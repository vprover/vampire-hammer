#include "ClauseFeedback.hpp"
#include "Kernel/Clause.hpp"

#include <algorithm>
#include <array>
#include <bitset>
#include <climits>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <iostream>
#include <mutex>
#include <sstream>
#include <type_traits>
#include <unordered_map>
#include <unistd.h>

namespace ClauseFeedback {
namespace {

using Kernel::Clause;

const auto mode = std::getenv("VAMPIRE_HAMMER_FEEDBACK");
const bool aware = mode && std::strcmp(mode, "2") == 0;
const bool enabled = aware || (mode && std::strcmp(mode, "1") == 0);

// In version two, Lean supplies exactly the symbols with global interpretations.
// Fresh solver symbols and local variables alone cannot guide theorem lookup.
const auto keys = [] {
  std::unordered_map<std::string, unsigned> tokens;
  if (aware) {
    if (auto value = std::getenv("VAMPIRE_HAMMER_FEEDBACK_SYMBOLS")) {
      std::istringstream input(value);
      std::string word;
      while (input >> word)
        tokens.emplace(word, tokens.size());
    }
  }
  return tokens;
}();

// Lean keeps the best score per symbol. Within either ranking a second
// clause with exactly the same keys adds no evidence. For larger signatures
// still filter by exact tokens, but deduplicate by text.
using KeySet = std::bitset<256>;

bool hasKey(const std::string& text, KeySet& found)
{
  if (keys.empty())
    return true;
  constexpr auto chars = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_$";
  auto start = text.find_first_of(chars);
  while (start != std::string::npos) {
    auto end = text.find_first_not_of(chars, start);
    auto key = keys.find(text.substr(start, end - start));
    if (key != keys.end()) {
      if (keys.size() > found.size())
        return true;
      found.set(key->second);
    }
    start = text.find_first_of(chars, end);
  }
  return found.any();
}

// Never retain a clause pointer. The timer only sees locked copies and
// cannot walk the inference graph or format a clause being deleted.
struct Entry {
  unsigned score = 0;
  unsigned number = 0;
  bool unresolved = false;
  char text[384] = {};
  KeySet symbols{};
};
static_assert(std::is_trivially_copyable_v<Entry> && sizeof(Entry) <= PIPE_BUF);
using Sample = std::array<Entry, 8>;
Sample best{}; // version one sample, or the productive ranking in version two
Sample mergedFrontier{}; // completed portfolio workers
// Candidates can be promoted or removed. Keep some spares until reporting.
std::array<Entry, 32> frontier{};
unsigned weakest = 0;
std::mutex guard;
bool inPortfolio = false;
int channel[2] = {-1, -1};

void insert(Sample& sample, const Entry& entry)
{
  if (entry.score <= sample.back().score)
    return;
  auto it = std::find_if(sample.begin(), sample.end(), [&](const Entry& old) {
    return entry.symbols.any() ? entry.symbols == old.symbols :
                                 std::strcmp(old.text, entry.text) == 0;
  });
  if (it == sample.end())
    it = sample.end() - 1;
  else if (it->score >= entry.score)
    return;
  while (it != sample.begin() && (it-1)->score < entry.score) {
    *it = *(it-1);
    --it;
  }
  *it = entry;
}

bool eligible(Clause* c)
{
  return c->derivedFromGoal() && !c->isEmpty() && c->size() <= 4 &&
         c->weight() <= 64 && !c->isPureTheoryDescendant();
}

unsigned compactness(Clause* c)
{
  return 1 + (c->size() == 1 ? 32 : 0) + (4 - c->size()) * 8 +
         (64 - c->weight()) + (c->isGround() ? 8 : 0) + (c->noSplits() ? 4 : 0);
}

void capture(Clause* c, unsigned score, bool unresolved)
{
  // Saturation is the only writer. Reject weak candidates before formatting.
  if (score <= (unresolved ? frontier[weakest].score : best.back().score))
    return;
  const auto text = c->literalsOnlyToString();
  Entry entry{score, c->number(), unresolved};
  if (text.empty() || text.size() >= sizeof(entry.text) ||
      text.find_first_of("\r\n\0", 0, 3) != std::string::npos || !hasKey(text, entry.symbols))
    return;
  std::memcpy(entry.text, text.data(), text.size());
  std::lock_guard lock(guard);
  if (!unresolved) {
    insert(best, entry);
    return;
  }
  frontier[weakest] = entry;
  weakest = std::min_element(frontier.begin(), frontier.end(),
    [](const Entry& a, const Entry& b) { return a.score < b.score; }) - frontier.begin();
}

void candidate(Clause* c, bool active)
{
  if (!eligible(c))
    return;
  // A short, all-negative consequence describes an outstanding obligation.
  // Active leaves have already survived the selected-clause checks.
  unsigned score = compactness(c) + (c->isFromPreprocessing() ? 0 : 100) +
                   (c->numPositiveLiterals() == 0 ? 32 : 0) + (active ? 16 : 0);
  capture(c, score, true);
}

} // namespace

void waiting(Clause* c)
{
  if (aware)
    candidate(c, false);
}

void forget(Clause* c)
{
  if (!aware || !c->derivedFromGoal())
    return;
  for (unsigned i = 0; i < frontier.size(); ++i) {
    if (frontier[i].score && frontier[i].number == c->number()) {
      std::lock_guard lock(guard);
      frontier[i].score = 0;
      weakest = i;
      return;
    }
  }
}

void observe(Clause* c)
{
  if (!enabled || !c->derivedFromGoal())
    return;
  if (!aware) {
    // Preserve the original active-clause strategy and scoring.
    if (eligible(c))
      capture(c, compactness(c) + (c->isFromPreprocessing() ? 0 : 160), false);
    return;
  }
  if (!c->isFromPreprocessing()) {
    // Only credit actual inferences whose conclusion survived to activation.
    // Rank the parent by its best such child, rewarding a reduction.
    unsigned childBonus = eligible(c) ? compactness(c) / 2 : 0;
    auto& inference = c->inference();
    auto it = inference.iterator();
    while (inference.hasNext(it)) {
      auto unit = inference.next(it);
      if (!unit->isClause())
        continue;
      auto parent = unit->asClause();
      if (!eligible(parent))
        continue;
      forget(parent);
      unsigned score = compactness(parent) + (parent->isFromPreprocessing() ? 0 : 52) +
                       childBonus + (c->weight() < parent->weight() ? 32 : 0);
      capture(parent, score, false);
    }
  }
  candidate(c, true);
}

void report(std::ostream& out, bool model)
{
  if (!enabled)
    return;
  Sample productive, unresolved;
  {
    std::lock_guard lock(guard);
    productive = best;
    unresolved = mergedFrontier;
    if (aware)
      for (const auto& entry : frontier)
        if (entry.score)
          insert(unresolved, entry);
  }
  // Alternate rankings in the pipe so even a short read budget covers both.
  // A winning model travels in Vampire's usual result file. A refutation
  // calls neither. Non-blocking atomic writes cannot hold up worker exit.
  if (inPortfolio && !model) {
    if (channel[1] >= 0)
      for (unsigned i = 0; i < productive.size(); ++i)
        for (auto entry : {&productive[i], &unresolved[i]})
          if (entry->score && ::write(channel[1], entry, sizeof(Entry)) != sizeof(Entry))
            return;
    return;
  }
  out << "% VH_FEEDBACK " << (aware ? 2 : 1) << '\n';
  for (const auto& entry : productive)
    if (entry.score)
      out << (aware ? "% VH_PRODUCTIVE " : "% VH_CLAUSE ") << entry.score << ' ' << entry.text << '\n';
  for (const auto& entry : unresolved)
    if (entry.score)
      out << "% VH_UNRESOLVED " << entry.score << ' ' << entry.text << '\n';
  out.flush();
}

void beginPortfolio()
{
  if (!enabled)
    return;
  inPortfolio = true;
  if (::pipe(channel) == 0 &&
      (::fcntl(channel[0], F_SETFL, O_NONBLOCK) < 0 ||
       ::fcntl(channel[1], F_SETFL, O_NONBLOCK) < 0)) {
    ::close(channel[0]);
    ::close(channel[1]);
    channel[0] = channel[1] = -1;
  }
}

void beginWorker()
{
  // Failed workers contribute to the parent's aggregate. A model must
  // describe its own saturation run, without samples inherited at fork.
  if (aware) {
    best = {};
    mergedFrontier = {};
  }
}

void collectWorker()
{
  if (channel[0] < 0)
    return;
  Entry entry;
  while (::read(channel[0], &entry, sizeof(entry)) == sizeof(entry))
    insert(entry.unresolved ? mergedFrontier : best, entry);
}

void endPortfolio(bool success)
{
  if (!inPortfolio)
    return;
  inPortfolio = false;
  if (channel[0] >= 0) {
    collectWorker();
    ::close(channel[0]);
    ::close(channel[1]);
    channel[0] = channel[1] = -1;
  }
  if (!success)
    report(std::cout);
}

} // namespace ClauseFeedback
