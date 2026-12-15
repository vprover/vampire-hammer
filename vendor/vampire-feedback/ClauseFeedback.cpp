#include "ClauseFeedback.hpp"
#include "Kernel/Clause.hpp"

#include <algorithm>
#include <array>
#include <climits>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <iostream>
#include <mutex>
#include <unistd.h>

namespace ClauseFeedback {
namespace {

const bool enabled = [] {
  auto value = std::getenv("VAMPIRE_HAMMER_FEEDBACK");
  return value && std::strcmp(value, "1") == 0;
}();

// Only copied values survive an activation. The timeout thread must never
// walk the active set or format a clause being simplified or deleted.
struct Entry {
  unsigned score = 0;
  char text[384] = {};
};
static_assert(sizeof(Entry) <= PIPE_BUF, "each worker write must be atomic");
using Sample = std::array<Entry, 8>;
Sample best{};
std::mutex guard;
bool inPortfolio = false;
int channel[2] = {-1, -1};

void insert(const Entry& entry)
{
  if (entry.score <= best.back().score)
    return;
  auto it = std::find_if(best.begin(), best.end(), [&](const Entry& old) {
    return std::strcmp(old.text, entry.text) == 0;
  });
  if (it == best.end())
    it = best.end() - 1;
  else if (it->score >= entry.score)
    return;
  while (it != best.begin() && (it-1)->score < entry.score) {
    *it = *(it-1);
    --it;
  }
  *it = entry;
}

} // namespace

void observe(Kernel::Clause* clause)
{
  if (!enabled || !clause->derivedFromGoal() || clause->isEmpty() ||
      clause->size() > 4 || clause->weight() > 64 || clause->isPureTheoryDescendant())
    return;

  // Prefer clauses produced during search to the preprocessed goal.
  // Within that tier, prefer units, compact clauses and ground literals.
  const unsigned score = 1 + (clause->isFromPreprocessing() ? 0 : 160) +
      (clause->size() == 1 ? 32 : 0) + (4 - clause->size()) * 8 +
      (64 - clause->weight()) + (clause->isGround() ? 8 : 0) + (clause->noSplits() ? 4 : 0);
  if (score <= best.back().score)
    return;
  const auto text = clause->literalsOnlyToString();
  Entry entry{score};
  if (text.empty() || text.size() >= sizeof(entry.text) ||
      text.find_first_of("\r\n\0", 0, 3) != std::string::npos)
    return;
  std::memcpy(entry.text, text.data(), text.size());
  std::lock_guard lock(guard);
  insert(entry);
}

void report(std::ostream& out, bool model)
{
  if (!enabled)
    return;
  Sample snapshot;
  {
    std::lock_guard lock(guard);
    snapshot = best;
  }
  // Send best first. Non-blocking, atomic writes let a worker exit even
  // when the parent is waiting and the pipe is full. A winning model
  // travels in Vampire's usual result file. A refutation calls neither.
  if (inPortfolio && !model) {
    if (channel[1] >= 0)
      for (const auto& entry : snapshot)
        if (!entry.score || ::write(channel[1], &entry, sizeof(entry)) != sizeof(entry))
          break;
    return;
  }
  out << "% VH_FEEDBACK 1\n";
  for (const auto& entry : snapshot)
    if (entry.score)
      out << "% VH_CLAUSE " << entry.score << ' ' << entry.text << '\n';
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

void collectWorker()
{
  if (channel[0] < 0)
    return;
  Entry entry;
  while (::read(channel[0], &entry, sizeof(entry)) == sizeof(entry))
    insert(entry);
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
