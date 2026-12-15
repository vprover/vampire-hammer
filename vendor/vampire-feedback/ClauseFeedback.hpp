#pragma once

#include <iosfwd>

namespace Kernel { class Clause; }

// Opt-in observations for the Lean hammer. Never add anything to a proof.
namespace ClauseFeedback {
void observe(Kernel::Clause* clause);
void report(std::ostream& out, bool model = false);
void beginPortfolio();
void collectWorker();
void endPortfolio(bool success);
}
