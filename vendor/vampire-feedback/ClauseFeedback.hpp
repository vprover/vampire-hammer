#pragma once

#include <iosfwd>

namespace Kernel { class Clause; }

// Opt-in observations for the Lean hammer. Never add anything to a proof.
namespace ClauseFeedback {
void observe(Kernel::Clause* clause);
void waiting(Kernel::Clause* clause);
void forget(Kernel::Clause* clause);
void report(std::ostream& out, bool model = false);
void beginPortfolio();
void beginWorker();
void collectWorker();
void endPortfolio(bool success);
}
