# Higher-order support

A problem with functions as values, lambdas or quantifiers over functions is
typically exported as THF (TH0, or TH1 when it is polymorphic).
With `vampire.irEncoding` enabled, the tactic also tries to produce a
[first-order encoding](IR_DESIGN.md#first-order-encoding) in TF0 or TF1.
It can race the two renderings when parallel workers are available.
Use `vampire_export` to inspect the available renderings.

Replay supports certified substitutions, constrained equality inferences,
extensionality, Boolean rules, quantified proxies and selected choice axioms.
Atomic domains require checked inhabitation evidence. `Bool` and `Prop`
remain distinct. Coverage is experimental: unsupported terms or certificates
can prevent reconstruction even when Vampire finds a proof.

See [certificate requirements](VAMPIRE_HO_CERTIFICATES.md) and
[options](TACTIC_OPTIONS.md).
