# Higher-order support

A problem with functions as values, lambdas or quantifiers over functions is
exported as THF (TH0, or TH1 when it is polymorphic). Its first-order encoding
(applications through `app`, lifted lambdas, extensionality axioms) is
searched concurrently as TF0/TF1; see the first-order encoding section of the
[IR design](IR_DESIGN.md). `vampire.irEncoding` and `vampire.irEncodingFirst`
control the encoding, and `vampire_export` logs every rendering.

Replay supports certified substitutions, constrained equality inferences,
extensionality, Boolean rules, quantified proxies and selected choice axioms.
Atomic domains require checked inhabitation evidence. `Bool` and `Prop`
remain distinct. Coverage is experimental: unsupported terms or certificates
can prevent reconstruction even when Vampire finds a proof.

See [certificate requirements](VAMPIRE_HO_CERTIFICATES.md) and
[options](TACTIC_OPTIONS.md).
