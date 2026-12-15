import Lean
import Std.Sync.Mutex

/-!
# Persistent proof data

The cache carries no code or environment declarations. A reader must still
check an expression in the current Lean environment before using it as a
proof. The filename is an index only, and the complete key is checked on
every read. Corrupt or unsupported entries are cache misses.
-/

namespace VampireHammer.IR.DiskCache

open Lean

private inductive NamePart
  | text (value : String)
  | numeral (value : Nat)
  deriving ToJson, FromJson

private abbrev WireName := List NamePart

private def encodeName (name : Name) : WireName :=
  let rec go (name : Name) (parts : WireName) :=
    match name with
    | .anonymous => parts
    | .str parent value => go parent (.text value :: parts)
    | .num parent value => go parent (.numeral value :: parts)
  go name []

private def decodeName (parts : WireName) : Name :=
  parts.foldl (fun name part => match part with
    | .text value => .str name value
    | .numeral value => .num name value) .anonymous

private inductive WireData
  | text (value : String)
  | flag (value : Bool)
  | name (value : WireName)
  | natural (value : Nat)
  | integer (value : Int)
  deriving ToJson, FromJson

private def encodeValue : DataValue → Option WireData
  | .ofString value => some (.text value)
  | .ofBool value => some (.flag value)
  | .ofName value => some (.name (encodeName value))
  | .ofNat value => some (.natural value)
  | .ofInt value => some (.integer value)
  | .ofSyntax _ => none

private def decodeValue : WireData → DataValue
  | .text value => .ofString value
  | .flag value => .ofBool value
  | .name value => .ofName (decodeName value)
  | .natural value => .ofNat value
  | .integer value => .ofInt value

private inductive WireLevel
  | zero
  | succ (previous : Nat)
  | max (left right : Nat)
  | imax (left right : Nat)
  | param (name : WireName)
  deriving ToJson, FromJson

private inductive WireBinder
  | explicit | implicit | strictImplicit | instImplicit
  deriving ToJson, FromJson

private def encodeBinder : BinderInfo → WireBinder
  | .default => .explicit
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

private def decodeBinder : WireBinder → BinderInfo
  | .explicit => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

private inductive WireExpr
  | bvar (index : Nat)
  | sort (level : Nat)
  | const (name : WireName) (levels : List Nat)
  | app (fn arg : Nat)
  | lam (name : WireName) (domain body : Nat) (binder : WireBinder)
  | forallE (name : WireName) (domain body : Nat) (binder : WireBinder)
  | letE (name : WireName) (type value body : Nat) (nondep : Bool)
  | natural (value : Nat)
  | text (value : String)
  | mdata (entries : List (WireName × WireData)) (value : Nat)
  | proj (type : WireName) (index value : Nat)
  deriving ToJson, FromJson

private structure WireEntry where
  format : String
  leanVersion : String
  key : String
  levels : Array WireLevel
  expressions : Array WireExpr
  root : Nat
  deriving ToJson, FromJson

private def wireFormat := "vampire-hammer-proof-1"
private def toolchain := s!"{Lean.versionString}:{Lean.githash}"
private def maxNodes : Nat := 262144
private def maxBytes : Nat := 32 * 1024 * 1024

private structure Encoding where
  levels : Array WireLevel := #[]
  expressions : Array WireExpr := #[]
  levelIds : Std.HashMap Level Nat := {}
  expressionIds : ExprStructMap Nat := {}

private abbrev EncodeM := StateT Encoding Option

private partial def encodeLevel (level : Level) : EncodeM Nat := do
  if let some id := (← get).levelIds[level]? then return id
  let node ← match level with
    | .zero => pure .zero
    | .succ u => pure (.succ (← encodeLevel u))
    | .max u v => pure (.max (← encodeLevel u) (← encodeLevel v))
    | .imax u v => pure (.imax (← encodeLevel u) (← encodeLevel v))
    | .param name => pure (.param (encodeName name))
    | .mvar _ => failure
  let id := (← get).levels.size
  guard (id < maxNodes)
  modify fun state => { state with
    levels := state.levels.push node
    levelIds := state.levelIds.insert level id }
  return id

private partial def encodeExpr (expr : Expr) : EncodeM Nat := do
  let key : ExprStructEq := ⟨expr⟩
  if let some id := (← get).expressionIds[key]? then return id
  let node ← match expr with
    | .bvar index => pure (.bvar index)
    | .sort level => pure (.sort (← encodeLevel level))
    | .const name levels =>
      guard (name != ``sorryAx)
      pure (.const (encodeName name) (← levels.mapM encodeLevel))
    | .app fn arg => pure (.app (← encodeExpr fn) (← encodeExpr arg))
    | .lam name domain body binder =>
      pure (.lam (encodeName name) (← encodeExpr domain) (← encodeExpr body) (encodeBinder binder))
    | .forallE name domain body binder =>
      pure (.forallE (encodeName name) (← encodeExpr domain) (← encodeExpr body) (encodeBinder binder))
    | .letE name type value body nondep =>
      pure (.letE (encodeName name) (← encodeExpr type) (← encodeExpr value) (← encodeExpr body) nondep)
    | .lit (.natVal value) => pure (.natural value)
    | .lit (.strVal value) => pure (.text value)
    | .mdata data value =>
      -- Scalar annotations round-trip. Skip the entire entry if it contains
      -- syntax metadata, whose provenance this format cannot preserve.
      let entries ← data.entries.mapM fun (name, entry) => do
        let some entry := encodeValue entry | failure
        return (encodeName name, entry)
      pure (.mdata entries (← encodeExpr value))
    | .proj type index value => pure (.proj (encodeName type) index (← encodeExpr value))
    | .fvar _ | .mvar _ => failure
  let id := (← get).expressions.size
  guard (id < maxNodes)
  modify fun state => { state with
    expressions := state.expressions.push node
    expressionIds := state.expressionIds.insert key id }
  return id

private def closed (expr : Expr) : Bool :=
  !expr.hasFVar && !expr.hasMVar && !expr.hasLooseBVars

private def encode (key : String) (proof : Expr) : Option WireEntry := do
  guard (closed proof)
  let (root, state) ← (encodeExpr proof).run {}
  return {
    format := wireFormat
    leanVersion := toolchain
    key := key
    levels := state.levels
    expressions := state.expressions
    root := root
  }

-- A node can refer only to earlier nodes. Decoding the arrays in order
-- rejects cyclic or out-of-range references and restores shared objects.
private def decodeLevels (nodes : Array WireLevel) : Option (Array Level) :=
  nodes.foldlM (fun (levels : Array Level) node => do
    let level ← match node with
      | .zero => pure .zero
      | .succ u => pure (.succ (← levels[u]?))
      | .max u v => pure (.max (← levels[u]?) (← levels[v]?))
      | .imax u v => pure (.imax (← levels[u]?) (← levels[v]?))
      | .param name => pure (.param (decodeName name))
    return levels.push level) #[]

private def decodeExpressions (levels : Array Level) (nodes : Array WireExpr) : Option (Array Expr) :=
  nodes.foldlM (fun (exprs : Array Expr) node => do
    let expr ← match node with
      | .bvar index => pure (.bvar index)
      | .sort level => pure (.sort (← levels[level]?))
      | .const name args =>
        let name := decodeName name
        guard (name != ``sorryAx)
        pure (.const name (← args.mapM (fun level => levels[level]?)))
      | .app fn arg => pure (.app (← exprs[fn]?) (← exprs[arg]?))
      | .lam name domain body binder =>
        pure (.lam (decodeName name) (← exprs[domain]?) (← exprs[body]?) (decodeBinder binder))
      | .forallE name domain body binder =>
        pure (.forallE (decodeName name) (← exprs[domain]?) (← exprs[body]?) (decodeBinder binder))
      | .letE name type value body nondep =>
        pure (.letE (decodeName name) (← exprs[type]?) (← exprs[value]?) (← exprs[body]?) nondep)
      | .natural value => pure (.lit (.natVal value))
      | .text value => pure (.lit (.strVal value))
      | .mdata entries value =>
        let data : MData := ⟨entries.map (fun (name, entry) => (decodeName name, decodeValue entry))⟩
        pure (.mdata data (← exprs[value]?))
      | .proj type index value => pure (.proj (decodeName type) index (← exprs[value]?))
    return exprs.push expr) #[]

private def decode (key : String) (entry : WireEntry) : Option Expr := do
  guard (entry.format == wireFormat && entry.leanVersion == toolchain && entry.key == key)
  guard (entry.levels.size ≤ maxNodes && entry.expressions.size ≤ maxNodes)
  let levels ← decodeLevels entry.levels
  let exprs ← decodeExpressions levels entry.expressions
  let proof ← exprs[entry.root]?
  guard (closed proof)
  return proof

-- The wire format uses only integer JSON literals and shallow containers.
-- Limit parser nesting and decimal expansion before parsing untrusted data.
private def boundedJson (bytes : ByteArray) : Bool := Id.run do
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  let mut digits := 0
  for byte in bytes do
    if quoted then
      if escaped then escaped := false
      else if byte == 92 then escaped := true
      else if byte == 34 then quoted := false
    else
      if byte >= 48 && byte <= 57 then
        digits := digits + 1
        if digits > 1024 then return false
      else
        if digits > 0 && (byte == 46 || byte == 69 || byte == 101) then return false
        digits := 0
      if byte == 34 then quoted := true
      else if byte == 91 || byte == 123 then
        depth := depth + 1
        if depth > 64 then return false
      else if byte == 93 || byte == 125 then
        if depth == 0 then return false
        depth := depth - 1
  return !quoted && depth == 0

private def entryPath (dir : System.FilePath) (key : String) : System.FilePath :=
  dir / s!"proof-{hash key}.json"

private def readBounded (path : System.FilePath) : IO (Option ByteArray) := do
  let metadata ← path.symlinkMetadata
  unless metadata.type == .file && metadata.byteSize.toNat ≤ maxBytes do return none
  let handle ← IO.FS.Handle.mk path .read
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← handle.read 65536
    if chunk.isEmpty then return some bytes
    if bytes.size + chunk.size > maxBytes then return none
    bytes := bytes ++ chunk
  return none

/-- Read closed proof data with a matching complete key. -/
def read? (dir : System.FilePath) (key : String) : IO (Option Expr) := do
  try
    let some bytes ← readBounded (entryPath dir key) | return none
    unless boundedJson bytes do return none
    let some input := String.fromUTF8? bytes | return none
    let .ok json := Json.parse input | return none
    let .ok entry := fromJson? json | return none
    return decode key entry
  catch _ => return none

private initialize temporaryIds : Std.Mutex Nat ← Std.Mutex.new 0

private def writeTemporary (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let handle ← IO.FS.Handle.mk path .writeNew
  try
    handle.write bytes
    handle.flush
  catch error =>
    try IO.FS.removeFile path catch _ => pure ()
    throw error

private def publish (dir path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  IO.FS.createDirAll dir
  let id ← temporaryIds.atomically do
    let next ← get
    set (next + 1)
    return next
  let temp := dir / s!".tmp-{← IO.Process.getPID}-{← IO.monoNanosNow}-{id}"
  writeTemporary temp bytes
  try
    IO.FS.rename temp path
  finally
    try IO.FS.removeFile temp catch _ => pure ()

/-- Atomically replace one entry with closed, supported proof data. -/
def write (dir : System.FilePath) (key : String) (proof : Expr) : IO Unit := do
  let some entry := encode key proof | return
  let bytes := (toJson entry).compress.toUTF8
  unless bytes.size ≤ maxBytes && boundedJson bytes do return
  try publish dir (entryPath dir key) bytes catch _ => pure ()

/-- Encode a closed expression for use in a key, retaining binder names and
    annotations and visiting repeated subterms through the shared node table. -/
def exprKey? (expr : Expr) : Option String := do
  let entry ← encode "" expr
  let key := (toJson entry).compress
  guard (key.utf8ByteSize ≤ maxBytes)
  return key

end VampireHammer.IR.DiskCache
