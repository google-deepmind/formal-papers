module

public meta import Batteries.Linter.Basic
public meta import PaperLib.Meta.Linter.Common
public meta import Lean.Linter.Basic

/-!
# `PaperLib.Meta.Linter.StructurePropField`

Flags `structure` and `class` declarations with fields of type `Prop` or
`... → Prop`, preventing unconstrained propositions or predicates from being
bundled inside data/hypothesis records.

Provides both:
1. `@[env_linter] public def structurePropField` — zero-import post-build environment
   linter executed automatically by `lake exe runLinter` across all `PaperLib` and
   `Papers` `.olean`s without requiring `import PaperLib.Meta` in library headers.
2. `structurePropFieldLinter` — opt-in command syntax linter retained for interactive use.
-/

public meta section

open Lean Elab Meta Command Linter

/-- The `structurePropField` linter option. -/
register_option linter.structurePropField : Bool := {
  defValue := true
  descr :=
    "if true, warns when a structure field has type Prop or (... → Prop), indicating an " ++
    "unconstrained bundled proposition or predicate"
}

/-- Returns `true` when `type` reduces under `whnfR` to `Prop` after stripping `∀`/`→` binders. -/
partial def isUnconstrainedPropOrPred (type : Expr) : MetaM Bool := do
  let t ← whnfR type
  match t with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun x ↦ isUnconstrainedPropOrPred (b.instantiate1 x)
  | .sort .zero => return true
  | _ => return false

open Batteries.Linter in
/-- Post-build environment linter flagging `structure`/`class` declarations with
direct (non-subobject) fields of type `Prop` or `... → Prop`. -/
@[env_linter] public def structurePropField : Batteries.Linter where
  noErrorsFound := "No structures with unconstrained Prop or (... → Prop) fields"
  errorsFound := "FOUND structures with unconstrained Prop or (... → Prop) fields"
  test declName := do
    if declName.isInternal || (← isAutoDecl declName) then return none
    let env ← getEnv
    let some structInfo := getStructureInfo? env declName | return none
    let mut badFields : Array Name := #[]
    for fieldInfo in structInfo.fieldInfo do
      if fieldInfo.subobject?.isNone then
        if let some constInfo := env.find? fieldInfo.projFn then
          if ← isUnconstrainedPropOrPred constInfo.type then
            badFields := badFields.push fieldInfo.fieldName
    if badFields.isEmpty then return none
    let names := ", ".intercalate (badFields.toList.map toString)
    return m!"structure field(s) [{names}] have type `Prop` or `... → Prop`;       do not bundle unconstrained propositions or predicates inside structures"

/-- Warns when a `structure` or `class` field has type `Prop` or `... → Prop`. -/
@[simp] def structurePropFieldLinter : Linter where
  run := withSetOptionIn fun stx ↦ do
    unless getLinterValue linter.structurePropField (← getLinterOptions) do return
    let some structStx := stx.find? (·.getKind == ``Lean.Parser.Command.structure) | return
    let declId := structStx[1][0].getId
    let env ← getEnv
    let currNs ← getCurrNamespace
    let candidates := [currNs ++ declId, declId.replacePrefix `_root_ .anonymous, declId]
    let some structInfo := candidates.findSome? (getStructureInfo? env) | return
    for fieldInfo in structInfo.fieldInfo do
      if fieldInfo.subobject?.isNone then
        if let some constInfo := env.find? fieldInfo.projFn then
          let isPropField ← liftTermElabM (isUnconstrainedPropOrPred constInfo.type)
          if isPropField then
            Linter.logLintIf linter.structurePropField structStx[1][0]
              m!"Structure field '{fieldInfo.fieldName}' has type `Prop` or `... → Prop`. \
                Do not bundle unconstrained propositions or predicates inside structures."

initialize addLinter structurePropFieldLinter

end
