module

public import PaperLib.Optimization.IntervalContractor.IntervalArith

/-!
# Syntax-Tree Propagation (`HC4Revise`) and Awake-Set Fixed-Point Propagation

Forward-backward arithmetic syntax-tree propagation (`HC4Revise`) and awake-set fixed-point
constraint propagation over `Interval` and `NonemptyInterval`:

1. **Arithmetic syntax trees and `HC4Revise` contractors (`Optimization`)**: recursive syntax
   trees `IntervalExpr`, variable support `IntervalExpr.vars`, point evaluation `IntervalExpr.eval`,
   bottom-up enclosure `IntervalExpr.evalInterval` (fundamental interval enclosure theorem),
   top-down backward propagation `IntervalExpr.propagate` (contractance and soundness across
   repeated variables), equality/inequality contractors `hc4ReviseEq`, `hc4ReviseLe`,
   `hc4ReviseIcc`, and a concrete `Fin 2 → ℝ` benchmark.
2. **Scope-local contractors and awake-set fixed-point propagation (`Optimization`)**: variable
   scope locality `IsScopeLocal` (satisfied by cylindrical lifts `cylindricalContractor` of
   coordinate contractors such as `finsetHullContractor` and by `HC4Revise` contractors), awake-set
   state carrier `AwakeState`, transition `awakeStep`, reachable states `AwakeReachable`, loop
   invariants (contractance, completeness, and awake-complement stationarity), simultaneous
   fixed-point characterization, and explicit finite-step termination bounds over closed box
   families.

## Main declarations

- **Syntax trees and `HC4Revise`**: `Optimization.IntervalExpr`, `Optimization.IntervalExpr.vars`,
  `Optimization.IntervalExpr.eval`, `Optimization.IntervalExpr.evalInterval`,
  `Optimization.IntervalExpr.mem_evalInterval`, `Optimization.IntervalExpr.propagate`,
  `Optimization.IntervalExpr.propagate_le`, `Optimization.IntervalExpr.mem_propagate`,
  `Optimization.hc4ReviseEq`, `Optimization.hc4ReviseLe`, `Optimization.hc4ReviseIcc`,
  `Optimization.isContractor_hc4ReviseEq`, `Optimization.isContractor_hc4ReviseLe`,
  `Optimization.isContractor_hc4ReviseIcc`, `Optimization.fin2_hc4Revise_benchmark`.
- **Scope locality and awake-set propagation**: `Optimization.AwakeState`,
  `Optimization.IsScopeLocal`, `Optimization.cylindricalContractor`,
  `Optimization.isContractor_cylindricalContractor`,
  `Optimization.isScopeLocal_cylindricalContractor`,
  `Optimization.isContractor_and_scopeLocal_cylindrical_finsetHull`,
  `Optimization.isScopeLocal_hc4ReviseEq`, `Optimization.isScopeLocal_hc4ReviseLe`,
  `Optimization.isScopeLocal_hc4ReviseIcc`, `Optimization.awakeStep`, `Optimization.AwakeReachable`,
  `Optimization.AwakeReachable.box_le`, `Optimization.AwakeReachable.inter_iInter_subset`,
  `Optimization.AwakeReachable.fixedPoint_of_notMem_awake`,
  `Optimization.AwakeReachable.forall_fixedPoint_of_awake_eq_empty`,
  `Optimization.AwakeReachable.greatest_common_fixedPoint`, `Optimization.awakePotential`,
  `Optimization.awakePotential_awakeStep_lt`, `Optimization.awake_strict_contractions_le`,
  `Optimization.awake_trace_length_le`, `Optimization.exists_awakeReachable_fixedPoint_of_closed`.

## References

* Charlie Vanaret, *Interval constraint programming for globally solving catalog-based
  categorical optimization*, arXiv:2104.03652 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set

namespace Optimization

/-! ### Arithmetic syntax trees and `HC4Revise` contractors -/

/-- Recursive arithmetic syntax trees over variable index type `V`. -/
inductive IntervalExpr (V : Type*) where
  /-- Leaf variable node reading coordinate `v : V`. -/ | var (v : V) : IntervalExpr V
  /-- Leaf real scalar constant node. -/ | const (c : ℝ) : IntervalExpr V
  /-- Unary arithmetic negation node. -/ | neg (e : IntervalExpr V) : IntervalExpr V
  /-- Binary addition node. -/ | add (e₁ e₂ : IntervalExpr V) : IntervalExpr V
  /-- Binary subtraction node. -/ | sub (e₁ e₂ : IntervalExpr V) : IntervalExpr V
  /-- Binary multiplication node. -/ | mul (e₁ e₂ : IntervalExpr V) : IntervalExpr V
  /-- Unary exact-range squaring node. -/ | sq (e : IntervalExpr V) : IntervalExpr V
  /-- Unary cubing node. -/ | cube (e : IntervalExpr V) : IntervalExpr V

namespace IntervalExpr

section Eval
variable {V : Type*}

/-- Set of leaf variables occurring in an arithmetic syntax tree `e`. -/
def vars : IntervalExpr V → Set V
  | var v => {v} | const _ => ∅ | neg e | sq e | cube e => e.vars
  | add e₁ e₂ | sub e₁ e₂ | mul e₁ e₂ => e₁.vars ∪ e₂.vars

theorem vars_def (e : IntervalExpr V) :
    e.vars = match e with
      | var v => {v} | const _ => ∅ | neg e₁ | sq e₁ | cube e₁ => e₁.vars
      | add e₁ e₂ | sub e₁ e₂ | mul e₁ e₂ => e₁.vars ∪ e₂.vars := by cases e <;> rfl

@[simp] theorem vars_var (v : V) : (var v).vars = {v} := rfl

@[simp] theorem vars_const (c : ℝ) : (const c : IntervalExpr V).vars = ∅ := rfl

@[simp] theorem vars_neg (e : IntervalExpr V) : (neg e).vars = e.vars := rfl

@[simp] theorem vars_add (e₁ e₂ : IntervalExpr V) : (add e₁ e₂).vars = e₁.vars ∪ e₂.vars := rfl

@[simp] theorem vars_sub (e₁ e₂ : IntervalExpr V) : (sub e₁ e₂).vars = e₁.vars ∪ e₂.vars := rfl

@[simp] theorem vars_mul (e₁ e₂ : IntervalExpr V) : (mul e₁ e₂).vars = e₁.vars ∪ e₂.vars := rfl

@[simp] theorem vars_sq (e : IntervalExpr V) : (sq e).vars = e.vars := rfl

@[simp] theorem vars_cube (e : IntervalExpr V) : (cube e).vars = e.vars := rfl

/-- Real point evaluation of an arithmetic syntax tree `e` at `z : V → ℝ`. -/
def eval : IntervalExpr V → (V → ℝ) → ℝ
  | var v, z => z v | const c, _ => c | neg e, z => -e.eval z
  | add e₁ e₂, z => e₁.eval z + e₂.eval z | sub e₁ e₂, z => e₁.eval z - e₂.eval z
  | mul e₁ e₂, z => e₁.eval z * e₂.eval z
  | sq e, z => (e.eval z) ^ 2 | cube e, z => (e.eval z) ^ 3

theorem eval_def (e : IntervalExpr V) (z : V → ℝ) :
    e.eval z = match e with
      | var v => z v | const c => c | neg e₁ => -e₁.eval z
      | add e₁ e₂ => e₁.eval z + e₂.eval z | sub e₁ e₂ => e₁.eval z - e₂.eval z
      | mul e₁ e₂ => e₁.eval z * e₂.eval z
      | sq e₁ => (e₁.eval z) ^ 2 | cube e₁ => (e₁.eval z) ^ 3 := by cases e <;> rfl

@[simp] theorem eval_var (v : V) (z : V → ℝ) : (var v).eval z = z v := rfl

@[simp] theorem eval_const (c : ℝ) (z : V → ℝ) : (const c).eval z = c := rfl

@[simp] theorem eval_neg (e : IntervalExpr V) (z : V → ℝ) : (neg e).eval z = -e.eval z := rfl

@[simp] theorem eval_add (e₁ e₂ : IntervalExpr V) (z : V → ℝ) :
    (add e₁ e₂).eval z = e₁.eval z + e₂.eval z := rfl

@[simp] theorem eval_sub (e₁ e₂ : IntervalExpr V) (z : V → ℝ) :
    (sub e₁ e₂).eval z = e₁.eval z - e₂.eval z := rfl

@[simp] theorem eval_mul (e₁ e₂ : IntervalExpr V) (z : V → ℝ) :
    (mul e₁ e₂).eval z = e₁.eval z * e₂.eval z := rfl

@[simp] theorem eval_sq (e : IntervalExpr V) (z : V → ℝ) : (sq e).eval z = (e.eval z) ^ 2 := rfl

@[simp] theorem eval_cube (e : IntervalExpr V) (z : V → ℝ) :
    (cube e).eval z = (e.eval z) ^ 3 := rfl

/-- Bottom-up forward interval evaluation of `e` under environment `env : V → Interval ℝ`. -/
noncomputable def evalInterval : IntervalExpr V → (V → Interval ℝ) → Interval ℝ
  | var v, env => env v | const c, _ => Interval.pure c
  | neg e, env => -(e.evalInterval env)
  | add e₁ e₂, env => e₁.evalInterval env + e₂.evalInterval env
  | sub e₁ e₂, env => e₁.evalInterval env - e₂.evalInterval env
  | mul e₁ e₂, env => Interval.realMul (e₁.evalInterval env) (e₂.evalInterval env)
  | sq e, env => Interval.realSq (e.evalInterval env)
  | cube e, env => Interval.realCube (e.evalInterval env)

theorem evalInterval_def (e : IntervalExpr V) (env : V → Interval ℝ) :
    e.evalInterval env = match e with
      | var v => env v | const c => Interval.pure c
      | neg e₁ => -(e₁.evalInterval env)
      | add e₁ e₂ => e₁.evalInterval env + e₂.evalInterval env
      | sub e₁ e₂ => e₁.evalInterval env - e₂.evalInterval env
      | mul e₁ e₂ => Interval.realMul (e₁.evalInterval env) (e₂.evalInterval env)
      | sq e₁ => Interval.realSq (e₁.evalInterval env)
      | cube e₁ => Interval.realCube (e₁.evalInterval env) := by cases e <;> rfl

@[simp] theorem evalInterval_var (v : V) (env : V → Interval ℝ) :
    (var v).evalInterval env = env v := rfl

@[simp] theorem evalInterval_const (c : ℝ) (env : V → Interval ℝ) :
    (const c).evalInterval env = Interval.pure c := rfl

@[simp] theorem evalInterval_neg (e : IntervalExpr V) (env : V → Interval ℝ) :
    (neg e).evalInterval env = -(e.evalInterval env) := rfl

@[simp] theorem evalInterval_add (e₁ e₂ : IntervalExpr V) (env : V → Interval ℝ) :
    (add e₁ e₂).evalInterval env = e₁.evalInterval env + e₂.evalInterval env := rfl

@[simp] theorem evalInterval_sub (e₁ e₂ : IntervalExpr V) (env : V → Interval ℝ) :
    (sub e₁ e₂).evalInterval env = e₁.evalInterval env - e₂.evalInterval env := rfl

@[simp] theorem evalInterval_mul (e₁ e₂ : IntervalExpr V) (env : V → Interval ℝ) :
    (mul e₁ e₂).evalInterval env =
      Interval.realMul (e₁.evalInterval env) (e₂.evalInterval env) := rfl

@[simp] theorem evalInterval_sq (e : IntervalExpr V) (env : V → Interval ℝ) :
    (sq e).evalInterval env = Interval.realSq (e.evalInterval env) := rfl

@[simp] theorem evalInterval_cube (e : IntervalExpr V) (env : V → Interval ℝ) :
    (cube e).evalInterval env = Interval.realCube (e.evalInterval env) := rfl

/-- `evalInterval` depends only on the coordinate intervals of variables in `e.vars`. -/
theorem evalInterval_congr {e : IntervalExpr V} {env₁ env₂ : V → Interval ℝ}
    (h : ∀ v ∈ e.vars, env₁ v = env₂ v) : e.evalInterval env₁ = e.evalInterval env₂ := by
  induction e with
  | var v => exact h v (mem_singleton v) | const _ => rfl
  | neg _ ih | sq _ ih | cube _ ih => simp [ih h]
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    simp [ih₁ fun _ hv ↦ h _ (subset_union_left hv), ih₂ fun _ hv ↦ h _ (subset_union_right hv)]

/-- Inclusion monotonicity of bottom-up interval evaluation `IntervalExpr.evalInterval`. -/
theorem evalInterval_mono {env₁ env₂ : V → Interval ℝ} (h : ∀ v, env₁ v ≤ env₂ v)
    (e : IntervalExpr V) : e.evalInterval env₁ ≤ e.evalInterval env₂ := by
  induction e with
  | var v => exact h v | const _ => exact le_rfl | neg _ ih => exact Interval.neg_mono ih
  | add _ _ ih₁ ih₂ => exact Interval.add_mono ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact Interval.sub_mono ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact Interval.realMul_mono ih₁ ih₂
  | sq _ ih => exact Interval.realSq_mono ih | cube _ ih => exact Interval.realCube_mono ih

/-- Fundamental interval enclosure theorem: if `z v ∈ env v` for every variable `v`, then
`e.eval z ∈ e.evalInterval env`. -/
theorem mem_evalInterval {z : V → ℝ} {env : V → Interval ℝ} (hz : ∀ v, z v ∈ env v)
    (e : IntervalExpr V) : e.eval z ∈ e.evalInterval env := by
  induction e with
  | var v => exact hz v | const c => exact Interval.mem_pure_self c
  | neg _ ih => exact Interval.neg_mem_neg ih
  | add _ _ ih₁ ih₂ => exact Interval.add_mem_add ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact Interval.sub_mem_sub ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact Interval.mem_realMul ih₁ ih₂
  | sq _ ih => exact Interval.mem_realSq ih | cube _ ih => exact Interval.mem_realCube ih

end Eval

section Propagate
variable {V : Type*} [DecidableEq V]

/-- Top-down backward interval propagation across `e`: refines `env` with respect to
`e.eval z ∈ target`, updating the left operand environment before projecting onto the right. -/
noncomputable def propagate : IntervalExpr V → (V → Interval ℝ) → Interval ℝ → (V → Interval ℝ)
  | var v, env, target => Function.update env v (env v ⊓ target)
  | const c, env, target => by classical exact if c ∈ target then env else fun _ ↦ ⊥
  | neg e, env, target => e.propagate env (projNeg target (e.evalInterval env))
  | add e₁ e₂, env, target =>
    let env₁ := e₁.propagate env (projAddLeft target (e₁.evalInterval env) (e₂.evalInterval env))
    e₂.propagate env₁ (projAddRight target (e₁.evalInterval env₁) (e₂.evalInterval env))
  | sub e₁ e₂, env, target =>
    let env₁ := e₁.propagate env (projSubLeft target (e₁.evalInterval env) (e₂.evalInterval env))
    e₂.propagate env₁ (projSubRight target (e₁.evalInterval env₁) (e₂.evalInterval env))
  | mul e₁ e₂, env, target =>
    let env₁ := e₁.propagate env (projMulLeft target (e₁.evalInterval env) (e₂.evalInterval env))
    e₂.propagate env₁ (projMulRight target (e₁.evalInterval env₁) (e₂.evalInterval env))
  | sq e, env, target => e.propagate env (projSq target (e.evalInterval env))
  | cube e, env, target => e.propagate env (projCube target (e.evalInterval env))

theorem propagate_def (e : IntervalExpr V) (env : V → Interval ℝ) (target : Interval ℝ) :
    e.propagate env target = match e with
      | var v => Function.update env v (env v ⊓ target)
      | const c => by classical exact if c ∈ target then env else fun _ ↦ ⊥
      | neg e₁ => e₁.propagate env (projNeg target (e₁.evalInterval env))
      | add e₁ e₂ =>
        let d := e₁.propagate env (projAddLeft target (e₁.evalInterval env) (e₂.evalInterval env))
        e₂.propagate d (projAddRight target (e₁.evalInterval d) (e₂.evalInterval env))
      | sub e₁ e₂ =>
        let d := e₁.propagate env (projSubLeft target (e₁.evalInterval env) (e₂.evalInterval env))
        e₂.propagate d (projSubRight target (e₁.evalInterval d) (e₂.evalInterval env))
      | mul e₁ e₂ =>
        let d := e₁.propagate env (projMulLeft target (e₁.evalInterval env) (e₂.evalInterval env))
        e₂.propagate d (projMulRight target (e₁.evalInterval d) (e₂.evalInterval env))
      | sq e₁ => e₁.propagate env (projSq target (e₁.evalInterval env))
      | cube e₁ => e₁.propagate env (projCube target (e₁.evalInterval env)) := by cases e <;> rfl

@[simp] theorem propagate_var (v : V) (env : V → Interval ℝ) (target : Interval ℝ) :
    (var v).propagate env target = Function.update env v (env v ⊓ target) := rfl

/-- Constant propagation preserves `env` when `c ∈ target`. -/
theorem propagate_const_of_mem {c : ℝ} (env : V → Interval ℝ) {target : Interval ℝ}
    (hc : c ∈ target) : (const c).propagate env target = env := by
  classical rw [propagate_def]; exact ite_eq_left hc

/-- Constant propagation collapses the environment to `fun _ ↦ ⊥` when `c ∉ target`. -/
theorem propagate_const_of_notMem {c : ℝ} (env : V → Interval ℝ) {target : Interval ℝ}
    (hc : c ∉ target) : (const c).propagate env target = fun _ ↦ ⊥ := by
  classical rw [propagate_def]; exact ite_eq_right hc

@[simp] theorem propagate_neg (e : IntervalExpr V) (env : V → Interval ℝ) (target : Interval ℝ) :
    (neg e).propagate env target = e.propagate env (projNeg target (e.evalInterval env)) := rfl

@[simp] theorem propagate_add (e₁ e₂ : IntervalExpr V) (env : V → Interval ℝ)
    (target : Interval ℝ) :
    (add e₁ e₂).propagate env target =
      let env₁ := e₁.propagate env (projAddLeft target (e₁.evalInterval env) (e₂.evalInterval env))
      e₂.propagate env₁ (projAddRight target (e₁.evalInterval env₁) (e₂.evalInterval env)) := rfl

@[simp] theorem propagate_sub (e₁ e₂ : IntervalExpr V) (env : V → Interval ℝ)
    (target : Interval ℝ) :
    (sub e₁ e₂).propagate env target =
      let env₁ := e₁.propagate env (projSubLeft target (e₁.evalInterval env) (e₂.evalInterval env))
      e₂.propagate env₁ (projSubRight target (e₁.evalInterval env₁) (e₂.evalInterval env)) := rfl

@[simp] theorem propagate_mul (e₁ e₂ : IntervalExpr V) (env : V → Interval ℝ)
    (target : Interval ℝ) :
    (mul e₁ e₂).propagate env target =
      let env₁ := e₁.propagate env (projMulLeft target (e₁.evalInterval env) (e₂.evalInterval env))
      e₂.propagate env₁ (projMulRight target (e₁.evalInterval env₁) (e₂.evalInterval env)) := rfl

@[simp] theorem propagate_sq (e : IntervalExpr V) (env : V → Interval ℝ) (target : Interval ℝ) :
    (sq e).propagate env target = e.propagate env (projSq target (e.evalInterval env)) := rfl

@[simp] theorem propagate_cube (e : IntervalExpr V) (env : V → Interval ℝ) (target : Interval ℝ) :
    (cube e).propagate env target = e.propagate env (projCube target (e.evalInterval env)) := rfl

/-- Coordinatewise contractance of top-down syntax-tree propagation. -/
theorem propagate_le (e : IntervalExpr V) (env : V → Interval ℝ) (target : Interval ℝ) (v : V) :
    e.propagate env target v ≤ env v := by
  induction e generalizing env target with
  | var w =>
    obtain rfl | hvw := eq_or_ne v w
    · simp
    · simp [Function.update_of_ne hvw]
  | const c =>
    by_cases hc : c ∈ target
    · rw [propagate_const_of_mem env hc]
    · rw [propagate_const_of_notMem env hc]; exact bot_le
  | neg _ ih | sq _ ih | cube _ ih => exact ih _ _
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact (ih₂ _ _).trans (ih₁ _ _)

/-- Soundness/completeness of top-down syntax-tree propagation across arbitrary repeated
variables: if `∀ v, z v ∈ env v` and `e.eval z ∈ target`, then
`∀ v, z v ∈ e.propagate env target v`. -/
theorem mem_propagate {e : IntervalExpr V} {z : V → ℝ} {env : V → Interval ℝ}
    {target : Interval ℝ} (hz : ∀ v, z v ∈ env v) (ht : e.eval z ∈ target) (v : V) :
    z v ∈ e.propagate env target v := by
  induction e generalizing env target v with
  | var w =>
    obtain rfl | hvw := eq_or_ne v w
    · rw [propagate_var, Function.update_self, ← SetLike.mem_coe, Interval.coe_inf]
      exact ⟨hz v, ht⟩
    · simpa [Function.update_of_ne hvw] using hz v
  | const c => rw [eval_const] at ht; rw [propagate_const_of_mem env ht]; exact hz v
  | neg e₁ ih => exact ih hz (mem_projNeg (mem_evalInterval hz e₁) ht) v
  | add e₁ e₂ ih₁ ih₂ =>
    have hz₁ := ih₁ hz (mem_projAddLeft (mem_evalInterval hz e₁) (mem_evalInterval hz e₂) ht)
    exact ih₂ hz₁ (mem_projAddRight (mem_evalInterval hz₁ e₁) (mem_evalInterval hz e₂) ht) v
  | sub e₁ e₂ ih₁ ih₂ =>
    have hz₁ := ih₁ hz (mem_projSubLeft (mem_evalInterval hz e₁) (mem_evalInterval hz e₂) ht)
    exact ih₂ hz₁ (mem_projSubRight (mem_evalInterval hz₁ e₁) (mem_evalInterval hz e₂) ht) v
  | mul e₁ e₂ ih₁ ih₂ =>
    have hz₁ := ih₁ hz (mem_projMulLeft (mem_evalInterval hz e₁) (mem_evalInterval hz e₂) ht)
    exact ih₂ hz₁ (mem_projMulRight (mem_evalInterval hz₁ e₁) (mem_evalInterval hz e₂) ht) v
  | sq e₁ ih => exact ih hz (mem_projSq (mem_evalInterval hz e₁) ht) v
  | cube e₁ ih => exact ih hz (mem_projCube (mem_evalInterval hz e₁) ht) v

private lemma propagate_bot_env (e : IntervalExpr V) (target : Interval ℝ) :
    e.propagate (fun _ ↦ ⊥) target = fun _ ↦ ⊥ := by
  induction e generalizing target with
  | var v => ext w; obtain rfl | hwv := eq_or_ne w v <;> simp [Function.update_of_ne, *]
  | const c =>
    by_cases hc : c ∈ target
    · exact propagate_const_of_mem _ hc
    · exact propagate_const_of_notMem _ hc
  | neg _ ih | sq _ ih | cube _ ih => exact ih _
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => dsimp; rw [ih₁]; exact ih₂ _

private lemma scope_tri_seq {scope : Set V} {e₁ e₂ : IntervalExpr V}
    (hv₁ : e₁.vars ⊆ scope) {env₁ env₂ : V → Interval ℝ} (hag : ∀ v ∈ scope, env₁ v = env₂ v)
    (pL pR : Interval ℝ → Interval ℝ → Interval ℝ)
    (ih₁ : ∀ {env₁ env₂ : V → Interval ℝ}, (∀ v ∈ scope, env₁ v = env₂ v) → ∀ t,
      (e₁.propagate env₁ t = (fun _ ↦ ⊥) ∧ e₁.propagate env₂ t = (fun _ ↦ ⊥)) ∨
        ((∀ v ∈ scope, e₁.propagate env₁ t v = e₁.propagate env₂ t v) ∧
          (∀ v ∉ scope, e₁.propagate env₁ t v = env₁ v ∧ e₁.propagate env₂ t v = env₂ v)))
    (ih₂ : ∀ {env₁ env₂ : V → Interval ℝ}, (∀ v ∈ scope, env₁ v = env₂ v) → ∀ t,
      (e₂.propagate env₁ t = (fun _ ↦ ⊥) ∧ e₂.propagate env₂ t = (fun _ ↦ ⊥)) ∨
        ((∀ v ∈ scope, e₂.propagate env₁ t v = e₂.propagate env₂ t v) ∧
          (∀ v ∉ scope, e₂.propagate env₁ t v = env₁ v ∧ e₂.propagate env₂ t v = env₂ v)))
    (hv₂ : e₂.vars ⊆ scope) :
    let d₁ := e₁.propagate env₁ (pL (e₁.evalInterval env₁) (e₂.evalInterval env₁))
    let d₂ := e₁.propagate env₂ (pL (e₁.evalInterval env₂) (e₂.evalInterval env₂))
    (e₂.propagate d₁ (pR (e₁.evalInterval d₁) (e₂.evalInterval env₁)) = (fun _ ↦ ⊥) ∧
        e₂.propagate d₂ (pR (e₁.evalInterval d₂) (e₂.evalInterval env₂)) = (fun _ ↦ ⊥)) ∨
      ((∀ v ∈ scope, e₂.propagate d₁ (pR (e₁.evalInterval d₁) (e₂.evalInterval env₁)) v =
          e₂.propagate d₂ (pR (e₁.evalInterval d₂) (e₂.evalInterval env₂)) v) ∧
        (∀ v ∉ scope,
          e₂.propagate d₁ (pR (e₁.evalInterval d₁) (e₂.evalInterval env₁)) v = env₁ v ∧
          e₂.propagate d₂ (pR (e₁.evalInterval d₂) (e₂.evalInterval env₂)) v = env₂ v)) := by
  dsimp only
  rw [e₁.evalInterval_congr fun v hv ↦ hag v (hv₁ hv),
    e₂.evalInterval_congr fun v hv ↦ hag v (hv₂ hv)]
  rcases ih₁ hag (pL (e₁.evalInterval env₂) (e₂.evalInterval env₂)) with
    ⟨hb₁, hb₂⟩ | ⟨hag', hout'⟩
  · rw [hb₁, hb₂, propagate_bot_env]; exact Or.inl ⟨rfl, rfl⟩
  · rw [e₁.evalInterval_congr fun v hv ↦ hag' v (hv₁ hv)]
    rcases ih₂ hag' _ with ⟨hb₁, hb₂⟩ | ⟨hag'', hout''⟩
    · exact Or.inl ⟨hb₁, hb₂⟩
    · exact Or.inr ⟨hag'', fun v hv ↦
        ⟨(hout'' v hv).1.trans (hout' v hv).1, (hout'' v hv).2.trans (hout' v hv).2⟩⟩

private lemma propagate_scope_trichotomy {e : IntervalExpr V} {scope : Set V}
    (hvars : e.vars ⊆ scope) {env₁ env₂ : V → Interval ℝ}
    (hag : ∀ v ∈ scope, env₁ v = env₂ v) (target : Interval ℝ) :
    (e.propagate env₁ target = (fun _ ↦ ⊥) ∧ e.propagate env₂ target = (fun _ ↦ ⊥)) ∨
      ((∀ v ∈ scope, e.propagate env₁ target v = e.propagate env₂ target v) ∧
        (∀ v ∉ scope, e.propagate env₁ target v = env₁ v ∧
          e.propagate env₂ target v = env₂ v)) := by
  induction e generalizing env₁ env₂ target with
  | var w =>
    have hw : w ∈ scope := hvars (mem_singleton w)
    refine Or.inr ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · obtain rfl | hvw := eq_or_ne v w <;> simp [Function.update_of_ne, hag v hv, *]
    · simp [Function.update_of_ne (show v ≠ w from fun h ↦ hv (h ▸ hw))]
  | const c =>
    by_cases hc : c ∈ target
    · rw [propagate_const_of_mem env₁ hc, propagate_const_of_mem env₂ hc]
      exact Or.inr ⟨hag, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    · rw [propagate_const_of_notMem env₁ hc, propagate_const_of_notMem env₂ hc]
      exact Or.inl ⟨rfl, rfl⟩
  | neg e₁ ih =>
    dsimp only [propagate_neg]; rw [e₁.evalInterval_congr fun v hv ↦ hag v (hvars hv)]
    exact ih hvars hag _
  | sq e₁ ih =>
    dsimp only [propagate_sq]; rw [e₁.evalInterval_congr fun v hv ↦ hag v (hvars hv)]
    exact ih hvars hag _
  | cube e₁ ih =>
    dsimp only [propagate_cube]; rw [e₁.evalInterval_congr fun v hv ↦ hag v (hvars hv)]
    exact ih hvars hag _
  | add _ _ ih₁ ih₂ =>
    exact scope_tri_seq (subset_union_left.trans hvars) hag (projAddLeft target)
      (projAddRight target) (ih₁ (subset_union_left.trans hvars))
      (ih₂ (subset_union_right.trans hvars)) (subset_union_right.trans hvars)
  | sub _ _ ih₁ ih₂ =>
    exact scope_tri_seq (subset_union_left.trans hvars) hag (projSubLeft target)
      (projSubRight target) (ih₁ (subset_union_left.trans hvars))
      (ih₂ (subset_union_right.trans hvars)) (subset_union_right.trans hvars)
  | mul _ _ ih₁ ih₂ =>
    exact scope_tri_seq (subset_union_left.trans hvars) hag (projMulLeft target)
      (projMulRight target) (ih₁ (subset_union_left.trans hvars))
      (ih₂ (subset_union_right.trans hvars)) (subset_union_right.trans hvars)

end Propagate

end IntervalExpr

section HC4Revise

private lemma pi_coord_coe {V : Type*} (s : NonemptyInterval (V → ℝ)) :
    Interval.pi (s : Interval (V → ℝ)).coord = (s : Interval (V → ℝ)) := by
  apply SetLike.coe_injective
  simpa only [Interval.coe_pi, Interval.coord_coe, Interval.coe_coe, NonemptyInterval.coe_def]
    using Set.pi_univ_Icc s.fst s.snd

variable {V : Type*} [DecidableEq V]

/-- Forward-backward equality contractor `HC4Revise` for
`{z : V → ℝ | e₁.eval z = e₂.eval z}`. -/
noncomputable def hc4ReviseEq (e₁ e₂ : IntervalExpr V) : Interval (V → ℝ) → Interval (V → ℝ)
  | ⊥ => ⊥
  | some s =>
    let env := (s : Interval (V → ℝ)).coord
    let root := e₁.evalInterval env ⊓ e₂.evalInterval env
    Interval.pi (e₂.propagate (e₁.propagate env root) root)

theorem hc4ReviseEq_def (e₁ e₂ : IntervalExpr V) (s : NonemptyInterval (V → ℝ)) :
    hc4ReviseEq e₁ e₂ s =
      Interval.pi (e₂.propagate
        (e₁.propagate (s : Interval (V → ℝ)).coord
          (e₁.evalInterval (s : Interval (V → ℝ)).coord ⊓
            e₂.evalInterval (s : Interval (V → ℝ)).coord))
        (e₁.evalInterval (s : Interval (V → ℝ)).coord ⊓
          e₂.evalInterval (s : Interval (V → ℝ)).coord)) := rfl

@[simp] theorem hc4ReviseEq_bot (e₁ e₂ : IntervalExpr V) : hc4ReviseEq e₁ e₂ ⊥ = ⊥ := rfl

/-- `hc4ReviseEq e₁ e₂` is a Chabert--Jaulin contractor for
`{z : V → ℝ | e₁.eval z = e₂.eval z}`. -/
theorem isContractor_hc4ReviseEq (e₁ e₂ : IntervalExpr V) :
    IsContractor {z : V → ℝ | e₁.eval z = e₂.eval z} (hc4ReviseEq e₁ e₂) := by
  refine ⟨fun B ↦ ?_, fun B z hz ↦ ?_⟩
  · cases B with | bot => exact bot_le | coe s =>
      rw [hc4ReviseEq_def]
      exact (Interval.pi_mono fun v ↦
        (e₂.propagate_le _ _ v).trans (e₁.propagate_le _ _ v)).trans_eq (pi_coord_coe s)
  · cases B with | bot => cases hz.1 | coe s =>
      rw [hc4ReviseEq_def, Interval.coe_pi, Set.mem_univ_pi]
      intro v; rw [SetLike.mem_coe]
      have hcoord : ∀ u, z u ∈ (s : Interval (V → ℝ)).coord u := Interval.mem_coord_of_mem hz.1
      have hroot : e₁.eval z ∈
          e₁.evalInterval (s : Interval (V → ℝ)).coord ⊓
            e₂.evalInterval (s : Interval (V → ℝ)).coord := by
        rw [← SetLike.mem_coe, Interval.coe_inf]
        exact ⟨e₁.mem_evalInterval hcoord, hz.2.symm ▸ e₂.mem_evalInterval hcoord⟩
      exact e₂.mem_propagate (e₁.mem_propagate hcoord hroot) (hz.2 ▸ hroot) v

/-- Forward-backward upper-inequality contractor `HC4Revise` for `{z : V → ℝ | e.eval z ≤ ub}`. -/
noncomputable def hc4ReviseLe (e : IntervalExpr V) (ub : ℝ) : Interval (V → ℝ) → Interval (V → ℝ)
  | ⊥ => ⊥
  | some s =>
    let env := (s : Interval (V → ℝ)).coord
    Interval.pi (e.propagate env (projLe ub (e.evalInterval env)))

theorem hc4ReviseLe_def (e : IntervalExpr V) (ub : ℝ) (s : NonemptyInterval (V → ℝ)) :
    hc4ReviseLe e ub s =
      Interval.pi (e.propagate (s : Interval (V → ℝ)).coord
        (projLe ub (e.evalInterval (s : Interval (V → ℝ)).coord))) := rfl

@[simp] theorem hc4ReviseLe_bot (e : IntervalExpr V) (ub : ℝ) : hc4ReviseLe e ub ⊥ = ⊥ := rfl

/-- `hc4ReviseLe e ub` is a Chabert--Jaulin contractor for `{z : V → ℝ | e.eval z ≤ ub}`. -/
theorem isContractor_hc4ReviseLe (e : IntervalExpr V) (ub : ℝ) :
    IsContractor {z : V → ℝ | e.eval z ≤ ub} (hc4ReviseLe e ub) := by
  refine ⟨fun B ↦ ?_, fun B z hz ↦ ?_⟩
  · cases B with | bot => exact bot_le | coe s =>
      rw [hc4ReviseLe_def]
      exact (Interval.pi_mono fun v ↦ e.propagate_le _ _ v).trans_eq (pi_coord_coe s)
  · cases B with | bot => cases hz.1 | coe s =>
      rw [hc4ReviseLe_def, Interval.coe_pi, Set.mem_univ_pi]
      intro v; rw [SetLike.mem_coe]
      have hcoord : ∀ u, z u ∈ (s : Interval (V → ℝ)).coord u := Interval.mem_coord_of_mem hz.1
      exact e.mem_propagate hcoord (mem_projLe (e.mem_evalInterval hcoord) hz.2) v

/-- Forward-backward two-sided inequality contractor `HC4Revise` for
`{z : V → ℝ | lo ≤ e.eval z ∧ e.eval z ≤ hi}`. -/
noncomputable def hc4ReviseIcc (e : IntervalExpr V) (lo hi : ℝ) :
    Interval (V → ℝ) → Interval (V → ℝ)
  | ⊥ => ⊥
  | some s =>
    let env := (s : Interval (V → ℝ)).coord
    Interval.pi (e.propagate env (projIcc lo hi (e.evalInterval env)))

theorem hc4ReviseIcc_def (e : IntervalExpr V) (lo hi : ℝ) (s : NonemptyInterval (V → ℝ)) :
    hc4ReviseIcc e lo hi s =
      Interval.pi (e.propagate (s : Interval (V → ℝ)).coord
        (projIcc lo hi (e.evalInterval (s : Interval (V → ℝ)).coord))) := rfl

@[simp] theorem hc4ReviseIcc_bot (e : IntervalExpr V) (lo hi : ℝ) :
    hc4ReviseIcc e lo hi ⊥ = ⊥ := rfl

/-- `hc4ReviseIcc e lo hi` is a Chabert--Jaulin contractor for
`{z : V → ℝ | lo ≤ e.eval z ∧ e.eval z ≤ hi}`. -/
theorem isContractor_hc4ReviseIcc (e : IntervalExpr V) (lo hi : ℝ) :
    IsContractor {z : V → ℝ | lo ≤ e.eval z ∧ e.eval z ≤ hi} (hc4ReviseIcc e lo hi) := by
  refine ⟨fun B ↦ ?_, fun B z hz ↦ ?_⟩
  · cases B with | bot => exact bot_le | coe s =>
      rw [hc4ReviseIcc_def]
      exact (Interval.pi_mono fun v ↦ e.propagate_le _ _ v).trans_eq (pi_coord_coe s)
  · cases B with | bot => cases hz.1 | coe s =>
      rw [hc4ReviseIcc_def, Interval.coe_pi, Set.mem_univ_pi]
      intro v; rw [SetLike.mem_coe]
      have hcoord : ∀ u, z u ∈ (s : Interval (V → ℝ)).coord u := Interval.mem_coord_of_mem hz.1
      exact e.mem_propagate hcoord (mem_projIcc (e.mem_evalInterval hcoord) hz.2.1 hz.2.2) v

end HC4Revise

/-! ### Scope-locality and awake-set fixed-point constraint propagation -/

/-- State of an awake-set constraint propagation loop over `Interval α` with index type `ι`. -/
@[ext]
structure AwakeState (α ι : Type*) [LE α] where
  /-- Current extended interval box. -/
  box : Interval α
  /-- Finite set of currently awake constraint indices. -/
  awake : Finset ι

section ScopeLocal

private lemma nonemptyInterval_ext_coord {V : Type*} {s₁ s₂ : NonemptyInterval (V → ℝ)}
    (h : ∀ v : V, (s₁ : Interval (V → ℝ)).coord v = (s₂ : Interval (V → ℝ)).coord v) :
    s₁ = s₂ := by
  apply NonemptyInterval.toProd_injective
  ext v <;>
    · have hv := h v
      rw [Interval.coord_coe, Interval.coord_coe, Interval.coe_inj,
        ← NonemptyInterval.toProd_injective.eq_iff, Prod.mk.injEq] at hv
      first | exact hv.1 | exact hv.2

/-- Scope-locality of `C : Interval (V → ℝ) → Interval (V → ℝ)` with respect to `scope : Set V`:
out-of-scope coordinates are preserved when `C s ≠ ⊥`, and emptiness and in-scope coordinates of
`C s` depend only on the coordinates of `s` inside `scope`. -/
def IsScopeLocal {V : Type*} (scope : Set V)
    (C : Interval (V → ℝ) → Interval (V → ℝ)) : Prop :=
  (∀ (s : NonemptyInterval (V → ℝ)), C s ≠ ⊥ →
    ∀ v ∉ scope, (C s).coord v = (s : Interval (V → ℝ)).coord v) ∧
  (∀ (s₁ s₂ : NonemptyInterval (V → ℝ)),
    (∀ v ∈ scope, (s₁ : Interval (V → ℝ)).coord v = (s₂ : Interval (V → ℝ)).coord v) →
    (C s₁ = ⊥ ↔ C s₂ = ⊥) ∧ ∀ v ∈ scope, (C s₁).coord v = (C s₂).coord v)

theorem isScopeLocal_def {V : Type*} (scope : Set V)
    (C : Interval (V → ℝ) → Interval (V → ℝ)) :
    IsScopeLocal scope C =
      ((∀ (s : NonemptyInterval (V → ℝ)), C s ≠ ⊥ →
        ∀ v ∉ scope, (C s).coord v = (s : Interval (V → ℝ)).coord v) ∧
      (∀ (s₁ s₂ : NonemptyInterval (V → ℝ)),
        (∀ v ∈ scope, (s₁ : Interval (V → ℝ)).coord v = (s₂ : Interval (V → ℝ)).coord v) →
        (C s₁ = ⊥ ↔ C s₂ = ⊥) ∧ ∀ v ∈ scope, (C s₁).coord v = (C s₂).coord v)) := rfl

theorem isScopeLocal_iff {V : Type*} {scope : Set V}
    {C : Interval (V → ℝ) → Interval (V → ℝ)} :
    IsScopeLocal scope C ↔
      (∀ (s : NonemptyInterval (V → ℝ)), C s ≠ ⊥ →
        ∀ v ∉ scope, (C s).coord v = (s : Interval (V → ℝ)).coord v) ∧
      (∀ (s₁ s₂ : NonemptyInterval (V → ℝ)),
        (∀ v ∈ scope, (s₁ : Interval (V → ℝ)).coord v = (s₂ : Interval (V → ℝ)).coord v) →
        (C s₁ = ⊥ ↔ C s₂ = ⊥) ∧ ∀ v ∈ scope, (C s₁).coord v = (C s₂).coord v) := Iff.rfl

/-- Fixed-point transfer for scope-local operators: if `s₁` and `s₂` agree on `scope` and
`C s₁ = s₁`, then `C s₂ = s₂`. -/
theorem IsScopeLocal.fixedPoint_of_coord_eq {V : Type*} {scope : Set V}
    {C : Interval (V → ℝ) → Interval (V → ℝ)} (hC : IsScopeLocal scope C)
    {s₁ s₂ : NonemptyInterval (V → ℝ)}
    (hcoord : ∀ v ∈ scope, (s₁ : Interval (V → ℝ)).coord v = (s₂ : Interval (V → ℝ)).coord v)
    (hfix : C s₁ = s₁) : C s₂ = s₂ := by
  have hs₁_ne : C s₁ ≠ ⊥ := by rw [hfix]; exact WithBot.coe_ne_bot
  have hs₂_ne : C s₂ ≠ ⊥ := fun h₂ ↦ hs₁_ne ((hC.2 s₁ s₂ hcoord).1.2 h₂)
  have hout := hC.1 s₂ hs₂_ne
  lift C s₂ to NonemptyInterval (V → ℝ) using hs₂_ne with t₂ ht₂
  rw [Interval.coe_inj]
  refine nonemptyInterval_ext_coord fun v ↦ ?_
  by_cases hv : v ∈ scope
  · rw [ht₂, ← (hC.2 s₁ s₂ hcoord).2 v hv, hfix, hcoord v hv]
  · exact ht₂ ▸ hout v hv

/-- Monotonicity of `IsScopeLocal` with respect to enlarging `scope`. -/
theorem IsScopeLocal.mono {V : Type*} {scope₁ scope₂ : Set V}
    {C : Interval (V → ℝ) → Interval (V → ℝ)} (hsub : scope₁ ⊆ scope₂)
    (hC : IsScopeLocal scope₁ C) : IsScopeLocal scope₂ C := by
  refine ⟨fun s hs v hv ↦ hC.1 s hs v (fun h ↦ hv (hsub h)), fun s₁ s₂ hcoord ↦ ?_⟩
  have h₁ := hC.2 s₁ s₂ fun v hv ↦ hcoord v (hsub hv)
  refine ⟨h₁.1, fun v hv₂ ↦ ?_⟩
  by_cases hv₁ : v ∈ scope₁
  · exact h₁.2 v hv₁
  · by_cases hb : C s₁ = ⊥
    · rw [hb, h₁.1.1 hb]
    · have hb₂ : C s₂ ≠ ⊥ := fun h ↦ hb (h₁.1.2 h)
      rw [hC.1 s₁ hb v hv₁, hC.1 s₂ hb₂ v hv₁, hcoord v hv₂]

/-- Cylindrical coordinate lift of a sub-coordinate operator
`C₀ : Interval (W → ℝ) → Interval (W → ℝ)` along `p : W → V` to `Interval (V → ℝ)`. -/
noncomputable def cylindricalContractor {V W : Type*} (p : W → V)
    (C₀ : Interval (W → ℝ) → Interval (W → ℝ)) : Interval (V → ℝ) → Interval (V → ℝ)
  | ⊥ => ⊥
  | some s => by
    classical
    let subBox : NonemptyInterval (W → ℝ) :=
      ⟨⟨fun w ↦ s.fst (p w), fun w ↦ s.snd (p w)⟩, fun w ↦ s.fst_le_snd (p w)⟩
    let Y' := C₀ subBox
    exact if Y' = ⊥ then ⊥
      else Interval.pi fun v ↦
        if h : ∃ w, p w = v then Y'.coord h.choose else (s : Interval (V → ℝ)).coord v

theorem cylindricalContractor_def {V W : Type*} (p : W → V)
    (C₀ : Interval (W → ℝ) → Interval (W → ℝ)) (s : NonemptyInterval (V → ℝ)) :
    cylindricalContractor p C₀ s = by
      classical
      let subBox : NonemptyInterval (W → ℝ) :=
        ⟨⟨fun w ↦ s.fst (p w), fun w ↦ s.snd (p w)⟩, fun w ↦ s.fst_le_snd (p w)⟩
      let Y' := C₀ subBox
      exact if Y' = ⊥ then ⊥
        else Interval.pi fun v ↦
          if h : ∃ w, p w = v then Y'.coord h.choose else (s : Interval (V → ℝ)).coord v := rfl

@[simp] theorem cylindricalContractor_bot {V W : Type*} (p : W → V)
    (C₀ : Interval (W → ℝ) → Interval (W → ℝ)) :
    cylindricalContractor p C₀ ⊥ = ⊥ := rfl

private lemma cylindrical_coord_ne_bot {V W : Type*} (p : W → V) {Y' : Interval (W → ℝ)}
    (hY : Y' ≠ ⊥) (s : NonemptyInterval (V → ℝ)) [DecidablePred (fun v ↦ ∃ w, p w = v)] (v : V) :
    (if h : ∃ w, p w = v then Y'.coord h.choose else (s : Interval (V → ℝ)).coord v) ≠ ⊥ := by
  split_ifs
  · exact mt Interval.coord_eq_bot_iff.1 hY
  · exact WithBot.coe_ne_bot

/-- If `C₀` is a contractor for `S₀ : Set (W → ℝ)` and `p : W → V` is injective, then
`cylindricalContractor p C₀` is a contractor for `{z : V → ℝ | (fun w ↦ z (p w)) ∈ S₀}`. -/
theorem isContractor_cylindricalContractor {V W : Type*} {p : W → V} (hp : Injective p)
    {S₀ : Set (W → ℝ)} {C₀ : Interval (W → ℝ) → Interval (W → ℝ)} (hC₀ : IsContractor S₀ C₀) :
    IsContractor {z : V → ℝ | (fun w ↦ z (p w)) ∈ S₀} (cylindricalContractor p C₀) := by
  refine ⟨fun B ↦ ?_, fun B z hz ↦ ?_⟩
  · cases B with | bot => exact bot_le | coe s =>
      classical
      let subBox : NonemptyInterval (W → ℝ) :=
        ⟨⟨fun w ↦ s.fst (p w), fun w ↦ s.snd (p w)⟩, fun w ↦ s.fst_le_snd (p w)⟩
      rw [cylindricalContractor_def]; dsimp only
      split_ifs
      · exact bot_le
      · refine (Interval.pi_mono fun v ↦ ?_).trans_eq (pi_coord_coe s)
        split_ifs with h
        · obtain ⟨w, rfl⟩ := h
          have hw : (∃ w', p w' = p w) := ⟨w, rfl⟩
          rw [show hw.choose = w from hp hw.choose_spec]
          exact Interval.coord_mono (hC₀.le subBox) w
        · exact le_rfl
  · cases B with | bot => cases hz.1 | coe s =>
      classical
      let subBox : NonemptyInterval (W → ℝ) :=
        ⟨⟨fun w ↦ s.fst (p w), fun w ↦ s.snd (p w)⟩, fun w ↦ s.fst_le_snd (p w)⟩
      have hzW : (fun w ↦ z (p w)) ∈ (subBox : Interval (W → ℝ)) :=
        ⟨fun w ↦ hz.1.1 (p w), fun w ↦ hz.1.2 (p w)⟩
      have hzC : (fun w ↦ z (p w)) ∈ C₀ subBox := hC₀.mem_of_mem hzW hz.2
      have hne : C₀ subBox ≠ ⊥ := Interval.ne_bot_of_mem_interval hzC
      rw [cylindricalContractor_def]; dsimp only
      split_ifs with hbot
      · exact absurd hbot hne
      · rw [Interval.coe_pi, Set.mem_univ_pi]
        intro v; rw [SetLike.mem_coe]
        split_ifs with h
        · simpa only [h.choose_spec] using Interval.mem_coord_of_mem hzC h.choose
        · exact Interval.mem_coord_of_mem hz.1 v

/-- `cylindricalContractor p C₀` is scope-local to `scope` whenever `Set.range p ⊆ scope`. -/
theorem isScopeLocal_cylindricalContractor {V W : Type*} (p : W → V)
    {scope : Set V} (hrange : Set.range p ⊆ scope)
    (C₀ : Interval (W → ℝ) → Interval (W → ℝ)) :
    IsScopeLocal scope (cylindricalContractor p C₀) := by
  refine IsScopeLocal.mono hrange ⟨fun s hs v hv ↦ ?_, fun s₁ s₂ hcoord ↦ ?_⟩
  · classical
    let subBox : NonemptyInterval (W → ℝ) :=
      ⟨⟨fun w ↦ s.fst (p w), fun w ↦ s.snd (p w)⟩, fun w ↦ s.fst_le_snd (p w)⟩
    have heq : cylindricalContractor p C₀ s = if C₀ subBox = ⊥ then ⊥
        else Interval.pi fun v ↦
          if h : ∃ w, p w = v then (C₀ subBox).coord h.choose else (s : Interval (V → ℝ)).coord v :=
      rfl
    rw [heq] at hs ⊢
    by_cases hbot : C₀ subBox = ⊥
    · rw [ite_eq_left hbot] at hs; exact absurd rfl hs
    · rw [ite_eq_right hbot,
        Interval.coord_pi_of_forall_ne_bot (cylindrical_coord_ne_bot p hbot s) v,
        dite_eq_right (fun hex ↦ hv hex : ¬ ∃ w, p w = v)]
  · classical
    let sub₁ : NonemptyInterval (W → ℝ) :=
      ⟨⟨fun w ↦ s₁.fst (p w), fun w ↦ s₁.snd (p w)⟩, fun w ↦ s₁.fst_le_snd (p w)⟩
    let sub₂ : NonemptyInterval (W → ℝ) :=
      ⟨⟨fun w ↦ s₂.fst (p w), fun w ↦ s₂.snd (p w)⟩, fun w ↦ s₂.fst_le_snd (p w)⟩
    have hsub : sub₁ = sub₂ := nonemptyInterval_ext_coord fun w ↦ by
      simpa [sub₁, sub₂, Interval.coord_coe] using hcoord (p w) ⟨w, rfl⟩
    have heq₁ : cylindricalContractor p C₀ s₁ = if C₀ sub₁ = ⊥ then ⊥
        else Interval.pi fun v ↦
          if h : ∃ w, p w = v then (C₀ sub₁).coord h.choose else (s₁ : Interval (V → ℝ)).coord v :=
      rfl
    have heq₂ : cylindricalContractor p C₀ s₂ = if C₀ sub₂ = ⊥ then ⊥
        else Interval.pi fun v ↦
          if h : ∃ w, p w = v then (C₀ sub₂).coord h.choose else (s₂ : Interval (V → ℝ)).coord v :=
      rfl
    rw [heq₁, heq₂, hsub]
    by_cases hbot : C₀ sub₂ = ⊥
    · simp [hbot]
    · have hif₁ : (if C₀ sub₂ = ⊥ then ⊥ else Interval.pi fun v ↦
          if h : ∃ w, p w = v then (C₀ sub₂).coord h.choose else
            (s₁ : Interval (V → ℝ)).coord v) =
          Interval.pi fun v ↦
            if h : ∃ w, p w = v then (C₀ sub₂).coord h.choose else
              (s₁ : Interval (V → ℝ)).coord v :=
        ite_eq_right hbot
      have hif₂ : (if C₀ sub₂ = ⊥ then ⊥ else Interval.pi fun v ↦
          if h : ∃ w, p w = v then (C₀ sub₂).coord h.choose else
            (s₂ : Interval (V → ℝ)).coord v) =
          Interval.pi fun v ↦
            if h : ∃ w, p w = v then (C₀ sub₂).coord h.choose else
              (s₂ : Interval (V → ℝ)).coord v :=
        ite_eq_right hbot
      rw [hif₁, hif₂]
      have hne₁ : (Interval.pi fun v ↦
          if h : ∃ w, p w = v then (C₀ sub₂).coord h.choose else (s₁ : Interval (V → ℝ)).coord v) ≠
            ⊥ :=
        Interval.pi_eq_bot_iff.not.2 fun ⟨u, hu⟩ ↦ cylindrical_coord_ne_bot p hbot s₁ u hu
      have hne₂ : (Interval.pi fun v ↦
          if h : ∃ w, p w = v then (C₀ sub₂).coord h.choose else (s₂ : Interval (V → ℝ)).coord v) ≠
            ⊥ :=
        Interval.pi_eq_bot_iff.not.2 fun ⟨u, hu⟩ ↦ cylindrical_coord_ne_bot p hbot s₂ u hu
      refine ⟨iff_of_false hne₁ hne₂, fun v hv ↦ ?_⟩
      rw [Interval.coord_pi_of_forall_ne_bot (cylindrical_coord_ne_bot p hbot s₁) v,
        Interval.coord_pi_of_forall_ne_bot (cylindrical_coord_ne_bot p hbot s₂) v]
      split_ifs
      · rfl
      · exact absurd hv ‹_›

/-- Cylindrical lift of `finsetHullContractor F` along an injective coordinate map `p : W → V` is
both a contractor for `{z : V → ℝ | (fun w ↦ z (p w)) ∈ (F : Set (W → ℝ))}` and scope-local to
`Set.range p`. -/
theorem isContractor_and_scopeLocal_cylindrical_finsetHull {V W : Type*} {p : W → V}
    (hp : Injective p) (F : Finset (W → ℝ)) :
    IsContractor {z : V → ℝ | (fun w ↦ z (p w)) ∈ (F : Set (W → ℝ))}
        (cylindricalContractor p (finsetHullContractor F)) ∧
      IsScopeLocal (Set.range p) (cylindricalContractor p (finsetHullContractor F)) :=
  ⟨isContractor_cylindricalContractor hp (isContractor_finsetHullContractor F),
   isScopeLocal_cylindricalContractor p Subset.rfl (finsetHullContractor F)⟩

private lemma isScopeLocal_of_pi_env {V : Type*} {scope : Set V}
    (C : Interval (V → ℝ) → Interval (V → ℝ)) (F : (V → Interval ℝ) → (V → Interval ℝ))
    (hC_coe : ∀ s : NonemptyInterval (V → ℝ), C s = Interval.pi (F (s : Interval (V → ℝ)).coord))
    (htri : ∀ {env₁ env₂ : V → Interval ℝ}, (∀ v ∈ scope, env₁ v = env₂ v) →
      (F env₁ = (fun _ ↦ ⊥) ∧ F env₂ = (fun _ ↦ ⊥)) ∨
        ((∀ v ∈ scope, F env₁ v = F env₂ v) ∧
          (∀ v ∉ scope, F env₁ v = env₁ v ∧ F env₂ v = env₂ v))) :
    IsScopeLocal scope C := by
  by_cases hV : IsEmpty V
  · exact ⟨fun _ _ v ↦ hV.elim v, fun s₁ s₂ _ ↦ by
      obtain rfl : s₁ = s₂ := Subsingleton.elim s₁ s₂
      exact ⟨Iff.rfl, fun _ _ ↦ rfl⟩⟩
  · have hneV : Nonempty V := not_isEmpty_iff.1 hV
    refine ⟨fun s hs v hv ↦ ?_, fun s₁ s₂ hcoord ↦ ?_⟩
    · rw [hC_coe] at hs ⊢
      have hall : ∀ u, F (s : Interval (V → ℝ)).coord u ≠ ⊥ := fun u hu ↦
        hs (Interval.pi_eq_bot_iff.2 ⟨u, hu⟩)
      rw [Interval.coord_pi_of_forall_ne_bot hall v]
      rcases htri (env₁ := (s : Interval (V → ℝ)).coord) (env₂ := (s : Interval (V → ℝ)).coord)
          (fun _ _ ↦ rfl) with ⟨hb, _⟩ | ⟨_, hout⟩
      · obtain ⟨v₀⟩ := hneV; exact absurd (congr_fun hb v₀) (hall v₀)
      · exact (hout v hv).1
    · rw [hC_coe s₁, hC_coe s₂]
      rcases htri hcoord with ⟨hb₁, hb₂⟩ | ⟨hag, hout⟩
      · obtain ⟨v₀⟩ := hneV
        rw [Interval.pi_eq_bot_iff.2 ⟨v₀, congr_fun hb₁ v₀⟩,
          Interval.pi_eq_bot_iff.2 ⟨v₀, congr_fun hb₂ v₀⟩]
        exact ⟨Iff.rfl, fun _ _ ↦ rfl⟩
      · have hpi_iff :
            Interval.pi (F (s₁ : Interval (V → ℝ)).coord) = ⊥ ↔
              Interval.pi (F (s₂ : Interval (V → ℝ)).coord) = ⊥ := by
          rw [Interval.pi_eq_bot_iff, Interval.pi_eq_bot_iff]
          refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
          · by_cases hus : u ∈ scope
            · exact ⟨u, hag u hus ▸ hu⟩
            · rw [(hout u hus).1, Interval.coord_coe] at hu; exact absurd hu WithBot.coe_ne_bot
          · by_cases hus : u ∈ scope
            · exact ⟨u, (hag u hus).symm ▸ hu⟩
            · rw [(hout u hus).2, Interval.coord_coe] at hu; exact absurd hu WithBot.coe_ne_bot
        refine ⟨hpi_iff, fun v hv ↦ ?_⟩
        by_cases hp₁ : Interval.pi (F (s₁ : Interval (V → ℝ)).coord) = ⊥
        · rw [hp₁, hpi_iff.1 hp₁]
        · have hp₂ : Interval.pi (F (s₂ : Interval (V → ℝ)).coord) ≠ ⊥ := mt hpi_iff.2 hp₁
          rw [Interval.coord_pi_of_forall_ne_bot
              (fun u hu ↦ hp₁ (Interval.pi_eq_bot_iff.2 ⟨u, hu⟩)) v,
            Interval.coord_pi_of_forall_ne_bot
              (fun u hu ↦ hp₂ (Interval.pi_eq_bot_iff.2 ⟨u, hu⟩)) v, hag v hv]

/-- `hc4ReviseEq e₁ e₂` is scope-local to `scope` whenever `e₁.vars ⊆ scope` and
`e₂.vars ⊆ scope`. -/
theorem isScopeLocal_hc4ReviseEq {V : Type*} [DecidableEq V] {e₁ e₂ : IntervalExpr V}
    {scope : Set V} (h₁ : e₁.vars ⊆ scope) (h₂ : e₂.vars ⊆ scope) :
    IsScopeLocal scope (hc4ReviseEq e₁ e₂) := by
  refine isScopeLocal_of_pi_env (hc4ReviseEq e₁ e₂)
    (fun env ↦ e₂.propagate (e₁.propagate env (e₁.evalInterval env ⊓ e₂.evalInterval env))
      (e₁.evalInterval env ⊓ e₂.evalInterval env))
    (hc4ReviseEq_def e₁ e₂) fun {env₁ env₂} hag ↦ ?_
  have hroot : e₁.evalInterval env₁ ⊓ e₂.evalInterval env₁ =
      e₁.evalInterval env₂ ⊓ e₂.evalInterval env₂ := by
    rw [e₁.evalInterval_congr fun v hv ↦ hag v (h₁ hv),
      e₂.evalInterval_congr fun v hv ↦ hag v (h₂ hv)]
  rw [hroot]
  rcases e₁.propagate_scope_trichotomy h₁ hag _ with ⟨hb₁, hb₂⟩ | ⟨hag', hout'⟩
  · rw [hb₁, hb₂, IntervalExpr.propagate_bot_env]; exact Or.inl ⟨rfl, rfl⟩
  · rcases e₂.propagate_scope_trichotomy h₂ hag' _ with ⟨hb₁, hb₂⟩ | ⟨hag'', hout''⟩
    · exact Or.inl ⟨hb₁, hb₂⟩
    · exact Or.inr ⟨hag'', fun v hv ↦
        ⟨(hout'' v hv).1.trans (hout' v hv).1, (hout'' v hv).2.trans (hout' v hv).2⟩⟩

/-- `hc4ReviseLe e ub` is scope-local to `scope` whenever `e.vars ⊆ scope`. -/
theorem isScopeLocal_hc4ReviseLe {V : Type*} [DecidableEq V] {e : IntervalExpr V} (ub : ℝ)
    {scope : Set V} (h : e.vars ⊆ scope) :
    IsScopeLocal scope (hc4ReviseLe e ub) := by
  refine isScopeLocal_of_pi_env (hc4ReviseLe e ub)
    (fun env ↦ e.propagate env (projLe ub (e.evalInterval env)))
    (hc4ReviseLe_def e ub) fun {env₁ env₂} hag ↦ ?_
  rw [e.evalInterval_congr fun v hv ↦ hag v (h hv)]
  exact e.propagate_scope_trichotomy h hag _

/-- `hc4ReviseIcc e lo hi` is scope-local to `scope` whenever `e.vars ⊆ scope`. -/
theorem isScopeLocal_hc4ReviseIcc {V : Type*} [DecidableEq V] {e : IntervalExpr V} (lo hi : ℝ)
    {scope : Set V} (h : e.vars ⊆ scope) :
    IsScopeLocal scope (hc4ReviseIcc e lo hi) := by
  refine isScopeLocal_of_pi_env (hc4ReviseIcc e lo hi)
    (fun env ↦ e.propagate env (projIcc lo hi (e.evalInterval env)))
    (hc4ReviseIcc_def e lo hi) fun {env₁ env₂} hag ↦ ?_
  rw [e.evalInterval_congr fun v hv ↦ hag v (h hv)]
  exact e.propagate_scope_trichotomy h hag _

end ScopeLocal

section Potential

variable {V ι : Type*} [Fintype ι]

/-- Lexicographic termination potential `(card ι + 1) * (|{B ∈ R | B ≤ st.box}| - 1) + |st.awake|`
over a finite family `R` of extended interval boxes. -/
noncomputable def awakePotential (R : Finset (Interval (V → ℝ))) (st : AwakeState (V → ℝ) ι) : ℕ :=
  by classical exact (Fintype.card ι + 1) * ((R.filter (· ≤ st.box)).card - 1) + st.awake.card

theorem awakePotential_def (R : Finset (Interval (V → ℝ))) (st : AwakeState (V → ℝ) ι)
    [DecidablePred (· ≤ st.box)] :
    awakePotential R st =
      (Fintype.card ι + 1) * ((R.filter (· ≤ st.box)).card - 1) + st.awake.card := by
  unfold awakePotential; congr 1; congr 1; congr 1; congr 1
  exact Finset.filter_congr_decidable R (· ≤ st.box) _

/-- Upper bound `(card ι + 1) * (R.card - 1) + st.awake.card` on `awakePotential R st`. -/
theorem awakePotential_le (R : Finset (Interval (V → ℝ))) (st : AwakeState (V → ℝ) ι) :
    awakePotential R st ≤ (Fintype.card ι + 1) * (R.card - 1) + st.awake.card := by
  classical
  rw [awakePotential_def]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Finset.card_filter_le _ _) 1)) _

end Potential

section AwakePropagation

variable {V ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-step awake-set transition: if `i ∈ st.awake`, contracts `st.box` via `C i`; if
unchanged, removes `i` from `st.awake`, and if strictly contracted, wakes up all constraints `j`
whose `scope j` contains a modified coordinate. Returns `st` unchanged when `i ∉ st.awake`. -/
noncomputable def awakeStep (C : ι → Interval (V → ℝ) → Interval (V → ℝ)) (scope : ι → Set V)
    (st : AwakeState (V → ℝ) ι) (i : ι) : AwakeState (V → ℝ) ι := by
  classical
  exact if i ∈ st.awake then
    let X' := C i st.box
    if X' = st.box then ⟨st.box, st.awake.erase i⟩
    else ⟨X', (st.awake.erase i) ∪
      Finset.univ.filter (fun j ↦ ∃ v ∈ scope j, X'.coord v ≠ st.box.coord v)⟩
  else st

theorem awakeStep_def (C : ι → Interval (V → ℝ) → Interval (V → ℝ)) (scope : ι → Set V)
    (st : AwakeState (V → ℝ) ι) (i : ι) :
    awakeStep C scope st i = by
      classical
      exact if i ∈ st.awake then
        let X' := C i st.box
        if X' = st.box then ⟨st.box, st.awake.erase i⟩
        else ⟨X', (st.awake.erase i) ∪
          Finset.univ.filter (fun j ↦ ∃ v ∈ scope j, X'.coord v ≠ st.box.coord v)⟩
      else st := rfl

/-- `awakeStep` leaves `st` unchanged when `i ∉ st.awake`. -/
theorem awakeStep_of_notMem (C : ι → Interval (V → ℝ) → Interval (V → ℝ)) (scope : ι → Set V)
    {st : AwakeState (V → ℝ) ι} {i : ι} (hi : i ∉ st.awake) :
    awakeStep C scope st i = st := by
  classical rw [awakeStep_def]; exact ite_eq_right hi

/-- When `i ∈ st.awake`, `(awakeStep C scope st i).box` equals `C i st.box`. -/
theorem awakeStep_box_of_mem (C : ι → Interval (V → ℝ) → Interval (V → ℝ)) (scope : ι → Set V)
    {st : AwakeState (V → ℝ) ι} {i : ι} (hi : i ∈ st.awake) :
    (awakeStep C scope st i).box = C i st.box := by
  classical
  rw [awakeStep_def]; dsimp only; rw [ite_eq_left hi]
  by_cases heq : C i st.box = st.box
  · rw [ite_eq_left heq]; exact heq.symm
  · rw [ite_eq_right heq]

/-- Single-step box contractance for `awakeStep`. -/
theorem awakeStep_box_le {C : ι → Interval (V → ℝ) → Interval (V → ℝ)} (scope : ι → Set V)
    (hC : ∀ j B, C j B ≤ B) (st : AwakeState (V → ℝ) ι) (i : ι) :
    (awakeStep C scope st i).box ≤ st.box := by
  by_cases hi : i ∈ st.awake
  · rw [awakeStep_box_of_mem C scope hi]; exact hC i st.box
  · rw [awakeStep_of_notMem C scope hi]

/-- Reachable states of the awake-set fixed-point algorithm starting from `⟨X₀, Finset.univ⟩`. -/
inductive AwakeReachable (C : ι → Interval (V → ℝ) → Interval (V → ℝ)) (scope : ι → Set V)
    (X₀ : Interval (V → ℝ)) : AwakeState (V → ℝ) ι → Prop where
  /-- Initial state with full awake set `Finset.univ`. -/
  | init : AwakeReachable C scope X₀ ⟨X₀, Finset.univ⟩
  /-- Single transition step along constraint index `i : ι`. -/
  | step {st : AwakeState (V → ℝ) ι} (i : ι) :
      AwakeReachable C scope X₀ st → AwakeReachable C scope X₀ (awakeStep C scope st i)

namespace AwakeReachable

/-- Loop invariant (I1) — contractance: every reachable state satisfies `st.box ≤ X₀`. -/
theorem box_le {C : ι → Interval (V → ℝ) → Interval (V → ℝ)} {scope : ι → Set V}
    {X₀ : Interval (V → ℝ)} {st : AwakeState (V → ℝ) ι} (hC : ∀ j B, C j B ≤ B)
    (hr : AwakeReachable C scope X₀ st) : st.box ≤ X₀ := by
  induction hr with
  | init => exact le_rfl
  | step i _ ih => exact (awakeStep_box_le scope hC _ i).trans ih

/-- Loop invariant (I2) — completeness: if each `C j` is a contractor for `S j`, then every
reachable state encloses `(X₀ : Set (V → ℝ)) ∩ ⋂ j, S j`. -/
theorem inter_iInter_subset {S : ι → Set (V → ℝ)} {C : ι → Interval (V → ℝ) → Interval (V → ℝ)}
    {scope : ι → Set V} {X₀ : Interval (V → ℝ)} {st : AwakeState (V → ℝ) ι}
    (hC : ∀ j, IsContractor (S j) (C j)) (hr : AwakeReachable C scope X₀ st) :
    (X₀ : Set (V → ℝ)) ∩ (⋂ j, S j) ⊆ (st.box : Set (V → ℝ)) := by
  induction hr with
  | init => exact inter_subset_left
  | @step st₀ i _ ih =>
    intro z hz; have hz₀ : z ∈ st₀.box := ih hz
    by_cases hi : i ∈ st₀.awake
    · rw [SetLike.mem_coe, awakeStep_box_of_mem C scope hi]
      exact (hC i).mem_of_mem hz₀ (mem_iInter.1 hz.2 i)
    · rwa [awakeStep_of_notMem C scope hi]

/-- Loop invariant (I3) — awake-complement stationarity: if each `C j` is contractive and
scope-local to `scope j`, then every dormant constraint `j ∉ st.awake` fixes `st.box`. -/
theorem fixedPoint_of_notMem_awake {C : ι → Interval (V → ℝ) → Interval (V → ℝ)}
    {scope : ι → Set V} {X₀ : Interval (V → ℝ)} {st : AwakeState (V → ℝ) ι}
    (hle : ∀ j B, C j B ≤ B) (hloc : ∀ j, IsScopeLocal (scope j) (C j))
    (hr : AwakeReachable C scope X₀ st) :
    ∀ j ∉ st.awake, C j st.box = st.box := by
  induction hr with
  | init => intro j hj; exact absurd (Finset.mem_univ j) hj
  | @step st₀ i _ ih =>
    classical rw [awakeStep_def]; dsimp only
    split_ifs with hi heq
    · intro j hj; obtain rfl | hji := eq_or_ne j i
      · exact heq
      · exact ih j (fun h ↦ hj (Finset.mem_erase.2 ⟨hji, h⟩))
    · intro j hj
      rw [Finset.mem_union] at hj
      have hnot_chg : ∀ v ∈ scope j, (C i st₀.box).coord v = st₀.box.coord v := by
        intro v hv; by_contra hne
        exact hj (Or.inr ((@Finset.mem_filter _
          (fun j ↦ ∃ v ∈ scope j, (C i st₀.box).coord v ≠ st₀.box.coord v)
          (Classical.decPred _) Finset.univ j).2 ⟨Finset.mem_univ j, v, hv, hne⟩))
      have hj_erase : j ∉ st₀.awake.erase i := fun h ↦ hj (Or.inl h)
      by_cases hbot : C i st₀.box = ⊥
      · rw [hbot]; exact le_bot_iff.1 (hle j ⊥)
      · have hst₀_ne : st₀.box ≠ ⊥ := fun hb ↦ hbot (le_bot_iff.1 (hb ▸ hle i st₀.box))
        lift st₀.box to NonemptyInterval (V → ℝ) using hst₀_ne with s₀
        have hbot' : C i s₀ ≠ ⊥ := hbot
        have hloc_out := (hloc j).1 s₀
        lift C i s₀ to NonemptyInterval (V → ℝ) using hbot' with s' hs'
        have hji : j ≠ i := by
          rintro rfl; apply heq; rw [Interval.coe_inj]
          refine nonemptyInterval_ext_coord fun v ↦ ?_
          by_cases hvs : v ∈ scope j
          · exact hnot_chg v hvs
          · exact hs' ▸ hloc_out (hs' ▸ WithBot.coe_ne_bot) v hvs
        exact (hloc j).fixedPoint_of_coord_eq (fun v hv ↦ (hnot_chg v hv).symm)
          (ih j fun h ↦ hj_erase (Finset.mem_erase.2 ⟨hji, h⟩))
    · exact ih

/-- Simultaneous fixed-point theorem: when `st` is reachable and `st.awake = ∅`, every constraint
operator `C j` fixes `st.box`. -/
theorem forall_fixedPoint_of_awake_eq_empty {C : ι → Interval (V → ℝ) → Interval (V → ℝ)}
    {scope : ι → Set V} {X₀ : Interval (V → ℝ)} {st : AwakeState (V → ℝ) ι}
    (hle : ∀ j B, C j B ≤ B) (hloc : ∀ j, IsScopeLocal (scope j) (C j))
    (hr : AwakeReachable C scope X₀ st) (hemp : st.awake = ∅) (j : ι) :
    C j st.box = st.box :=
  hr.fixedPoint_of_notMem_awake hle hloc j (by simp [hemp])

/-- Greatest common fixed-point property under monotone operators: every common fixed point
`Y ≤ X₀` is bounded above by `st.box` at every reachable state `st`. -/
theorem greatest_common_fixedPoint {C : ι → Interval (V → ℝ) → Interval (V → ℝ)}
    {scope : ι → Set V} {X₀ Y : Interval (V → ℝ)} {st : AwakeState (V → ℝ) ι}
    (hmono : ∀ j, Monotone (C j)) (hr : AwakeReachable C scope X₀ st)
    (hY₀ : Y ≤ X₀) (hfix : ∀ j, C j Y = Y) : Y ≤ st.box := by
  induction hr with
  | init => exact hY₀
  | @step st₀ i _ ih =>
    by_cases hi : i ∈ st₀.awake
    · rw [awakeStep_box_of_mem C scope hi, ← hfix i]; exact hmono i ih
    · rwa [awakeStep_of_notMem C scope hi]

end AwakeReachable

private lemma card_filter_le_lt_of_lt {R : Finset (Interval (V → ℝ))} {X' X : Interval (V → ℝ)}
    [DecidablePred (· ≤ X')] [DecidablePred (· ≤ X)]
    (hX : X ∈ R) (hlt : X' < X) :
    (R.filter (· ≤ X')).card < (R.filter (· ≤ X)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun B hB ↦ ?_, fun heq ↦ ?_⟩)
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hB).1, (Finset.mem_filter.1 hB).2.trans hlt.le⟩
  · have hmem : X ∈ R.filter (· ≤ X') := heq ▸ Finset.mem_filter.2 ⟨hX, le_rfl⟩
    exact (not_le_of_gt hlt) (Finset.mem_filter.1 hmem).2

/-- Every active transition step (`i ∈ st.awake`) inside a finite box family `R` strictly decreases
`awakePotential R`. -/
theorem awakePotential_awakeStep_lt {C : ι → Interval (V → ℝ) → Interval (V → ℝ)}
    (scope : ι → Set V) (hle : ∀ j B, C j B ≤ B) {R : Finset (Interval (V → ℝ))}
    {st : AwakeState (V → ℝ) ι} {i : ι} (hi : i ∈ st.awake) (hX : st.box ∈ R)
    (hX' : (awakeStep C scope st i).box ∈ R) :
    awakePotential R (awakeStep C scope st i) < awakePotential R st := by
  classical
  have hawake_pos : 1 ≤ st.awake.card := Finset.one_le_card.2 ⟨i, hi⟩
  rw [awakePotential_def R (awakeStep C scope st i), awakePotential_def R st]
  by_cases heq : C i st.box = st.box
  · have hstep : awakeStep C scope st i = ⟨st.box, st.awake.erase i⟩ := by
      rw [awakeStep_def]; dsimp only; rw [ite_eq_left hi, ite_eq_left heq]
    have hcard_erase : (st.awake.erase i).card = st.awake.card - 1 := Finset.card_erase_of_mem hi
    have hbox_eq : (awakeStep C scope st i).box = st.box := by rw [hstep]
    have haw_eq : (awakeStep C scope st i).awake = st.awake.erase i := by rw [hstep]
    have hfilt_eq :
        (R.filter (· ≤ (awakeStep C scope st i).box)).card = (R.filter (· ≤ st.box)).card := by
      congr 1; ext B; simp [hbox_eq]
    rw [hfilt_eq, haw_eq, hcard_erase]; omega
  · have hbox : (awakeStep C scope st i).box = C i st.box := awakeStep_box_of_mem C scope hi
    have hlt_box : (awakeStep C scope st i).box < st.box :=
      lt_of_le_of_ne (hbox ▸ hle i st.box) (hbox ▸ heq)
    have hsub_lt := card_filter_le_lt_of_lt hX hlt_box
    have hpos' : 1 ≤ (R.filter (· ≤ (awakeStep C scope st i).box)).card :=
      Finset.one_le_card.2 ⟨_, Finset.mem_filter.2 ⟨hX', le_rfl⟩⟩
    have haw_le : (awakeStep C scope st i).awake.card ≤ Fintype.card ι := Finset.card_le_univ _
    have hmul :
        (Fintype.card ι + 1) * (((R.filter (· ≤ (awakeStep C scope st i).box)).card - 1) + 1) ≤
          (Fintype.card ι + 1) * ((R.filter (· ≤ st.box)).card - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega

/-- Along any active trajectory `traj` (`idx t ∈ (traj t).awake`) whose boxes remain in `R`, the
number of strict contractions `(traj (t + 1)).box ≠ (traj t).box` in `T` steps is at most
`R.card - 1`. -/
theorem awake_strict_contractions_le {C : ι → Interval (V → ℝ) → Interval (V → ℝ)}
    (scope : ι → Set V) (hle : ∀ j B, C j B ≤ B) (R : Finset (Interval (V → ℝ)))
    (traj : ℕ → AwakeState (V → ℝ) ι) (idx : ℕ → ι) (T : ℕ)
    (hstep : ∀ t < T, idx t ∈ (traj t).awake ∧ traj (t + 1) = awakeStep C scope (traj t) (idx t))
    (hmem : ∀ t ≤ T, (traj t).box ∈ R) [DecidablePred fun t ↦ (traj (t + 1)).box ≠ (traj t).box] :
    ((Finset.range T).filter (fun t ↦ (traj (t + 1)).box ≠ (traj t).box)).card ≤ R.card - 1 := by
  classical
  suffices hbound : ∀ k ≤ T,
      ((Finset.range k).filter (fun t ↦ (traj (t + 1)).box ≠ (traj t).box)).card +
        ((R.filter (· ≤ (traj k).box)).card - 1) ≤ (R.filter (· ≤ (traj 0).box)).card - 1 by
    have hT := hbound T le_rfl
    have hleR : (R.filter (· ≤ (traj 0).box)).card ≤ R.card := Finset.card_filter_le _ _
    omega
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_le hk
    have ihk := ih hkT.le
    rw [Finset.range_add_one, Finset.filter_insert]
    have hbox_le : (traj (k + 1)).box ≤ (traj k).box := by
      rw [(hstep k hkT).2]; exact awakeStep_box_le scope hle _ _
    have hpos_k1 : 1 ≤ (R.filter (· ≤ (traj (k + 1)).box)).card :=
      Finset.one_le_card.2 ⟨_, Finset.mem_filter.2 ⟨hmem (k + 1) hk, le_rfl⟩⟩
    split_ifs with hne
    · rw [Finset.card_insert_of_notMem (by simp)]
      have hlt_card := card_filter_le_lt_of_lt (hmem k hkT.le) (lt_of_le_of_ne hbox_le hne)
      omega
    · push Not at hne
      have hfilt_eq :
          (R.filter (· ≤ (traj (k + 1)).box)).card = (R.filter (· ≤ (traj k).box)).card := by
        congr 1; ext B; simp [hne]
      rw [hfilt_eq]; omega

/-- Explicit finite-step bound `T ≤ (card ι + 1) * (R.card - 1) + (traj 0).awake.card` for any
active awake-set transition trajectory whose boxes lie in a finite family `R`. -/
theorem awake_trace_length_le {C : ι → Interval (V → ℝ) → Interval (V → ℝ)}
    (scope : ι → Set V) (hle : ∀ j B, C j B ≤ B) (R : Finset (Interval (V → ℝ)))
    (traj : ℕ → AwakeState (V → ℝ) ι) (idx : ℕ → ι) (T : ℕ)
    (hstep : ∀ t < T, idx t ∈ (traj t).awake ∧ traj (t + 1) = awakeStep C scope (traj t) (idx t))
    (hmem : ∀ t ≤ T, (traj t).box ∈ R) :
    T ≤ (Fintype.card ι + 1) * (R.card - 1) + (traj 0).awake.card := by
  suffices hpot : ∀ k ≤ T, k + awakePotential R (traj k) ≤ awakePotential R (traj 0) by
    exact (Nat.le_add_right T _).trans ((hpot T le_rfl).trans (awakePotential_le R (traj 0)))
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_le hk
    have hlt : awakePotential R (traj (k + 1)) < awakePotential R (traj k) := by
      rw [(hstep k hkT).2]
      exact awakePotential_awakeStep_lt scope hle (hstep k hkT).1 (hmem k hkT.le)
        ((hstep k hkT).2 ▸ hmem (k + 1) hk)
    have ihk := ih hkT.le; omega

/-- Over any finite box family `R` containing `X₀` and closed under every `C j`, the awake-set
algorithm terminates in finitely many steps at a reachable state `st` with `st.awake = ∅` and
simultaneous fixed point `∀ j, C j st.box = st.box`. -/
theorem exists_awakeReachable_fixedPoint_of_closed
    {C : ι → Interval (V → ℝ) → Interval (V → ℝ)} {scope : ι → Set V}
    (hle : ∀ j B, C j B ≤ B) (hloc : ∀ j, IsScopeLocal (scope j) (C j))
    {R : Finset (Interval (V → ℝ))} {X₀ : Interval (V → ℝ)} (hX₀ : X₀ ∈ R)
    (hclosed : ∀ j, ∀ B ∈ R, C j B ∈ R) :
    ∃ st : AwakeState (V → ℝ) ι,
      AwakeReachable C scope X₀ st ∧ st.awake = ∅ ∧ ∀ j, C j st.box = st.box := by
  suffices hgen : ∀ (n : ℕ) (st : AwakeState (V → ℝ) ι),
      AwakeReachable C scope X₀ st → st.box ∈ R → awakePotential R st ≤ n →
      ∃ st' : AwakeState (V → ℝ) ι, AwakeReachable C scope X₀ st' ∧ st'.awake = ∅ by
    obtain ⟨st', hr', hemp⟩ := hgen (awakePotential R ⟨X₀, Finset.univ⟩) ⟨X₀, Finset.univ⟩
      AwakeReachable.init hX₀ le_rfl
    exact ⟨st', hr', hemp, hr'.forall_fixedPoint_of_awake_eq_empty hle hloc hemp⟩
  intro n; induction n with
  | zero =>
    intro st hr _ hpot; refine ⟨st, hr, ?_⟩
    classical rw [awakePotential_def] at hpot; exact Finset.card_eq_zero.1 (by omega)
  | succ n ih =>
    intro st hr hstR hpot
    rcases st.awake.eq_empty_or_nonempty with hemp | ⟨i, hi⟩
    · exact ⟨st, hr, hemp⟩
    · have hnextR : (awakeStep C scope st i).box ∈ R := by
        rw [awakeStep_box_of_mem C scope hi]; exact hclosed i st.box hstR
      have hlt := awakePotential_awakeStep_lt scope hle hi hstR hnextR
      exact ih (awakeStep C scope st i) (AwakeReachable.step i hr) hnextR (by omega)

end AwakePropagation

/-! ### Concrete `Fin 2 → ℝ` benchmark -/

/-- Concrete `Fin 2 → ℝ` benchmark for `hc4ReviseEq` and `hc4ReviseLe`: on `[0, 20] × [-10, 10]`,
`hc4ReviseEq` on `2 * z₀ = 16 - z₁ ^ 2` contracts to `[0, 8] × [-4, 4]`, and `hc4ReviseLe` on
`z₀ ^ 3 ≤ 8` then contracts to `[0, 2] × [-4, 4]`. -/
theorem fin2_hc4Revise_benchmark :
    let B₀ : NonemptyInterval (Fin 2 → ℝ) :=
      ⟨⟨fun i ↦ if i = 0 then 0 else -10, fun i ↦ if i = 0 then 20 else 10⟩,
        fun i ↦ by fin_cases i <;> norm_num⟩
    let B₁ := hc4ReviseEq (.mul (.const 2) (.var (0 : Fin 2)))
      (.sub (.const 16) (.sq (.var (1 : Fin 2)))) B₀
    let B₂ := hc4ReviseLe (.cube (.var (0 : Fin 2))) 8 B₁
    B₁.coord 0 = Interval.ofEndpoints 0 8 (by norm_num) ∧
      B₁.coord 1 = Interval.ofEndpoints (-4) 4 (by norm_num) ∧
      B₂.coord 0 = Interval.ofEndpoints 0 2 (by norm_num) ∧
      B₂.coord 1 = Interval.ofEndpoints (-4) 4 (by norm_num) := by
  intro B₀ B₁ B₂
  let e₁ : IntervalExpr (Fin 2) := .mul (.const 2) (.var 0)
  let e₂ : IntervalExpr (Fin 2) := .sub (.const 16) (.sq (.var 1))
  have hc0 : (B₀ : Interval (Fin 2 → ℝ)).coord 0 = Interval.ofEndpoints 0 20 (by norm_num) := rfl
  have hc1 : (B₀ : Interval (Fin 2 → ℝ)).coord 1 =
      Interval.ofEndpoints (-10) 10 (by norm_num) := rfl
  have hev₁ : e₁.evalInterval (B₀ : Interval (Fin 2 → ℝ)).coord =
      Interval.ofEndpoints 0 40 (by norm_num) := by
    simp only [e₁, IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const,
      IntervalExpr.evalInterval_var, hc0,
      Interval.realMul_pure_pos_left (by norm_num : (0 : ℝ) ≤ 2)]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨by norm_num, by norm_num⟩
  have hsq1 : Interval.realSq ((B₀ : Interval (Fin 2 → ℝ)).coord 1) =
      Interval.ofEndpoints 0 100 (by norm_num) := by
    rw [hc1, Interval.realSq_ofEndpoints_of_le_zero_of_zero_le _ (by norm_num) (by norm_num)]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨rfl, by norm_num⟩
  have hev₂ : e₂.evalInterval (B₀ : Interval (Fin 2 → ℝ)).coord =
      Interval.ofEndpoints (-84) 16 (by norm_num) := by
    simp only [e₂, IntervalExpr.evalInterval_sub, IntervalExpr.evalInterval_const,
      IntervalExpr.evalInterval_sq, IntervalExpr.evalInterval_var, hsq1,
      ← Interval.ofEndpoints_eq_pure 16, Interval.sub_ofEndpoints]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨by norm_num, by norm_num⟩
  let root₀ := Interval.ofEndpoints 0 16 (by norm_num)
  have hroot : e₁.evalInterval (B₀ : Interval (Fin 2 → ℝ)).coord ⊓
      e₂.evalInterval (B₀ : Interval (Fin 2 → ℝ)).coord = root₀ := by
    rw [hev₁, hev₂, Interval.inf_ofEndpoints_of_le _ _ (by norm_num)]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨by norm_num, by norm_num⟩
  have hprop₁ : e₁.propagate (B₀ : Interval (Fin 2 → ℝ)).coord root₀ =
      Function.update (B₀ : Interval (Fin 2 → ℝ)).coord 0
        (Interval.ofEndpoints 0 8 (by norm_num)) := by
    dsimp only [e₁, IntervalExpr.propagate_mul, IntervalExpr.evalInterval_const,
      IntervalExpr.evalInterval_var]
    have hmem2 : (2 : ℝ) ∈ projMulLeft root₀ (Interval.pure 2)
        ((B₀ : Interval (Fin 2 → ℝ)).coord 0) :=
      mem_projMulLeft (Interval.mem_pure_self 2)
        (show (0 : ℝ) ∈ (B₀ : Interval (Fin 2 → ℝ)).coord 0 by rw [hc0]; norm_num)
        (by dsimp only [root₀]; rw [Interval.mem_ofEndpoints_iff]; norm_num)
    have h8 : projMulRight root₀ (Interval.pure 2) ((B₀ : Interval (Fin 2 → ℝ)).coord 0) =
        Interval.ofEndpoints 0 8 (by norm_num) := by
      dsimp only [root₀]; rw [projMulRight_pure_pos (by norm_num : (0 : ℝ) < 2), hc0,
        Interval.inf_ofEndpoints_of_le _ _ (by norm_num)]
      exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨by norm_num, by norm_num⟩
    have h8' : (B₀ : Interval (Fin 2 → ℝ)).coord 0 ⊓ Interval.ofEndpoints 0 8 (by norm_num) =
        Interval.ofEndpoints 0 8 (by norm_num) := by
      rw [hc0, Interval.inf_ofEndpoints_of_le _ _ (by norm_num)]
      exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨by norm_num, by norm_num⟩
    rw [IntervalExpr.propagate_const_of_mem _ hmem2, IntervalExpr.propagate_var, h8, h8']
  let env₁ := Function.update (B₀ : Interval (Fin 2 → ℝ)).coord 0
    (Interval.ofEndpoints 0 8 (by norm_num))
  have henv₁_1 : env₁ 1 = Interval.ofEndpoints (-10) 10 (by norm_num) := by simp [env₁, hc1]
  have hprop₂ : e₂.propagate env₁ root₀ =
      Function.update env₁ 1 (Interval.ofEndpoints (-4) 4 (by norm_num)) := by
    dsimp only [e₂, IntervalExpr.propagate_sub, IntervalExpr.evalInterval_const,
      IntervalExpr.evalInterval_sq, IntervalExpr.evalInterval_var]
    have hsq_env₁ : Interval.realSq (env₁ 1) = Interval.ofEndpoints 0 100 (by norm_num) := by
      rw [henv₁_1]; exact hsq1
    have hmem16 : (16 : ℝ) ∈ projSubLeft root₀ (Interval.pure 16) (Interval.realSq (env₁ 1)) :=
      mem_projSubLeft (Interval.mem_pure_self 16)
        (show (0 : ℝ) ∈ Interval.realSq (env₁ 1) by rw [hsq_env₁]; norm_num)
        (by dsimp only [root₀]; rw [Interval.mem_ofEndpoints_iff]; norm_num)
    have hsub_r : projSubRight root₀ (Interval.pure 16) (Interval.realSq (env₁ 1)) = root₀ := by
      dsimp only [root₀]; rw [projSubRight_def, hsq_env₁, ← Interval.ofEndpoints_eq_pure 16,
        Interval.sub_ofEndpoints, Interval.inf_ofEndpoints_of_le _ _ (by norm_num)]
      exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨by norm_num, by norm_num⟩
    have hsqrt16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq_p : env₁ 1 ⊓ projSq root₀ (env₁ 1) = Interval.ofEndpoints (-4) 4 (by norm_num) := by
      rw [inf_eq_right.2 (projSq_le root₀ (env₁ 1))]
      dsimp only [root₀]; rw [projSq_ofEndpoints_of_nonneg _ (by norm_num), henv₁_1]
      have hl : Interval.ofEndpoints (-10) 10 (by norm_num) ⊓
          Interval.ofEndpoints (-Real.sqrt 16) (-Real.sqrt (max 0 0))
            (neg_le_neg (Real.sqrt_le_sqrt (by norm_num))) =
          Interval.ofEndpoints (-4) 0 (by norm_num) := by
        have hle1 : max (-10 : ℝ) (-Real.sqrt 16) ≤ min 10 (-Real.sqrt (max 0 0)) := by
          rw [hsqrt16]; simp
        rw [Interval.inf_ofEndpoints_of_le _ _ hle1]
        exact Interval.ofEndpoints_eq_ofEndpoints_iff.2
          ⟨by simp [hsqrt16]; norm_num, by simp⟩
      have hr : Interval.ofEndpoints (-10) 10 (by norm_num) ⊓
          Interval.ofEndpoints (Real.sqrt (max 0 0)) (Real.sqrt 16)
            (Real.sqrt_le_sqrt (by norm_num)) =
          Interval.ofEndpoints 0 4 (by norm_num) := by
        have hle2 : max (-10 : ℝ) (Real.sqrt (max 0 0)) ≤ min 10 (Real.sqrt 16) := by
          rw [hsqrt16]; simp
        rw [Interval.inf_ofEndpoints_of_le _ _ hle2]
        exact Interval.ofEndpoints_eq_ofEndpoints_iff.2
          ⟨by simp, by simp [hsqrt16]; norm_num⟩
      rw [hl, hr, Interval.sup_ofEndpoints]
      exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨by norm_num, by norm_num⟩
    rw [IntervalExpr.propagate_const_of_mem _ hmem16, IntervalExpr.propagate_sq,
      IntervalExpr.evalInterval_var, IntervalExpr.propagate_var, hsub_r, hsq_p]
  let env₂ := Function.update env₁ 1 (Interval.ofEndpoints (-4) 4 (by norm_num))
  have henv₂_ne : ∀ j : Fin 2, env₂ j ≠ ⊥ := fun j ↦ by fin_cases j <;> simp [env₂, env₁]
  have hB₁_eq : B₁ = Interval.pi env₂ := by
    dsimp only [B₁]; change hc4ReviseEq e₁ e₂ B₀ = _; rw [hc4ReviseEq_def, hroot, hprop₁, hprop₂]
  have hB₁_0 : B₁.coord 0 = Interval.ofEndpoints 0 8 (by norm_num) := by
    rw [hB₁_eq, Interval.coord_pi_of_forall_ne_bot henv₂_ne 0]; simp [env₂, env₁]
  have hB₁_1 : B₁.coord 1 = Interval.ofEndpoints (-4) 4 (by norm_num) := by
    rw [hB₁_eq, Interval.coord_pi_of_forall_ne_bot henv₂_ne 1]; simp [env₂]
  have hB₁_ne : B₁ ≠ ⊥ := fun hb ↦ by
    rw [hb] at hB₁_0; exact Interval.ofEndpoints_ne_bot _ _ _ hB₁_0.symm
  have hB₂_eq : B₂ = Interval.pi (Function.update B₁.coord 0
      (Interval.ofEndpoints 0 2 (by norm_num))) := by
    dsimp only [B₂]; lift B₁ to NonemptyInterval (Fin 2 → ℝ) using hB₁_ne with s₁ hs₁
    rw [hc4ReviseLe_def]; dsimp only [IntervalExpr.evalInterval_cube, IntervalExpr.evalInterval_var,
      IntervalExpr.propagate_cube, IntervalExpr.propagate_var]
    have hcbrt0 : Real.signedCbrt (0 ^ 3) = 0 := Real.signedCbrt_cube 0
    have hcbrt8 : Real.signedCbrt (min (8 ^ 3) 8) = 2 := by
      rw [show min ((8 : ℝ) ^ 3) 8 = 2 ^ 3 by norm_num, Real.signedCbrt_cube]
    have h2 : (s₁ : Interval (Fin 2 → ℝ)).coord 0 ⊓
        projCube (projLe 8 (Interval.realCube ((s₁ : Interval (Fin 2 → ℝ)).coord 0)))
          ((s₁ : Interval (Fin 2 → ℝ)).coord 0) = Interval.ofEndpoints 0 2 (by norm_num) := by
      rw [inf_eq_right.2 (projCube_le _ _), hB₁_0, Interval.realCube_ofEndpoints,
        projLe_ofEndpoints_of_le _ (by norm_num), projCube_ofEndpoints,
        Interval.inf_ofEndpoints_of_le _ _ (by rw [hcbrt0, hcbrt8]; norm_num)]
      exact Interval.ofEndpoints_eq_ofEndpoints_iff.2
        ⟨by rw [hcbrt0]; norm_num, by rw [hcbrt8]; norm_num⟩
    rw [h2]
  have henv₃_ne : ∀ j : Fin 2,
      Function.update B₁.coord 0 (Interval.ofEndpoints 0 2 (by norm_num)) j ≠ ⊥ := fun j ↦ by
    fin_cases j
    · simp
    · simp [hB₁_1]
  refine ⟨hB₁_0, hB₁_1, ?_, ?_⟩
  · rw [hB₂_eq, Interval.coord_pi_of_forall_ne_bot henv₃_ne 0]; simp
  · rw [hB₂_eq, Interval.coord_pi_of_forall_ne_bot henv₃_ne 1]; simp [hB₁_1]

end Optimization
