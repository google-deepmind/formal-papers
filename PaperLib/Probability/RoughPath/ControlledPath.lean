module

public import PaperLib.Topology.ConstrainedRoughPaths.TwoParamHolder
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Holder

/-!
# Gubinelli Controlled Rough Paths, Banach Completeness, and Smooth Composition

This module develops Gubinelli $\alpha$-controlled paths $(Y, Y')$ over a two-parameter
$\alpha$-Hölder increment $X : T \times T \to V$, constructs the Banach space
$\mathscr{D}_X^{2\alpha}([a, b], E)$ on compact intervals, proves first-level $\alpha$-Hölder
regularity and Gubinelli-derivative non-uniqueness, and proves $C^2(\mathbb{R})$ composition
stability.

## Main declarations

- `RoughPath.controlledRemainder`, `RoughPath.IsControlledPath`, `RoughPath.controlledSubmodule`:
  controlled Taylor remainder, $\alpha$-controlled path predicate, and $\mathbb{R}$-submodule.
- `RoughPath.exists_isControlledPath_ne_zero`, `RoughPath.exists_not_isControlledPath`:
  domain-authentic positive and negative witnesses on $[0, 1]$.
- `RoughPath.controlledBasepoint`, `RoughPath.ControlledPath`,
  `RoughPath.ControlledPath.controlledSeminorm`: bundled Banach space
  $\mathscr{D}_X^{2\alpha}([a, b], E)$ with basepoint-pinned norm, Hölder regularity
  (`RoughPath.ControlledPath.norm_deriv_apply_le`, `RoughPath.ControlledPath.norm_path_sub_le`),
  and continuity (`RoughPath.ControlledPath.continuous_deriv`,
  `RoughPath.ControlledPath.continuous_path`).
- `RoughPath.ControlledPath.const`, `RoughPath.ControlledPath.ofChordal`,
  `RoughPath.ControlledPath.ofZeroPath`, `RoughPath.exists_ne_controlledPath_same_zero_path`:
  canonical constructions and Hahn–Banach non-uniqueness of Gubinelli derivatives.
- `RoughPath.isControlledPath_comp_contDiff_two`, `RoughPath.ControlledPath.compContDiffTwo`:
  smooth $C^2(\mathbb{R})$ composition stability.
-/

@[expose] public section

open scoped NNReal

namespace RoughPath

universe u v w

/-! ### Controlled Taylor remainder, `IsControlledPath`, and submodule structure -/

section ControlledRemainder
variable {T : Type u} {V : Type v} {E : Type w}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The controlled Taylor remainder $R^Y_{X, Y, Y'}(s, t) = Y(t) - Y(s) - Y'(s)(X(s, t))$. -/
def controlledRemainder (X : T × T → V) (Y : T → E) (Y' : T → V →L[ℝ] E) (st : T × T) : E :=
  Y st.2 - Y st.1 - Y' st.1 (X st)

/-- Definitional expansion of `RoughPath.controlledRemainder`. -/
theorem controlledRemainder_def (X : T × T → V) (Y : T → E) (Y' : T → V →L[ℝ] E) :
    controlledRemainder X Y Y' = fun st : T × T ↦ Y st.2 - Y st.1 - Y' st.1 (X st) := rfl

/-- Pointwise evaluation of `RoughPath.controlledRemainder`. -/
@[simp, grind =] theorem controlledRemainder_apply (X : T × T → V) (Y : T → E)
    (Y' : T → V →L[ℝ] E) (st : T × T) :
    controlledRemainder X Y Y' st = Y st.2 - Y st.1 - Y' st.1 (X st) := rfl

/-- The controlled Taylor remainder of the zero pair $(0, 0)$ vanishes. -/
@[simp, grind =] theorem controlledRemainder_zero (X : T × T → V) :
    controlledRemainder X (0 : T → E) (0 : T → V →L[ℝ] E) = 0 := by ext st; simp

/-- Additivity of `RoughPath.controlledRemainder` in the pair $(Y, Y')$. -/
@[simp, grind =] theorem controlledRemainder_add (X : T × T → V) (Y₁ Y₂ : T → E)
    (Y'₁ Y'₂ : T → V →L[ℝ] E) : controlledRemainder X (Y₁ + Y₂) (Y'₁ + Y'₂) =
      controlledRemainder X Y₁ Y'₁ + controlledRemainder X Y₂ Y'₂ := by
  ext st; simp only [controlledRemainder_apply, Pi.add_apply, FunLike.coe_add]; abel

/-- Negation preservation for `RoughPath.controlledRemainder`. -/
@[simp, grind =] theorem controlledRemainder_neg (X : T × T → V) (Y : T → E) (Y' : T → V →L[ℝ] E) :
    controlledRemainder X (-Y) (-Y') = -controlledRemainder X Y Y' := by
  ext st; simp only [controlledRemainder_apply, Pi.neg_apply, FunLike.coe_neg]; abel

/-- Subtraction linearity of `RoughPath.controlledRemainder` in the pair $(Y, Y')$. -/
@[simp, grind =] theorem controlledRemainder_sub (X : T × T → V) (Y₁ Y₂ : T → E)
    (Y'₁ Y'₂ : T → V →L[ℝ] E) : controlledRemainder X (Y₁ - Y₂) (Y'₁ - Y'₂) =
      controlledRemainder X Y₁ Y'₁ - controlledRemainder X Y₂ Y'₂ := by
  ext st; simp only [controlledRemainder_apply, Pi.sub_apply, FunLike.coe_sub]; abel

/-- Real scalar linearity of `RoughPath.controlledRemainder` in the pair $(Y, Y')$. -/
@[simp, grind =] theorem controlledRemainder_smul (X : T × T → V) (c : ℝ) (Y : T → E)
    (Y' : T → V →L[ℝ] E) :
    controlledRemainder X (c • Y) (c • Y') = c • controlledRemainder X Y Y' := by
  ext st; simp [controlledRemainder_apply, smul_sub]
end ControlledRemainder

section IsControlledPath
variable {T : Type u} {V : Type v} {E : Type w} [PseudoMetricSpace T]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair $(Y, Y')$ is an $\alpha$-controlled path over $X : T \times T \to V$ when
$(s, t) \mapsto Y'(t) - Y'(s)$ belongs to $\mathcal{C}_2^\alpha(T, \mathcal{L}(V, E))$ and
`controlledRemainder X Y Y'` belongs to $\mathcal{C}_2^{2\alpha}(T, E)$. -/
def IsControlledPath (α : ℝ≥0) (X : T × T → V) (Y : T → E) (Y' : T → V →L[ℝ] E) : Prop :=
  MemTwoParamHolder α (fun st : T × T ↦ Y' st.2 - Y' st.1) ∧
    MemTwoParamHolder (2 * α) (controlledRemainder X Y Y')

/-- Definitional expansion of `RoughPath.IsControlledPath`. -/
theorem isControlledPath_def (α : ℝ≥0) (X : T × T → V) (Y : T → E) (Y' : T → V →L[ℝ] E) :
    IsControlledPath α X Y Y' = (MemTwoParamHolder α (fun st : T × T ↦ Y' st.2 - Y' st.1) ∧
      MemTwoParamHolder (2 * α) (controlledRemainder X Y Y')) := rfl

/-- Equational characterization of `RoughPath.IsControlledPath`. -/
@[grind =] theorem isControlledPath_iff {α : ℝ≥0} {X : T × T → V} {Y : T → E}
    {Y' : T → V →L[ℝ] E} : IsControlledPath α X Y Y' ↔
      MemTwoParamHolder α (fun st : T × T ↦ Y' st.2 - Y' st.1) ∧
        MemTwoParamHolder (2 * α) (controlledRemainder X Y Y') := Iff.rfl

/-- The zero pair $(0, 0)$ satisfies `RoughPath.IsControlledPath` over every driver $X$. -/
@[simp] theorem isControlledPath_zero (α : ℝ≥0) (X : T × T → V) :
    IsControlledPath α X (0 : T → E) (0 : T → V →L[ℝ] E) :=
  ⟨by simp only [Pi.zero_apply, sub_self]; exact memTwoParamHolder_zero α,
    by rw [controlledRemainder_zero]; exact memTwoParamHolder_zero (2 * α)⟩

/-- Closure of `RoughPath.IsControlledPath` under pointwise addition. -/
theorem IsControlledPath.add {α : ℝ≥0} {X : T × T → V} {Y₁ Y₂ : T → E}
    {Y'₁ Y'₂ : T → V →L[ℝ] E} (h₁ : IsControlledPath α X Y₁ Y'₁)
    (h₂ : IsControlledPath α X Y₂ Y'₂) : IsControlledPath α X (Y₁ + Y₂) (Y'₁ + Y'₂) := by
  refine ⟨?_, ?_⟩
  · have heq : (fun st : T × T ↦ (Y'₁ + Y'₂) st.2 - (Y'₁ + Y'₂) st.1) =
        (fun st : T × T ↦ Y'₁ st.2 - Y'₁ st.1) + fun st : T × T ↦ Y'₂ st.2 - Y'₂ st.1 := by
      ext st x; simp only [Pi.add_apply, FunLike.coe_add, FunLike.coe_sub, Pi.sub_apply]; abel
    rw [heq]; exact h₁.1.add h₂.1
  · rw [controlledRemainder_add]; exact h₁.2.add h₂.2

/-- Closure of `RoughPath.IsControlledPath` under pointwise negation. -/
theorem IsControlledPath.neg {α : ℝ≥0} {X : T × T → V} {Y : T → E} {Y' : T → V →L[ℝ] E}
    (h : IsControlledPath α X Y Y') : IsControlledPath α X (-Y) (-Y') := by
  refine ⟨?_, ?_⟩
  · have heq : (fun st : T × T ↦ (-Y') st.2 - (-Y') st.1) =
        -fun st : T × T ↦ Y' st.2 - Y' st.1 := by
      ext st x; simp only [Pi.neg_apply, FunLike.coe_neg, FunLike.coe_sub, Pi.sub_apply]; abel
    rw [heq]; exact h.1.neg
  · rw [controlledRemainder_neg]; exact h.2.neg

/-- Closure of `RoughPath.IsControlledPath` under pointwise subtraction. -/
theorem IsControlledPath.sub {α : ℝ≥0} {X : T × T → V} {Y₁ Y₂ : T → E}
    {Y'₁ Y'₂ : T → V →L[ℝ] E} (h₁ : IsControlledPath α X Y₁ Y'₁)
    (h₂ : IsControlledPath α X Y₂ Y'₂) : IsControlledPath α X (Y₁ - Y₂) (Y'₁ - Y'₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Closure of `RoughPath.IsControlledPath` under real scalar multiplication. -/
theorem IsControlledPath.smul {α : ℝ≥0} {X : T × T → V} {Y : T → E} {Y' : T → V →L[ℝ] E}
    (c : ℝ) (h : IsControlledPath α X Y Y') : IsControlledPath α X (c • Y) (c • Y') := by
  refine ⟨?_, ?_⟩
  · have heq : (fun st : T × T ↦ (c • Y') st.2 - (c • Y') st.1) =
        c • fun st : T × T ↦ Y' st.2 - Y' st.1 := by ext st x; simp [smul_sub]
    rw [heq]; exact h.1.smul c
  · rw [controlledRemainder_smul]; exact h.2.smul c

/-- Every constant path $(t \mapsto y_0, 0)$ satisfies `RoughPath.IsControlledPath`. -/
theorem isControlledPath_const (α : ℝ≥0) (X : T × T → V) (y₀ : E) :
    IsControlledPath α X (fun _ ↦ y₀) 0 :=
  ⟨by simp only [Pi.zero_apply, sub_self]; exact memTwoParamHolder_zero α, by
    rw [show controlledRemainder X (fun _ ↦ y₀) (0 : T → V →L[ℝ] E) = 0 by ext; simp]
    exact memTwoParamHolder_zero (2 * α)⟩

/-- Chordal pair $(x, \mathrm{id}_V)$ satisfies `IsControlledPath` when $X = \delta_1 x$. -/
theorem isControlledPath_of_chordal (α : ℝ≥0) {X : T × T → V} {x : T → V}
    (hX : ∀ s t : T, X (s, t) = x t - x s) :
    IsControlledPath α X x (fun _ ↦ ContinuousLinearMap.id ℝ V) :=
  ⟨by simp only [sub_self]; exact memTwoParamHolder_zero α, by
    rw [show controlledRemainder X x (fun _ ↦ ContinuousLinearMap.id ℝ V) = 0 by
      ext ⟨s, t⟩; simp [hX s t]]
    exact memTwoParamHolder_zero (2 * α)⟩
end IsControlledPath

/-- The $\mathbb{R}$-submodule of $\alpha$-controlled pairs $(Y, Y')$ inside
$(T \to E) \times (T \to \mathcal{L}(V, E))$. -/
def controlledSubmodule (α : ℝ≥0) {T : Type u} {V : Type v} [PseudoMetricSpace T]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (X : T × T → V) (E : Type w)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ ((T → E) × (T → V →L[ℝ] E)) where
  carrier := {p | IsControlledPath α X p.1 p.2}
  zero_mem' := isControlledPath_zero α X
  add_mem' := fun h₁ h₂ ↦ h₁.add h₂
  smul_mem' := fun c _ h ↦ h.smul c

/-- Definitional expansion of the carrier of `RoughPath.controlledSubmodule`. -/
theorem controlledSubmodule_def (α : ℝ≥0) {T : Type u} {V : Type v} [PseudoMetricSpace T]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (X : T × T → V) (E : Type w)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (controlledSubmodule α X E : Set ((T → E) × (T → V →L[ℝ] E))) =
      {p | IsControlledPath α X p.1 p.2} := rfl

/-- Membership in `RoughPath.controlledSubmodule α X E` is equivalent to `IsControlledPath`. -/
@[simp, grind =] theorem mem_controlledSubmodule_iff {T : Type u} {V : Type v} {E : Type w}
    [PseudoMetricSpace T] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0} {X : T × T → V}
    {p : (T → E) × (T → V →L[ℝ] E)} :
    p ∈ controlledSubmodule α X E ↔ IsControlledPath α X p.1 p.2 := Iff.rfl

/-! ### Domain-authentic `[Nontrivial]` witnesses for `IsControlledPath` -/

section ControlledWitnesses
/-- Positive nontrivial witness on $[0, 1]$: $(t \mapsto t, \mathrm{id}_{\mathbb{R}})$ is a
nonzero $\frac{1}{2}$-controlled path over $(s, t) \mapsto t - s$. -/
theorem exists_isControlledPath_ne_zero :
    ∃ (X : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ)
      (Y : Set.Icc (0 : ℝ) 1 → ℝ) (Y' : Set.Icc (0 : ℝ) 1 → ℝ →L[ℝ] ℝ),
      Y ≠ 0 ∧ Y' ≠ 0 ∧ IsControlledPath (1 / 2 : ℝ≥0) X Y Y' := by
  refine ⟨fun st ↦ (st.2 : ℝ) - (st.1 : ℝ), fun t ↦ (t : ℝ),
    fun _ ↦ ContinuousLinearMap.id ℝ ℝ, fun hY ↦ ?_, fun hY' ↦ ?_,
    isControlledPath_of_chordal (1 / 2 : ℝ≥0) fun _ _ ↦ rfl⟩
  · have h1 := congrFun hY ⟨1, by norm_num⟩; norm_num at h1
  · have h0 := congrArg (fun f : Set.Icc (0 : ℝ) 1 → ℝ →L[ℝ] ℝ ↦ f ⟨0, by norm_num⟩ 1) hY'
    norm_num at h0

/-- Negative nontrivial witness on $[0, 1]$: over $X = 0$, the indicator at $0$ paired with
$Y' = 0$ fails `IsControlledPath 1`. -/
theorem exists_not_isControlledPath :
    ∃ (X : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ)
      (Y : Set.Icc (0 : ℝ) 1 → ℝ) (Y' : Set.Icc (0 : ℝ) 1 → ℝ →L[ℝ] ℝ),
      ¬ IsControlledPath 1 X Y Y' := by
  classical
  refine ⟨0, fun t ↦ if (t : ℝ) = 0 then 1 else 0, 0, fun ⟨_, C, hC⟩ ↦ ?_⟩
  let s₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let δ : ℝ := 1 / (2 * ((C : ℝ) + 1))
  have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let tδ : Set.Icc (0 : ℝ) 1 := ⟨δ, hδ_pos.le, hδ_lt.le⟩
  have hbound := hC s₀ tδ
  have hval : controlledRemainder (0 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ if (t : ℝ) = 0 then (1 : ℝ) else 0) 0 (s₀, tδ) = -1 := by
    rw [controlledRemainder_apply]
    change (if (tδ : ℝ) = 0 then (1 : ℝ) else 0) -
      (if (0 : ℝ) = 0 then 1 else 0) - (0 : ℝ →L[ℝ] ℝ) 0 = -1
    have ht : ¬ ((tδ : ℝ) = 0) := hδ_pos.ne'
    simp [ht]
  have hdist : dist s₀ tδ = δ := by
    rw [Subtype.dist_eq, Real.dist_eq]; change |0 - δ| = δ
    rw [zero_sub, abs_neg, abs_of_pos hδ_pos]
  rw [hval, norm_neg, norm_one, hdist,
    show δ ^ ((2 * (1 : ℝ≥0) : ℝ≥0) : ℝ) = δ ^ (2 : ℕ) by norm_num] at hbound
  have hδ2 : δ ^ (2 : ℕ) ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hδ_pos.le hδ_lt.le
  have hlt1 : (C : ℝ) * δ ^ (2 : ℕ) < 1 := calc
    (C : ℝ) * δ ^ (2 : ℕ) ≤ ((C : ℝ) + 1) * δ := by nlinarith
    _ = 1 / 2 := by dsimp [δ]; field_simp
    _ < 1 := by norm_num
  linarith

/-- Positive `[Nontrivial]` witness for `RoughPath.IsControlledPath`. -/
example : ∃ (T V E : Type) (pm : PseudoMetricSpace T) (ngV : SeminormedAddCommGroup V)
    (nsV : @NormedSpace ℝ V _ ngV) (ngE : SeminormedAddCommGroup E) (nsE : @NormedSpace ℝ E _ ngE),
    Nontrivial T ∧ Nontrivial V ∧ Nontrivial E ∧
      ∃ X Y Y', @IsControlledPath T V E pm ngV nsV ngE nsE (1 / 2) X Y Y' := by
  obtain ⟨X, Y, Y', _, _, h⟩ := exists_isControlledPath_ne_zero
  exact ⟨Set.Icc (0 : ℝ) 1, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (inferInstance : Nontrivial unitInterval), inferInstance, inferInstance,
    X, Y, Y', h⟩

/-- Negative `[Nontrivial]` witness for `RoughPath.IsControlledPath`. -/
example : ∃ (T V E : Type) (pm : PseudoMetricSpace T) (ngV : SeminormedAddCommGroup V)
    (nsV : @NormedSpace ℝ V _ ngV) (ngE : SeminormedAddCommGroup E) (nsE : @NormedSpace ℝ E _ ngE),
    Nontrivial T ∧ Nontrivial V ∧ Nontrivial E ∧
      ∃ X Y Y', ¬ @IsControlledPath T V E pm ngV nsV ngE nsE 1 X Y Y' :=
  ⟨Set.Icc (0 : ℝ) 1, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (inferInstance : Nontrivial unitInterval), inferInstance, inferInstance,
    exists_not_isControlledPath⟩
end ControlledWitnesses

/-! ### Bundled Gubinelli controlled path space $\mathscr{D}_X^{2\alpha}([a, b], E)$ -/

/-- The left endpoint $a \in [a, b]$ used to pin controlled path norms on `Set.Icc a b`. -/
def controlledBasepoint {a b : ℝ} (hab : a ≤ b) : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩

/-- Definitional expansion of `RoughPath.controlledBasepoint`. -/
theorem controlledBasepoint_def {a b : ℝ} (hab : a ≤ b) :
    controlledBasepoint hab = ⟨a, Set.left_mem_Icc.mpr hab⟩ := rfl

/-- Coercion of `RoughPath.controlledBasepoint hab` to `ℝ` equals the left endpoint `a`. -/
@[simp, grind =] theorem coe_controlledBasepoint {a b : ℝ} (hab : a ≤ b) :
    ((controlledBasepoint hab : Set.Icc a b) : ℝ) = a := rfl

/-- The bundled space $\mathscr{D}_X^{2\alpha}([a, b], E)$ of $\alpha$-controlled paths $(Y, Y')$
over $X \in \mathcal{C}_2^\alpha([a, b], V)$ on a compact interval $[a, b]$ ($a \le b$). -/
structure ControlledPath (α : ℝ≥0) {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (hab : a ≤ b) (X : TwoParamHolderSpace α (Set.Icc a b) V)
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying element of `RoughPath.controlledSubmodule`. -/
  toSubmodule : controlledSubmodule α (X : Set.Icc a b × Set.Icc a b → V) E

namespace ControlledPath

section Algebraic
variable {α : ℝ≥0} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a b : ℝ} {hab : a ≤ b} {X : TwoParamHolderSpace α (Set.Icc a b) V}
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-level trajectory $Y : [a, b] \to E$ of a bundled controlled path. -/
def path (Y : ControlledPath α a b hab X E) : Set.Icc a b → E := Y.toSubmodule.val.1

/-- Definitional expansion of `ControlledPath.path`. -/
theorem path_def (Y : ControlledPath α a b hab X E) : Y.path = Y.toSubmodule.val.1 := rfl

/-- The Gubinelli derivative $Y' : [a, b] \to \mathcal{L}(V, E)$ of a bundled controlled path. -/
def deriv (Y : ControlledPath α a b hab X E) : Set.Icc a b → V →L[ℝ] E := Y.toSubmodule.val.2

/-- Definitional expansion of `ControlledPath.deriv`. -/
theorem deriv_def (Y : ControlledPath α a b hab X E) : Y.deriv = Y.toSubmodule.val.2 := rfl

/-- Two bundled controlled paths are equal iff their paths and Gubinelli derivatives agree. -/
@[ext] theorem ext {Y₁ Y₂ : ControlledPath α a b hab X E}
    (hpath : Y₁.path = Y₂.path) (hderiv : Y₁.deriv = Y₂.deriv) : Y₁ = Y₂ := by
  cases Y₁; cases Y₂; congr 1; exact Subtype.ext (Prod.ext hpath hderiv)

/-- Construct an element of `ControlledPath` from a pair $(Y, Y')$ satisfying `IsControlledPath`. -/
def ofIsControlledPath (Y : Set.Icc a b → E) (Y' : Set.Icc a b → V →L[ℝ] E)
    (h : IsControlledPath α (X : Set.Icc a b × Set.Icc a b → V) Y Y') :
    ControlledPath α a b hab X E := ⟨⟨(Y, Y'), h⟩⟩

/-- Definitional expansion of `ControlledPath.ofIsControlledPath`. -/
theorem ofIsControlledPath_def (Y : Set.Icc a b → E) (Y' : Set.Icc a b → V →L[ℝ] E)
    (h : IsControlledPath α (X : Set.Icc a b × Set.Icc a b → V) Y Y') :
    ofIsControlledPath (hab := hab) Y Y' h = ⟨⟨(Y, Y'), h⟩⟩ := rfl

/-- The path component of `ControlledPath.ofIsControlledPath Y Y' h` is `Y`. -/
@[simp, grind =] theorem ofIsControlledPath_path (Y : Set.Icc a b → E)
    (Y' : Set.Icc a b → V →L[ℝ] E)
    (h : IsControlledPath α (X : Set.Icc a b × Set.Icc a b → V) Y Y') :
    (ofIsControlledPath (hab := hab) Y Y' h).path = Y := rfl

/-- The Gubinelli derivative of `ControlledPath.ofIsControlledPath Y Y' h` is `Y'`. -/
@[simp, grind =] theorem ofIsControlledPath_deriv (Y : Set.Icc a b → E)
    (Y' : Set.Icc a b → V →L[ℝ] E)
    (h : IsControlledPath α (X : Set.Icc a b × Set.Icc a b → V) Y Y') :
    (ofIsControlledPath (hab := hab) Y Y' h).deriv = Y' := rfl

/-- Every bundled controlled path satisfies `RoughPath.IsControlledPath`. -/
theorem isControlledPath (Y : ControlledPath α a b hab X E) :
    IsControlledPath α (X : Set.Icc a b × Set.Icc a b → V) Y.path Y.deriv := Y.toSubmodule.property

/-- The two-parameter $\alpha$-Hölder chordal increment $(s, t) \mapsto Y'(t) - Y'(s)$. -/
noncomputable def derivIncrement (Y : ControlledPath α a b hab X E) :
    TwoParamHolderSpace α (Set.Icc a b) (V →L[ℝ] E) :=
  TwoParamHolderSpace.ofMem (fun st ↦ Y.deriv st.2 - Y.deriv st.1) Y.isControlledPath.1

/-- Definitional expansion of `ControlledPath.derivIncrement`. -/
theorem derivIncrement_def (Y : ControlledPath α a b hab X E) : Y.derivIncrement =
    TwoParamHolderSpace.ofMem (fun st ↦ Y.deriv st.2 - Y.deriv st.1) Y.isControlledPath.1 := rfl

/-- Pointwise evaluation of `ControlledPath.derivIncrement`. -/
@[simp, grind =] theorem derivIncrement_apply (Y : ControlledPath α a b hab X E)
    (st : Set.Icc a b × Set.Icc a b) : Y.derivIncrement st = Y.deriv st.2 - Y.deriv st.1 := rfl

/-- The two-parameter $2\alpha$-Hölder controlled Taylor remainder
$R^Y_{X, Y, Y'} \in \mathcal{C}_2^{2\alpha}([a, b], E)$. -/
noncomputable def remainder (Y : ControlledPath α a b hab X E) :
    TwoParamHolderSpace (2 * α) (Set.Icc a b) E :=
  TwoParamHolderSpace.ofMem
    (controlledRemainder (X : Set.Icc a b × Set.Icc a b → V) Y.path Y.deriv) Y.isControlledPath.2

/-- Definitional expansion of `ControlledPath.remainder`. -/
theorem remainder_def (Y : ControlledPath α a b hab X E) : Y.remainder = TwoParamHolderSpace.ofMem
    (controlledRemainder (X : Set.Icc a b × Set.Icc a b → V) Y.path Y.deriv)
    Y.isControlledPath.2 := rfl

/-- Pointwise evaluation of `ControlledPath.remainder`. -/
@[simp, grind =] theorem remainder_apply (Y : ControlledPath α a b hab X E)
    (st : Set.Icc a b × Set.Icc a b) :
    Y.remainder st = Y.path st.2 - Y.path st.1 - Y.deriv st.1 (X st) := rfl

/-- Zero element of `ControlledPath`. -/
instance instZero : Zero (ControlledPath α a b hab X E) := ⟨⟨0⟩⟩

/-- Pointwise addition on `ControlledPath`. -/
instance instAdd : Add (ControlledPath α a b hab X E) :=
    ⟨fun Y₁ Y₂ ↦ ⟨Y₁.toSubmodule + Y₂.toSubmodule⟩⟩

/-- Pointwise negation on `ControlledPath`. -/
instance instNeg : Neg (ControlledPath α a b hab X E) := ⟨fun Y ↦ ⟨-Y.toSubmodule⟩⟩

/-- Pointwise subtraction on `ControlledPath`. -/
instance instSub : Sub (ControlledPath α a b hab X E) :=
    ⟨fun Y₁ Y₂ ↦ ⟨Y₁.toSubmodule - Y₂.toSubmodule⟩⟩

/-- Natural-number scalar multiplication on `ControlledPath`. -/
instance instSMulNat : SMul ℕ (ControlledPath α a b hab X E) := ⟨fun n Y ↦ ⟨n • Y.toSubmodule⟩⟩

/-- Integer scalar multiplication on `ControlledPath`. -/
instance instSMulInt : SMul ℤ (ControlledPath α a b hab X E) := ⟨fun n Y ↦ ⟨n • Y.toSubmodule⟩⟩

/-- Real scalar multiplication on `ControlledPath`. -/
instance instSMulReal : SMul ℝ (ControlledPath α a b hab X E) := ⟨fun c Y ↦ ⟨c • Y.toSubmodule⟩⟩

/-- The path component of `0 : ControlledPath α a b hab X E` is `0`. -/
@[simp, grind =] theorem path_zero : (0 : ControlledPath α a b hab X E).path = 0 := rfl

/-- The Gubinelli derivative of `0 : ControlledPath α a b hab X E` is `0`. -/
@[simp, grind =] theorem deriv_zero : (0 : ControlledPath α a b hab X E).deriv = 0 := rfl

/-- Path component of a sum of controlled paths. -/
@[simp, grind =] theorem path_add (Y₁ Y₂ : ControlledPath α a b hab X E) :
    (Y₁ + Y₂).path = Y₁.path + Y₂.path := rfl

/-- Gubinelli derivative of a sum of controlled paths. -/
@[simp, grind =] theorem deriv_add (Y₁ Y₂ : ControlledPath α a b hab X E) :
    (Y₁ + Y₂).deriv = Y₁.deriv + Y₂.deriv := rfl

/-- Path component of the negation of a controlled path. -/
@[simp, grind =] theorem path_neg (Y : ControlledPath α a b hab X E) : (-Y).path = -Y.path := rfl

/-- Gubinelli derivative of the negation of a controlled path. -/
@[simp, grind =] theorem deriv_neg (Y : ControlledPath α a b hab X E) : (-Y).deriv = -Y.deriv := rfl

/-- Path component of a difference of controlled paths. -/
@[simp, grind =] theorem path_sub (Y₁ Y₂ : ControlledPath α a b hab X E) :
    (Y₁ - Y₂).path = Y₁.path - Y₂.path := rfl

/-- Gubinelli derivative of a difference of controlled paths. -/
@[simp, grind =] theorem deriv_sub (Y₁ Y₂ : ControlledPath α a b hab X E) :
    (Y₁ - Y₂).deriv = Y₁.deriv - Y₂.deriv := rfl

/-- Path component of a natural-number multiple of a controlled path. -/
@[simp, grind =] theorem path_nsmul (n : ℕ) (Y : ControlledPath α a b hab X E) :
    (n • Y).path = n • Y.path := rfl

/-- Gubinelli derivative of a natural-number multiple of a controlled path. -/
@[simp, grind =] theorem deriv_nsmul (n : ℕ) (Y : ControlledPath α a b hab X E) :
    (n • Y).deriv = n • Y.deriv := rfl

/-- Path component of an integer multiple of a controlled path. -/
@[simp, grind =] theorem path_zsmul (n : ℤ) (Y : ControlledPath α a b hab X E) :
    (n • Y).path = n • Y.path := rfl

/-- Gubinelli derivative of an integer multiple of a controlled path. -/
@[simp, grind =] theorem deriv_zsmul (n : ℤ) (Y : ControlledPath α a b hab X E) :
    (n • Y).deriv = n • Y.deriv := rfl

/-- Path component of a real scalar multiple of a controlled path. -/
@[simp, grind =] theorem path_smul (c : ℝ) (Y : ControlledPath α a b hab X E) :
    (c • Y).path = c • Y.path := rfl

/-- Gubinelli derivative of a real scalar multiple of a controlled path. -/
@[simp, grind =] theorem deriv_smul (c : ℝ) (Y : ControlledPath α a b hab X E) :
    (c • Y).deriv = c • Y.deriv := rfl

/-- The derivative increment of the zero controlled path vanishes. -/
@[simp, grind =] theorem derivIncrement_zero :
    (0 : ControlledPath α a b hab X E).derivIncrement = 0 := by ext st; simp

/-- The controlled Taylor remainder of the zero controlled path vanishes. -/
@[simp, grind =] theorem remainder_zero :
    (0 : ControlledPath α a b hab X E).remainder = 0 := by ext st; simp

/-- Additivity of `ControlledPath.derivIncrement`. -/
@[simp, grind =] theorem derivIncrement_add (Y₁ Y₂ : ControlledPath α a b hab X E) :
    (Y₁ + Y₂).derivIncrement = Y₁.derivIncrement + Y₂.derivIncrement := by ext st; simp; abel

/-- Additivity of `ControlledPath.remainder`. -/
@[simp, grind =] theorem remainder_add (Y₁ Y₂ : ControlledPath α a b hab X E) :
    (Y₁ + Y₂).remainder = Y₁.remainder + Y₂.remainder := by ext st; simp; abel

/-- Negation preservation for `ControlledPath.derivIncrement`. -/
@[simp, grind =] theorem derivIncrement_neg (Y : ControlledPath α a b hab X E) :
    (-Y).derivIncrement = -Y.derivIncrement := by ext st; simp; abel

/-- Negation preservation for `ControlledPath.remainder`. -/
@[simp, grind =] theorem remainder_neg (Y : ControlledPath α a b hab X E) :
    (-Y).remainder = -Y.remainder := by ext st; simp; abel

/-- Subtraction linearity of `ControlledPath.derivIncrement`. -/
@[simp, grind =] theorem derivIncrement_sub (Y₁ Y₂ : ControlledPath α a b hab X E) :
    (Y₁ - Y₂).derivIncrement = Y₁.derivIncrement - Y₂.derivIncrement := by ext st; simp; abel

/-- Subtraction linearity of `ControlledPath.remainder`. -/
@[simp, grind =] theorem remainder_sub (Y₁ Y₂ : ControlledPath α a b hab X E) :
    (Y₁ - Y₂).remainder = Y₁.remainder - Y₂.remainder := by ext st; simp; abel

/-- Real scalar linearity of `ControlledPath.derivIncrement`. -/
@[simp, grind =] theorem derivIncrement_smul (c : ℝ) (Y : ControlledPath α a b hab X E) :
    (c • Y).derivIncrement = c • Y.derivIncrement := by ext st; simp [smul_sub]

/-- Real scalar linearity of `ControlledPath.remainder`. -/
@[simp, grind =] theorem remainder_smul (c : ℝ) (Y : ControlledPath α a b hab X E) :
    (c • Y).remainder = c • Y.remainder := by ext st; simp [smul_sub]

/-- Additive commutative group structure on `ControlledPath`. -/
instance instAddCommGroup : AddCommGroup (ControlledPath α a b hab X E) :=
  Function.Injective.addCommGroup ControlledPath.toSubmodule
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ControlledPath.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `ControlledPath`. -/
instance instModule : Module ℝ (ControlledPath α a b hab X E) :=
  Function.Injective.module ℝ
    ({ toFun := ControlledPath.toSubmodule, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      ControlledPath α a b hab X E →+ _)
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ControlledPath.mk h) (fun _ _ ↦ rfl)
end Algebraic

/-! ### Normed space structure, Hölder bounds, and Banach completeness -/

section NormedAndComplete
variable {α : ℝ≥0} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a b : ℝ} {hab : a ≤ b} {X : TwoParamHolderSpace α (Set.Icc a b) V}
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homogeneous controlled seminorm
$\|Y, Y'\|_{X, 2\alpha} = \|\delta_1 Y'\|_\alpha + \|R^Y_{X, Y, Y'}\|_{2\alpha}$. -/
noncomputable def controlledSeminorm (Y : ControlledPath α a b hab X E) : ℝ :=
  ‖Y.derivIncrement‖ + ‖Y.remainder‖

/-- Definitional expansion of `ControlledPath.controlledSeminorm`. -/
theorem controlledSeminorm_def (Y : ControlledPath α a b hab X E) :
    Y.controlledSeminorm = ‖Y.derivIncrement‖ + ‖Y.remainder‖ := rfl

/-- Nonnegativity of `ControlledPath.controlledSeminorm`. -/
theorem controlledSeminorm_nonneg (Y : ControlledPath α a b hab X E) :
    0 ≤ Y.controlledSeminorm := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
  exact add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The homogeneous controlled seminorm of the zero controlled path is `0`. -/
@[simp, grind =] theorem controlledSeminorm_zero :
    (0 : ControlledPath α a b hab X E).controlledSeminorm = 0 := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance; simp [controlledSeminorm_def]

/-- Basepoint-pinned norm $\|Y(a)\| + \|Y'(a)\| + \|\delta_1 Y'\|_\alpha + \|R^Y\|_{2\alpha}$. -/
noncomputable instance instNorm : Norm (ControlledPath α a b hab X E) where
  norm Y := ‖Y.path (controlledBasepoint hab)‖ + ‖Y.deriv (controlledBasepoint hab)‖ +
    ‖Y.derivIncrement‖ + ‖Y.remainder‖

/-- Definitional expansion of the norm on `ControlledPath`. -/
theorem norm_def (Y : ControlledPath α a b hab X E) :
    ‖Y‖ = ‖Y.path (controlledBasepoint hab)‖ + ‖Y.deriv (controlledBasepoint hab)‖ +
      ‖Y.derivIncrement‖ + ‖Y.remainder‖ := rfl

/-- Normed additive commutative group structure on `ControlledPath α a b hab X E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ControlledPath α a b hab X E) :=
  let core : NormedSpace.Core ℝ (ControlledPath α a b hab X E) :=
    { norm_nonneg := fun Y ↦ by
        let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
        rw [norm_def]; positivity
      norm_smul := fun c Y ↦ by
        let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
        simp only [norm_def, path_smul, deriv_smul, derivIncrement_smul, remainder_smul,
          Pi.smul_apply, norm_smul]; ring
      norm_triangle := fun Y₁ Y₂ ↦ by
        let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
        simp only [norm_def, path_add, deriv_add, derivIncrement_add, remainder_add, Pi.add_apply]
        linarith [
          norm_add_le (Y₁.path (controlledBasepoint hab)) (Y₂.path (controlledBasepoint hab)),
          norm_add_le (Y₁.deriv (controlledBasepoint hab)) (Y₂.deriv (controlledBasepoint hab)),
          norm_add_le Y₁.derivIncrement Y₂.derivIncrement,
          norm_add_le Y₁.remainder Y₂.remainder]
      norm_eq_zero_iff := fun Y ↦ by
        let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
        refine ⟨fun h0 ↦ ?_, ?_⟩
        · rw [norm_def] at h0
          have hn1 := norm_nonneg (Y.path (controlledBasepoint hab))
          have hn2 := norm_nonneg (Y.deriv (controlledBasepoint hab))
          have hn3 := norm_nonneg Y.derivIncrement
          have hn4 := norm_nonneg Y.remainder
          have hp_base : Y.path (controlledBasepoint hab) = 0 := norm_eq_zero.mp (by linarith)
          have hd_base : Y.deriv (controlledBasepoint hab) = 0 := norm_eq_zero.mp (by linarith)
          have hi_zero : Y.derivIncrement = 0 := norm_eq_zero.mp (by linarith)
          have hr_zero : Y.remainder = 0 := norm_eq_zero.mp (by linarith)
          refine ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
          · have ht : Y.remainder (controlledBasepoint hab, t) = 0 := by rw [hr_zero]; rfl
            rwa [remainder_apply, hp_base, hd_base, sub_zero, zero_apply, sub_zero] at ht
          · have ht : Y.derivIncrement (controlledBasepoint hab, t) = 0 := by rw [hi_zero]; rfl
            rwa [derivIncrement_apply, hd_base, sub_zero] at ht
        · rintro rfl; simp [norm_def] }
  NormedAddCommGroup.ofCore core

/-- Real normed vector space structure on `ControlledPath α a b hab X E`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (ControlledPath α a b hab X E) where
  toModule := inferInstance
  norm_smul_le c Y := by
    let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
    simp only [norm_def, path_smul, deriv_smul, derivIncrement_smul, remainder_smul,
      Pi.smul_apply, norm_smul]; linarith

private theorem rpow_two_mul_nnreal {d : ℝ} (hd : 0 ≤ d) (γ : ℝ≥0) :
    d ^ ((2 * γ : ℝ≥0) : ℝ) = d ^ (γ : ℝ) * d ^ (γ : ℝ) := by
  rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_comm, Real.rpow_mul hd, Real.rpow_two, sq]

/-- Uniform Gubinelli derivative bound on $[a, b]$:
$\|Y'(t)\| \le \|Y'(a)\| + \|\delta_1 Y'\|_\alpha (b - a)^\alpha$ for all $t \in [a, b]$. -/
theorem norm_deriv_apply_le (Y : ControlledPath α a b hab X E) (t : Set.Icc a b) :
    ‖Y.deriv t‖ ≤ ‖Y.deriv (controlledBasepoint hab)‖ +
      ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ) := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
  let t₀ := controlledBasepoint hab
  calc
    ‖Y.deriv t‖ = ‖Y.deriv t₀ + Y.derivIncrement (t₀, t)‖ := by
      rw [derivIncrement_apply, add_sub_cancel]
    _ ≤ ‖Y.deriv t₀‖ + ‖Y.derivIncrement (t₀, t)‖ := norm_add_le _ _
    _ ≤ ‖Y.deriv t₀‖ + ‖Y.derivIncrement‖ * dist t₀ t ^ (α : ℝ) :=
      add_le_add le_rfl (Y.derivIncrement.norm_apply_le t₀ t)
    _ ≤ ‖Y.deriv t₀‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
        ((Subtype.dist_eq t₀ t).trans_le ((Metric.dist_le_diam_of_mem
          (Metric.isBounded_Icc a b) t₀.property t.property).trans_eq (Real.diam_Icc hab)))
        α.coe_nonneg) (norm_nonneg _))

/-- First-level $\alpha$-Hölder path bound on $[a, b]$:
$\|Y(t) - Y(s)\| \le \bigl((\|Y'(a)\| + \|\delta_1 Y'\|_\alpha (b - a)^\alpha)\|X\|_\alpha +
\|R^Y\|_{2\alpha}(b - a)^\alpha\bigr)|t - s|^\alpha$ for all $s, t \in [a, b]$. -/
theorem norm_path_sub_le (Y : ControlledPath α a b hab X E) (s t : Set.Icc a b) :
    ‖Y.path t - Y.path s‖ ≤
      ((‖Y.deriv (controlledBasepoint hab)‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) * ‖X‖ +
        ‖Y.remainder‖ * (b - a) ^ (α : ℝ)) * |(t : ℝ) - (s : ℝ)| ^ (α : ℝ) := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
  have hdist_eq : dist s t = |(t : ℝ) - (s : ℝ)| := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  calc
    ‖Y.path t - Y.path s‖ = ‖Y.deriv s (X (s, t)) + Y.remainder (s, t)‖ := by
      rw [remainder_apply]; congr 1; abel
    _ ≤ ‖Y.deriv s (X (s, t))‖ + ‖Y.remainder (s, t)‖ := norm_add_le _ _
    _ ≤ ‖Y.deriv s‖ * ‖X (s, t)‖ + ‖Y.remainder‖ * dist s t ^ ((2 * α : ℝ≥0) : ℝ) :=
      add_le_add ((Y.deriv s).le_opNorm _) (Y.remainder.norm_apply_le s t)
    _ ≤ (‖Y.deriv (controlledBasepoint hab)‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) *
          (‖X‖ * dist s t ^ (α : ℝ)) +
        ‖Y.remainder‖ * ((b - a) ^ (α : ℝ) * dist s t ^ (α : ℝ)) := by
      refine add_le_add (mul_le_mul (Y.norm_deriv_apply_le s) (X.norm_apply_le s t)
        (norm_nonneg _) (by positivity)) ?_
      rw [rpow_two_mul_nnreal dist_nonneg α]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg
        ((Subtype.dist_eq s t).trans_le ((Metric.dist_le_diam_of_mem
          (Metric.isBounded_Icc a b) s.property t.property).trans_eq (Real.diam_Icc hab)))
        α.coe_nonneg) (Real.rpow_nonneg dist_nonneg _)) (norm_nonneg _)
    _ = ((‖Y.deriv (controlledBasepoint hab)‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) * ‖X‖ +
          ‖Y.remainder‖ * (b - a) ^ (α : ℝ)) * |(t : ℝ) - (s : ℝ)| ^ (α : ℝ) := by
      rw [hdist_eq]; ring

/-- Uniform trajectory bound on $[a, b]$ deduced from `ControlledPath.norm_path_sub_le`. -/
theorem norm_path_apply_le (Y : ControlledPath α a b hab X E) (t : Set.Icc a b) :
    ‖Y.path t‖ ≤ ‖Y.path (controlledBasepoint hab)‖ +
      ((‖Y.deriv (controlledBasepoint hab)‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) * ‖X‖ +
        ‖Y.remainder‖ * (b - a) ^ (α : ℝ)) * (b - a) ^ (α : ℝ) := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
  let t₀ := controlledBasepoint hab
  have hsub : |(t : ℝ) - (t₀ : ℝ)| ≤ b - a := by
    rw [← Real.dist_eq]
    exact (Metric.dist_le_diam_of_mem (Metric.isBounded_Icc a b) t.property t₀.property).trans_eq
      (Real.diam_Icc hab)
  calc
    ‖Y.path t‖ = ‖Y.path t₀ + (Y.path t - Y.path t₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Y.path t₀‖ + ‖Y.path t - Y.path t₀‖ := norm_add_le _ _
    _ ≤ ‖Y.path t₀‖ + ((‖Y.deriv t₀‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) * ‖X‖ +
          ‖Y.remainder‖ * (b - a) ^ (α : ℝ)) * |(t : ℝ) - (t₀ : ℝ)| ^ (α : ℝ) :=
      add_le_add le_rfl (Y.norm_path_sub_le t₀ t)
    _ ≤ ‖Y.path t₀‖ + ((‖Y.deriv t₀‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) * ‖X‖ +
          ‖Y.remainder‖ * (b - a) ^ (α : ℝ)) * (b - a) ^ (α : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hsub α.coe_nonneg) (by positivity))

private theorem continuous_of_norm_sub_le_rpow {F : Type*} [SeminormedAddCommGroup F]
    {f : Set.Icc a b → F} (C : ℝ) (hα : 0 < α)
    (hf : ∀ s t : Set.Icc a b, ‖f t - f s‖ ≤ C * dist s t ^ (α : ℝ)) : Continuous f := by
  let C' : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  refine HolderWith.continuous (C := C') (r := α) (fun t s ↦ ?_) hα
  rw [edist_dist, edist_dist]
  have hts : dist (f t) (f s) ≤ (C' : ℝ) * dist t s ^ (α : ℝ) :=
    (dist_eq_norm (f t) (f s)).le.trans ((hf s t).trans (by
      rw [dist_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg dist_nonneg _)))
  exact (ENNReal.ofReal_le_ofReal hts).trans_eq (by
    rw [ENNReal.ofReal_mul C'.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg])

/-- When $\alpha > 0$, the Gubinelli derivative $Y'$ is continuous on $[a, b]$. -/
theorem continuous_deriv (Y : ControlledPath α a b hab X E) (hα : 0 < α) : Continuous Y.deriv := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
  exact continuous_of_norm_sub_le_rpow ‖Y.derivIncrement‖ hα fun s t ↦
    Y.derivIncrement.norm_apply_le s t

/-- When $\alpha > 0$, the trajectory $Y : [a, b] \to E$ of a controlled path is continuous. -/
theorem continuous_path (Y : ControlledPath α a b hab X E) (hα : 0 < α) : Continuous Y.path := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
  refine continuous_of_norm_sub_le_rpow
    ((‖Y.deriv (controlledBasepoint hab)‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) * ‖X‖ +
      ‖Y.remainder‖ * (b - a) ^ (α : ℝ)) hα fun s t ↦ ?_
  have hdist_eq : |(t : ℝ) - (s : ℝ)| = dist s t := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  simpa only [hdist_eq] using Y.norm_path_sub_le s t

private theorem cauchySeq_of_le_norm_sub {F : Type*} [SeminormedAddCommGroup F]
    {u : ℕ → ControlledPath α a b hab X E} (hu : CauchySeq u) (g : ControlledPath α a b hab X E → F)
    (hg : ∀ m n : ℕ, ‖g (u m) - g (u n)‖ ≤ ‖u m - u n‖) : CauchySeq (fun n ↦ g (u n)) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm n hn ↦ by
    rw [dist_eq_norm]; exact (hg m n).trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn)⟩

/-- Whenever $E$ is a Banach space, $\mathscr{D}_X^{2\alpha}([a, b], E)$ is a Banach space. -/
noncomputable instance instCompleteSpace [CompleteSpace E] :
    CompleteSpace (ControlledPath α a b hab X E) :=
  let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    let t₀ := controlledBasepoint hab
    obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_norm_sub hu
      (fun Y ↦ Y.path t₀) fun m n ↦ by
        rw [norm_def, ← Pi.sub_apply, ← path_sub]
        linarith [norm_nonneg ((u m - u n).deriv t₀), norm_nonneg (u m - u n).derivIncrement,
          norm_nonneg (u m - u n).remainder])
    obtain ⟨y'₀, hy'₀⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_norm_sub hu
      (fun Y ↦ Y.deriv t₀) fun m n ↦ by
        rw [norm_def, ← Pi.sub_apply, ← deriv_sub]
        linarith [norm_nonneg ((u m - u n).path t₀), norm_nonneg (u m - u n).derivIncrement,
          norm_nonneg (u m - u n).remainder])
    obtain ⟨Δ', hΔ'⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_norm_sub hu
      ControlledPath.derivIncrement fun m n ↦ by
        rw [norm_def, ← derivIncrement_sub]
        linarith [norm_nonneg ((u m - u n).path t₀), norm_nonneg ((u m - u n).deriv t₀),
          norm_nonneg (u m - u n).remainder])
    obtain ⟨R, hR⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_norm_sub hu
      ControlledPath.remainder fun m n ↦ by
        rw [norm_def, ← remainder_sub]
        linarith [norm_nonneg ((u m - u n).path t₀), norm_nonneg ((u m - u n).deriv t₀),
          norm_nonneg (u m - u n).derivIncrement])
    have hΔ'_pt (s t : Set.Icc a b) :=
      ((TwoParamHolderSpace.evalCLM s t).continuous.tendsto Δ').comp hΔ'
    have hR_pt (s t : Set.Icc a b) :=
      ((TwoParamHolderSpace.evalCLM s t).continuous.tendsto R).comp hR
    let Y' : Set.Icc a b → V →L[ℝ] E := fun t ↦ y'₀ + Δ' (t₀, t)
    have hY'_lim (t : Set.Icc a b) :
        Filter.Tendsto (fun n ↦ (u n).deriv t) Filter.atTop (nhds (Y' t)) := by
      rw [show (fun n ↦ (u n).deriv t) = fun n ↦ (u n).deriv t₀ + (u n).derivIncrement (t₀, t) by
        ext n x; simp]
      exact hy'₀.add (hΔ'_pt t₀ t)
    let Y : Set.Icc a b → E := fun t ↦ y₀ + y'₀ (X (t₀, t)) + R (t₀, t)
    have hY_lim (t : Set.Icc a b) :
        Filter.Tendsto (fun n ↦ (u n).path t) Filter.atTop (nhds (Y t)) := by
      rw [show (fun n ↦ (u n).path t) =
          fun n ↦ (u n).path t₀ + (u n).deriv t₀ (X (t₀, t)) + (u n).remainder (t₀, t) by
        ext n; simp [remainder_apply]]
      exact (hy₀.add
        (((ContinuousLinearMap.apply ℝ E (X (t₀, t))).continuous.tendsto y'₀).comp hy'₀)).add
        (hR_pt t₀ t)
    have hΔ'_eq (s t : Set.Icc a b) : Δ' (s, t) = Y' t - Y' s :=
      tendsto_nhds_unique (hΔ'_pt s t) ((hY'_lim t).sub (hY'_lim s))
    have hR_eq (s t : Set.Icc a b) : R (s, t) = controlledRemainder X Y Y' (s, t) :=
      tendsto_nhds_unique (hR_pt s t) (((hY_lim t).sub (hY_lim s)).sub
        (((ContinuousLinearMap.apply ℝ E (X (s, t))).continuous.tendsto (Y' s)).comp (hY'_lim s)))
    have hctrl : IsControlledPath α (X : Set.Icc a b × Set.Icc a b → V) Y Y' :=
      ⟨by rw [show (fun st : Set.Icc a b × Set.Icc a b ↦ Y' st.2 - Y' st.1) = Δ' from
          funext fun ⟨s, t⟩ ↦ (hΔ'_eq s t).symm]; exact Δ'.memTwoParamHolder,
        by rw [show controlledRemainder (X : Set.Icc a b × Set.Icc a b → V) Y Y' = R from
          funext fun ⟨s, t⟩ ↦ (hR_eq s t).symm]; exact R.memTwoParamHolder⟩
    let Y_lim : ControlledPath α a b hab X E := ofIsControlledPath Y Y' hctrl
    have hinc_lim : Y_lim.derivIncrement = Δ' :=
      TwoParamHolderSpace.ext fun ⟨s, t⟩ ↦ (hΔ'_eq s t).symm
    have hrem_lim : Y_lim.remainder = R := TwoParamHolderSpace.ext fun ⟨s, t⟩ ↦ (hR_eq s t).symm
    have hp_lim : Y_lim.path t₀ = y₀ := tendsto_nhds_unique (hY_lim t₀) hy₀
    have hd_lim : Y_lim.deriv t₀ = y'₀ := tendsto_nhds_unique (hY'_lim t₀) hy'₀
    refine ⟨Y_lim, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    rw [show (fun n ↦ ‖u n - Y_lim‖) = fun n ↦ ‖(u n).path t₀ - y₀‖ + ‖(u n).deriv t₀ - y'₀‖ +
          ‖(u n).derivIncrement - Δ'‖ + ‖(u n).remainder - R‖ by
      ext n; rw [norm_def]
      change ‖(u n).path t₀ - Y_lim.path t₀‖ + ‖(u n).deriv t₀ - Y_lim.deriv t₀‖ +
          ‖(u n - Y_lim).derivIncrement‖ + ‖(u n - Y_lim).remainder‖ = _
      rw [hp_lim, hd_lim, derivIncrement_sub, remainder_sub, hinc_lim, hrem_lim]]
    simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hy₀).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hy'₀)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hΔ')).add (tendsto_iff_norm_sub_tendsto_zero.mp hR)
end NormedAndComplete

/-! ### Canonical constructions and non-uniqueness of Gubinelli derivatives -/

section ExamplesAndNonUniqueness
variable {α : ℝ≥0} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a b : ℝ} (hab : a ≤ b) {X : TwoParamHolderSpace α (Set.Icc a b) V}
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant controlled pair $(t \mapsto y_0, 0) \in \mathscr{D}_X^{2\alpha}([a, b], E)$. -/
def const (X : TwoParamHolderSpace α (Set.Icc a b) V) (y₀ : E) : ControlledPath α a b hab X E :=
  ofIsControlledPath (fun _ ↦ y₀) 0
    (isControlledPath_const α (X : Set.Icc a b × Set.Icc a b → V) y₀)

/-- Definitional expansion of `ControlledPath.const`. -/
theorem const_def (X : TwoParamHolderSpace α (Set.Icc a b) V) (y₀ : E) :
    const hab X y₀ = ofIsControlledPath (fun _ ↦ y₀) 0
      (isControlledPath_const α (X : Set.Icc a b × Set.Icc a b → V) y₀) := rfl

/-- The underlying trajectory of `ControlledPath.const hab X y₀` is constantly `y₀`. -/
@[simp, grind =] theorem const_path (X : TwoParamHolderSpace α (Set.Icc a b) V) (y₀ : E) :
    (const hab X y₀).path = fun _ ↦ y₀ := rfl

/-- The Gubinelli derivative of `ControlledPath.const hab X y₀` is `0`. -/
@[simp, grind =] theorem const_deriv (X : TwoParamHolderSpace α (Set.Icc a b) V) (y₀ : E) :
    (const hab X y₀).deriv = 0 := rfl

/-- The controlled Taylor remainder of `ControlledPath.const hab X y₀` vanishes. -/
@[simp, grind =] theorem remainder_const (X : TwoParamHolderSpace α (Set.Icc a b) V) (y₀ : E) :
    (const hab X y₀).remainder = 0 := by ext st; simp

/-- Tautological chordal pair $(x, \mathrm{id}_V)$ when $X(s, t) = x(t) - x(s)$ on $[a, b]$. -/
def ofChordal (x : Set.Icc a b → V) (hX : ∀ s t : Set.Icc a b, X (s, t) = x t - x s) :
    ControlledPath α a b hab X V :=
  ofIsControlledPath x (fun _ ↦ ContinuousLinearMap.id ℝ V) (isControlledPath_of_chordal α hX)

/-- Definitional expansion of `ControlledPath.ofChordal`. -/
theorem ofChordal_def (x : Set.Icc a b → V) (hX : ∀ s t : Set.Icc a b, X (s, t) = x t - x s) :
    ofChordal hab x hX = ofIsControlledPath x (fun _ ↦ ContinuousLinearMap.id ℝ V)
      (isControlledPath_of_chordal α hX) := rfl

/-- The underlying trajectory of `ControlledPath.ofChordal hab x hX` is `x`. -/
@[simp, grind =] theorem ofChordal_path (x : Set.Icc a b → V)
    (hX : ∀ s t : Set.Icc a b, X (s, t) = x t - x s) : (ofChordal hab x hX).path = x := rfl

/-- The Gubinelli derivative of `ControlledPath.ofChordal hab x hX` is constantly `id ℝ V`. -/
@[simp, grind =] theorem ofChordal_deriv (x : Set.Icc a b → V)
    (hX : ∀ s t : Set.Icc a b, X (s, t) = x t - x s) :
    (ofChordal hab x hX).deriv = fun _ ↦ ContinuousLinearMap.id ℝ V := rfl

/-- The controlled Taylor remainder of `ControlledPath.ofChordal hab x hX` vanishes. -/
@[simp, grind =] theorem remainder_ofChordal (x : Set.Icc a b → V)
    (hX : ∀ s t : Set.Icc a b, X (s, t) = x t - x s) :
    (ofChordal hab x hX).remainder = 0 := by ext ⟨s, t⟩; simp [hX s t]

/-- Pure-derivative pair $(0, \Psi)$ is $\alpha$-controlled when $X \in \mathcal{C}_2^{2\alpha}$. -/
theorem isControlledPath_zero_path_of_memTwoParamHolder (hab : a ≤ b)
    (hX2 : MemTwoParamHolder (2 * α) (X : Set.Icc a b × Set.Icc a b → V))
    {Ψ : Set.Icc a b → V →L[ℝ] E}
    (hΨ : MemTwoParamHolder α (fun st : Set.Icc a b × Set.Icc a b ↦ Ψ st.2 - Ψ st.1)) :
    IsControlledPath α (X : Set.Icc a b × Set.Icc a b → V) 0 Ψ := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := inferInstance
  refine ⟨hΨ, ?_⟩
  obtain ⟨CX, hCX⟩ := hX2
  obtain ⟨CΨ, hCΨ⟩ := hΨ
  let t₀ := controlledBasepoint hab
  let D : ℝ := ‖Ψ t₀‖ + (CΨ : ℝ) * (b - a) ^ (α : ℝ)
  have hD_nn : 0 ≤ D :=
    add_nonneg (norm_nonneg _) (mul_nonneg CΨ.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _))
  have hΨ_bound (s : Set.Icc a b) : ‖Ψ s‖ ≤ D := calc
    ‖Ψ s‖ = ‖Ψ t₀ + (Ψ s - Ψ t₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Ψ t₀‖ + (CΨ : ℝ) * dist t₀ s ^ (α : ℝ) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (hCΨ t₀ s))
    _ ≤ D := add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      ((Subtype.dist_eq t₀ s).trans_le ((Metric.dist_le_diam_of_mem
        (Metric.isBounded_Icc a b) t₀.property s.property).trans_eq (Real.diam_Icc hab)))
      α.coe_nonneg) CΨ.coe_nonneg)
  refine ⟨⟨D * (CX : ℝ), mul_nonneg hD_nn CX.coe_nonneg⟩, fun s t ↦ ?_⟩
  calc
    ‖controlledRemainder (X : Set.Icc a b × Set.Icc a b → V) 0 Ψ (s, t)‖
        = ‖Ψ s (X (s, t))‖ := by simp [controlledRemainder_apply]
    _ ≤ D * ((CX : ℝ) * dist s t ^ ((2 * α : ℝ≥0) : ℝ)) :=
      ((Ψ s).le_opNorm _).trans (mul_le_mul (hΨ_bound s) (hCX s t) (norm_nonneg _) hD_nn)
    _ = ((⟨D * (CX : ℝ), mul_nonneg hD_nn CX.coe_nonneg⟩ : ℝ≥0) : ℝ) *
        dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by change _ = (D * (CX : ℝ)) * _; ring

/-- Bundled pure-derivative controlled path $(0, \Psi) \in \mathscr{D}_X^{2\alpha}([a, b], E)$. -/
def ofZeroPath (hX2 : MemTwoParamHolder (2 * α) (X : Set.Icc a b × Set.Icc a b → V))
    (Ψ : Set.Icc a b → V →L[ℝ] E)
    (hΨ : MemTwoParamHolder α (fun st : Set.Icc a b × Set.Icc a b ↦ Ψ st.2 - Ψ st.1)) :
    ControlledPath α a b hab X E :=
  ofIsControlledPath 0 Ψ (isControlledPath_zero_path_of_memTwoParamHolder hab hX2 hΨ)

/-- Definitional expansion of `ControlledPath.ofZeroPath`. -/
theorem ofZeroPath_def (hX2 : MemTwoParamHolder (2 * α) (X : Set.Icc a b × Set.Icc a b → V))
    (Ψ : Set.Icc a b → V →L[ℝ] E)
    (hΨ : MemTwoParamHolder α (fun st : Set.Icc a b × Set.Icc a b ↦ Ψ st.2 - Ψ st.1)) :
    ofZeroPath hab hX2 Ψ hΨ =
      ofIsControlledPath 0 Ψ (isControlledPath_zero_path_of_memTwoParamHolder hab hX2 hΨ) := rfl

/-- The underlying trajectory of `ControlledPath.ofZeroPath` is `0`. -/
@[simp, grind =] theorem ofZeroPath_path
    (hX2 : MemTwoParamHolder (2 * α) (X : Set.Icc a b × Set.Icc a b → V))
    (Ψ : Set.Icc a b → V →L[ℝ] E)
    (hΨ : MemTwoParamHolder α (fun st : Set.Icc a b × Set.Icc a b ↦ Ψ st.2 - Ψ st.1)) :
    (ofZeroPath hab hX2 Ψ hΨ).path = 0 := rfl

/-- The Gubinelli derivative of `ControlledPath.ofZeroPath` is `Ψ`. -/
@[simp, grind =] theorem ofZeroPath_deriv
    (hX2 : MemTwoParamHolder (2 * α) (X : Set.Icc a b × Set.Icc a b → V))
    (Ψ : Set.Icc a b → V →L[ℝ] E)
    (hΨ : MemTwoParamHolder α (fun st : Set.Icc a b × Set.Icc a b ↦ Ψ st.2 - Ψ st.1)) :
    (ofZeroPath hab hX2 Ψ hΨ).deriv = Ψ := rfl
end ExamplesAndNonUniqueness
end ControlledPath

/-- Non-uniqueness of Gubinelli derivatives: whenever $X \in \mathcal{C}_2^{2\alpha}([a, b], V)$
and both $V$ and $E$ are nontrivial, there exist two distinct bundled controlled paths in
$\mathscr{D}_X^{2\alpha}([a, b], E)$ sharing the zero trajectory. -/
theorem exists_ne_controlledPath_same_zero_path {α : ℝ≥0}
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {a b : ℝ} (hab : a ≤ b) {X : TwoParamHolderSpace α (Set.Icc a b) V}
    (hX2 : MemTwoParamHolder (2 * α) (X : Set.Icc a b × Set.Icc a b → V))
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ Y₁ Y₂ : ControlledPath α a b hab X E, Y₁.path = 0 ∧ Y₂.path = 0 ∧ Y₁ ≠ Y₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨f, _, hf⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  let L : V →L[ℝ] E := f.smulRight e
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hfe : L v = 0 := by rw [h0]; rfl
    rw [ContinuousLinearMap.smulRight_apply, hf, smul_eq_zero] at hfe
    exact hfe.elim (norm_ne_zero_iff.mpr hv) he
  have hΨ : MemTwoParamHolder α (fun st : Set.Icc a b × Set.Icc a b ↦
      (fun _ : Set.Icc a b ↦ L) st.2 - (fun _ : Set.Icc a b ↦ L) st.1) := by
    simp only [sub_self]; exact memTwoParamHolder_zero α
  refine ⟨0, ControlledPath.ofZeroPath hab hX2 (fun _ ↦ L) hΨ,
    ControlledPath.path_zero, ControlledPath.ofZeroPath_path hab hX2 (fun _ ↦ L) hΨ, fun heq ↦ ?_⟩
  have hd := congrArg (fun Y : ControlledPath α a b hab X E ↦ Y.deriv (controlledBasepoint hab))
    heq
  simp only [ControlledPath.deriv_zero, Pi.zero_apply, ControlledPath.ofZeroPath_deriv] at hd
  exact hL_ne hd.symm

/-- Non-degeneracy witness: `ControlledPath (1 / 2) 0 1 zero_le_one X ℝ` is nontrivial over the
nonzero chordal driver $X(s, t) = t - s$ on $[0, 1]$. -/
example : ∃ (X : TwoParamHolderSpace (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1) ℝ),
    X ≠ 0 ∧ Nontrivial (ControlledPath (1 / 2 : ℝ≥0) 0 1 zero_le_one X ℝ) := by
  have hX_mem : MemTwoParamHolder (1 / 2 : ℝ≥0)
      (fun st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (st.2 : ℝ) - (st.1 : ℝ)) := by
    refine ⟨1, fun s t ↦ ?_⟩
    have hd : dist s t ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.2, t.property.1]⟩
    have hnorm : ‖(t : ℝ) - (s : ℝ)‖ = dist s t := by
      rw [Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm]
    rw [hnorm, NNReal.coe_one, one_mul, show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num]
    calc dist s t = dist s t ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ dist s t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd (by norm_num)
          (by norm_num)
  let X : TwoParamHolderSpace (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1) ℝ :=
    TwoParamHolderSpace.ofMem _ hX_mem
  refine ⟨X, fun h0 ↦ ?_, ⟨⟨0, ControlledPath.ofChordal zero_le_one (fun t ↦ (t : ℝ))
    (fun _ _ ↦ rfl), fun heq ↦ ?_⟩⟩⟩
  · have h1 : X (⟨0, by norm_num⟩, ⟨1, by norm_num⟩) = 0 := by rw [h0]; rfl
    norm_num [X] at h1
  · have h1 := congrArg (fun Y : ControlledPath (1 / 2 : ℝ≥0) 0 1 zero_le_one X ℝ ↦
      Y.path ⟨1, by norm_num⟩) heq
    change (0 : ℝ) = 1 at h1
    exact zero_ne_one h1

/-! ### Smooth $C^2(\mathbb{R})$ composition stability of scalar controlled paths -/

section SmoothComposition
variable {α : ℝ≥0} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a b : ℝ} (hab : a ≤ b) {X : TwoParamHolderSpace α (Set.Icc a b) V}

/-- Smooth $C^2(\mathbb{R})$ composition stability for scalar $\alpha$-controlled paths. -/
theorem isControlledPath_comp_contDiff_two (Y : ControlledPath α a b hab X ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    IsControlledPath α (X : Set.Icc a b × Set.Icc a b → V)
      (fun t ↦ φ (Y.path t)) (fun t ↦ _root_.deriv φ (Y.path t) • Y.deriv t) := by
  let _ : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
  let t₀ := controlledBasepoint hab
  let DY' : ℝ := ‖Y.deriv t₀‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)
  have hDY'_nn : 0 ≤ DY' := by positivity
  let CY : ℝ := DY' * ‖X‖ + ‖Y.remainder‖ * (b - a) ^ (α : ℝ)
  have hCY_nn : 0 ≤ CY := by positivity
  have hY_sub (s t : Set.Icc a b) : ‖Y.path t - Y.path s‖ ≤ CY * dist s t ^ (α : ℝ) := by
    have hdist_eq : |(t : ℝ) - (s : ℝ)| = dist s t := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    simpa only [hdist_eq] using Y.norm_path_sub_le s t
  let M : ℝ := ‖Y.path t₀‖ + CY * (b - a) ^ (α : ℝ)
  have hY_mem (t : Set.Icc a b) : Y.path t ∈ Set.Icc (-M) M := by
    rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]; exact Y.norm_path_apply_le t
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (_root_.deriv φ) := hφ.differentiable_deriv_two
  obtain ⟨L₁', hL₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-M) M) (hφ.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨L₂', hL₂'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-M) M)
    ((by simpa using hφ.deriv' : ContDiff ℝ 1 (_root_.deriv φ)).continuous_deriv_one.continuousOn)
  let L₁ : ℝ := max L₁' 0
  let L₂ : ℝ := max L₂' 0
  have hL₁_nn : 0 ≤ L₁ := le_max_right _ _
  have hL₂_nn : 0 ≤ L₂ := le_max_right _ _
  have hL₁ (x : ℝ) (hx : x ∈ Set.Icc (-M) M) : ‖_root_.deriv φ x‖ ≤ L₁ :=
    (hL₁' x hx).trans (le_max_left _ _)
  have hL₂ (x : ℝ) (hx : x ∈ Set.Icc (-M) M) : ‖_root_.deriv (_root_.deriv φ) x‖ ≤ L₂ :=
    (hL₂' x hx).trans (le_max_left _ _)
  refine ⟨⟨⟨L₂ * CY * DY' + L₁ * ‖Y.derivIncrement‖, by positivity⟩, fun s t ↦ ?_⟩,
    ⟨⟨L₂ * CY ^ 2 + L₁ * ‖Y.remainder‖, by positivity⟩, fun s t ↦ ?_⟩⟩
  · have hdecomp : _root_.deriv φ (Y.path t) • Y.deriv t - _root_.deriv φ (Y.path s) • Y.deriv s =
        (_root_.deriv φ (Y.path t) - _root_.deriv φ (Y.path s)) • Y.deriv t +
          _root_.deriv φ (Y.path s) • Y.derivIncrement (s, t) := by
      ext x
      simp only [ControlledPath.derivIncrement_apply, FunLike.coe_sub, FunLike.coe_add,
        FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hlip := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hd2 z) hL₂ (hY_mem s) (hY_mem t)
    calc
      ‖_root_.deriv φ (Y.path t) • Y.deriv t - _root_.deriv φ (Y.path s) • Y.deriv s‖
          ≤ ‖_root_.deriv φ (Y.path t) - _root_.deriv φ (Y.path s)‖ * ‖Y.deriv t‖ +
            ‖_root_.deriv φ (Y.path s)‖ * ‖Y.derivIncrement (s, t)‖ := by
        rw [hdecomp, ← norm_smul, ← norm_smul]; exact norm_add_le _ _
      _ ≤ (L₂ * ‖Y.path t - Y.path s‖) * DY' + L₁ * (‖Y.derivIncrement‖ * dist s t ^ (α : ℝ)) :=
        add_le_add (mul_le_mul hlip (Y.norm_deriv_apply_le t) (norm_nonneg _)
          (mul_nonneg hL₂_nn (norm_nonneg _)))
          (mul_le_mul (hL₁ (Y.path s) (hY_mem s)) (Y.derivIncrement.norm_apply_le s t)
            (norm_nonneg _) hL₁_nn)
      _ ≤ (L₂ * (CY * dist s t ^ (α : ℝ))) * DY' +
            L₁ * (‖Y.derivIncrement‖ * dist s t ^ (α : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hY_sub s t) hL₂_nn) hDY'_nn)
          le_rfl
      _ = ((⟨L₂ * CY * DY' + L₁ * ‖Y.derivIncrement‖, by positivity⟩ : ℝ≥0) : ℝ) *
            dist s t ^ (α : ℝ) := by
        change _ = (L₂ * CY * DY' + L₁ * ‖Y.derivIncrement‖) * dist s t ^ (α : ℝ); ring
  · let u := Y.path s
    let v := Y.path t
    let g : ℝ → ℝ := fun x ↦ φ x - _root_.deriv φ u * x
    have hg_diff (x : ℝ) (_ : x ∈ Set.uIcc u v) :
        HasDerivWithinAt g (_root_.deriv φ x - _root_.deriv φ u) (Set.uIcc u v) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ _root_.deriv φ u * y) (_root_.deriv φ u * 1) x :=
        (hasDerivAt_id' x).const_mul (_root_.deriv φ u)
      rw [mul_one] at hlin; exact ((hd1 x).hasDerivAt.sub hlin).hasDerivWithinAt
    have hsub : Set.uIcc u v ⊆ Set.Icc (-M) M := Set.uIcc_subset_Icc (hY_mem s) (hY_mem t)
    have hg_bound (x : ℝ) (hx : x ∈ Set.uIcc u v) :
        ‖_root_.deriv φ x - _root_.deriv φ u‖ ≤ L₂ * ‖v - u‖ := by
      have hlip := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hd2 z) hL₂ (hY_mem s) (hsub hx)
      have hxu : ‖x - u‖ ≤ ‖v - u‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
        rcases hx with ⟨hx1, hx2⟩
        rcases le_total u v with huv | huv
        · rw [inf_eq_left.mpr huv] at hx1; rw [sup_eq_right.mpr huv] at hx2
          rw [abs_of_nonneg (sub_nonneg.mpr huv)]; exact ⟨by linarith, by linarith⟩
        · rw [inf_eq_right.mpr huv] at hx1; rw [sup_eq_left.mpr huv] at hx2
          rw [abs_of_nonpos (sub_nonpos.mpr huv)]; exact ⟨by linarith, by linarith⟩
      exact hlip.trans (mul_le_mul_of_nonneg_left hxu hL₂_nn)
    have hmvt := (convex_uIcc u v).norm_image_sub_le_of_norm_hasDerivWithin_le hg_diff hg_bound
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [show g v - g u = φ v - φ u - _root_.deriv φ u * (v - u) by dsimp [g]; ring] at hmvt
    have htaylor :
        ‖φ (Y.path t) - φ (Y.path s) - _root_.deriv φ (Y.path s) * (Y.path t - Y.path s)‖ ≤
          L₂ * (CY ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ)) := calc
      ‖φ (Y.path t) - φ (Y.path s) - _root_.deriv φ (Y.path s) * (Y.path t - Y.path s)‖
          ≤ L₂ * (‖Y.path t - Y.path s‖ * ‖Y.path t - Y.path s‖) := by rw [← mul_assoc]; exact hmvt
      _ ≤ L₂ * ((CY * dist s t ^ (α : ℝ)) * (CY * dist s t ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hY_sub s t) (hY_sub s t) (norm_nonneg _)
          (mul_nonneg hCY_nn (Real.rpow_nonneg dist_nonneg _))) hL₂_nn
      _ = L₂ * (CY ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ)) := by
        rw [ControlledPath.rpow_two_mul_nnreal dist_nonneg α]; ring
    have hrem_split : controlledRemainder (X : Set.Icc a b × Set.Icc a b → V)
          (fun r ↦ φ (Y.path r)) (fun r ↦ _root_.deriv φ (Y.path r) • Y.deriv r) (s, t) =
        (φ (Y.path t) - φ (Y.path s) - _root_.deriv φ (Y.path s) * (Y.path t - Y.path s)) +
          _root_.deriv φ (Y.path s) * Y.remainder (s, t) := by
      simp only [controlledRemainder_apply, ControlledPath.remainder_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]; ring
    calc
      ‖controlledRemainder (X : Set.Icc a b × Set.Icc a b → V)
          (fun r ↦ φ (Y.path r)) (fun r ↦ _root_.deriv φ (Y.path r) • Y.deriv r) (s, t)‖
          ≤ ‖φ (Y.path t) - φ (Y.path s) - _root_.deriv φ (Y.path s) * (Y.path t - Y.path s)‖ +
            ‖_root_.deriv φ (Y.path s) * Y.remainder (s, t)‖ := by
        rw [hrem_split]; exact norm_add_le _ _
      _ ≤ L₂ * (CY ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ)) +
          L₁ * (‖Y.remainder‖ * dist s t ^ ((2 * α : ℝ≥0) : ℝ)) :=
        add_le_add htaylor (by
          rw [norm_mul]
          exact mul_le_mul (hL₁ (Y.path s) (hY_mem s)) (Y.remainder.norm_apply_le s t)
            (norm_nonneg _) hL₁_nn)
      _ = ((⟨L₂ * CY ^ 2 + L₁ * ‖Y.remainder‖, by positivity⟩ : ℝ≥0) : ℝ) *
          dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
        change _ = (L₂ * CY ^ 2 + L₁ * ‖Y.remainder‖) * dist s t ^ ((2 * α : ℝ≥0) : ℝ); ring

namespace ControlledPath

/-- Pushforward $(\varphi \circ Y, (\varphi' \circ Y) Y')$ along $\varphi \in C^2(\mathbb{R})$. -/
noncomputable def compContDiffTwo (Y : ControlledPath α a b hab X ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    ControlledPath α a b hab X ℝ :=
  ofIsControlledPath (fun t ↦ φ (Y.path t)) (fun t ↦ _root_.deriv φ (Y.path t) • Y.deriv t)
    (isControlledPath_comp_contDiff_two hab Y hφ)

/-- Definitional expansion of `ControlledPath.compContDiffTwo`. -/
theorem compContDiffTwo_def (Y : ControlledPath α a b hab X ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) : compContDiffTwo hab Y hφ =
      ofIsControlledPath (fun t ↦ φ (Y.path t)) (fun t ↦ _root_.deriv φ (Y.path t) • Y.deriv t)
        (isControlledPath_comp_contDiff_two hab Y hφ) := rfl

/-- The underlying trajectory of `compContDiffTwo hab Y hφ` is `φ ∘ Y.path`. -/
@[simp, grind =] theorem compContDiffTwo_path (Y : ControlledPath α a b hab X ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) : (compContDiffTwo hab Y hφ).path = fun t ↦ φ (Y.path t) := rfl

/-- The Gubinelli derivative of `compContDiffTwo hab Y hφ` is `t ↦ φ'(Y(t)) • Y'(t)`. -/
@[simp, grind =] theorem compContDiffTwo_deriv (Y : ControlledPath α a b hab X ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    (compContDiffTwo hab Y hφ).deriv = fun t ↦ _root_.deriv φ (Y.path t) • Y.deriv t := rfl
end ControlledPath
end SmoothComposition
end RoughPath
