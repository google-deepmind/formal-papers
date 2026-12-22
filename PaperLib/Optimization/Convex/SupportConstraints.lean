module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Support Constraints and Calafiore–Campi Cardinality Bound

General theory of convex optimization feasibility sets, support constraints, active-constraint
properties, and the Calafiore–Campi support-constraint cardinality bound on arbitrary
finite-dimensional real vector spaces:

1. **Convex program feasible sets**: `Optimization.convexProgramFeasibleSet` (`X ∩ ⋂ i ∈ s, C i`),
   membership characterization, empty index set, antitonicity, and convexity.
2. **Support constraints**: `Optimization.IsSupportConstraint` (removing constraint `k ∈ s` allows
   strictly improving the optimal objective value), optimal-value characterizations via `IsMinOn`,
   strict-minimizer criterion, and the active-constraint theorem
   `Optimization.eq_zero_of_isSupportConstraint` showing that a convex functional support constraint
   must hold with equality at every optimal solution.
3. **Calafiore–Campi cardinality bound**:
   `Optimization.card_le_finrank_of_convexProgram_support` and
   `Optimization.card_filter_isSupportConstraint_le_finrank`, proving via Radon's affine-dependence
   partition theorem that the number of support constraints of a convex program on a
   finite-dimensional real vector space `E` is at most `Module.finrank ℝ E`, together with
   specializations to linear objectives, `Fin n → ℝ`, functional convex inequalities, and unique
   subproblem minimizers.

All results are proved under standard Lean axioms.

## Main declarations

* `Optimization.convexProgramFeasibleSet`, `Optimization.convex_convexProgramFeasibleSet`.
* `Optimization.IsSupportConstraint`, `Optimization.isSupportConstraint_iff_of_isMinOn`,
  `Optimization.eq_zero_of_isSupportConstraint`.
* `Optimization.card_le_finrank_of_convexProgram_support`,
  `Optimization.card_filter_isSupportConstraint_le_finrank`,
  `Optimization.card_filter_isSupportConstraint_linear_le_finrank`,
  `Optimization.card_filter_isSupportConstraint_fin_le`,
  `Optimization.card_filter_isSupportConstraint_linear_fin_le`,
  `Optimization.card_filter_isSupportConstraint_func_le_finrank`,
  `Optimization.card_support_subset_le_finrank_of_unique`.
-/

public section

open Set

namespace Optimization

/-! ### 1. Convex program feasible sets -/

section FeasibleSet

variable {E ι : Type*}

/-- Feasible set `X ∩ ⋂ i ∈ s, C i` of a constrained optimization problem with domain `X`,
constraint family `C`, and finite constraint index set `s`. -/
@[expose]
def convexProgramFeasibleSet (X : Set E) (C : ι → Set E) (s : Finset ι) : Set E :=
  X ∩ ⋂ i ∈ s, C i

/-- Definitional unfolding of `Optimization.convexProgramFeasibleSet`. -/
theorem convexProgramFeasibleSet_def (X : Set E) (C : ι → Set E) (s : Finset ι) :
    convexProgramFeasibleSet X C s = X ∩ ⋂ i ∈ s, C i :=
  rfl

/-- Membership characterization for `Optimization.convexProgramFeasibleSet`. -/
@[simp, grind =]
theorem mem_convexProgramFeasibleSet_iff {X : Set E} {C : ι → Set E} {s : Finset ι} {x : E} :
    x ∈ convexProgramFeasibleSet X C s ↔ x ∈ X ∧ ∀ i ∈ s, x ∈ C i := by
  simp [convexProgramFeasibleSet]

/-- Removing all indexed constraints leaves the domain `X`. -/
@[simp, grind =]
theorem convexProgramFeasibleSet_empty (X : Set E) (C : ι → Set E) :
    convexProgramFeasibleSet X C ∅ = X := by
  ext x
  simp

/-- Feasible set for a singleton constraint index set. -/
@[simp]
theorem convexProgramFeasibleSet_singleton (X : Set E) (C : ι → Set E) (i : ι) :
    convexProgramFeasibleSet X C {i} = X ∩ C i := by
  ext x
  simp

/-- The feasible set is contained in the base domain `X`. -/
theorem convexProgramFeasibleSet_subset (X : Set E) (C : ι → Set E) (s : Finset ι) :
    convexProgramFeasibleSet X C s ⊆ X :=
  fun _ hx ↦ (mem_convexProgramFeasibleSet_iff.mp hx).1

/-- Adding constraints shrinks the feasible set. -/
theorem convexProgramFeasibleSet_antitone (X : Set E) (C : ι → Set E) {s t : Finset ι}
    (hst : s ⊆ t) :
    convexProgramFeasibleSet X C t ⊆ convexProgramFeasibleSet X C s := by
  intro x hx
  rw [mem_convexProgramFeasibleSet_iff] at hx ⊢
  exact ⟨hx.1, fun i hi ↦ hx.2 i (hst hi)⟩

/-- Removing a single constraint `k` enlarges the feasible set. -/
theorem convexProgramFeasibleSet_subset_erase [DecidableEq ι] (X : Set E) (C : ι → Set E)
    (s : Finset ι) (k : ι) :
    convexProgramFeasibleSet X C s ⊆ convexProgramFeasibleSet X C (s.erase k) :=
  convexProgramFeasibleSet_antitone X C (Finset.erase_subset k s)

/-- Convexity of `Optimization.convexProgramFeasibleSet` when `X` and all active `C i` (`i ∈ s`)
are convex. -/
theorem convex_convexProgramFeasibleSet [AddCommMonoid E] [Module ℝ E] {X : Set E}
    (hX : Convex ℝ X) {C : ι → Set E} {s : Finset ι} (hC : ∀ i ∈ s, Convex ℝ (C i)) :
    Convex ℝ (convexProgramFeasibleSet X C s) := by
  rw [convexProgramFeasibleSet_def]
  exact hX.inter (convex_iInter fun i ↦ convex_iInter fun hi ↦ hC i hi)

/-- Restricting functional constraint sets to the base domain `X` does not change
`Optimization.convexProgramFeasibleSet`. -/
theorem convexProgramFeasibleSet_setOf_le_eq (X : Set E) (g : ι → E → ℝ) (s : Finset ι) :
    convexProgramFeasibleSet X (fun i ↦ {x ∈ X | g i x ≤ 0}) s =
      convexProgramFeasibleSet X (fun i ↦ {x | g i x ≤ 0}) s := by
  ext x
  simp only [mem_convexProgramFeasibleSet_iff, mem_ofPred_eq]
  exact ⟨fun hx ↦ ⟨hx.1, fun i hi ↦ (hx.2 i hi).2⟩,
    fun hx ↦ ⟨hx.1, fun i hi ↦ ⟨hx.1, hx.2 i hi⟩⟩⟩

end FeasibleSet

/-! ### 2. Support constraints and active-constraint property -/

section SupportConstraint

variable {E ι : Type*}

/-- Constraint `k ∈ s` is a support constraint for `(X, J, C, s)` if there exists an optimal
feasible solution `xStar` on `s` whose objective value can be strictly improved after removing `k`
from `s`. -/
@[expose]
def IsSupportConstraint [DecidableEq ι] (X : Set E) (J : E → ℝ) (C : ι → Set E) (s : Finset ι)
    (k : ι) : Prop :=
  k ∈ s ∧ ∃ xStar ∈ convexProgramFeasibleSet X C s,
    (∀ y ∈ convexProgramFeasibleSet X C s, J xStar ≤ J y) ∧
    ∃ y ∈ convexProgramFeasibleSet X C (s.erase k), J y < J xStar

/-- Definitional unfolding of `Optimization.IsSupportConstraint`. -/
theorem isSupportConstraint_def [DecidableEq ι] (X : Set E) (J : E → ℝ) (C : ι → Set E)
    (s : Finset ι) (k : ι) :
    IsSupportConstraint X J C s k =
      (k ∈ s ∧ ∃ xStar ∈ convexProgramFeasibleSet X C s,
        (∀ y ∈ convexProgramFeasibleSet X C s, J xStar ≤ J y) ∧
        ∃ y ∈ convexProgramFeasibleSet X C (s.erase k), J y < J xStar) :=
  rfl

/-- Characterization of `Optimization.IsSupportConstraint`. -/
theorem isSupportConstraint_iff [DecidableEq ι] {X : Set E} {J : E → ℝ} {C : ι → Set E}
    {s : Finset ι} {k : ι} :
    IsSupportConstraint X J C s k ↔
      k ∈ s ∧ ∃ xStar ∈ convexProgramFeasibleSet X C s,
        (∀ y ∈ convexProgramFeasibleSet X C s, J xStar ≤ J y) ∧
        ∃ y ∈ convexProgramFeasibleSet X C (s.erase k), J y < J xStar :=
  Iff.rfl

/-- A support constraint belongs to the index set `s`. -/
theorem IsSupportConstraint.mem [DecidableEq ι] {X : Set E} {J : E → ℝ} {C : ι → Set E}
    {s : Finset ι} {k : ι} (h : IsSupportConstraint X J C s k) : k ∈ s :=
  h.1

/-- Given any minimizer `xStar` of `J` over `convexProgramFeasibleSet X C s`, `k` is a support
constraint iff `k ∈ s` and some point feasible for `s.erase k` attains strictly smaller objective
value than `J xStar`. -/
theorem isSupportConstraint_iff_exists_lt_of_isMinOn [DecidableEq ι] {X : Set E} {J : E → ℝ}
    {C : ι → Set E} {s : Finset ι} {k : ι} {xStar : E}
    (hx_mem : xStar ∈ convexProgramFeasibleSet X C s)
    (hx_opt : IsMinOn J (convexProgramFeasibleSet X C s) xStar) :
    IsSupportConstraint X J C s k ↔
      k ∈ s ∧ ∃ y ∈ convexProgramFeasibleSet X C (s.erase k), J y < J xStar := by
  constructor
  · rintro ⟨hk, x₀, hx₀_mem, hx₀_opt, y, hy_mem, hy_lt⟩
    have hval : J x₀ = J xStar := le_antisymm (hx₀_opt xStar hx_mem) (hx_opt hx₀_mem)
    exact ⟨hk, y, hy_mem, hval ▸ hy_lt⟩
  · rintro ⟨hk, y, hy_mem, hy_lt⟩
    exact ⟨hk, xStar, hx_mem, fun z hz ↦ hx_opt hz, y, hy_mem, hy_lt⟩

/-- Given minimizers `xStar` on `s` and `xk` on `s.erase k`, `k` is a support constraint iff `k ∈ s`
and `J xk < J xStar`. -/
theorem isSupportConstraint_iff_of_isMinOn [DecidableEq ι] {X : Set E} {J : E → ℝ}
    {C : ι → Set E} {s : Finset ι} {k : ι} {xStar xk : E}
    (hx_mem : xStar ∈ convexProgramFeasibleSet X C s)
    (hx_opt : IsMinOn J (convexProgramFeasibleSet X C s) xStar)
    (hxk_mem : xk ∈ convexProgramFeasibleSet X C (s.erase k))
    (hxk_opt : IsMinOn J (convexProgramFeasibleSet X C (s.erase k)) xk) :
    IsSupportConstraint X J C s k ↔ k ∈ s ∧ J xk < J xStar := by
  rw [isSupportConstraint_iff_exists_lt_of_isMinOn hx_mem hx_opt]
  constructor
  · rintro ⟨hk, y, hy_mem, hy_lt⟩
    exact ⟨hk, lt_of_le_of_lt (hxk_opt hy_mem) hy_lt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨hk, xk, hxk_mem, hlt⟩

/-- If `xStar` is optimal on `s` and `xk ≠ xStar` is the strict minimizer of `J` on `s.erase k`
for `k ∈ s`, then `k` is a support constraint. -/
theorem isSupportConstraint_of_unique_erase [DecidableEq ι] {X : Set E} {J : E → ℝ}
    {C : ι → Set E} {s : Finset ι} {k : ι} {xStar xk : E} (hk : k ∈ s)
    (hx_mem : xStar ∈ convexProgramFeasibleSet X C s)
    (hx_opt : ∀ y ∈ convexProgramFeasibleSet X C s, J xStar ≤ J y)
    (hxk_mem : xk ∈ convexProgramFeasibleSet X C (s.erase k))
    (hxk_strict : ∀ y ∈ convexProgramFeasibleSet X C (s.erase k), y ≠ xk → J xk < J y)
    (hne : xk ≠ xStar) :
    IsSupportConstraint X J C s k := by
  have hx_sub : xStar ∈ convexProgramFeasibleSet X C (s.erase k) :=
    convexProgramFeasibleSet_subset_erase X C s k hx_mem
  exact ⟨hk, xStar, hx_mem, hx_opt, xk, hxk_mem, hxk_strict xStar hx_sub hne.symm⟩

/-- Restricting functional constraint sets to `X` preserves `Optimization.IsSupportConstraint`. -/
theorem isSupportConstraint_setOf_le_iff [DecidableEq ι] {X : Set E} {J : E → ℝ}
    {g : ι → E → ℝ} {s : Finset ι} {k : ι} :
    IsSupportConstraint X J (fun i ↦ {x ∈ X | g i x ≤ 0}) s k ↔
      IsSupportConstraint X J (fun i ↦ {x | g i x ≤ 0}) s k := by
  simp only [isSupportConstraint_iff, convexProgramFeasibleSet_setOf_le_eq]

/-- **Active-constraint property** (domain-restricted version): if constraint `k` is represented on
`X` by a convex inequality `f x ≤ 0`, the remaining constraints `i ∈ s.erase k` are convex, and
`k` is a support constraint, then `f xStar = 0` at every optimal feasible solution `xStar`. -/
theorem eq_zero_of_isSupportConstraint_of_mem_iff [AddCommMonoid E] [Module ℝ E] [DecidableEq ι]
    {X : Set E} {J f : E → ℝ} (hJ : ConvexOn ℝ X J) (hf : ConvexOn ℝ X f)
    {C : ι → Set E} {s : Finset ι} {k : ι} (hC : ∀ i ∈ s.erase k, Convex ℝ (C i))
    (hCk : ∀ x ∈ X, x ∈ C k ↔ f x ≤ 0) (hsup : IsSupportConstraint X J C s k)
    {xStar : E} (hx_mem : xStar ∈ convexProgramFeasibleSet X C s)
    (hx_opt : ∀ y ∈ convexProgramFeasibleSet X C s, J xStar ≤ J y) :
    f xStar = 0 := by
  obtain ⟨hk, x₀, hx₀_mem, hx₀_opt, y, hy_mem, hy_lt⟩ := hsup
  have hval : J x₀ = J xStar := le_antisymm (hx₀_opt xStar hx_mem) (hx_opt x₀ hx₀_mem)
  have hy_lt' : J y < J xStar := hval ▸ hy_lt
  rw [mem_convexProgramFeasibleSet_iff] at hx_mem hy_mem
  have hfx_le : f xStar ≤ 0 := (hCk xStar hx_mem.1).mp (hx_mem.2 k hk)
  by_contra hne
  have hfx_lt : f xStar < 0 := lt_of_le_of_ne hfx_le hne
  let denom : ℝ := max (f y) 0 - f xStar + 1
  have hdenom_pos : 0 < denom := by
    have hmax : 0 ≤ max (f y) 0 := le_max_right _ _
    linarith
  let θ : ℝ := (-f xStar) / denom
  have hθ_pos : 0 < θ := div_pos (neg_pos.mpr hfx_lt) hdenom_pos
  have hθ_lt_one : θ < 1 := by
    rw [div_lt_one hdenom_pos]
    have hmax : 0 ≤ max (f y) 0 := le_max_right _ _
    dsimp only [denom]
    linarith
  have hθ_nonneg : 0 ≤ θ := hθ_pos.le
  have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_lt_one.le
  have hsum : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
  let z : E := (1 - θ) • xStar + θ • y
  have hz_X : z ∈ X := hJ.1 hx_mem.1 hy_mem.1 h1θ_nonneg hθ_nonneg hsum
  have hfz : f z ≤ 0 := by
    have hconv := hf.2 hx_mem.1 hy_mem.1 h1θ_nonneg hθ_nonneg hsum
    simp only [smul_eq_mul] at hconv
    have hfy_le : f y - f xStar ≤ denom := by
      have hmax : f y ≤ max (f y) 0 := le_max_left _ _
      dsimp only [denom]
      linarith
    have hmul : θ * (f y - f xStar) ≤ -f xStar := by
      calc
        θ * (f y - f xStar) ≤ θ * denom := mul_le_mul_of_nonneg_left hfy_le hθ_nonneg
        _ = -f xStar := by
          dsimp only [θ]
          field_simp [hdenom_pos.ne']
    have hlin : (1 - θ) * f xStar + θ * f y = f xStar + θ * (f y - f xStar) := by ring
    dsimp only [z]
    linarith
  have hz_feas : z ∈ convexProgramFeasibleSet X C s := by
    refine mem_convexProgramFeasibleSet_iff.mpr ⟨hz_X, fun i hi ↦ ?_⟩
    by_cases hik : i = k
    · subst hik
      exact (hCk z hz_X).mpr hfz
    · exact hC i (Finset.mem_erase.mpr ⟨hik, hi⟩) (hx_mem.2 i hi)
        (hy_mem.2 i (Finset.mem_erase.mpr ⟨hik, hi⟩)) h1θ_nonneg hθ_nonneg hsum
  have hJz : J z < J xStar := by
    have hconv := hJ.2 hx_mem.1 hy_mem.1 h1θ_nonneg hθ_nonneg hsum
    simp only [smul_eq_mul] at hconv
    have hneg : θ * (J y - J xStar) < 0 := mul_neg_of_pos_of_neg hθ_pos (sub_neg.mpr hy_lt')
    have hlin : (1 - θ) * J xStar + θ * J y = J xStar + θ * (J y - J xStar) := by ring
    dsimp only [z]
    linarith
  exact hJz.not_ge (hx_opt z hz_feas)

/-- **Active-constraint property**: if `C k = {x | f x ≤ 0}` with `f` convex on `X`, the remaining
constraints `i ∈ s.erase k` are convex, `J` is convex on `X`, and `k` is a support constraint,
then `f xStar = 0` at every optimal feasible solution `xStar`. -/
theorem eq_zero_of_isSupportConstraint [AddCommMonoid E] [Module ℝ E] [DecidableEq ι]
    {X : Set E} {J f : E → ℝ} (hJ : ConvexOn ℝ X J) (hf : ConvexOn ℝ X f)
    {C : ι → Set E} {s : Finset ι} {k : ι} (hC : ∀ i ∈ s.erase k, Convex ℝ (C i))
    (hCk : C k = {x | f x ≤ 0}) (hsup : IsSupportConstraint X J C s k)
    {xStar : E} (hx_mem : xStar ∈ convexProgramFeasibleSet X C s)
    (hx_opt : ∀ y ∈ convexProgramFeasibleSet X C s, J xStar ≤ J y) :
    f xStar = 0 :=
  eq_zero_of_isSupportConstraint_of_mem_iff hJ hf hC
    (fun x _ ↦ by simp [hCk]) hsup hx_mem hx_opt

end SupportConstraint

/-! ### 3. Calafiore–Campi support-constraint cardinality bound -/

section CardinalityBound

/-- **Calafiore–Campi (2005) Theorem 2 (general subset form)**: in a finite-dimensional real
vector space `E`, if `xStar` minimizes a convex function `J` over
`convexProgramFeasibleSet X C s` and for every `i ∈ T` removing `i` permits a strictly better
feasible objective value (`T ⊆ s` follows automatically from `hx_opt` and `herase`), then
`T.card ≤ Module.finrank ℝ E`. Proved by contradiction via Radon's affine-dependence partition
theorem. -/
theorem card_le_finrank_of_convexProgram_support {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [DecidableEq ι]
    {X : Set E} (hX : Convex ℝ X) {J : E → ℝ} (hJ : ConvexOn ℝ X J)
    {C : ι → Set E} {s T : Finset ι} (hC : ∀ i ∈ s, Convex ℝ (C i))
    {xStar : E} (hx_mem : xStar ∈ convexProgramFeasibleSet X C s)
    (hx_opt : ∀ y ∈ convexProgramFeasibleSet X C s, J xStar ≤ J y)
    (herase : ∀ i ∈ T, ∃ y ∈ convexProgramFeasibleSet X C (s.erase i), J y < J xStar) :
    T.card ≤ Module.finrank ℝ E := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T₀, hT₀T, hT₀_card⟩ := Finset.exists_subset_card_eq hgt
  let p : Option T₀ → E := fun q ↦
    match q with
    | none => xStar
    | some i => (herase i.val (hT₀T i.property)).choose
  have hp_spec : ∀ i : T₀,
      p (some i) ∈ convexProgramFeasibleSet X C (s.erase i.val) ∧ J (p (some i)) < J xStar :=
    fun i ↦ (herase i.val (hT₀T i.property)).choose_spec
  have hcard : Fintype.card (Option T₀) = Module.finrank ℝ E + 2 := by
    rw [Fintype.card_option, Fintype.card_coe, hT₀_card]
  have hnot_ind : ¬ AffineIndependent ℝ p := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ p hcard]
    exact Submodule.finrank_le (vectorSpan ℝ (Set.range p))
  obtain ⟨A, z, hzA, hzAc⟩ := Convex.radon_partition hnot_ind
  classical
  let B : Set (Option T₀) := if none ∈ A then Aᶜ else A
  let B' : Set (Option T₀) := if none ∈ A then A else Aᶜ
  have hnone_B : none ∉ B := by
    dsimp only [B]
    split_ifs with h <;> simp [h]
  have hzB : z ∈ convexHull ℝ (p '' B) := by
    dsimp only [B]
    split_ifs <;> assumption
  have hzB' : z ∈ convexHull ℝ (p '' B') := by
    dsimp only [B']
    split_ifs <;> assumption
  have hBB' : ∀ q : Option T₀, q ∈ B → q ∉ B' := by
    intro q hq
    dsimp only [B, B'] at hq ⊢
    split_ifs at hq ⊢ <;> simp_all
  have hz_lt_set : z ∈ {x ∈ X | J x < J xStar} := by
    refine convexHull_min ?_ (hJ.convex_lt (J xStar)) hzB
    rintro _ ⟨q, hq, rfl⟩
    cases q with
    | none => exact absurd hq hnone_B
    | some i =>
      have hi_mem := (mem_convexProgramFeasibleSet_iff.mp (hp_spec i).1).1
      exact ⟨hi_mem, (hp_spec i).2⟩
  have hx_mem' := mem_convexProgramFeasibleSet_iff.mp hx_mem
  have hz_feas : z ∈ convexProgramFeasibleSet X C s := by
    refine mem_convexProgramFeasibleSet_iff.mpr ⟨hz_lt_set.1, fun k hk ↦ ?_⟩
    have hCk : Convex ℝ (X ∩ C k) := hX.inter (hC k hk)
    by_cases hkT : k ∈ T₀
    · let qk : Option T₀ := some ⟨k, hkT⟩
      by_cases hqkB : qk ∈ B
      · have hmem : z ∈ X ∩ C k := by
          refine convexHull_min ?_ hCk hzB'
          rintro _ ⟨q, hq, rfl⟩
          cases q with
          | none => exact ⟨hx_mem'.1, hx_mem'.2 k hk⟩
          | some i =>
            have hne : i.val ≠ k := by
              intro heq
              have hqi : (some i : Option T₀) = qk := by
                simp only [qk, Option.some.injEq]
                exact Subtype.ext heq
              exact hBB' qk hqkB (hqi ▸ hq)
            have hi_mem := mem_convexProgramFeasibleSet_iff.mp (hp_spec i).1
            exact ⟨hi_mem.1, hi_mem.2 k (Finset.mem_erase.mpr ⟨hne.symm, hk⟩)⟩
        exact hmem.2
      · have hmem : z ∈ X ∩ C k := by
          refine convexHull_min ?_ hCk hzB
          rintro _ ⟨q, hq, rfl⟩
          cases q with
          | none => exact absurd hq hnone_B
          | some i =>
            have hne : i.val ≠ k := by
              intro heq
              have hqi : (some i : Option T₀) = qk := by
                simp only [qk, Option.some.injEq]
                exact Subtype.ext heq
              exact hqkB (hqi ▸ hq)
            have hi_mem := mem_convexProgramFeasibleSet_iff.mp (hp_spec i).1
            exact ⟨hi_mem.1, hi_mem.2 k (Finset.mem_erase.mpr ⟨hne.symm, hk⟩)⟩
        exact hmem.2
    · have hmem : z ∈ X ∩ C k := by
        refine convexHull_min ?_ hCk hzB
        rintro _ ⟨q, hq, rfl⟩
        cases q with
        | none => exact absurd hq hnone_B
        | some i =>
          have hne : k ≠ i.val := fun heq ↦ hkT (heq ▸ i.property)
          have hi_mem := mem_convexProgramFeasibleSet_iff.mp (hp_spec i).1
          exact ⟨hi_mem.1, hi_mem.2 k (Finset.mem_erase.mpr ⟨hne, hk⟩)⟩
      exact hmem.2
  exact hz_lt_set.2.not_ge (hx_opt z hz_feas)

/-- **Calafiore–Campi (2005) Theorem 2**: in a finite-dimensional real vector space `E`, the
number of support constraints in a convex program over `X` with convex objective `J` and convex
constraint sets `C i` (`i ∈ s`) is at most `Module.finrank ℝ E`. -/
theorem card_filter_isSupportConstraint_le_finrank {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [DecidableEq ι]
    {X : Set E} (hX : Convex ℝ X) {J : E → ℝ} (hJ : ConvexOn ℝ X J)
    {C : ι → Set E} {s : Finset ι} (hC : ∀ i ∈ s, Convex ℝ (C i))
    [DecidablePred (IsSupportConstraint X J C s)] :
    (s.filter (IsSupportConstraint X J C s)).card ≤ Module.finrank ℝ E := by
  set T := s.filter (IsSupportConstraint X J C s)
  by_cases hT : T.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hT
    have hk₀_sup : IsSupportConstraint X J C s k₀ := (Finset.mem_filter.mp hk₀).2
    obtain ⟨_, xStar, hx_mem, hx_opt, _⟩ := hk₀_sup
    refine card_le_finrank_of_convexProgram_support hX hJ hC hx_mem hx_opt (fun i hi ↦ ?_)
    obtain ⟨_, xi, hxi_mem, hxi_opt, y, hy_mem, hy_lt⟩ := (Finset.mem_filter.mp hi).2
    have hval : J xi = J xStar := le_antisymm (hxi_opt xStar hx_mem) (hx_opt xi hxi_mem)
    exact ⟨y, hy_mem, hval ▸ hy_lt⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    simp [hT]

/-- Specialization of `Optimization.card_filter_isSupportConstraint_le_finrank` to a linear
objective `c : E →ₗ[ℝ] ℝ`. -/
theorem card_filter_isSupportConstraint_linear_le_finrank {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [DecidableEq ι]
    {X : Set E} (hX : Convex ℝ X) (c : E →ₗ[ℝ] ℝ)
    {C : ι → Set E} {s : Finset ι} (hC : ∀ i ∈ s, Convex ℝ (C i))
    [DecidablePred (IsSupportConstraint X c C s)] :
    (s.filter (IsSupportConstraint X c C s)).card ≤ Module.finrank ℝ E :=
  card_filter_isSupportConstraint_le_finrank hX (c.convexOn hX) hC

/-- Specialization of `Optimization.card_filter_isSupportConstraint_le_finrank` to `Fin n → ℝ`,
bounding the number of support constraints by `n`. -/
theorem card_filter_isSupportConstraint_fin_le {ι : Type*} [DecidableEq ι] {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) {J : (Fin n → ℝ) → ℝ} (hJ : ConvexOn ℝ X J)
    {C : ι → Set (Fin n → ℝ)} {s : Finset ι} (hC : ∀ i ∈ s, Convex ℝ (C i))
    [DecidablePred (IsSupportConstraint X J C s)] :
    (s.filter (IsSupportConstraint X J C s)).card ≤ n := by
  simpa only [Module.finrank_fin_fun] using
    card_filter_isSupportConstraint_le_finrank hX hJ hC

/-- Specialization of `Optimization.card_filter_isSupportConstraint_le_finrank` to `Fin n → ℝ`
with a linear objective `c : (Fin n → ℝ) →ₗ[ℝ] ℝ`. -/
theorem card_filter_isSupportConstraint_linear_fin_le {ι : Type*} [DecidableEq ι] {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) (c : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    {C : ι → Set (Fin n → ℝ)} {s : Finset ι} (hC : ∀ i ∈ s, Convex ℝ (C i))
    [DecidablePred (IsSupportConstraint X c C s)] :
    (s.filter (IsSupportConstraint X c C s)).card ≤ n :=
  card_filter_isSupportConstraint_fin_le hX (c.convexOn hX) hC

/-- Functional-inequality specialization of
`Optimization.card_filter_isSupportConstraint_le_finrank` for constraints `{x | g i x ≤ 0}`
where each `g i` is convex on `X`. -/
theorem card_filter_isSupportConstraint_func_le_finrank {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [DecidableEq ι]
    {X : Set E} (hX : Convex ℝ X) {J : E → ℝ} (hJ : ConvexOn ℝ X J)
    {g : ι → E → ℝ} {s : Finset ι} (hg : ∀ i ∈ s, ConvexOn ℝ X (g i))
    [DecidablePred (IsSupportConstraint X J (fun i ↦ {x | g i x ≤ 0}) s)] :
    (s.filter (IsSupportConstraint X J (fun i ↦ {x | g i x ≤ 0}) s)).card ≤
      Module.finrank ℝ E := by
  classical
  have hC' : ∀ i ∈ s, Convex ℝ {x ∈ X | g i x ≤ 0} :=
    fun i hi ↦ (hg i hi).convex_le 0
  have hle := card_filter_isSupportConstraint_le_finrank hX hJ hC'
  have hfilt : s.filter (IsSupportConstraint X J (fun i ↦ {x | g i x ≤ 0}) s) =
      s.filter (IsSupportConstraint X J (fun i ↦ {x ∈ X | g i x ≤ 0}) s) := by
    ext k
    simp only [Finset.mem_filter, isSupportConstraint_setOf_le_iff]
  simpa only [hfilt] using hle

/-- Unique-minimizer specialization of `Optimization.card_le_finrank_of_convexProgram_support`:
if `xStar` minimizes `J` on `s` and for each `i ∈ T` the subproblem on `s.erase i` has a strict
minimizer `xi ≠ xStar` (`T ⊆ s` follows automatically from `hx_opt` and `huniq`), then
`T.card ≤ Module.finrank ℝ E`. -/
theorem card_support_subset_le_finrank_of_unique {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [DecidableEq ι]
    {X : Set E} (hX : Convex ℝ X) {J : E → ℝ} (hJ : ConvexOn ℝ X J)
    {C : ι → Set E} {s T : Finset ι} (hC : ∀ i ∈ s, Convex ℝ (C i))
    {xStar : E} (hx_mem : xStar ∈ convexProgramFeasibleSet X C s)
    (hx_opt : ∀ y ∈ convexProgramFeasibleSet X C s, J xStar ≤ J y)
    (huniq : ∀ i ∈ T, ∃ xi ∈ convexProgramFeasibleSet X C (s.erase i),
      (∀ y ∈ convexProgramFeasibleSet X C (s.erase i), y ≠ xi → J xi < J y) ∧ xi ≠ xStar) :
    T.card ≤ Module.finrank ℝ E := by
  refine card_le_finrank_of_convexProgram_support hX hJ hC hx_mem hx_opt (fun i hi ↦ ?_)
  obtain ⟨xi, hxi_mem, hxi_strict, hne⟩ := huniq i hi
  have hx_sub : xStar ∈ convexProgramFeasibleSet X C (s.erase i) :=
    convexProgramFeasibleSet_subset_erase X C s i hx_mem
  exact ⟨xi, hxi_mem, hxi_strict xStar hx_sub hne.symm⟩

end CardinalityBound

end Optimization
