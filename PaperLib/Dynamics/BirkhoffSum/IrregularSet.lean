module

public import PaperLib.Dynamics.BirkhoffSum.Defs
public import Mathlib.Analysis.Normed.Module.Basic

import PaperLib.Dynamics.BirkhoffSum.Basic

/-!
# Birkhoff Irregular Sets, Divergence Criteria, and Product Systems

This module develops the theory of Birkhoff irregular (historic) sets `birkhoffIrregularSet` for
discrete-time dynamical systems $T : X \to X$ and observables valued in topological
$\mathbb{R}$-modules and real normed spaces:

- Semiconjugacy pullbacks (`Function.Semiconj.birkhoffIrregularSet_comp`), strict $T$-invariance
  and forward-iterate invariance (`preimage_birkhoffIrregularSet`,
  `mem_birkhoffIrregularSet_apply_iff`, `mem_birkhoffIrregularSet_iterate_iff`,
  `mapsTo_birkhoffIrregularSet`), vanishing on constant observables (`birkhoffIrregularSet_const`),
  exclusion of fixed and periodic points (`Function.IsFixedPt.notMem_birkhoffIrregularSet`,
  `Function.IsPeriodicPt.notMem_birkhoffIrregularSet`,
  `disjoint_periodicPts_birkhoffIrregularSet`), and invariance under affine transformations and
  bounded dynamical coboundaries (`birkhoffIrregularSet_neg`, `birkhoffIrregularSet_smul`,
  `birkhoffIrregularSet_add_const`, `birkhoffIrregularSet_add_coboundary_of_isBounded_range`,
  `birkhoffIrregularSet_add_coboundary_of_norm_le`,
  `birkhoffIrregularSet_coboundary_of_isBounded_range`,
  `birkhoffIrregularSet_coboundary_of_norm_le`).
- Subsequence divergence criteria via distinct Hausdorff subsequence limits
  (`mem_birkhoffIrregularSet_of_subseq_tendsto_ne`), separated asymptotic upper and lower bounds on
  $\mathbb{R}$ (`mem_birkhoffIrregularSet_of_subseq_le_ge`), and alternating-target convergence in
  normed spaces (`not_exists_tendsto_birkhoffAverage_of_tendsto_alternating`,
  `mem_birkhoffIrregularSet_of_tendsto_alternating`).
- Coordinate pullbacks, additive product inclusions, empty-factor characterizations, and
  nonemptiness propagation on product dynamical systems (`birkhoffIrregularSet_prod_fst`,
  `birkhoffIrregularSet_prod_snd`, `birkhoffIrregularSet_prod_add_subset`,
  `prod_birkhoffIrregularSet_subset_prod_add`, `birkhoffIrregularSet_prod_subset_prod_add`,
  `birkhoffIrregularSet_prod_add_eq_of_right_empty`,
  `birkhoffIrregularSet_prod_add_eq_of_left_empty`, `birkhoffIrregularSet_prod_add_eq_empty`,
  `birkhoffIrregularSet_prod_add_nonempty_of_left`,
  `birkhoffIrregularSet_prod_add_nonempty_of_right`), together with explicit positive and negative
  membership witnesses on the one-sided full shift over `Bool`
  (`exists_mem_birkhoffIrregularSet_shift_bool`, `notMem_birkhoffIrregularSet_const_false`).

## Main declarations

- `Function.Semiconj.birkhoffIrregularSet_comp`, `preimage_birkhoffIrregularSet`,
  `mapsTo_birkhoffIrregularSet`, `disjoint_periodicPts_birkhoffIrregularSet`: pullback, strict
  invariance, and disjointness from periodic points.
- `birkhoffIrregularSet_neg`, `birkhoffIrregularSet_smul`, `birkhoffIrregularSet_add_const`,
  `birkhoffIrregularSet_add_coboundary_of_isBounded_range`,
  `birkhoffIrregularSet_coboundary_of_isBounded_range`: affine and bounded-coboundary invariance.
- `mem_birkhoffIrregularSet_of_subseq_tendsto_ne`, `mem_birkhoffIrregularSet_of_subseq_le_ge`,
  `mem_birkhoffIrregularSet_of_tendsto_alternating`: subsequence criteria for membership in
  `birkhoffIrregularSet`.
- `birkhoffIrregularSet_prod_add_subset`, `birkhoffIrregularSet_prod_add_eq_of_right_empty`,
  `birkhoffIrregularSet_prod_add_eq_of_left_empty`,
  `exists_mem_birkhoffIrregularSet_shift_bool`, `notMem_birkhoffIrregularSet_const_false`:
  product-system decompositions and symbolic non-vacuity and non-tautology witnesses.

## References

* Tianlong Zhang, Ercai Chen, Xiaoyao Zhou, *Irregular set and metric mean dimension with
  potential*, arXiv:2407.17079 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

section SemiconjAndConst

/-- Under a semiconjugacy `π : X → Y` from `T` to `S`, the Birkhoff irregular set of `ψ ∘ π`
equals the preimage under `π` of the Birkhoff irregular set of `ψ`. -/
theorem Function.Semiconj.birkhoffIrregularSet_comp {X Y E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [Module ℝ E] {π : X → Y} {T : X → X} {S : Y → Y}
    (hπ : Function.Semiconj π T S) (ψ : Y → E) :
    birkhoffIrregularSet T (ψ ∘ π) = π ⁻¹' birkhoffIrregularSet S ψ := by
  ext x
  simp only [mem_birkhoffIrregularSet, mem_preimage, hπ.birkhoffAverage_comp_apply ℝ ψ]

/-- The Birkhoff irregular set of any constant observable `fun _ ↦ c` is empty. -/
@[simp]
theorem birkhoffIrregularSet_const {X E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [Module ℝ E] (T : X → X) (c : E) : birkhoffIrregularSet T (fun _ ↦ c) = ∅ := by
  ext x
  simp only [mem_birkhoffIrregularSet, mem_empty_iff_false, iff_false, not_forall,
    Classical.not_not]
  refine ⟨c, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (birkhoffAverage_const_apply ℝ T c (Nat.cast_ne_zero.mpr hn) x).symm

/-- No fixed point of `T : X → X` belongs to the Birkhoff irregular set of any observable
`φ : X → E`. -/
theorem Function.IsFixedPt.notMem_birkhoffIrregularSet {X E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [Module ℝ E] {T : X → X} {x : X} (hx : Function.IsFixedPt T x)
    (φ : X → E) : x ∉ birkhoffIrregularSet T φ := by
  rw [notMem_birkhoffIrregularSet_iff]
  refine ⟨φ x, mem_birkhoffLevelSet.mpr (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (hx.birkhoffAverage_eq ℝ φ (Nat.cast_ne_zero.mpr hn)).symm

end SemiconjAndConst

section StrictInvariance

variable {X E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E]

/-- The Birkhoff irregular set is strictly `T`-invariant: its preimage under `T` equals itself. -/
@[simp, grind =]
theorem preimage_birkhoffIrregularSet (T : X → X) (φ : X → E) :
    T ⁻¹' birkhoffIrregularSet T φ = birkhoffIrregularSet T φ := by
  ext x
  simp only [mem_preimage, mem_birkhoffIrregularSet, tendsto_birkhoffAverage_apply_iff]

/-- A point `T x` belongs to `birkhoffIrregularSet T φ` if and only if `x` does. -/
theorem mem_birkhoffIrregularSet_apply_iff {T : X → X} {φ : X → E} {x : X} :
    T x ∈ birkhoffIrregularSet T φ ↔ x ∈ birkhoffIrregularSet T φ := by
  simp only [mem_birkhoffIrregularSet, tendsto_birkhoffAverage_apply_iff]

/-- Any forward iterate `T^[k] x` belongs to `birkhoffIrregularSet T φ` if and only if `x` does. -/
theorem mem_birkhoffIrregularSet_iterate_iff {T : X → X} {φ : X → E} (k : ℕ) {x : X} :
    T^[k] x ∈ birkhoffIrregularSet T φ ↔ x ∈ birkhoffIrregularSet T φ := by
  simp only [mem_birkhoffIrregularSet, tendsto_birkhoffAverage_iterate_iff]

/-- The Birkhoff irregular set `birkhoffIrregularSet T φ` is forward-invariant under `T`. -/
theorem mapsTo_birkhoffIrregularSet (T : X → X) (φ : X → E) :
    Set.MapsTo T (birkhoffIrregularSet T φ) (birkhoffIrregularSet T φ) :=
  fun _ hx ↦ mem_birkhoffIrregularSet_apply_iff.mpr hx

end StrictInvariance

section AffineInvariance

/-- Negating an observable leaves its Birkhoff irregular set unchanged. -/
@[simp]
theorem birkhoffIrregularSet_neg {X E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] (T : X → X) (φ : X → E) :
    birkhoffIrregularSet T (fun x ↦ -φ x) = birkhoffIrregularSet T φ := by
  ext x
  simp only [mem_birkhoffIrregularSet]
  have hneg : (fun n ↦ birkhoffAverage ℝ T (fun y ↦ -φ y) n x) =
      fun n ↦ -birkhoffAverage ℝ T φ n x := by
    ext n
    exact birkhoffAverage_neg_apply (R := ℝ) (f := T) (g := φ) n x
  rw [hneg]
  exact ⟨fun h α hα ↦ h (-α) hα.neg, fun h α hα ↦ h (-α) (by simpa using hα.neg)⟩

/-- Scaling an observable by a nonzero real scalar `c ≠ 0` leaves its Birkhoff irregular set
unchanged. -/
theorem birkhoffIrregularSet_smul {X E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [Module ℝ E] [ContinuousSMul ℝ E] (T : X → X) {c : ℝ} (hc : c ≠ 0) (φ : X → E) :
    birkhoffIrregularSet T (fun x ↦ c • φ x) = birkhoffIrregularSet T φ := by
  ext x
  simp only [mem_birkhoffIrregularSet, birkhoffAverage_smul_apply]
  refine ⟨fun h α hα ↦ h (c • α) (hα.const_smul c), fun h α hα ↦ h (c⁻¹ • α) ?_⟩
  simpa [smul_smul, inv_mul_cancel₀ hc] using hα.const_smul c⁻¹

/-- Adding a constant `c ∈ E` to an observable leaves its Birkhoff irregular set unchanged. -/
@[simp]
theorem birkhoffIrregularSet_add_const {X E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] (T : X → X) (φ : X → E) (c : E) :
    birkhoffIrregularSet T (fun x ↦ φ x + c) = birkhoffIrregularSet T φ := by
  ext x
  simp only [mem_birkhoffIrregularSet]
  have h_ev : (fun n ↦ birkhoffAverage ℝ T (fun y ↦ φ y + c) n x) =ᶠ[atTop]
      fun n ↦ birkhoffAverage ℝ T φ n x + c := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [show (fun y ↦ φ y + c) = φ + fun _ ↦ c from rfl, birkhoffAverage_add_apply,
      birkhoffAverage_const_apply ℝ T c (Nat.cast_ne_zero.mpr hn) x]
  refine ⟨fun h α hα ↦ h (α + c) ((tendsto_congr' h_ev).mpr (hα.add_const c)),
    fun h α hα ↦ h (α - c) ?_⟩
  have h1 : Tendsto (fun n ↦ birkhoffAverage ℝ T φ n x + c) atTop (𝓝 α) :=
    (tendsto_congr' h_ev).mp hα
  simpa using h1.sub_const c

end AffineInvariance

section SeminormedCohomologyAndPeriodic

/-- In a real seminormed space, no periodic point of positive period `0 < p` under `T : X → X`
belongs to the Birkhoff irregular set of any observable `φ : X → E`. -/
theorem Function.IsPeriodicPt.notMem_birkhoffIrregularSet {X E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : X → X} {x : X} {p : ℕ}
    (hx : Function.IsPeriodicPt T p x) (hp : 0 < p) (φ : X → E) :
    x ∉ birkhoffIrregularSet T φ := by
  rw [notMem_birkhoffIrregularSet_iff]
  exact ⟨birkhoffAverage ℝ T φ p x, mem_birkhoffLevelSet.mpr (hx.tendsto_birkhoffAverage hp φ)⟩

/-- In a real seminormed space, the set of periodic points `Function.periodicPts T` is disjoint
from `birkhoffIrregularSet T φ` for every observable `φ : X → E`. -/
theorem disjoint_periodicPts_birkhoffIrregularSet {X E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (T : X → X) (φ : X → E) :
    Disjoint (Function.periodicPts T) (birkhoffIrregularSet T φ) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, hx⟩
  exact hx.notMem_birkhoffIrregularSet hp φ

section CoboundaryInvariance

variable {X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Adding a dynamical coboundary `x ↦ u (T x) - u x` of a function `u : X → E` with bounded range
leaves the Birkhoff irregular set unchanged. -/
theorem birkhoffIrregularSet_add_coboundary_of_isBounded_range (T : X → X) (φ : X → E)
    {u : X → E} (hu : Bornology.IsBounded (Set.range u)) :
    birkhoffIrregularSet T (fun x ↦ φ x + (u (T x) - u x)) = birkhoffIrregularSet T φ := by
  ext x
  simp only [mem_birkhoffIrregularSet]
  have hcob := tendsto_birkhoffAverage_coboundary_of_isBounded_range T hu x
  have hadd : (fun n ↦ birkhoffAverage ℝ T (fun y ↦ φ y + (u (T y) - u y)) n x) =
      fun n ↦ birkhoffAverage ℝ T φ n x + birkhoffAverage ℝ T (fun y ↦ u (T y) - u y) n x := by
    ext n
    exact birkhoffAverage_add_apply ℝ n x
  rw [hadd]
  exact ⟨fun h α hα ↦ h α (by simpa using hα.add hcob),
    fun h α hα ↦ h α (by simpa using hα.sub hcob)⟩

/-- Adding a dynamical coboundary `x ↦ u (T x) - u x` of a uniformly norm-bounded function
`‖u x‖ ≤ M` leaves the Birkhoff irregular set unchanged. -/
theorem birkhoffIrregularSet_add_coboundary_of_norm_le (T : X → X) (φ : X → E) {u : X → E}
    {M : ℝ} (hu : ∀ x, ‖u x‖ ≤ M) :
    birkhoffIrregularSet T (fun x ↦ φ x + (u (T x) - u x)) = birkhoffIrregularSet T φ :=
  birkhoffIrregularSet_add_coboundary_of_isBounded_range T φ
    (isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨y, rfl⟩; exact hu y⟩)

/-- The Birkhoff irregular set of a dynamical coboundary `x ↦ u (T x) - u x` with bounded range is
empty. -/
theorem birkhoffIrregularSet_coboundary_of_isBounded_range (T : X → X) {u : X → E}
    (hu : Bornology.IsBounded (Set.range u)) :
    birkhoffIrregularSet T (fun x ↦ u (T x) - u x) = ∅ := by
  simpa using birkhoffIrregularSet_add_coboundary_of_isBounded_range T (fun _ ↦ 0) hu

/-- The Birkhoff irregular set of a dynamical coboundary `x ↦ u (T x) - u x` of a uniformly
norm-bounded function `‖u x‖ ≤ M` is empty. -/
theorem birkhoffIrregularSet_coboundary_of_norm_le (T : X → X) {u : X → E} {M : ℝ}
    (hu : ∀ x, ‖u x‖ ≤ M) : birkhoffIrregularSet T (fun x ↦ u (T x) - u x) = ∅ := by
  simpa using birkhoffIrregularSet_add_coboundary_of_norm_le T (fun _ ↦ 0) hu

end CoboundaryInvariance

end SeminormedCohomologyAndPeriodic

section DivergenceCriteria

/-- Distinct-subsequence limit criterion for `birkhoffIrregularSet`: in a Hausdorff topological
`ℝ`-module `E`, if along two subsequences `k₁, k₂ → ∞` the Birkhoff averages at `x` converge to
distinct limits `α₁ ≠ α₂`, then `x ∈ birkhoffIrregularSet T φ`. -/
theorem mem_birkhoffIrregularSet_of_subseq_tendsto_ne {X E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [T2Space E] [Module ℝ E] {T : X → X} {φ : X → E} {x : X}
    {k₁ k₂ : ℕ → ℕ} (hk₁ : Tendsto k₁ atTop atTop) (hk₂ : Tendsto k₂ atTop atTop) {α₁ α₂ : E}
    (h₁ : Tendsto (fun m ↦ birkhoffAverage ℝ T φ (k₁ m) x) atTop (𝓝 α₁))
    (h₂ : Tendsto (fun m ↦ birkhoffAverage ℝ T φ (k₂ m) x) atTop (𝓝 α₂)) (hne : α₁ ≠ α₂) :
    x ∈ birkhoffIrregularSet T φ := by
  rw [mem_birkhoffIrregularSet]
  intro α hα
  exact hne ((tendsto_nhds_unique h₁ (hα.comp hk₁)).trans (tendsto_nhds_unique (hα.comp hk₂) h₂))

/-- Separated asymptotic bound criterion for `birkhoffIrregularSet`: for a real observable
`φ : X → ℝ`, if along two subsequences `k₁, k₂ → ∞` the Birkhoff averages are eventually at most
`α` and eventually at least `β` with `α < β`, then `x ∈ birkhoffIrregularSet T φ`. -/
theorem mem_birkhoffIrregularSet_of_subseq_le_ge {X : Type*} {T : X → X} {φ : X → ℝ} {x : X}
    {k₁ k₂ : ℕ → ℕ} (hk₁ : Tendsto k₁ atTop atTop) (hk₂ : Tendsto k₂ atTop atTop) {α β : ℝ}
    (hαβ : α < β) (hle : ∀ᶠ m in atTop, birkhoffAverage ℝ T φ (k₁ m) x ≤ α)
    (hge : ∀ᶠ m in atTop, β ≤ birkhoffAverage ℝ T φ (k₂ m) x) :
    x ∈ birkhoffIrregularSet T φ := by
  rw [mem_birkhoffIrregularSet]
  intro γ hγ
  have h1 : γ ≤ α := le_of_tendsto (hγ.comp hk₁) hle
  have h2 : β ≤ γ := ge_of_tendsto (hγ.comp hk₂) hge
  linarith

/-- Alternating-target subsequence divergence in a real normed space: if `α₁ ≠ α₂` and the distance
from `birkhoffAverage ℝ T φ (t k) x` to the parity-alternating target (`α₁` for even `k`, `α₂` for
odd `k`) tends to `0`, then `k ↦ birkhoffAverage ℝ T φ (t k) x` admits no limit in `E`. -/
theorem not_exists_tendsto_birkhoffAverage_of_tendsto_alternating {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : X → X} {φ : X → E} {x : X} {t : ℕ → ℕ}
    {α₁ α₂ : E} (hne : α₁ ≠ α₂)
    (halt : Tendsto (fun k : ℕ ↦
      ‖birkhoffAverage ℝ T φ (t k) x - if k % 2 = 0 then α₁ else α₂‖) atTop (𝓝 0)) :
    ¬ ∃ α : E, Tendsto (fun k ↦ birkhoffAverage ℝ T φ (t k) x) atTop (𝓝 α) := by
  rintro ⟨α, hα⟩
  have heven_idx : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp only [id_eq]; omega) tendsto_id
  have hodd_idx : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp only [id_eq]; omega) tendsto_id
  have heven_norm :
      Tendsto (fun m : ℕ ↦ ‖birkhoffAverage ℝ T φ (t (2 * m)) x - α₁‖) atTop (𝓝 0) :=
    (halt.comp heven_idx).congr fun m ↦ by simp [Function.comp_apply, Nat.mul_mod_right]
  have hodd_norm :
      Tendsto (fun m : ℕ ↦ ‖birkhoffAverage ℝ T φ (t (2 * m + 1)) x - α₂‖) atTop (𝓝 0) :=
    (halt.comp hodd_idx).congr fun m ↦ by simp [Function.comp_apply]
  have h₁ : Tendsto (fun m : ℕ ↦ birkhoffAverage ℝ T φ (t (2 * m)) x) atTop (𝓝 α₁) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr heven_norm
  have h₂ : Tendsto (fun m : ℕ ↦ birkhoffAverage ℝ T φ (t (2 * m + 1)) x) atTop (𝓝 α₂) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hodd_norm
  exact hne ((tendsto_nhds_unique h₁ (hα.comp heven_idx)).trans
    (tendsto_nhds_unique (hα.comp hodd_idx) h₂))

/-- Alternating-target criterion for `birkhoffIrregularSet` in a real normed space: if `t k → ∞`,
`α₁ ≠ α₂`, and `‖birkhoffAverage ℝ T φ (t k) x - α_{k mod 2}‖ → 0`, then
`x ∈ birkhoffIrregularSet T φ`. -/
theorem mem_birkhoffIrregularSet_of_tendsto_alternating {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : X → X} {φ : X → E} {x : X} {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    {α₁ α₂ : E} (hne : α₁ ≠ α₂)
    (halt : Tendsto (fun k : ℕ ↦
      ‖birkhoffAverage ℝ T φ (t k) x - if k % 2 = 0 then α₁ else α₂‖) atTop (𝓝 0)) :
    x ∈ birkhoffIrregularSet T φ := by
  rw [mem_birkhoffIrregularSet]
  exact fun α hα ↦
    not_exists_tendsto_birkhoffAverage_of_tendsto_alternating hne halt ⟨α, hα.comp ht⟩

end DivergenceCriteria

section ProductPullbacks

/-- On a product dynamical system `Prod.map f g`, the Birkhoff irregular set of an observable
pulled back along `Prod.fst` is `birkhoffIrregularSet f φ ×ˢ Set.univ`. -/
@[simp]
theorem birkhoffIrregularSet_prod_fst {X Y E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [Module ℝ E] (f : X → X) (g : Y → Y) (φ : X → E) :
    birkhoffIrregularSet (Prod.map f g) (fun q ↦ φ q.1) =
      birkhoffIrregularSet f φ ×ˢ (Set.univ : Set Y) := by
  ext ⟨x, y⟩
  simp

/-- On a product dynamical system `Prod.map f g`, the Birkhoff irregular set of an observable
pulled back along `Prod.snd` is `Set.univ ×ˢ birkhoffIrregularSet g ψ`. -/
@[simp]
theorem birkhoffIrregularSet_prod_snd {X Y E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [Module ℝ E] (f : X → X) (g : Y → Y) (ψ : Y → E) :
    birkhoffIrregularSet (Prod.map f g) (fun q ↦ ψ q.2) =
      (Set.univ : Set X) ×ˢ birkhoffIrregularSet g ψ := by
  ext ⟨x, y⟩
  simp

end ProductPullbacks

section ProductAdditive

variable {X Y E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module ℝ E]

/-- On a product dynamical system `Prod.map f g`, every point in the Birkhoff irregular set of the
additive observable `(x, y) ↦ φ x + ψ y` has at least one irregular coordinate. -/
theorem birkhoffIrregularSet_prod_add_subset (f : X → X) (g : Y → Y) (φ : X → E) (ψ : Y → E) :
    birkhoffIrregularSet (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2) ⊆
      (birkhoffIrregularSet f φ ×ˢ Set.univ) ∪ (Set.univ ×ˢ birkhoffIrregularSet g ψ) := by
  rintro ⟨x, y⟩ hxy
  by_contra hnot
  simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or,
    notMem_birkhoffIrregularSet_iff, mem_birkhoffLevelSet] at hnot
  rcases hnot with ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩
  refine mem_birkhoffIrregularSet.mp hxy (α + β) ?_
  simp only [birkhoffAverage_prod_add]
  exact hα.add hβ

/-- Pairing a regular point in `birkhoffLevelSet f φ α` on the first factor with an irregular point
in `birkhoffIrregularSet g ψ` on the second factor yields an irregular point of
`(x, y) ↦ φ x + ψ y` under `Prod.map f g`. -/
theorem prod_birkhoffIrregularSet_subset_prod_add (f : X → X) (g : Y → Y) (φ : X → E) (ψ : Y → E)
    (α : E) :
    birkhoffLevelSet f φ α ×ˢ birkhoffIrregularSet g ψ ⊆
      birkhoffIrregularSet (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [mem_birkhoffLevelSet] at hx
  rw [mem_birkhoffIrregularSet] at hy ⊢
  intro γ hγ
  simp only [birkhoffAverage_prod_add] at hγ
  exact hy (γ - α) (by simpa [add_sub_cancel_left] using hγ.sub hx)

/-- Pairing an irregular point in `birkhoffIrregularSet f φ` on the first factor with a regular
point in `birkhoffLevelSet g ψ β` on the second factor yields an irregular point of
`(x, y) ↦ φ x + ψ y` under `Prod.map f g`. -/
theorem birkhoffIrregularSet_prod_subset_prod_add (f : X → X) (g : Y → Y) (φ : X → E) (ψ : Y → E)
    (β : E) :
    birkhoffIrregularSet f φ ×ˢ birkhoffLevelSet g ψ β ⊆
      birkhoffIrregularSet (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [mem_birkhoffLevelSet] at hy
  rw [mem_birkhoffIrregularSet] at hx ⊢
  intro γ hγ
  simp only [birkhoffAverage_prod_add] at hγ
  exact hx (γ - β) (by simpa using hγ.sub hy)

/-- When `birkhoffIrregularSet g ψ = ∅`, the Birkhoff irregular set of `(x, y) ↦ φ x + ψ y` under
`Prod.map f g` equals `birkhoffIrregularSet f φ ×ˢ Set.univ`. -/
theorem birkhoffIrregularSet_prod_add_eq_of_right_empty (f : X → X) (g : Y → Y) (φ : X → E)
    {ψ : Y → E} (hψ : birkhoffIrregularSet g ψ = ∅) :
    birkhoffIrregularSet (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2) =
      birkhoffIrregularSet f φ ×ˢ Set.univ := by
  apply Subset.antisymm
  · refine (birkhoffIrregularSet_prod_add_subset f g φ ψ).trans ?_
    simp [hψ]
  · rintro ⟨x, y⟩ ⟨hx, _⟩
    have hy_not : y ∉ birkhoffIrregularSet g ψ := by simp [hψ]
    obtain ⟨β, hβ⟩ := notMem_birkhoffIrregularSet_iff.mp hy_not
    exact birkhoffIrregularSet_prod_subset_prod_add f g φ ψ β ⟨hx, hβ⟩

/-- When `birkhoffIrregularSet f φ = ∅`, the Birkhoff irregular set of `(x, y) ↦ φ x + ψ y` under
`Prod.map f g` equals `Set.univ ×ˢ birkhoffIrregularSet g ψ`. -/
theorem birkhoffIrregularSet_prod_add_eq_of_left_empty (f : X → X) (g : Y → Y) {φ : X → E}
    (ψ : Y → E) (hφ : birkhoffIrregularSet f φ = ∅) :
    birkhoffIrregularSet (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2) =
      Set.univ ×ˢ birkhoffIrregularSet g ψ := by
  apply Subset.antisymm
  · refine (birkhoffIrregularSet_prod_add_subset f g φ ψ).trans ?_
    simp [hφ]
  · rintro ⟨x, y⟩ ⟨_, hy⟩
    have hx_not : x ∉ birkhoffIrregularSet f φ := by simp [hφ]
    obtain ⟨α, hα⟩ := notMem_birkhoffIrregularSet_iff.mp hx_not
    exact prod_birkhoffIrregularSet_subset_prod_add f g φ ψ α ⟨hα, hy⟩

/-- When both factor Birkhoff irregular sets `birkhoffIrregularSet f φ` and
`birkhoffIrregularSet g ψ` are empty, the Birkhoff irregular set of `(x, y) ↦ φ x + ψ y` under
`Prod.map f g` is empty. -/
theorem birkhoffIrregularSet_prod_add_eq_empty {f : X → X} {g : Y → Y} {φ : X → E} {ψ : Y → E}
    (hφ : birkhoffIrregularSet f φ = ∅) (hψ : birkhoffIrregularSet g ψ = ∅) :
    birkhoffIrregularSet (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2) = ∅ := by
  rw [birkhoffIrregularSet_prod_add_eq_of_right_empty f g φ hψ, hφ, empty_prod]

/-- If `birkhoffIrregularSet f φ` is nonempty and `y ∈ birkhoffLevelSet g ψ β`, then the Birkhoff
irregular set of `(x, y) ↦ φ x + ψ y` under `Prod.map f g` is nonempty. -/
theorem birkhoffIrregularSet_prod_add_nonempty_of_left {f : X → X} {g : Y → Y} {φ : X → E}
    {ψ : Y → E} (hφ : (birkhoffIrregularSet f φ).Nonempty) {y : Y} {β : E}
    (hy : y ∈ birkhoffLevelSet g ψ β) :
    (birkhoffIrregularSet (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2)).Nonempty := by
  rcases hφ with ⟨x, hx⟩
  exact ⟨(x, y), birkhoffIrregularSet_prod_subset_prod_add f g φ ψ β ⟨hx, hy⟩⟩

/-- If `x ∈ birkhoffLevelSet f φ α` and `birkhoffIrregularSet g ψ` is nonempty, then the Birkhoff
irregular set of `(x, y) ↦ φ x + ψ y` under `Prod.map f g` is nonempty. -/
theorem birkhoffIrregularSet_prod_add_nonempty_of_right {f : X → X} {g : Y → Y} {φ : X → E}
    {ψ : Y → E} {x : X} {α : E} (hx : x ∈ birkhoffLevelSet f φ α)
    (hψ : (birkhoffIrregularSet g ψ).Nonempty) :
    (birkhoffIrregularSet (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2)).Nonempty := by
  rcases hψ with ⟨y, hy⟩
  exact ⟨(x, y), prod_birkhoffIrregularSet_subset_prod_add f g φ ψ α ⟨hx, hy⟩⟩

end ProductAdditive

section SymbolicShiftWitnesses

private def fouradicLevel : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n + 1 < 4 then 0 else fouradicLevel ((n + 1) / 4) + 1

private lemma fouradicLevel_eq {n k : ℕ} (hlo : 4 ^ k ≤ n) (hhi : n < 4 ^ (k + 1)) :
    fouradicLevel n = k := by
  induction k generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [pow_zero, zero_add, pow_one] at hlo hhi
    simp [fouradicLevel, hhi]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hge4 : ¬ m + 1 < 4 := by
      have h4 : 4 ≤ 4 ^ (k + 1) := by
        calc
          4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [fouradicLevel, ite_eq_right hge4]
    have hdiv_lo : 4 ^ k ≤ (m + 1) / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      simpa [pow_succ] using hlo
    have hdiv_hi : (m + 1) / 4 < 4 ^ (k + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hhi
    rw [ih hdiv_lo hdiv_hi]

private def fouradicBlockSeq (n : ℕ) : Bool :=
  fouradicLevel (n + 1) % 2 == 1

private lemma oneSidedShift_iterate_apply {α : Type*} (k : ℕ) (x : ℕ → α) (n : ℕ) :
    (fun (s : ℕ → α) (m : ℕ) ↦ s (m + 1))^[k] x n = x (n + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    exact congrArg x (Nat.add_assoc n k 1)

private lemma birkhoffSum_fouradicBlockSeq_even (m : ℕ) :
    (3 * 4 ^ (2 * m + 1) : ℝ) ≤
      birkhoffSum (fun (s : ℕ → Bool) (k : ℕ) ↦ s (k + 1))
        (fun s ↦ if s 0 then (1 : ℝ) else 0) (4 ^ (2 * m + 2) - 1) fouradicBlockSeq := by
  have hsub : Finset.Ico (4 ^ (2 * m + 1) - 1) (4 ^ (2 * m + 2) - 1) ⊆
      Finset.range (4 ^ (2 * m + 2) - 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hnonneg : ∀ j ∈ Finset.range (4 ^ (2 * m + 2) - 1),
      (0 : ℝ) ≤ (if ((fun (s : ℕ → Bool) (k : ℕ) ↦ s (k + 1))^[j] fouradicBlockSeq) 0
        then (1 : ℝ) else 0) := fun j _ ↦ by split_ifs <;> norm_num
  have hpow1 : 1 ≤ 4 ^ (2 * m + 1) := Nat.one_le_pow _ _ (by norm_num)
  calc
    (3 * 4 ^ (2 * m + 1) : ℝ) =
        ∑ _j ∈ Finset.Ico (4 ^ (2 * m + 1) - 1) (4 ^ (2 * m + 2) - 1), (1 : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hlen : (4 ^ (2 * m + 2) - 1) - (4 ^ (2 * m + 1) - 1) = 3 * 4 ^ (2 * m + 1) := by
        have hmul : 4 ^ (2 * m + 2) = 4 * 4 ^ (2 * m + 1) := by
          rw [pow_succ, mul_comm]
        omega
      rw [hlen]
      push_cast
      ring
    _ = ∑ j ∈ Finset.Ico (4 ^ (2 * m + 1) - 1) (4 ^ (2 * m + 2) - 1),
          (if ((fun (s : ℕ → Bool) (k : ℕ) ↦ s (k + 1))^[j] fouradicBlockSeq) 0
            then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [oneSidedShift_iterate_apply, zero_add]
      rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
      have hj1_lo : 4 ^ (2 * m + 1) ≤ j + 1 := by omega
      have hj1_hi : j + 1 < 4 ^ (2 * m + 2) := by omega
      have hlog : fouradicLevel (j + 1) = 2 * m + 1 := fouradicLevel_eq hj1_lo hj1_hi
      have hd : fouradicBlockSeq j = true := by
        simp [fouradicBlockSeq, hlog, Nat.add_mod]
      simp [hd]
    _ ≤ birkhoffSum (fun (s : ℕ → Bool) (k : ℕ) ↦ s (k + 1))
          (fun s ↦ if s 0 then (1 : ℝ) else 0) (4 ^ (2 * m + 2) - 1) fouradicBlockSeq :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hnonneg j hj

private lemma birkhoffSum_fouradicBlockSeq_odd (m : ℕ) :
    birkhoffSum (fun (s : ℕ → Bool) (k : ℕ) ↦ s (k + 1))
      (fun s ↦ if s 0 then (1 : ℝ) else 0) (4 ^ (2 * m + 3) - 1) fouradicBlockSeq ≤
        (4 ^ (2 * m + 2) - 1 : ℝ) := by
  have hsplit : Finset.range (4 ^ (2 * m + 3) - 1) =
      Finset.range (4 ^ (2 * m + 2) - 1) ∪
        Finset.Ico (4 ^ (2 * m + 2) - 1) (4 ^ (2 * m + 3) - 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    have hle : 4 ^ (2 * m + 2) ≤ 4 ^ (2 * m + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdisj : Disjoint (Finset.range (4 ^ (2 * m + 2) - 1))
      (Finset.Ico (4 ^ (2 * m + 2) - 1) (4 ^ (2 * m + 3) - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := Finset.mem_range.mp hj1
    have h2 := (Finset.mem_Ico.mp hj2).1
    omega
  rw [birkhoffSum, hsplit, Finset.sum_union hdisj]
  have hzero : ∑ j ∈ Finset.Ico (4 ^ (2 * m + 2) - 1) (4 ^ (2 * m + 3) - 1),
      (if ((fun (s : ℕ → Bool) (k : ℕ) ↦ s (k + 1))^[j] fouradicBlockSeq) 0
        then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [oneSidedShift_iterate_apply, zero_add]
    rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
    have hpow1 : 1 ≤ 4 ^ (2 * m + 2) := Nat.one_le_pow _ _ (by norm_num)
    have hj1_lo : 4 ^ (2 * m + 2) ≤ j + 1 := by omega
    have hj1_hi : j + 1 < 4 ^ (2 * m + 3) := by omega
    have hlog : fouradicLevel (j + 1) = 2 * m + 2 := fouradicLevel_eq hj1_lo hj1_hi
    have hd : fouradicBlockSeq j = false := by
      simp [fouradicBlockSeq, hlog]
    simp [hd]
  rw [hzero, add_zero]
  have hpow1 : 1 ≤ 4 ^ (2 * m + 2) := Nat.one_le_pow _ _ (by norm_num)
  calc
    ∑ j ∈ Finset.range (4 ^ (2 * m + 2) - 1),
        (if ((fun (s : ℕ → Bool) (k : ℕ) ↦ s (k + 1))^[j] fouradicBlockSeq) 0
          then (1 : ℝ) else 0) ≤
        ∑ _j ∈ Finset.range (4 ^ (2 * m + 2) - 1), (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> norm_num
    _ = (4 ^ (2 * m + 2) - 1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_sub hpow1,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Non-vacuity witness for `birkhoffIrregularSet`: under the one-sided full shift on `ℕ → Bool`
and the initial-coordinate indicator potential `x ↦ if x 0 then 1 else 0`, there exists a sequence
whose Birkhoff averages oscillate and fail to converge to any real limit. -/
theorem exists_mem_birkhoffIrregularSet_shift_bool :
    ∃ s : ℕ → Bool,
      s ∈ birkhoffIrregularSet (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1))
        (fun x ↦ if x 0 then (1 : ℝ) else 0) := by
  let T : (ℕ → Bool) → (ℕ → Bool) := fun x k ↦ x (k + 1)
  let φ : (ℕ → Bool) → ℝ := fun x ↦ if x 0 then 1 else 0
  have heven : ∀ m : ℕ,
      (3 / 4 : ℝ) ≤ birkhoffAverage ℝ T φ (4 ^ (2 * m + 2) - 1) fouradicBlockSeq := fun m ↦ by
    have hpow16 : 16 ≤ 4 ^ (2 * m + 2) := by
      calc
        16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ (2 * m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hn_pos : (0 : ℝ) < ((4 ^ (2 * m + 2) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 4 ^ (2 * m + 2) - 1)
    rw [birkhoffAverage, smul_eq_mul, le_inv_mul_iff₀ hn_pos]
    have hcast : ((4 ^ (2 * m + 2) - 1 : ℕ) : ℝ) = (4 : ℝ) ^ (2 * m + 2) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hle : ((4 ^ (2 * m + 2) - 1 : ℕ) : ℝ) * (3 / 4) ≤ 3 * (4 : ℝ) ^ (2 * m + 1) := by
      rw [hcast, pow_add, pow_add]
      linarith
    exact hle.trans (birkhoffSum_fouradicBlockSeq_even m)
  have hodd : ∀ m : ℕ, birkhoffAverage ℝ T φ (4 ^ (2 * m + 3) - 1) fouradicBlockSeq ≤ 1 / 4 :=
    fun m ↦ by
      have hpow64 : 64 ≤ 4 ^ (2 * m + 3) := by
        calc
          64 = 4 ^ 3 := by norm_num
          _ ≤ 4 ^ (2 * m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hn_pos : (0 : ℝ) < ((4 ^ (2 * m + 3) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 4 ^ (2 * m + 3) - 1)
      rw [birkhoffAverage, smul_eq_mul, inv_mul_le_iff₀ hn_pos]
      have hcast : ((4 ^ (2 * m + 3) - 1 : ℕ) : ℝ) = (4 : ℝ) ^ (2 * m + 3) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      refine (birkhoffSum_fouradicBlockSeq_odd m).trans ?_
      rw [hcast, pow_add, pow_add]
      linarith
  have hsub_odd : Tendsto (fun m : ℕ ↦ 4 ^ (2 * m + 3) - 1) atTop atTop :=
    tendsto_atTop_mono
      (fun m ↦ by
        dsimp only [id_eq]
        have := (Nat.lt_pow_self (a := 4) (n := 2 * m + 3) (by norm_num)).le
        omega)
      tendsto_id
  have hsub_even : Tendsto (fun m : ℕ ↦ 4 ^ (2 * m + 2) - 1) atTop atTop :=
    tendsto_atTop_mono
      (fun m ↦ by
        dsimp only [id_eq]
        have := (Nat.lt_pow_self (a := 4) (n := 2 * m + 2) (by norm_num)).le
        omega)
      tendsto_id
  exact ⟨fouradicBlockSeq, mem_birkhoffIrregularSet_of_subseq_le_ge hsub_odd hsub_even
    (by norm_num : (1 / 4 : ℝ) < 3 / 4) (Eventually.of_forall hodd) (Eventually.of_forall heven)⟩

/-- Non-tautology witness for `birkhoffIrregularSet`: under the one-sided full shift on `ℕ → Bool`,
the constant `false` sequence does not belong to the Birkhoff irregular set of
`x ↦ if x 0 then 1 else 0`. -/
theorem notMem_birkhoffIrregularSet_const_false :
    (fun _ : ℕ ↦ false) ∉ birkhoffIrregularSet (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1))
      (fun x ↦ if x 0 then (1 : ℝ) else 0) := by
  have hfix : IsFixedPt (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) (fun _ : ℕ ↦ false) := rfl
  exact hfix.notMem_birkhoffIrregularSet (fun x ↦ if x 0 then (1 : ℝ) else 0)

end SymbolicShiftWitnesses
