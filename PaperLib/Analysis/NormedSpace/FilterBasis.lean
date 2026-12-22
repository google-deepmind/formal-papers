module

public import PaperLib.Order.Filter.Analytic
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal

import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Filter Bases, Partial Sum Projections, and Analytic Automatic Continuity

This module develops filter bases (`NormedSpace.IsFilterBasis`) in topological modules and Banach
spaces. A sequence `u : ℕ → X` is an `F`-basis for `F : Filter ℕ` if every `x : X` admits a unique
scalar sequence `a : ℕ → 𝕜` whose partial sums `∑ k ∈ Finset.range (n + 1), a k • u k` converge
to `x` along `F`.

When addition and scalar multiplication are continuous, uniqueness yields linear coordinate forms
`IsFilterBasis.coordLinear` and partial sum maps `IsFilterBasis.partialSumLinear`. When `F` is free
(`F.IsFree`), `(u, coordLinear)` is algebraically biorthogonal, forcing linear independence,
injectivity, non-vanishing, infinite dimensionality over division rings, dense linear span, and
separability over separable scalar rings. Given continuous coordinate functionals, we build dual
functionals `IsFilterBasis.coordCLM`, idempotent projections `IsFilterBasis.partialSumCLM` and
`IsFilterBasis.remainderCLM`, Markushevich basis bridges, and sharp norm comparisons. We connect
`IsFilterBasis` to `SchauderBasis`, prove `tendsto_partialSumCLM_atTop_of_bddAbove`, prove the
de Rancourt–Kania–Swaczyna automatic continuity theorem (`continuous_coordLinear_of_isAnalytic`),
and supply positive and negative examples on `ℓ²(ℕ, ℝ)` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `NormedSpace.IsFilterBasis`, `NormedSpace.isFilterBasis_def`, `NormedSpace.isFilterBasis_iff`,
  `NormedSpace.IsFilterBasis.coordFun`, `NormedSpace.IsFilterBasis.coordFun_tendsto`,
  `NormedSpace.IsFilterBasis.coordFun_unique`, `NormedSpace.IsFilterBasis.coordFun_add`,
  `NormedSpace.IsFilterBasis.coordFun_smul`, `NormedSpace.IsFilterBasis.coordLinear`,
  `NormedSpace.IsFilterBasis.partialSumLinear`,
  `NormedSpace.IsFilterBasis.tendsto_partialSumLinear`.
- `NormedSpace.IsFilterBasis.coordLinear_basis`, `NormedSpace.IsFilterBasis.linearIndependent`,
  `NormedSpace.IsFilterBasis.injective`, `NormedSpace.IsFilterBasis.ne_zero`,
  `NormedSpace.IsFilterBasis.not_finiteDimensional`, `NormedSpace.IsFilterBasis.dense_span`,
  `NormedSpace.IsFilterBasis.separableSpace`.
- `NormedSpace.IsFilterBasis.coordCLM`, `NormedSpace.IsFilterBasis.partialSumCLM`,
  `NormedSpace.IsFilterBasis.remainderCLM`, `NormedSpace.IsFilterBasis.tendsto_remainderCLM`,
  `NormedSpace.IsFilterBasis.isBiorthogonal_coordCLM`,
  `NormedSpace.IsFilterBasis.isMinimalFamily_of_isFilterBasis`,
  `NormedSpace.IsFilterBasis.isMarkushevichBasis_coordCLM`,
  `NormedSpace.IsFilterBasis.isIdempotentElem_partialSumCLM`,
  `NormedSpace.IsFilterBasis.isIdempotentElem_remainderCLM`,
  `NormedSpace.IsFilterBasis.range_partialSumCLM_eq_span`,
  `NormedSpace.IsFilterBasis.finiteDimensional_range_partialSumCLM`,
  `NormedSpace.IsFilterBasis.finrank_range_partialSumCLM`,
  `NormedSpace.IsFilterBasis.one_le_norm_partialSumCLM`,
  `NormedSpace.IsFilterBasis.one_le_norm_remainderCLM`,
  `NormedSpace.IsFilterBasis.norm_remainderCLM_le_norm_partialSumCLM_add_one`,
  `NormedSpace.IsFilterBasis.norm_partialSumCLM_le_norm_remainderCLM_add_one`,
  `NormedSpace.IsFilterBasis.norm_remainderCLM_le_two_mul_norm_partialSumCLM`,
  `NormedSpace.IsFilterBasis.norm_partialSumCLM_le_two_mul_norm_remainderCLM`.
- `SchauderBasis.isFilterBasis`,
  `NormedSpace.IsFilterBasis.tendsto_partialSumCLM_atTop_of_bddAbove`,
  `NormedSpace.IsFilterBasis.toSchauderBasis_of_bddAbove`,
  `NormedSpace.IsFilterBasis.continuous_coordLinear_of_isAnalytic`,
  `NormedSpace.exists_isFilterBasis_atTop_lp_two`,
  `NormedSpace.not_isFilterBasis_euclideanSpace_fin_two`, `NormedSpace.not_isFilterBasis_const`.

## References

* V. Kadets, M. Manskova, *Norms of partial sums operators for a basis with respect to a
  filter*, arXiv:2509.20002 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace NormedSpace

/-! ### Definition and algebraic linearity -/

section BasicDefs
variable {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]

/-- A sequence `u : ℕ → X` is an *`F`-basis* (`IsFilterBasis F u`) for a filter `F : Filter ℕ`
if every `x : X` admits a unique scalar sequence `a : ℕ → 𝕜` whose finite partial sums
`∑ k ∈ Finset.range (n + 1), a k • u k` converge to `x` along `F`. -/
@[expose]
def IsFilterBasis (F : Filter ℕ) (u : ℕ → X) : Prop :=
  ∀ x : X, ∃! a : ℕ → 𝕜,
    Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), a k • u k) F (𝓝 x)

/-- Definitional unfolding of `IsFilterBasis`. -/
lemma isFilterBasis_def (F : Filter ℕ) (u : ℕ → X) :
    IsFilterBasis (𝕜 := 𝕜) F u =
      (∀ x : X, ∃! a : ℕ → 𝕜,
        Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), a k • u k) F (𝓝 x)) := rfl

/-- Logical equivalence unfolding `IsFilterBasis`. -/
lemma isFilterBasis_iff {F : Filter ℕ} {u : ℕ → X} :
    IsFilterBasis (𝕜 := 𝕜) F u ↔
      ∀ x : X, ∃! a : ℕ → 𝕜,
        Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), a k • u k) F (𝓝 x) := Iff.rfl

namespace IsFilterBasis
variable {F : Filter ℕ} {u : ℕ → X}

/-- The unique coefficient sequence `a : ℕ → 𝕜` expanding `x : X` along an `F`-basis `u`. -/
@[expose]
noncomputable def coordFun (hu : IsFilterBasis (𝕜 := 𝕜) F u) (x : X) : ℕ → 𝕜 :=
  Classical.choose (hu x).exists

/-- The partial sums of `hu.coordFun x` converge to `x` along `F`. -/
lemma coordFun_tendsto (hu : IsFilterBasis (𝕜 := 𝕜) F u) (x : X) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), hu.coordFun x k • u k) F (𝓝 x) :=
  Classical.choose_spec (hu x).exists

/-- Any scalar sequence whose partial sums converge to `x` along `F` equals `hu.coordFun x`. -/
lemma coordFun_unique (hu : IsFilterBasis (𝕜 := 𝕜) F u) {x : X} {a : ℕ → 𝕜}
    (ha : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), a k • u k) F (𝓝 x)) :
    a = hu.coordFun x := (hu x).unique ha (hu.coordFun_tendsto x)

/-- Under continuous addition, `hu.coordFun` is additive. -/
lemma coordFun_add [ContinuousAdd X] (hu : IsFilterBasis (𝕜 := 𝕜) F u) (x y : X) :
    hu.coordFun (x + y) = hu.coordFun x + hu.coordFun y := by
  refine (hu.coordFun_unique ?_).symm
  have hsum : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (hu.coordFun x k + hu.coordFun y k) • u k) =
      fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), hu.coordFun x k • u k) +
        ∑ k ∈ Finset.range (n + 1), hu.coordFun y k • u k := by
    ext n; simp only [add_smul, Finset.sum_add_distrib]
  simpa only [Pi.add_apply, hsum] using (hu.coordFun_tendsto x).add (hu.coordFun_tendsto y)

/-- Under continuous constant scalar multiplication, `hu.coordFun` is `𝕜`-homogeneous. -/
lemma coordFun_smul [ContinuousConstSMul 𝕜 X] (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (c : 𝕜) (x : X) : hu.coordFun (c • x) = c • hu.coordFun x := by
  refine (hu.coordFun_unique ?_).symm
  have hsum : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (c * hu.coordFun x k) • u k) =
      fun n : ℕ ↦ c • ∑ k ∈ Finset.range (n + 1), hu.coordFun x k • u k := by
    ext n; simp only [mul_smul, Finset.smul_sum]
  simpa only [Pi.smul_apply, smul_eq_mul, hsum] using (hu.coordFun_tendsto x).const_smul c

section LinearMaps
variable [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]

/-- The `k`-th coordinate linear functional `X →ₗ[𝕜] 𝕜` of an `F`-basis. -/
@[expose]
noncomputable def coordLinear (hu : IsFilterBasis (𝕜 := 𝕜) F u) (k : ℕ) : X →ₗ[𝕜] 𝕜 where
  toFun x := hu.coordFun x k
  map_add' x y := congrFun (hu.coordFun_add x y) k
  map_smul' c x := congrFun (hu.coordFun_smul c x) k

@[simp] lemma coordLinear_apply (hu : IsFilterBasis (𝕜 := 𝕜) F u) (k : ℕ) (x : X) :
    hu.coordLinear k x = hu.coordFun x k := rfl

/-- The `n`-th partial sum linear operator
`x ↦ ∑ k ∈ Finset.range (n + 1), hu.coordLinear k x • u k`. -/
@[expose]
noncomputable def partialSumLinear (hu : IsFilterBasis (𝕜 := 𝕜) F u) (n : ℕ) : X →ₗ[𝕜] X where
  toFun x := ∑ k ∈ Finset.range (n + 1), hu.coordLinear k x • u k
  map_add' x y := by simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] lemma partialSumLinear_apply (hu : IsFilterBasis (𝕜 := 𝕜) F u) (n : ℕ) (x : X) :
    hu.partialSumLinear n x = ∑ k ∈ Finset.range (n + 1), hu.coordLinear k x • u k := rfl

/-- The partial sum operators `hu.partialSumLinear n x` converge to `x` along `F`. -/
theorem tendsto_partialSumLinear (hu : IsFilterBasis (𝕜 := 𝕜) F u) (x : X) :
    Filter.Tendsto (fun n : ℕ ↦ hu.partialSumLinear n x) F (𝓝 x) := hu.coordFun_tendsto x

end LinearMaps

/-! ### Structural properties for free filters -/

/-- For a free filter `F`, `(hu.coordLinear, u)` is biorthogonal:
`hu.coordLinear k (u j) = δ_{kj}`. -/
theorem coordLinear_basis [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree) (k j : ℕ) :
    hu.coordLinear k (u j) = if k = j then 1 else 0 := by
  let a : ℕ → 𝕜 := Pi.single j (1 : 𝕜)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ∑ i ∈ Finset.range (n + 1), a i • u i = u j := by
    refine Filter.eventually_atTop.mpr ⟨j, fun n hn ↦ ?_⟩
    have hj : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hsingle : ∀ i ∈ Finset.range (n + 1), a i • u i = if i = j then u j else 0 := fun i _ ↦ by
      by_cases hi : i = j <;> simp [a, hi]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq', ite_eq_left hj]
  have ht : Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), a i • u i) F (𝓝 (u j)) :=
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).mono_left hF.le_atTop
  simpa [a, Pi.single_apply] using congrFun (hu.coordFun_unique ht).symm k

/-- Every `F`-basis for a free filter `F` is `𝕜`-linearly independent. -/
theorem linearIndependent [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree) : LinearIndependent 𝕜 u := by
  refine linearIndependent_iff.mpr fun l hl ↦ l.ext fun k ↦ ?_
  have hk := congrArg (hu.coordLinear k) hl
  rw [map_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hk
  have hsum : ∑ j ∈ l.support, hu.coordLinear k (l j • u j) =
      ∑ j ∈ l.support, if k = j then l j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul, hu.coordLinear_basis hF, mul_ite, mul_one, mul_zero]
  rw [hsum, Finset.sum_ite_eq] at hk
  by_cases hmem : k ∈ l.support
  · simpa [hmem] using hk
  · exact Finsupp.notMem_support_iff.mp hmem

/-- Over a nontrivial ring, every `F`-basis for a free filter `F` is injective. -/
theorem injective [Nontrivial 𝕜] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree) : Function.Injective u :=
  (hu.linearIndependent hF).injective

/-- Over a nontrivial ring, every term of an `F`-basis for a free filter `F` is nonzero. -/
theorem ne_zero [Nontrivial 𝕜] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree) (n : ℕ) : u n ≠ 0 :=
  (hu.linearIndependent hF).ne_zero n

/-- The linear span of an `F`-basis for a free filter `F` is dense in `X`. -/
theorem dense_span (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree) :
    Dense (Submodule.span 𝕜 (Set.range u) : Set X) := by
  have : F.NeBot := hF.neBot
  intro x
  refine mem_closure_of_tendsto (hu.coordFun_tendsto x) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [SetLike.mem_coe]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- Over a separable topological ring (in particular any `RCLike` field), any topological module
admitting a free-filter basis is separable. -/
theorem separableSpace [TopologicalSpace 𝕜] [TopologicalSpace.SeparableSpace 𝕜]
    [ContinuousAdd X] [ContinuousSMul 𝕜 X] (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree) :
    TopologicalSpace.SeparableSpace X := by
  let f : ∀ N : ℕ, (Fin N → 𝕜) → X := fun N c ↦ ∑ i : Fin N, c i • u i
  have hf_cont : ∀ N : ℕ, Continuous (f N) := fun N ↦
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const
  choose D hDc hDd using fun N : ℕ ↦ TopologicalSpace.exists_countable_dense (Fin N → 𝕜)
  let S : Set X := ⋃ N : ℕ, f N '' D N
  have hS_dense : Dense S := by
    have hspan_sub : (Submodule.span 𝕜 (Set.range u) : Set X) ⊆ closure S := by
      intro x hx
      rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hx
      obtain ⟨c, rfl⟩ := hx
      let N : ℕ := c.support.sup id + 1
      have hsub : c.support ⊆ Finset.range N := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
      have heq : c.sum (fun i a ↦ a • u i) = f N (fun i : Fin N ↦ c i) := by
        rw [Finsupp.sum, Finset.sum_subset hsub fun k _ hk ↦ by
          simp [Finsupp.notMem_support_iff.mp hk], ← Fin.sum_univ_eq_sum_range]
      rw [heq]
      exact closure_mono (Set.subset_iUnion (fun M ↦ f M '' D M) N)
        (image_closure_subset_closure_image (hf_cont N)
          ⟨fun i : Fin N ↦ c i, (hDd N).closure_eq ▸ trivial, rfl⟩)
    rw [dense_iff_closure_eq]
    exact Set.Subset.antisymm (Set.subset_univ _)
      ((hu.dense_span hF).closure_eq ▸ closure_minimal hspan_sub isClosed_closure)
  exact ⟨⟨S, Set.countable_iUnion fun N ↦ (hDc N).image (f N), hS_dense⟩⟩

end IsFilterBasis
end BasicDefs

/-- Over a division ring, no finite-dimensional topological vector space admits a free-filter
basis. -/
theorem IsFilterBasis.not_finiteDimensional {𝕜 X : Type*} [DivisionRing 𝕜] [TopologicalSpace X]
    [AddCommGroup X] [Module 𝕜 X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {F : Filter ℕ} {u : ℕ → X} (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree) :
    ¬ FiniteDimensional 𝕜 X := by
  intro hfin
  have hle := ((hu.linearIndependent hF).comp (Fin.val : Fin (Module.finrank 𝕜 X + 1) → ℕ)
    Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-! ### Continuous coordinate functionals and partial sum projections -/

namespace IsFilterBasis

section GeneralCLM
variable {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [TopologicalSpace X]
  [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
  {F : Filter ℕ} {u : ℕ → X}

/-- The `k`-th continuous coordinate functional `StrongDual 𝕜 X` when `hu.coordLinear k` is
continuous. -/
@[expose]
noncomputable def coordCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (k : ℕ) : StrongDual 𝕜 X :=
  ⟨hu.coordLinear k, hcont k⟩

@[simp] lemma coordCLM_apply (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (k : ℕ) (x : X) :
    hu.coordCLM hcont k x = hu.coordLinear k x := rfl

/-- The `n`-th continuous partial sum projection `S n : X →L[𝕜] X`. -/
@[expose]
noncomputable def partialSumCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) : X →L[𝕜] X where
  toLinearMap := hu.partialSumLinear n
  cont := by
    change Continuous fun x ↦ ∑ k ∈ Finset.range (n + 1), hu.coordLinear k x • u k
    exact continuous_finsetSum (Finset.range (n + 1)) fun k _ ↦ (hcont k).smul continuous_const

@[simp] lemma partialSumCLM_apply (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) (x : X) :
    hu.partialSumCLM hcont n x = ∑ k ∈ Finset.range (n + 1), hu.coordCLM hcont k x • u k := rfl

/-- The `n`-th continuous remainder projection `R n = id - S n`. -/
@[expose]
noncomputable def remainderCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) : X →L[𝕜] X :=
  ContinuousLinearMap.id 𝕜 X - hu.partialSumCLM hcont n

@[simp] lemma remainderCLM_apply (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) (x : X) :
    hu.remainderCLM hcont n x = x - hu.partialSumCLM hcont n x := rfl

/-- The remainder projections `hu.remainderCLM hcont n x` converge to `0` along `F`. -/
theorem tendsto_remainderCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (x : X) :
    Filter.Tendsto (fun n : ℕ ↦ hu.remainderCLM hcont n x) F (𝓝 0) := by
  change Filter.Tendsto (fun n : ℕ ↦ x - hu.partialSumLinear n x) F (𝓝 0)
  simpa only [sub_self] using (tendsto_const_nhds (x := x)).sub (hu.tendsto_partialSumLinear x)

/-- Composition of partial sum projections satisfies `S n (S m x) = S (min n m) x`. -/
theorem partialSumCLM_comp_partialSumCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n m : ℕ) (x : X) :
    hu.partialSumCLM hcont n (hu.partialSumCLM hcont m x) =
      hu.partialSumCLM hcont (min n m) x := by
  simp only [partialSumCLM_apply, coordCLM_apply, map_sum, map_smul, hu.coordLinear_basis hF,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_range]
  have hcongr : ∀ k ∈ Finset.range (m + 1),
      hu.coordLinear k x • (if k < n + 1 then u k else 0) =
        if k < n + 1 then hu.coordLinear k x • u k else 0 := fun k _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Each partial sum projection `hu.partialSumCLM hcont n` is idempotent. -/
theorem isIdempotentElem_partialSumCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    IsIdempotentElem (hu.partialSumCLM hcont n) := by
  rw [IsIdempotentElem]; ext x
  change hu.partialSumCLM hcont n (hu.partialSumCLM hcont n x) = hu.partialSumCLM hcont n x
  rw [hu.partialSumCLM_comp_partialSumCLM hF hcont n n x, min_self]

/-- Each remainder projection `hu.remainderCLM hcont n` is idempotent. -/
theorem isIdempotentElem_remainderCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    IsIdempotentElem (hu.remainderCLM hcont n) := by
  change IsIdempotentElem (1 - hu.partialSumCLM hcont n)
  exact (hu.isIdempotentElem_partialSumCLM hF hcont n).one_sub

/-- The range of `hu.partialSumCLM hcont n` equals the linear span of `{u 0, ..., u n}`. -/
theorem range_partialSumCLM_eq_span (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    LinearMap.range (hu.partialSumCLM hcont n : X →ₗ[𝕜] X) =
      Submodule.span 𝕜 (u '' (Finset.range (n + 1) : Set ℕ)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, partialSumCLM_apply]
    exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨u k, ?_⟩
    rw [ContinuousLinearMap.coe_coe, partialSumCLM_apply]
    simp only [coordCLM_apply, hu.coordLinear_basis hF, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_coe.mp hk)]

end GeneralCLM

section DivisionRingRange

variable {𝕜 X : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜] [TopologicalSpace X]
  [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
  {F : Filter ℕ} {u : ℕ → X}

/-- Over a division ring, the range of `hu.partialSumCLM hcont n` is finite-dimensional. -/
theorem finiteDimensional_range_partialSumCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    FiniteDimensional 𝕜 (LinearMap.range (hu.partialSumCLM hcont n : X →ₗ[𝕜] X)) := by
  rw [hu.range_partialSumCLM_eq_span hF hcont n]
  exact FiniteDimensional.span_of_finite 𝕜 ((Finset.range (n + 1)).finite_toSet.image u)

/-- Over a division ring, the range of `hu.partialSumCLM hcont n` has dimension `n + 1`. -/
theorem finrank_range_partialSumCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    Module.finrank 𝕜 (LinearMap.range (hu.partialSumCLM hcont n : X →ₗ[𝕜] X)) = n + 1 := by
  rw [hu.range_partialSumCLM_eq_span hF hcont n, Set.image_eq_range, finrank_span_eq_card]
  · simp
  · exact (hu.linearIndependent hF).comp (fun i : (Finset.range (n + 1) : Set ℕ) ↦ i.val)
      Subtype.val_injective

end DivisionRingRange

section BiorthogonalBridges

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ} {u : ℕ → X}

/-- For a free-filter basis with continuous coordinate functionals, `(u, hu.coordCLM hcont)` is a
continuous biorthogonal system. -/
theorem isBiorthogonal_coordCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    NormedSpace.IsBiorthogonal u (hu.coordCLM hcont) :=
  isBiorthogonal_iff.mpr
    ⟨fun i ↦ by simp [hu.coordLinear_basis hF],
     fun i j hij ↦ by simp [hu.coordLinear_basis hF, hij]⟩

/-- Every free-filter basis with continuous coordinate functionals is a minimal family. -/
theorem isMinimalFamily_of_isFilterBasis (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    NormedSpace.IsMinimalFamily 𝕜 u :=
  (hu.isBiorthogonal_coordCLM hF hcont).isMinimalFamily

end BiorthogonalBridges

section MarkushevichAndNormBounds

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ} {u : ℕ → X}

/-- In a normed space, every free-filter basis with continuous coordinate functionals forms a
Markushevich basis. -/
theorem isMarkushevichBasis_coordCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    NormedSpace.IsMarkushevichBasis u (hu.coordCLM hcont) := by
  have : F.NeBot := hF.neBot
  refine isMarkushevichBasis_iff.mpr
    ⟨hu.isBiorthogonal_coordCLM hF hcont,
     isFundamental_iff.mpr (Submodule.dense_iff_topologicalClosure_eq_top.mp (hu.dense_span hF)),
     isTotalDual_iff.mpr fun v hv ↦ ?_⟩
  have hzero : (fun n : ℕ ↦ hu.partialSumLinear n v) = fun _ ↦ (0 : X) := by
    ext n; rw [partialSumLinear_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hk : hu.coordLinear k v = 0 := hv k
      rw [hk, zero_smul]
  exact tendsto_nhds_unique (hzero ▸ hu.tendsto_partialSumLinear v) tendsto_const_nhds

private lemma one_le_opNorm_of_fixed {T : X →L[𝕜] X} {v : X} (hv : v ≠ 0) (hfix : T v = v) :
    1 ≤ ‖T‖ := by
  have hle : ‖v‖ ≤ ‖T‖ * ‖v‖ := by simpa only [hfix] using T.le_opNorm v
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp (by simpa only [one_mul] using hle)

/-- Every partial sum projection of a free-filter basis has operator norm at least `1`. -/
theorem one_le_norm_partialSumCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    1 ≤ ‖hu.partialSumCLM hcont n‖ := by
  refine one_le_opNorm_of_fixed (hu.ne_zero hF 0) ?_
  simp only [partialSumCLM_apply, coordCLM_apply, hu.coordLinear_basis hF, ite_smul, one_smul,
    zero_smul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos n))]

/-- Every remainder projection of a free-filter basis has operator norm at least `1`. -/
theorem one_le_norm_remainderCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    1 ≤ ‖hu.remainderCLM hcont n‖ := by
  refine one_le_opNorm_of_fixed (hu.ne_zero hF (n + 1)) ?_
  simp only [remainderCLM_apply, partialSumCLM_apply, coordCLM_apply,
    hu.coordLinear_basis hF, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq', ite_eq_right (by simp), sub_zero]

/-- Operator norm bound `‖R n‖ ≤ ‖S n‖ + 1`. -/
theorem norm_remainderCLM_le_norm_partialSumCLM_add_one (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    ‖hu.remainderCLM hcont n‖ ≤ ‖hu.partialSumCLM hcont n‖ + 1 := by
  rw [remainderCLM]
  linarith [norm_sub_le (ContinuousLinearMap.id 𝕜 X) (hu.partialSumCLM hcont n),
    (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id 𝕜 X‖ ≤ 1)]

/-- Operator norm bound `‖S n‖ ≤ ‖R n‖ + 1`. -/
theorem norm_partialSumCLM_le_norm_remainderCLM_add_one (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    ‖hu.partialSumCLM hcont n‖ ≤ ‖hu.remainderCLM hcont n‖ + 1 := by
  have heq : hu.partialSumCLM hcont n = ContinuousLinearMap.id 𝕜 X - hu.remainderCLM hcont n := by
    rw [remainderCLM, sub_sub_cancel]
  rw [heq]
  linarith [norm_sub_le (ContinuousLinearMap.id 𝕜 X) (hu.remainderCLM hcont n),
    (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id 𝕜 X‖ ≤ 1)]

/-- Operator norm comparison `‖R n‖ ≤ 2 * ‖S n‖` for free-filter bases. -/
theorem norm_remainderCLM_le_two_mul_norm_partialSumCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hF : F.IsFree) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    ‖hu.remainderCLM hcont n‖ ≤ 2 * ‖hu.partialSumCLM hcont n‖ :=
  by linarith [hu.norm_remainderCLM_le_norm_partialSumCLM_add_one hcont n,
    hu.one_le_norm_partialSumCLM hF hcont n]

/-- Operator norm comparison `‖S n‖ ≤ 2 * ‖R n‖` for free-filter bases. -/
theorem norm_partialSumCLM_le_two_mul_norm_remainderCLM (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hF : F.IsFree) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    ‖hu.partialSumCLM hcont n‖ ≤ 2 * ‖hu.remainderCLM hcont n‖ :=
  by linarith [hu.norm_partialSumCLM_le_norm_remainderCLM_add_one hcont n,
    hu.one_le_norm_remainderCLM hF hcont n]

end MarkushevichAndNormBounds
end IsFilterBasis
end NormedSpace

/-! ### Schauder basis bridge and pointwise convergence criterion -/

namespace SchauderBasis

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : SchauderBasis 𝕜 X)

/-- Every classical `SchauderBasis` is a `Filter.atTop`-basis. -/
theorem isFilterBasis : NormedSpace.IsFilterBasis (𝕜 := 𝕜) Filter.atTop b := by
  intro x
  refine ⟨fun k ↦ b.coord k x, ?_, fun a ha ↦ ?_⟩
  · exact (Filter.tendsto_add_atTop_iff_nat 1).mpr
      (by simpa [SchauderBasis.proj_apply] using b.tendsto_proj x)
  · ext k
    have happly : Filter.Tendsto
        (fun n : ℕ ↦ b.coord k (∑ i ∈ Finset.range (n + 1), a i • b i)) Filter.atTop
        (𝓝 (b.coord k x)) := (b.coord k).continuous.continuousAt.tendsto.comp ha
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        b.coord k (∑ i ∈ Finset.range (n + 1), a i • b i) = a k :=
      Filter.eventually_atTop.mpr ⟨k, fun n hn ↦
        b.coord_sum a (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩
    exact tendsto_nhds_unique tendsto_const_nhds (happly.congr' hev)

@[simp] theorem coordFun_isFilterBasis (x : X) (k : ℕ) :
    b.isFilterBasis.coordFun x k = b.coord k x :=
  congrFun (b.isFilterBasis.coordFun_unique (x := x) (a := fun i ↦ b.coord i x)
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr
      (by simpa [SchauderBasis.proj_apply] using b.tendsto_proj x))).symm k

/-- The coordinate linear functional of `b.isFilterBasis` equals `(b.coord k : X →ₗ[𝕜] 𝕜)`. -/
theorem coordLinear_isFilterBasis (k : ℕ) :
    b.isFilterBasis.coordLinear k = (b.coord k : X →ₗ[𝕜] 𝕜) := by ext x; simp

/-- Every coordinate linear functional of `b.isFilterBasis` is continuous. -/
theorem continuous_coordLinear_isFilterBasis (k : ℕ) :
    Continuous (b.isFilterBasis.coordLinear k) := by
  have hfn : ⇑(b.isFilterBasis.coordLinear k) = ⇑(b.coord k) := funext fun x ↦ by simp
  rw [hfn]
  exact (b.coord k).continuous

@[simp] theorem coordCLM_isFilterBasis (k : ℕ) :
    b.isFilterBasis.coordCLM b.continuous_coordLinear_isFilterBasis k = b.coord k := by ext x; simp

@[simp] theorem partialSumCLM_isFilterBasis (n : ℕ) :
    b.isFilterBasis.partialSumCLM b.continuous_coordLinear_isFilterBasis n = b.proj (n + 1) := by
  ext x; simp

end SchauderBasis

namespace NormedSpace

namespace IsFilterBasis

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {F : Filter ℕ} {u : ℕ → X}

/-- **Uniform-boundedness convergence criterion**: if a free-filter basis has continuous
coordinate functionals and uniformly bounded partial sum projections, then the partial sums
converge to the identity pointwise along `Filter.atTop`. -/
theorem tendsto_partialSumCLM_atTop_of_bddAbove (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hF : F.IsFree) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k))
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖hu.partialSumCLM hcont n‖)) (x : X) :
    Filter.Tendsto (fun n : ℕ ↦ hu.partialSumCLM hcont n x) Filter.atTop (𝓝 x) := by
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 0
  have hSn_le : ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ ≤ M := fun n ↦
    (hC (Set.mem_range_self n)).trans (le_max_left _ _)
  have hM1_pos : 0 < M + 1 := by have : 0 ≤ M := le_max_right _ _; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp
    ((hu.dense_span hF).closure_eq ▸ Set.mem_univ x) (ε / (M + 1)) (div_pos hε hM1_pos)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
  obtain ⟨c, rfl⟩ := hy_span
  refine ⟨c.support.sup id, fun n hn ↦ ?_⟩
  have hfix : hu.partialSumCLM hcont n (c.sum fun i a ↦ a • u i) = c.sum fun i a ↦ a • u i := by
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n + 1 := Nat.lt_succ_of_le ((Finset.le_sup (f := id) hk).trans hn)
    simp only [map_smul, partialSumCLM_apply, coordCLM_apply, hu.coordLinear_basis hF, ite_smul,
      one_smul, zero_smul]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hk_lt)]
  have hdiff : hu.partialSumCLM hcont n x - x =
      hu.partialSumCLM hcont n (x - c.sum fun i a ↦ a • u i) -
        (x - c.sum fun i a ↦ a • u i) := by rw [map_sub, hfix]; abel
  rw [dist_eq_norm, hdiff]
  calc ‖hu.partialSumCLM hcont n (x - c.sum fun i a ↦ a • u i) -
          (x - c.sum fun i a ↦ a • u i)‖
      ≤ ‖hu.partialSumCLM hcont n (x - c.sum fun i a ↦ a • u i)‖ +
          ‖x - c.sum fun i a ↦ a • u i‖ := norm_sub_le _ _
    _ ≤ (‖hu.partialSumCLM hcont n‖ + 1) * ‖x - c.sum fun i a ↦ a • u i‖ := by
        have hop := (hu.partialSumCLM hcont n).le_opNorm (x - c.sum fun i a ↦ a • u i)
        linarith
    _ ≤ (M + 1) * ‖x - c.sum fun i a ↦ a • u i‖ := by gcongr; exact hSn_le n
    _ < (M + 1) * (ε / (M + 1)) := by gcongr; simpa only [dist_eq_norm] using hy_dist
    _ = ε := mul_div_cancel₀ ε hM1_pos.ne'

/-- Construct a classical `SchauderBasis` from any free-filter basis whose continuous partial sum
projections are uniformly bounded in operator norm. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toSchauderBasis_of_bddAbove (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k))
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖hu.partialSumCLM hcont n‖)) :
    SchauderBasis 𝕜 X where
  basis := u
  coord := hu.coordCLM hcont
  ortho i j := by by_cases hij : i = j <;> simp [hij, hu.coordLinear_basis hF]
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp
      (hu.tendsto_partialSumCLM_atTop_of_bddAbove hF hcont hbdd x)

@[simp] theorem coe_toSchauderBasis_of_bddAbove (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hF : F.IsFree) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k))
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖hu.partialSumCLM hcont n‖)) :
    ⇑(hu.toSchauderBasis_of_bddAbove hF hcont hbdd) = u := rfl

@[simp] theorem toSchauderBasis_of_bddAbove_coord (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hF : F.IsFree) (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k))
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖hu.partialSumCLM hcont n‖)) :
    (hu.toSchauderBasis_of_bddAbove hF hcont hbdd).coord = hu.coordCLM hcont := rfl

end IsFilterBasis
end NormedSpace

/-! ### De Rancourt–Kania–Swaczyna automatic continuity for analytic filters -/

namespace NormedSpace
namespace IsFilterBasis

/-- **De Rancourt–Kania–Swaczyna analytic automatic continuity theorem**: for any free analytic
filter `F` on `ℕ`, every coordinate functional `hu.coordLinear k` of an `F`-basis in a Banach
space over `ℝ` or `ℂ` is automatically continuous. -/
theorem continuous_coordLinear_of_isAnalytic {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {F : Filter ℕ} {u : ℕ → X} (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hF : F.IsFree) (hAn : F.IsAnalytic) :
    ∀ k : ℕ, Continuous (hu.coordLinear k) := by
  have : TopologicalSpace.SeparableSpace X := hu.separableSpace hF
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : PolishSpace X := PolishSpace.mk
  let S : (ℕ → 𝕜) → ℕ → X := fun a n ↦ ∑ k ∈ Finset.range (n + 1), a k • u k
  let E : Set (X × (ℕ → 𝕜)) := {p : X × (ℕ → 𝕜) | Filter.Tendsto (S p.2) F (𝓝 p.1)}
  let C : ℕ → Set ((X × (ℕ → 𝕜)) × (ℕ → Bool)) := fun m ↦ ⋂ n : ℕ,
    {q : (X × (ℕ → 𝕜)) × (ℕ → Bool) | q.2 n = true → dist (S q.1.2 n) q.1.1 ≤ 1 / ((m : ℝ) + 1)}
  have hC_closed : ∀ m : ℕ, IsClosed (C m) := fun m ↦ isClosed_iInter fun n ↦ by
    have hS : Continuous (fun q : (X × (ℕ → 𝕜)) × (ℕ → Bool) ↦ S q.1.2 n) := continuous_finsetSum
      _ fun k _ ↦ (((continuous_apply k).comp continuous_snd).comp continuous_fst).smul
        continuous_const
    have hEq : {q : (X × (ℕ → 𝕜)) × (ℕ → Bool) |
          q.2 n = true → dist (S q.1.2 n) q.1.1 ≤ 1 / ((m : ℝ) + 1)} =
        ((fun q : (X × (ℕ → 𝕜)) × (ℕ → Bool) ↦ q.2 n) ⁻¹' {false}) ∪
          ((fun q : (X × (ℕ → 𝕜)) × (ℕ → Bool) ↦ dist (S q.1.2 n) q.1.1) ⁻¹'
            Set.Iic (1 / ((m : ℝ) + 1))) := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_Iic]; cases q.2 n <;> simp
    rw [hEq]
    exact ((isClosed_discrete {false}).preimage ((continuous_apply n).comp continuous_snd)).union
      (isClosed_Iic.preimage (hS.dist (continuous_fst.comp continuous_fst)))
  let B : ℕ → Set ((X × (ℕ → 𝕜)) × (ℕ → Bool)) := fun m ↦
    ((Set.univ : Set (X × (ℕ → 𝕜))) ×ˢ F.cantorSet) ∩ C m
  have hE_eq : E = ⋂ m : ℕ, Prod.fst '' B m := by
    ext ⟨x, a⟩
    simp only [E, B, C, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_image, Prod.exists,
      exists_and_right, exists_eq_right, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      true_and, Filter.mem_cantorSet_iff]
    refine ⟨fun ht m ↦ ?_, fun hm ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    · have hmem : {n : ℕ | dist (S a n) x ≤ 1 / ((m : ℝ) + 1)} ∈ F :=
        ht (Metric.closedBall_mem_nhds x (by positivity))
      exact ⟨fun n ↦ decide (dist (S a n) x ≤ 1 / ((m : ℝ) + 1)),
        by simpa only [decide_eq_true_eq] using hmem, fun n hn ↦ of_decide_eq_true hn⟩
    · obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hε
      obtain ⟨ω, hωF, hωC⟩ := hm m
      exact Filter.mem_of_superset hωF fun n hn ↦ (hωC n hn).trans_lt hm_lt
  have hE_an : MeasureTheory.AnalyticSet E := by
    rw [hE_eq]
    exact MeasureTheory.AnalyticSet.iInter fun m ↦
      ((isClosed_univ.analyticSet.prod (Filter.isAnalytic_iff.mp hAn)).inter
        (hC_closed m).analyticSet).image_fst
  have hE_sigma : Descriptive.IsProjectiveSigma 1 E := hE_an.isProjectiveSigma_one
  intro k
  refine TauCeti.continuous_of_baireMeasurableSet_preimage_addMonoidHom (hu.coordLinear k)
    fun U hU ↦ ?_
  have hpre : hu.coordLinear k ⁻¹' U =
      Prod.fst '' (E ∩ ((fun p : X × (ℕ → 𝕜) ↦ p.2 k) ⁻¹' U)) := by
    ext x
    simp only [Set.mem_preimage, coordLinear_apply, Set.mem_image,
      Set.mem_inter_iff, Prod.exists, exists_and_right, exists_eq_right, E, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨hu.coordFun x, hu.coordFun_tendsto x, hx⟩,
      fun ⟨a, haE, haU⟩ ↦ hu.coordFun_unique haE ▸ haU⟩
  have hV_an : MeasureTheory.AnalyticSet ((fun p : X × (ℕ → 𝕜) ↦ p.2 k) ⁻¹' U) := by
    have : PolishSpace ((fun p : X × (ℕ → 𝕜) ↦ p.2 k) ⁻¹' U) :=
      (hU.preimage ((continuous_apply k).comp continuous_snd)).polishSpace
    rw [← @Subtype.range_val (X × (ℕ → 𝕜)) ((fun p : X × (ℕ → 𝕜) ↦ p.2 k) ⁻¹' U)]
    exact MeasureTheory.analyticSet_range_of_polishSpace continuous_subtypeVal
  exact (by rw [hpre]; exact (hE_sigma.analyticSet.inter hV_an).image_fst :
    MeasureTheory.AnalyticSet (hu.coordLinear k ⁻¹' U)).baireMeasurableSet

end IsFilterBasis
end NormedSpace

/-! ### Positive and negative examples -/

namespace NormedSpace

/-- Positive example on `ℓ²(ℕ, ℝ)`: the standard orthonormal coordinate sequence forms a
`Filter.atTop`-basis with continuous coordinate functionals and projections of norm `1`. -/
theorem exists_isFilterBasis_atTop_lp_two :
    ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (hu : IsFilterBasis (𝕜 := ℝ) Filter.atTop u)
      (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
      ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = 1 := by
  let u0 := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top
  let b : SchauderBasis ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := u0.toSchauderBasis
  refine ⟨b, b.isFilterBasis, b.continuous_coordLinear_isFilterBasis, fun n ↦ le_antisymm ?_
    (b.isFilterBasis.one_le_norm_partialSumCLM Filter.isFree_atTop
      b.continuous_coordLinear_isFilterBasis n)⟩
  rw [b.partialSumCLM_isFilterBasis n, UnconditionalSchauderBasis.toSchauderBasis_proj]
  exact lp.norm_unconditionalBasis_proj_le ENNReal.ofNat_ne_top (Finset.range (n + 1))

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: no sequence in a finite-dimensional Euclidean
plane is an `F`-basis for any free filter `F`. -/
theorem not_isFilterBasis_euclideanSpace_fin_two (F : Filter ℕ) (hF : F.IsFree)
    (u : ℕ → EuclideanSpace ℝ (Fin 2)) : ¬ IsFilterBasis (𝕜 := ℝ) F u :=
  fun hu ↦ hu.not_finiteDimensional hF inferInstance

/-- Negative witness: over a nontrivial ring, a constant sequence `fun _ ↦ x₀` is never an
`F`-basis for any free filter `F`. -/
theorem not_isFilterBasis_const {𝕜 X : Type*} [Ring 𝕜] [Nontrivial 𝕜] [TopologicalSpace X]
    [AddCommGroup X] [Module 𝕜 X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {F : Filter ℕ} (hF : F.IsFree) (x₀ : X) :
    ¬ IsFilterBasis (𝕜 := 𝕜) F (fun _ : ℕ ↦ x₀) :=
  fun hu ↦ (zero_ne_one : (0 : ℕ) ≠ 1) (hu.injective hF rfl)

end NormedSpace
