module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval

/-!
# Multivariate Wiener–Itô Chaos Subspaces and Orthogonal Projections

This module develops the orthogonal multivariate Wiener–Itô chaos decomposition on `(ι → ℝ, γ^ι)`
(`γ = gaussianReal 0 1`), building on `TauCeti.gaussianHermitePiBasis`:

* Multi-index total degree `ProbabilityTheory.multiIndexDeg` and finite degree shells
  `ProbabilityTheory.multiIndexFiber`.
* Finite-dimensional chaos subspaces `ProbabilityTheory.wienerChaosSubmodule`, their orthogonal
  projections `ProbabilityTheory.wienerChaosProj`, pairwise orthogonality, and zeroth-chaos
  expectation projection.
* Unconditional `L²` Wiener–Itô chaos expansion, Parseval identity, and variance decomposition.

## Main declarations

* `ProbabilityTheory.multiIndexDeg`, `ProbabilityTheory.multiIndexFiber`,
  `ProbabilityTheory.wienerChaosSubmodule`, `ProbabilityTheory.wienerChaosProj`,
  `ProbabilityTheory.wienerChaosProj_apply_eq_sum`,
  `ProbabilityTheory.isOrtho_wienerChaosSubmodule`,
  `ProbabilityTheory.wienerChaosProj_comp_wienerChaosProj`,
  `ProbabilityTheory.norm_wienerChaosProj_sq`, `ProbabilityTheory.wienerChaosProj_zero_apply`,
  `ProbabilityTheory.hasSum_wienerChaosProj`, `ProbabilityTheory.hasSum_norm_wienerChaosProj_sq`,
  `ProbabilityTheory.tsum_norm_wienerChaosProj_sq`,
  `ProbabilityTheory.variance_eq_tsum_norm_wienerChaosProj_succ_sq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### Multivariate Wiener–Itô Chaos Subspaces and Orthogonal Projections -/

section WienerChaos

variable {ι : Type*} [Fintype ι]

/-- Total degree `∑ i, a i` of a multivariate Hermite multi-index `a : ι → ℕ`. -/
def multiIndexDeg (a : ι → ℕ) : ℕ := ∑ i, a i

/-- Definitional evaluation of `multiIndexDeg`. -/
@[simp, grind =]
lemma multiIndexDeg_apply (a : ι → ℕ) : multiIndexDeg a = ∑ i, a i := rfl

/-- The zero multi-index has total degree `0`. -/
lemma multiIndexDeg_zero : multiIndexDeg (0 : ι → ℕ) = 0 := by simp [multiIndexDeg]

/-- A multi-index `a : ι → ℕ` has total degree `0` if and only if `a = 0`. -/
lemma multiIndexDeg_eq_zero_iff {a : ι → ℕ} : multiIndexDeg a = 0 ↔ a = 0 := by
  simp [multiIndexDeg, funext_iff]

/-- Incrementing one coordinate of a multi-index increases its total degree by `1`. -/
lemma multiIndexDeg_update_succ [DecidableEq ι] (b : ι → ℕ) (i : ι) :
    multiIndexDeg (Function.update b i (b i + 1)) = multiIndexDeg b + 1 := by
  rw [multiIndexDeg_apply, multiIndexDeg_apply, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ b (Finset.mem_univ i)]
  omega

variable (ι) in
/-- Finite shell `{a : ι → ℕ | ∑ i, a i = n}` of multi-indices of total degree `n`. -/
def multiIndexFiber (n : ℕ) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : ι ↦ Finset.range (n + 1)).filter (fun a ↦ ∑ i, a i = n)

/-- Membership criterion for the finite degree shell `multiIndexFiber ι n`. -/
@[simp, grind =]
theorem mem_multiIndexFiber_iff {n : ℕ} {a : ι → ℕ} :
    a ∈ multiIndexFiber ι n ↔ ∑ i, a i = n := by
  classical
  simp only [multiIndexFiber, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The degree-`0` multi-index shell consists solely of the zero multi-index. -/
@[simp]
theorem multiIndexFiber_zero : multiIndexFiber ι 0 = {0} := by ext a; simp [funext_iff]

/-- Distinct total-degree shells of multi-indices are disjoint. -/
theorem disjoint_multiIndexFiber {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (multiIndexFiber ι m) (multiIndexFiber ι n) := by
  rw [Finset.disjoint_left]
  intro a hm hn; rw [mem_multiIndexFiber_iff] at hm hn; exact hmn (hm.symm.trans hn)

variable (ι) in
/-- The `n`-th **Wiener–Itô chaos subspace** `wienerChaosSubmodule ι n` of `L²(γ^ι)`. -/
def wienerChaosSubmodule (n : ℕ) : Submodule ℝ (Lp ℝ 2 γ[ι]) :=
  Submodule.span ℝ ((TauCeti.gaussianHermitePiBasis ℝ ι) '' (multiIndexFiber ι n : Set (ι → ℕ)))

/-- Definitional expansion of `wienerChaosSubmodule ι n`. -/
lemma wienerChaosSubmodule_def (n : ℕ) :
    wienerChaosSubmodule ι n = Submodule.span ℝ
      ((TauCeti.gaussianHermitePiBasis ℝ ι) '' (multiIndexFiber ι n : Set (ι → ℕ))) := rfl

/-- Every Wiener–Itô chaos subspace is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalWienerChaosSubmodule (n : ℕ) :
    FiniteDimensional ℝ (wienerChaosSubmodule ι n) :=
  FiniteDimensional.span_of_finite ℝ ((multiIndexFiber ι n).finite_toSet.image _)

/-- Every Wiener–Itô chaos subspace is complete and admits an orthogonal projection. -/
instance instHasOrthogonalProjectionWienerChaosSubmodule (n : ℕ) :
    (wienerChaosSubmodule ι n).HasOrthogonalProjection := by
  have : CompleteSpace (wienerChaosSubmodule ι n) := FiniteDimensional.completeSpace ℝ _
  infer_instance

/-- Every Hermite basis vector `Ψ_a` of total degree `n` belongs to `wienerChaosSubmodule ι n`. -/
theorem gaussianHermitePiBasis_mem_wienerChaosSubmodule {n : ℕ} {a : ι → ℕ}
    (ha : a ∈ multiIndexFiber ι n) :
    TauCeti.gaussianHermitePiBasis ℝ ι a ∈ wienerChaosSubmodule ι n :=
  Submodule.subset_span ⟨a, ha, rfl⟩

variable (ι) in
/-- The `n`-th **Wiener chaos projection** `wienerChaosProj ι n` on `L²(γ^ι)`. -/
def wienerChaosProj (n : ℕ) : Lp ℝ 2 γ[ι] →L[ℝ] Lp ℝ 2 γ[ι] :=
  (wienerChaosSubmodule ι n).starProjection

/-- Definitional expansion of `wienerChaosProj ι n` as the orthogonal `starProjection` onto
`wienerChaosSubmodule ι n`. -/
lemma wienerChaosProj_def (n : ℕ) :
    wienerChaosProj ι n = (wienerChaosSubmodule ι n).starProjection := rfl

/-- The `n`-th Wiener chaos projection lands in `wienerChaosSubmodule ι n`. -/
@[simp]
theorem wienerChaosProj_mem (n : ℕ) (F : Lp ℝ 2 γ[ι]) :
    wienerChaosProj ι n F ∈ wienerChaosSubmodule ι n :=
  Submodule.starProjection_apply_mem (wienerChaosSubmodule ι n) F

/-- A function in `L²(γ^ι)` is fixed by `wienerChaosProj ι n` iff it lies in
`wienerChaosSubmodule ι n`. -/
@[simp]
theorem wienerChaosProj_eq_self_iff {n : ℕ} {F : Lp ℝ 2 γ[ι]} :
    wienerChaosProj ι n F = F ↔ F ∈ wienerChaosSubmodule ι n := by
  rw [wienerChaosProj_def]
  exact Submodule.starProjection_eq_self_iff

/-- The `n`-th Wiener chaos projection fixes every element of `wienerChaosSubmodule ι n`. -/
theorem wienerChaosProj_eq_self_of_mem {n : ℕ} {F : Lp ℝ 2 γ[ι]}
    (hF : F ∈ wienerChaosSubmodule ι n) : wienerChaosProj ι n F = F :=
  wienerChaosProj_eq_self_iff.mpr hF

/-- Explicit Hermite expansion formula for the `n`-th Wiener chaos projection:
`wienerChaosProj ι n F = ∑ a ∈ multiIndexFiber ι n, inner ℝ Ψ_a F • Ψ_a`. -/
theorem wienerChaosProj_apply_eq_sum (n : ℕ) (F : Lp ℝ 2 γ[ι]) :
    wienerChaosProj ι n F =
      ∑ a ∈ multiIndexFiber ι n,
        inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) F •
          TauCeti.gaussianHermitePiBasis ℝ ι a := by
  classical
  let s := multiIndexFiber ι n; let b := TauCeti.gaussianHermitePiBasis ℝ ι
  let onb := OrthonormalBasis.span b.orthonormal s
  have hcongr :
      wienerChaosProj ι n F = (Submodule.span ℝ (s.image b : Set _)).starProjection F := by
    rw [wienerChaosProj]
    have heq : wienerChaosSubmodule ι n = Submodule.span ℝ (s.image b : Set _) := by
      rw [wienerChaosSubmodule, Finset.coe_image]
    congr!
  have hproj : (Submodule.span ℝ (s.image b : Set _)).starProjection F =
      ∑ a : s, inner ℝ (onb a : Lp ℝ 2 _) F • (onb a : Lp ℝ 2 _) := by
    rw [onb.starProjection_eq_sum_rankOne, sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [InnerProductSpace.rankOne_apply]
  rw [hcongr, hproj, ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [OrthonormalBasis.span_apply]

/-- Multivariate Hermite coordinates of `wienerChaosProj ι n F`. -/
@[simp]
theorem gaussianHermitePiBasis_repr_wienerChaosProj (n : ℕ) (F : Lp ℝ 2 γ[ι]) (a : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (wienerChaosProj ι n F) a =
      if a ∈ multiIndexFiber ι n then (TauCeti.gaussianHermitePiBasis ℝ ι).repr F a else 0 := by
  classical
  rw [(TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply, wienerChaosProj_apply_eq_sum,
    inner_sum]
  have hterm : ∀ c : ι → ℕ,
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a)
        (inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι c) F •
          TauCeti.gaussianHermitePiBasis ℝ ι c) =
        inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι c) F * (if a = c then 1 else 0) := fun c ↦ by
    rw [inner_smul_right,
      orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ ι).orthonormal a c]
  simp_rw [hterm]
  split_ifs with ha
  · rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl, mul_one, ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply]
    · intro c _ hca; rw [ite_eq_right (Ne.symm hca), mul_zero]
    · intro hnot; exact False.elim (hnot ha)
  · refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [ite_eq_right (fun h : a = c ↦ ha (h ▸ hc)), mul_zero]

/-- Action of `wienerChaosProj ι n` on a multivariate Hermite basis element `Ψ_a`. -/
theorem wienerChaosProj_gaussianHermitePiBasis (n : ℕ) (a : ι → ℕ) :
    wienerChaosProj ι n (TauCeti.gaussianHermitePiBasis ℝ ι a) =
      if a ∈ multiIndexFiber ι n then TauCeti.gaussianHermitePiBasis ℝ ι a else 0 := by
  classical
  let b := TauCeti.gaussianHermitePiBasis ℝ ι
  rw [wienerChaosProj_apply_eq_sum]
  split_ifs with ha
  · rw [Finset.sum_eq_single a]
    · rw [orthonormal_iff_ite.mp b.orthonormal a a, ite_eq_left rfl, one_smul]
    · intro c _ hca; rw [orthonormal_iff_ite.mp b.orthonormal c a, ite_eq_right hca, zero_smul]
    · intro hnot; exact False.elim (hnot ha)
  · refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [orthonormal_iff_ite.mp b.orthonormal c a, ite_eq_right (fun h : c = a ↦ ha (h ▸ hc)),
      zero_smul]

/-- Distinct Wiener–Itô chaos subspaces are mutually orthogonal in `L²(γ^ι)`. -/
theorem isOrtho_wienerChaosSubmodule {m n : ℕ} (hmn : m ≠ n) :
    wienerChaosSubmodule ι m ⟂ wienerChaosSubmodule ι n := by
  classical
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rw [wienerChaosSubmodule] at hu hv
  refine Submodule.span_induction (p := fun u _ ↦ inner ℝ u v = 0) ?_ ?_ ?_ ?_ hu
  · intro u₀ hu₀; rcases hu₀ with ⟨a, ha, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ ↦ inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) v = 0) ?_ ?_ ?_ ?_ hv
    · intro v₀ hv₀; rcases hv₀ with ⟨b, hb, rfl⟩
      rw [orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ ι).orthonormal a b]
      exact ite_eq_right fun h : a = b ↦
        Finset.disjoint_left.mp (disjoint_multiIndexFiber hmn) ha (h ▸ hb)
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [real_inner_smul_right, hx, mul_zero]
  · simp
  · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, zero_add]
  · intro c x _ hx; rw [real_inner_smul_left, hx, mul_zero]

/-- Composition rule `wienerChaosProj ι m ∘L wienerChaosProj ι n = δ_{mn} • wienerChaosProj ι n`. -/
@[simp]
theorem wienerChaosProj_comp_wienerChaosProj (m n : ℕ) :
    (wienerChaosProj ι m).comp (wienerChaosProj ι n) =
      if m = n then wienerChaosProj ι n else 0 := by
  split_ifs with hmn
  · subst hmn; exact (wienerChaosSubmodule ι m).isIdempotentElem_starProjection.eq
  · exact (isOrtho_wienerChaosSubmodule hmn).starProjection_comp_starProjection

/-- Pointwise composition rule for Wiener chaos projections. -/
@[simp]
theorem wienerChaosProj_wienerChaosProj (m n : ℕ) (F : Lp ℝ 2 γ[ι]) :
    wienerChaosProj ι m (wienerChaosProj ι n F) =
      if m = n then wienerChaosProj ι n F else 0 := by
  have h := DFunLike.congr_fun (wienerChaosProj_comp_wienerChaosProj (ι := ι) m n) F
  rw [ContinuousLinearMap.comp_apply] at h; rw [h]; split_ifs <;> simp

/-- Every Wiener chaos projection is self-adjoint on `L²(γ^ι)`. -/
theorem isSelfAdjoint_wienerChaosProj (n : ℕ) : IsSelfAdjoint (wienerChaosProj ι n) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (wienerChaosSubmodule ι n).starProjection_isSymmetric

/-- Symmetric inner-product pairing for `wienerChaosProj ι n`. -/
theorem inner_wienerChaosProj_left (n : ℕ) (F G : Lp ℝ 2 γ[ι]) :
    inner ℝ (wienerChaosProj ι n F) G = inner ℝ F (wienerChaosProj ι n G) :=
  (wienerChaosSubmodule ι n).inner_starProjection_left_eq_right F G

/-- Squared `L²(γ^ι)` norm of `wienerChaosProj ι n F` as the finite fiber sum of squared Hermite
coordinates. -/
theorem norm_wienerChaosProj_sq (n : ℕ) (F : Lp ℝ 2 γ[ι]) :
    ‖wienerChaosProj ι n F‖ ^ 2 =
      ∑ a ∈ multiIndexFiber ι n, ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2 := by
  classical
  rw [← (TauCeti.gaussianHermitePiBasis ℝ ι).tsum_norm_inner_sq (wienerChaosProj ι n F)]
  have hcongr :
      (fun a : ι → ℕ ↦
        ‖inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) (wienerChaosProj ι n F)‖ ^ 2) =
      fun a ↦
        if a ∈ multiIndexFiber ι n then ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2
        else 0 := by
    ext a
    rw [← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply,
      gaussianHermitePiBasis_repr_wienerChaosProj]
    split_ifs with ha
    · rfl
    · rw [norm_zero, zero_pow two_ne_zero]
  rw [hcongr, tsum_eq_sum (s := multiIndexFiber ι n)]
  · exact Finset.sum_congr rfl fun a ha ↦ ite_eq_left ha
  · intro a ha; exact ite_eq_right ha

/-- The `0`-th multivariate Hermite basis element is the constant function `1` in `L²(γ^ι)`. -/
theorem gaussianHermitePiBasis_zero_eq_const :
    TauCeti.gaussianHermitePiBasis ℝ ι 0 = Lp.const 2 γ[ι] (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ ι 0,
    Lp.coeFn_const 2 γ[ι] (1 : ℝ)] with x hx hc
  rw [hx, hc, Function.const_apply]; simp

/-- The `0`-th multivariate Hermite coordinate of `F` equals `∫ x, F x ∂γ^ι`. -/
@[simp]
theorem gaussianHermitePiBasis_repr_zero (F : Lp ℝ 2 γ[ι]) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr F 0 = ∫ x, F x ∂γ[ι] := by
  rw [TauCeti.gaussianHermitePiBasis_repr_apply]; simp

/-- The zeroth Wiener chaos projection maps `F` to the constant `L²(γ^ι)` function
`∫ x, F x ∂γ^ι`. -/
theorem wienerChaosProj_zero_apply (F : Lp ℝ 2 γ[ι]) :
    wienerChaosProj ι 0 F = Lp.const 2 γ[ι] (∫ x, F x ∂γ[ι]) := by
  rw [wienerChaosProj_apply_eq_sum, multiIndexFiber_zero, Finset.sum_singleton,
    ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply, gaussianHermitePiBasis_repr_zero,
    gaussianHermitePiBasis_zero_eq_const, ← Lp.constₗ_apply 2 γ[ι] ℝ, ← map_smul, smul_eq_mul,
    mul_one, Lp.constₗ_apply]

/-- The `0`-th Wiener chaos subspace consists precisely of the constant functions in `L²(γ^ι)`. -/
theorem mem_wienerChaosSubmodule_zero_iff (F : Lp ℝ 2 γ[ι]) :
    F ∈ wienerChaosSubmodule ι 0 ↔ ∃ c : ℝ, F = Lp.const 2 γ[ι] c := by
  rw [wienerChaosSubmodule, multiIndexFiber_zero, Finset.coe_singleton, Set.image_singleton,
    Submodule.mem_span_singleton, gaussianHermitePiBasis_zero_eq_const]
  simp_rw [← Lp.constₗ_apply 2 γ[ι] ℝ, ← map_smul, smul_eq_mul, mul_one, Lp.constₗ_apply, eq_comm]

/-- Squared `L²` norm of the zeroth Wiener chaos projection equals the squared expectation. -/
@[simp]
theorem norm_wienerChaosProj_zero_sq (F : Lp ℝ 2 γ[ι]) :
    ‖wienerChaosProj ι 0 F‖ ^ 2 = (∫ x, F x ∂γ[ι]) ^ 2 := by
  rw [norm_wienerChaosProj_sq, multiIndexFiber_zero, Finset.sum_singleton,
    gaussianHermitePiBasis_repr_zero, Real.norm_eq_abs, sq_abs]

private lemma hasSum_fiber_multiIndex {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
    {g : (ι → ℕ) → E} {s : E} (hg : HasSum g s) :
    HasSum (fun n : ℕ ↦ ∑ a ∈ multiIndexFiber ι n, g a) s := by
  refine (hg.tsum_fiberwise multiIndexDeg).congr_fun fun n ↦ ?_
  have hsub : multiIndexDeg ⁻¹' ({n} : Set ℕ) = (multiIndexFiber ι n : Set (ι → ℕ)) := by
    ext a; simp [multiIndexDeg]
  rw [tsum_congr_set_coe g hsub]; exact (Finset.tsum_subtype (multiIndexFiber ι n) g).symm

/-- **Orthogonal Wiener–Itô chaos decomposition**: `HasSum (fun n ↦ wienerChaosProj ι n F) F`. -/
theorem hasSum_wienerChaosProj (F : Lp ℝ 2 γ[ι]) :
    HasSum (fun n : ℕ ↦ wienerChaosProj ι n F) F := by
  refine (hasSum_fiber_multiIndex ((TauCeti.gaussianHermitePiBasis ℝ ι).hasSum_repr F)).congr_fun
    fun n ↦ ?_
  rw [wienerChaosProj_apply_eq_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [(TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply]

/-- **Wiener–Itô chaos Parseval identity (`HasSum` form)**. -/
theorem hasSum_norm_wienerChaosProj_sq (F : Lp ℝ 2 γ[ι]) :
    HasSum (fun n : ℕ ↦ ‖wienerChaosProj ι n F‖ ^ 2) (‖F‖ ^ 2) := by
  have hparseval : HasSum
      (fun a : ι → ℕ ↦ ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) (‖F‖ ^ 2) := by
    simpa only [(TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply] using
      (TauCeti.gaussianHermitePiBasis ℝ ι).hasSum_norm_inner_sq F
  exact (hasSum_fiber_multiIndex hparseval).congr_fun fun n ↦ norm_wienerChaosProj_sq n F

/-- Summability of the squared Wiener chaos projection norms. -/
theorem summable_norm_wienerChaosProj_sq (F : Lp ℝ 2 γ[ι]) :
    Summable (fun n : ℕ ↦ ‖wienerChaosProj ι n F‖ ^ 2) :=
  (hasSum_norm_wienerChaosProj_sq F).summable

/-- **Wiener–Itô chaos Parseval identity (`tsum` form)**:
`∑' n : ℕ, ‖wienerChaosProj ι n F‖ ^ 2 = ‖F‖ ^ 2`. -/
theorem tsum_norm_wienerChaosProj_sq (F : Lp ℝ 2 γ[ι]) :
    ∑' n : ℕ, ‖wienerChaosProj ι n F‖ ^ 2 = ‖F‖ ^ 2 :=
  (hasSum_norm_wienerChaosProj_sq F).tsum_eq

/-- Variance of `F ∈ L²(γ^ι)` as `‖F - wienerChaosProj ι 0 F‖ ^ 2`. -/
theorem variance_eq_norm_sub_wienerChaosProj_zero_sq (F : Lp ℝ 2 γ[ι]) :
    Var[F; γ[ι]] = ‖F - wienerChaosProj ι 0 F‖ ^ 2 := by
  rw [variance_eq_integral (Lp.aestronglyMeasurable F).aemeasurable,
    ← Lp.integral_norm_sq_eq_norm_sq, wienerChaosProj_zero_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub F (Lp.const 2 γ[ι] (∫ x, F x ∂γ[ι])),
    Lp.coeFn_const 2 γ[ι] (∫ x, F x ∂γ[ι])] with x hsub hc
  rw [hsub, Pi.sub_apply, hc, Function.const_apply, Real.norm_eq_abs, sq_abs]

/-- **Wiener–Itô chaos variance formula**:
`Var[F; γ^ι] = ∑' n : ℕ, ‖wienerChaosProj ι (n + 1) F‖ ^ 2`. -/
theorem variance_eq_tsum_norm_wienerChaosProj_succ_sq (F : Lp ℝ 2 γ[ι]) :
    Var[F; γ[ι]] = ∑' n : ℕ, ‖wienerChaosProj ι (n + 1) F‖ ^ 2 := by
  have hvar : Var[F; γ[ι]] = ‖F‖ ^ 2 - ‖wienerChaosProj ι 0 F‖ ^ 2 := by
    rw [variance_eq_sub (Lp.memLp F), norm_wienerChaosProj_zero_sq,
      ← Lp.integral_norm_sq_eq_norm_sq]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.pow_apply]; rw [Real.norm_eq_abs, sq_abs]
  have hsplit := (summable_norm_wienerChaosProj_sq F).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit
  rw [hvar, ← tsum_norm_wienerChaosProj_sq F, ← hsplit]; ring

end WienerChaos

end ProbabilityTheory
