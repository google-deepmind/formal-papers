module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Vector-Valued RKHS Representers and Derivative Reproducing Property

This module develops finite-sample representers and feature-map characterizations for
vector-valued reproducing kernel Hilbert spaces, together with the directional and Fr\'echet
derivative reproducing property, derivative Gram kernels, and derivative representers for $C^2$
real scalar reproducing kernel Hilbert spaces:

1. **Vector-valued finite-sample representers (`RKHS.vecSampleSubspace`, `RKHS.vecSampleProj`)**:
   finite-sample kernel span, finite-dimensionality, closedness, completeness, orthogonal
   projection preserving sample values, quadratic norm formula, coercive representer theorem, and
   operator-valued kernel feature-map characterization.
2. **Directional and Fr\'echet derivative reproducing property (`RKHS.dirDerivKer`,
   `RKHS.dirDerivKerCLM`)**: $H$-norm convergence of difference quotients for $C^2$ kernels,
   evaluation and reproducing formulas, mixed second-derivative inner product, operator continuity,
   Fr\'echet differentiability, and $C^1$ regularity.
3. **Derivative Gram kernel and representers (`RKHS.derivKernel`, `RKHS.derivSampleSubspace`,
   `RKHS.derivSampleProj`)**: positive semidefiniteness of the derivative Gram kernel, finite-sample
   derivative projection, quadratic form, and derivative representer theorem.

## Main declarations

- Vector-valued representers (`RKHS`): `vecSampleSubspace`, `vecSampleSubspace_def`,
  `vecSampleSubspace_eq_span`, `kerFun_mem_vecSampleSubspace`, `sum_kerFun_mem_vecSampleSubspace`,
  `exists_coeffs_of_mem_vecSampleSubspace`, `mem_vecSampleSubspace_iff`,
  `instFiniteDimensionalVecSampleSubspace`, `instIsClosedVecSampleSubspace`,
  `instCompleteSpaceVecSampleSubspace`, `vecSampleProj`, `vecSampleProj_def`,
  `vecSampleProj_mem`, `vecSampleProj_apply`, `norm_vecSampleProj_le`, `norm_sq_sum_kerFun`,
  `exists_isMinOn_vecSampleSubspace`, `posSemidef_of_adjoint_comp`,
  `posSemidef_matrixKernel_iff_exists_feature`.
- Derivative reproducing property (`RKHS`): `dirDerivKer`, `dirDerivKer_def`,
  `tendsto_dirDerivKer`, `dirDerivKer_apply`, `hasDerivAt_eval_dirDerivKer`, `dirDerivKerCLM`,
  `dirDerivKerCLM_def`, `dirDerivKerCLM_apply`, `inner_dirDerivKer`, `continuous_dirDerivKerCLM`,
  `hasFDerivAt_rkhs`, `fderiv_rkhs`, `fderiv_rkhs_apply`, `contDiff_one_rkhs`.
- Derivative Gram kernel & representers (`RKHS`): `derivKernel`, `derivKernel_def`,
  `inner_derivKernel`, `posSemidef_derivKernel`, `derivSampleSubspace`, `derivSampleSubspace_def`,
  `dirDerivKer_mem_derivSampleSubspace`, `sum_dirDerivKer_mem_derivSampleSubspace`,
  `exists_coeffs_of_mem_derivSampleSubspace`, `mem_derivSampleSubspace_iff`,
  `instFiniteDimensionalDerivSampleSubspace`, `instIsClosedDerivSampleSubspace`,
  `instCompleteSpaceDerivSampleSubspace`, `derivSampleProj`, `derivSampleProj_def`,
  `derivSampleProj_mem`, `fderiv_derivSampleProj`, `fderiv_derivSampleProj_apply`,
  `norm_derivSampleProj_le`, `norm_sq_sum_dirDerivKer`, `exists_isMinOn_derivSampleSubspace`.

## References

* Brayan M. Shali, Henk J. van Waarde, *Kernel-based identification of nonlinear
  port-Hamiltonian systems*, arXiv:2606.12163 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Metric Set Submodule

open scoped InnerProductSpace Topology

namespace RKHS

universe u v w

/-! ### Private Minimization Helper -/

private lemma exists_isMinOn_of_finiteDimensional_proj {𝕜 H Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [TopologicalSpace Y]
    (U : Submodule 𝕜 H) [FiniteDimensional 𝕜 U] (Φ : H → Y)
    (hΦ_cont : Continuous (fun u : U ↦ Φ (u : H)))
    (hΦ_proj : ∀ f : H, Φ (U.starProjection f) = Φ f)
    {L : Y → ℝ} (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {r : ℝ → ℝ} (hr_cont : Continuous r) (hr_mono : MonotoneOn r (Set.Ici 0))
    (hr_tendsto : Tendsto r atTop atTop) :
    ∃ f₀ ∈ U, IsMinOn (fun f : H ↦ L (Φ f) + r ‖f‖) Set.univ f₀ := by
  have : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
  have : ProperSpace U := FiniteDimensional.proper 𝕜 U
  let J : H → ℝ := fun f ↦ L (Φ f) + r ‖f‖
  let J_U : U → ℝ := fun u ↦ J (u : H)
  have hJ_cont : Continuous J_U :=
    (hL_cont.comp hΦ_cont).add (hr_cont.comp (continuous_norm.comp continuous_subtypeVal))
  obtain ⟨C, hC⟩ := hL_bdd
  have hnorm_tendsto : Tendsto (fun u : U ↦ r ‖(u : H)‖) (cocompact U) atTop :=
    hr_tendsto.comp (tendsto_norm_cocompact_atTop.congr fun _ ↦ rfl)
  have hJ_tendsto : Tendsto J_U (cocompact U) atTop := by
    refine tendsto_atTop_mono (f := fun u : U ↦ C + r ‖(u : H)‖) ?_
      ((tendsto_const_nhds (x := C)).add_atTop hnorm_tendsto)
    intro u
    exact add_le_add (hC (Set.mem_range_self _)) le_rfl
  obtain ⟨u₀, hu₀⟩ := hJ_cont.exists_forall_le hJ_tendsto
  refine ⟨(u₀ : H), u₀.property, fun f _ ↦ ?_⟩
  have h1 : J (u₀ : H) ≤ J (U.starProjection f) :=
    hu₀ ⟨U.starProjection f, U.starProjection_apply_mem f⟩
  have h2 : J (U.starProjection f) ≤ J f := by
    dsimp only [J]
    rw [hΦ_proj f]
    exact add_le_add le_rfl
      (hr_mono (norm_nonneg _) (norm_nonneg _) (U.norm_starProjection_apply_le f))
  exact h1.trans h2

/-! ### Section 1: Vector-Valued RKHS Finite-Sample Projection and Representers -/

section VectorSampleSubspace

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X V]

/-- Finite-sample reproducing kernel subspace `⨆ i, range (kerFun H (x i))` in a vector-valued
reproducing kernel Hilbert space `H`. -/
def vecSampleSubspace {ι : Type*} (x : ι → X) : Submodule 𝕜 H :=
  ⨆ i : ι, LinearMap.range (kerFun H (x i)).toLinearMap

/-- Definitional unfolding of `RKHS.vecSampleSubspace`. -/
theorem vecSampleSubspace_def {ι : Type*} (x : ι → X) :
    vecSampleSubspace H x = ⨆ i : ι, LinearMap.range (kerFun H (x i)).toLinearMap := by
  rfl

/-- Span characterization of `RKHS.vecSampleSubspace`. -/
theorem vecSampleSubspace_eq_span {ι : Type*} (x : ι → X) :
    vecSampleSubspace H x = Submodule.span 𝕜 {kerFun H (x i) v | (i : ι) (v : V)} := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ ?_
    rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span ⟨i, v, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, v, rfl⟩
    exact Submodule.mem_iSup_of_mem i ⟨v, rfl⟩

/-- Every sample kernel vector `kerFun H (x i) v` belongs to `vecSampleSubspace H x`. -/
theorem kerFun_mem_vecSampleSubspace {ι : Type*} (x : ι → X) (i : ι) (v : V) :
    kerFun H (x i) v ∈ vecSampleSubspace H x :=
  Submodule.mem_iSup_of_mem i ⟨v, rfl⟩

/-- Every finite linear combination `∑ i, kerFun H (x i) (c i)` belongs to
`vecSampleSubspace H x`. -/
theorem sum_kerFun_mem_vecSampleSubspace {ι : Type*} [Fintype ι] (x : ι → X) (c : ι → V) :
    ∑ i, kerFun H (x i) (c i) ∈ vecSampleSubspace H x :=
  Submodule.sum_mem _ fun i _ ↦ kerFun_mem_vecSampleSubspace H x i (c i)

variable {H} in
/-- Every element of `vecSampleSubspace H x` over a `Fintype` index set is a finite sum
`∑ i, kerFun H (x i) (c i)`. -/
theorem exists_coeffs_of_mem_vecSampleSubspace {ι : Type*} [Fintype ι] {x : ι → X} {G : H}
    (hG : G ∈ vecSampleSubspace H x) :
    ∃ c : ι → V, G = ∑ i, kerFun H (x i) (c i) := by
  classical
  let S : Submodule 𝕜 H :=
    { carrier := {G : H | ∃ c : ι → V, G = ∑ i, kerFun H (x i) (c i)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro G₁ G₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp [map_add, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro a G ⟨c, rfl⟩
        exact ⟨a • c, by simp [map_smul, Finset.smul_sum]⟩ }
  have hle : vecSampleSubspace H x ≤ S := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨Pi.single i v, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  exact hle hG

variable {H} in
/-- Membership characterization of `vecSampleSubspace H x` as finite sums of kernel vectors. -/
theorem mem_vecSampleSubspace_iff {ι : Type*} [Fintype ι] {x : ι → X} {G : H} :
    G ∈ vecSampleSubspace H x ↔ ∃ c : ι → V, G = ∑ i, kerFun H (x i) (c i) :=
  ⟨exists_coeffs_of_mem_vecSampleSubspace,
    fun ⟨c, hc⟩ ↦ hc ▸ sum_kerFun_mem_vecSampleSubspace H x c⟩

/-- For a finite index type `ι` and finite-dimensional codomain `V`, `vecSampleSubspace H x` is
finite-dimensional over `𝕜`. -/
instance instFiniteDimensionalVecSampleSubspace {ι : Type*} [Finite ι] [FiniteDimensional 𝕜 V]
    (x : ι → X) : FiniteDimensional 𝕜 (vecSampleSubspace H x) := by
  rw [vecSampleSubspace_def]
  infer_instance

/-- For a finite index type `ι` and finite-dimensional codomain `V`, `vecSampleSubspace H x` is
closed in `H`. -/
instance instIsClosedVecSampleSubspace {ι : Type*} [Finite ι] [FiniteDimensional 𝕜 V]
    (x : ι → X) : IsClosed (vecSampleSubspace H x : Set H) :=
  Submodule.isClosed_of_finiteDimensional (vecSampleSubspace H x)

/-- For a finite index type `ι` and finite-dimensional codomain `V`, `vecSampleSubspace H x` is a
complete subspace of `H`. -/
instance instCompleteSpaceVecSampleSubspace {ι : Type*} [Finite ι] [FiniteDimensional 𝕜 V]
    (x : ι → X) : CompleteSpace (vecSampleSubspace H x) :=
  FiniteDimensional.completeSpace 𝕜 (vecSampleSubspace H x)

/-- Orthogonal projection of `G : H` onto `vecSampleSubspace H x`. -/
def vecSampleProj {ι : Type*} [Finite ι] [FiniteDimensional 𝕜 V] (x : ι → X) (G : H) : H :=
  (vecSampleSubspace H x).starProjection G

/-- Definitional unfolding of `RKHS.vecSampleProj`. -/
theorem vecSampleProj_def {ι : Type*} [Finite ι] [FiniteDimensional 𝕜 V] (x : ι → X) (G : H) :
    vecSampleProj H x G = (vecSampleSubspace H x).starProjection G := by
  rfl

section VectorProjAPI

variable {H}

/-- The projection `vecSampleProj H x G` belongs to `vecSampleSubspace H x`. -/
theorem vecSampleProj_mem {ι : Type*} [Finite ι] [FiniteDimensional 𝕜 V] (x : ι → X) (G : H) :
    vecSampleProj H x G ∈ vecSampleSubspace H x :=
  (vecSampleSubspace H x).starProjection_apply_mem G

/-- Orthogonal projection onto `vecSampleSubspace H x` preserves vector values at every sample
point `x i`. -/
@[simp]
theorem vecSampleProj_apply {ι : Type*} [Finite ι] [FiniteDimensional 𝕜 V] (x : ι → X) (G : H)
    (i : ι) : vecSampleProj H x G (x i) = G (x i) := by
  refine ext_inner_left 𝕜 fun v ↦ ?_
  have horth : ⟪kerFun H (x i) v, G - vecSampleProj H x G⟫_𝕜 = 0 := by
    rw [vecSampleProj_def, ← inner_conj_symm,
      (vecSampleSubspace H x).starProjection_inner_eq_zero G _
        (kerFun_mem_vecSampleSubspace H x i v), map_zero]
  rw [kerFun_inner, coe_sub, Pi.sub_apply, inner_sub_right, sub_eq_zero] at horth
  exact horth.symm

/-- Orthogonal projection onto `vecSampleSubspace H x` does not increase `‖G‖`. -/
theorem norm_vecSampleProj_le {ι : Type*} [Finite ι] [FiniteDimensional 𝕜 V] (x : ι → X)
    (G : H) : ‖vecSampleProj H x G‖ ≤ ‖G‖ :=
  (vecSampleSubspace H x).norm_starProjection_apply_le G

end VectorProjAPI

/-- Squared-norm quadratic form for a finite kernel linear combination
`∑ i, kerFun H (x i) (c i)` in terms of the operator-valued kernel `RKHS.kernel H`. -/
theorem norm_sq_sum_kerFun {ι : Type*} [Fintype ι] (x : ι → X) (c : ι → V) :
    ‖∑ i, kerFun H (x i) (c i)‖ ^ 2 =
      RCLike.re (∑ i, ∑ j, ⟪kernel H (x i) (x j) (c j), c i⟫_𝕜) := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
  congr 1
  simp_rw [inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (kernel_inner H (x i) (x j) (c j) (c i)).symm

/-- **Vector-valued RKHS representer theorem**: for a continuous loss `L : (ι → V) → ℝ` bounded
below and a continuous penalty `r : ℝ → ℝ` monotone on `[0, ∞)` with `Tendsto r atTop atTop`, the
regularized empirical objective `fun G : H ↦ L (fun i ↦ G (x i)) + r ‖G‖` attains a global
minimum at some `G₀ ∈ vecSampleSubspace H x`. -/
theorem exists_isMinOn_vecSampleSubspace {ι : Type*} [Finite ι] [FiniteDimensional 𝕜 V]
    (x : ι → X) {L : (ι → V) → ℝ} (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {r : ℝ → ℝ} (hr_cont : Continuous r) (hr_mono : MonotoneOn r (Set.Ici 0))
    (hr_tendsto : Tendsto r atTop atTop) :
    ∃ G₀ ∈ vecSampleSubspace H x,
      IsMinOn (fun G : H ↦ L (fun i ↦ G (x i)) + r ‖G‖) Set.univ G₀ := by
  refine exists_isMinOn_of_finiteDimensional_proj (vecSampleSubspace H x)
    (fun G i ↦ G (x i)) ?_ (fun G ↦ funext fun i ↦ vecSampleProj_apply x G i)
    hL_cont hL_bdd hr_cont hr_mono hr_tendsto
  exact continuous_pi fun i ↦ (continuous_eval_const (x i)).comp continuous_subtypeVal

end VectorSampleSubspace

section FeatureCharacterization

/-- Any operator-valued kernel admitting a factorization `K x y = (φ x).adjoint.comp (φ y)` into
bounded linear feature maps `φ : X → V →L[𝕜] W` is positive semidefinite. -/
theorem posSemidef_of_adjoint_comp {𝕜 X V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
    {K : Matrix X X (V →L[𝕜] V)} (φ : X → V →L[𝕜] W)
    (hK : ∀ x y, K x y = (φ x).adjoint.comp (φ y)) :
    K.PosSemidef := by
  rw [posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    simp [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint, hK]
  · have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪K x' x w, w'⟫_𝕜) =
        ⟪vv.sum fun x w ↦ φ x w, vv.sum fun x' w' ↦ φ x' w'⟫_𝕜 := by
      simp_rw [hK, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        Finsupp.sum_inner, Finsupp.inner_sum]
    rw [hsum]
    exact inner_self_nonneg

/-- **Feature-map characterization of operator-valued positive semidefinite kernels**: a matrix
`K : Matrix X X (V →L[𝕜] V)` is positive semidefinite if and only if there exist a Hilbert space
`W` over `𝕜` and a bounded linear feature family `φ : X → V →L[𝕜] W` such that
`K x y = (φ x).adjoint.comp (φ y)` for all `x, y : X`. -/
theorem posSemidef_matrixKernel_iff_exists_feature {𝕜 : Type u} {X : Type v} {V : Type w}
    [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (K : Matrix X X (V →L[𝕜] V)) :
    K.PosSemidef ↔
      ∃ (W : Type (max u v w)) (_ : NormedAddCommGroup W) (_ : InnerProductSpace 𝕜 W)
        (_ : CompleteSpace W) (φ : X → V →L[𝕜] W),
        ∀ x y, K x y = (φ x).adjoint.comp (φ y) := by
  constructor
  · intro hK
    let : Fact K.PosSemidef := ⟨hK⟩
    refine ⟨OfKernel K, inferInstance, inferInstance, inferInstance,
      fun x ↦ kerFun (OfKernel K) x, fun x y ↦ ?_⟩
    rw [← kernel_apply, OfKernel.kernel_ofKernel]
  · rintro ⟨W, _, _, _, φ, hK⟩
    exact posSemidef_of_adjoint_comp φ hK

end FeatureCharacterization

/-! ### Section 2: Directional and Fr\'echet Derivative Reproducing Property for C² Scalar RKHS -/

section DirDeriv

variable {E : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H E ℝ]

private lemma kernel_one_symm (a b : E) : kernel H a b 1 = kernel H b a 1 := by
  have hadj : (kernel H b a).adjoint = kernel H a b := (isHermitian_kernel H).apply a b
  have hin := ContinuousLinearMap.adjoint_inner_right (kernel H b a) (1 : ℝ) 1
  rw [hadj] at hin
  simpa [RCLike.inner_apply, starRingEnd_apply, star_trivial] using hin

private lemma inner_kerFun_one_kerFun_one (a b : E) :
    ⟪kerFun H a 1, kerFun H b 1⟫_ℝ = kernel H a b 1 := by
  rw [kerFun_inner, kerFun_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    mul_one, kernel_one_symm]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative reproducing kernel vector `∂_v k_y` at `y : E` in direction `v : E`,
defined as the `H`-limit of difference quotients
`t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1)` along `𝓝[≠] (0 : ℝ)`. -/
def dirDerivKer (y v : E) : H :=
  limUnder (𝓝[≠] (0 : ℝ)) fun t : ℝ ↦ t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1)

/-- Definitional unfolding of `RKHS.dirDerivKer`. -/
theorem dirDerivKer_def (y v : E) :
    dirDerivKer H y v =
      limUnder (𝓝[≠] (0 : ℝ)) fun t : ℝ ↦ t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1) := by
  rfl

private lemma exists_abs_lt_hasDerivAt_eq_div {φ φ' : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) :
    ∃ ξ : ℝ, |ξ| < |t| ∧ φ' ξ = (φ t - φ 0) / t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
      (fun x _ ↦ (hφ x).continuousAt.continuousWithinAt) (fun x _ ↦ hφ x)
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_neg hlt, abs_of_neg hξ.2]
      linarith [hξ.1]
    · rw [hslope]
      ring
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt
      (fun x _ ↦ (hφ x).continuousAt.continuousWithinAt) (fun x _ ↦ hφ x)
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_pos hgt, abs_of_pos hξ.1]
      exact hξ.2
    · simpa [sub_zero] using hslope

private lemma contDiff_slice_kernel
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (y v : E) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ kernel H (y + p.1 • v) (y + p.2 • v) 1) :=
  hk.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk
    (contDiff_const.add (contDiff_snd.smul contDiff_const)))

private lemma cauchy_dirDerivKer_quotient
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (y v : E) :
    Cauchy (Filter.map (fun t : ℝ ↦ t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1))
      (𝓝[≠] (0 : ℝ))) := by
  let D : ℝ → H := fun t ↦ t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1)
  let g : ℝ × ℝ → ℝ := fun p ↦ kernel H (y + p.1 • v) (y + p.2 • v) 1
  have hg : ContDiff ℝ 2 g := contDiff_slice_kernel H hk y v
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g p (1, 0)
  have hG₁_cd : ContDiff ℝ 1 G₁ :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hG₁_deriv (a b : ℝ) : HasDerivAt (fun x ↦ g (x, b)) (G₁ (a, b)) a := by
    have hg_diff := (hg.differentiable (by norm_num) (a, b)).hasFDerivAt
    convert (hg_diff.comp a (hasFDerivAt_prodMk_left a b)).hasDerivAt <;> rfl
  let G₁₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ G₁ p (0, 1)
  have hG₁₂_cont : Continuous G₁₂ :=
    (hG₁_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hG₁₂_deriv (ξ b : ℝ) : HasDerivAt (fun z ↦ G₁ (ξ, z)) (G₁₂ (ξ, b)) b := by
    have hG₁_diff := (hG₁_cd.differentiable (by norm_num) (ξ, b)).hasFDerivAt
    convert (hG₁_diff.comp b (hasFDerivAt_prodMk_right ξ b)).hasDerivAt <;> rfl
  have hinner (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∃ ξ η : ℝ, |ξ| < |a| ∧ |η| < |b| ∧ ⟪D a, D b⟫_ℝ = G₁₂ (ξ, η) := by
    have hF_deriv (x : ℝ) : HasDerivAt (fun u ↦ g (u, b) - g (u, 0)) (G₁ (x, b) - G₁ (x, 0)) x :=
      (hG₁_deriv x b).sub (hG₁_deriv x 0)
    obtain ⟨ξ, hξ, hslope₁⟩ := exists_abs_lt_hasDerivAt_eq_div ha hF_deriv
    obtain ⟨η, hη, hslope₂⟩ := exists_abs_lt_hasDerivAt_eq_div hb (hG₁₂_deriv ξ)
    refine ⟨ξ, η, hξ, hη, ?_⟩
    have hD : ⟪D a, D b⟫_ℝ = a⁻¹ * b⁻¹ * (g (a, b) - g (a, 0) - g (0, b) + g (0, 0)) := by
      simp only [D, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        inner_kerFun_one_kerFun_one, starRingEnd_apply, star_trivial]
      simp only [g, add_zero, zero_smul]
      ring
    rw [hD, hslope₂, hslope₁]
    field_simp [ha, hb]
    ring
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε ↦ ?_⟩
  have heps : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hG₁₂_cont.continuousAt (ε ^ 2 / 4) heps
  refine ⟨D '' (({0}ᶜ : Set ℝ) ∩ Metric.ball (0 : ℝ) δ),
    Filter.image_mem_map (inter_mem_nhdsWithin ({0}ᶜ : Set ℝ)
      (Metric.ball_mem_nhds (0 : ℝ) hδ)), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs0 : s ≠ 0 := hs.1
  have ht0 : t ≠ 0 := ht.1
  have hsδ : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs.2
  have htδ : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht.2
  obtain ⟨ξ₁, η₁, hξ₁, hη₁, h₁⟩ := hinner s s hs0 hs0
  obtain ⟨ξ₂, η₂, hξ₂, hη₂, h₂⟩ := hinner s t hs0 ht0
  obtain ⟨ξ₃, η₃, hξ₃, hη₃, h₃⟩ := hinner t s ht0 hs0
  obtain ⟨ξ₄, η₄, hξ₄, hη₄, h₄⟩ := hinner t t ht0 ht0
  have hbound (ξ η : ℝ) (hξ : |ξ| < δ) (hη : |η| < δ) :
      |G₁₂ (ξ, η) - G₁₂ (0, 0)| < ε ^ 2 / 4 := by
    have hdist : dist (ξ, η) (0, 0) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hξ, by simpa [Real.dist_eq] using hη⟩
    simpa [Real.dist_eq] using hδ_ball hdist
  have hb₁ := hbound ξ₁ η₁ (hξ₁.trans hsδ) (hη₁.trans hsδ)
  have hb₂ := hbound ξ₂ η₂ (hξ₂.trans hsδ) (hη₂.trans htδ)
  have hb₃ := hbound ξ₃ η₃ (hξ₃.trans htδ) (hη₃.trans hsδ)
  have hb₄ := hbound ξ₄ η₄ (hξ₄.trans htδ) (hη₄.trans htδ)
  have hsq : dist (D s) (D t) ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, h₁, h₂, h₃, h₄]
    have hdiff :
        G₁₂ (ξ₁, η₁) - G₁₂ (ξ₂, η₂) - (G₁₂ (ξ₃, η₃) - G₁₂ (ξ₄, η₄)) =
          (G₁₂ (ξ₁, η₁) - G₁₂ (0, 0)) - (G₁₂ (ξ₂, η₂) - G₁₂ (0, 0)) -
            (G₁₂ (ξ₃, η₃) - G₁₂ (0, 0)) + (G₁₂ (ξ₄, η₄) - G₁₂ (0, 0)) := by ring
    rw [hdiff]
    have habs :
        |(G₁₂ (ξ₁, η₁) - G₁₂ (0, 0)) - (G₁₂ (ξ₂, η₂) - G₁₂ (0, 0)) -
            (G₁₂ (ξ₃, η₃) - G₁₂ (0, 0)) + (G₁₂ (ξ₄, η₄) - G₁₂ (0, 0))| ≤
          |G₁₂ (ξ₁, η₁) - G₁₂ (0, 0)| + |G₁₂ (ξ₂, η₂) - G₁₂ (0, 0)| +
            |G₁₂ (ξ₃, η₃) - G₁₂ (0, 0)| + |G₁₂ (ξ₄, η₄) - G₁₂ (0, 0)| := by
      have h1 := abs_add_le ((G₁₂ (ξ₁, η₁) - G₁₂ (0, 0)) - (G₁₂ (ξ₂, η₂) - G₁₂ (0, 0)) -
        (G₁₂ (ξ₃, η₃) - G₁₂ (0, 0))) (G₁₂ (ξ₄, η₄) - G₁₂ (0, 0))
      have h2 := abs_sub ((G₁₂ (ξ₁, η₁) - G₁₂ (0, 0)) - (G₁₂ (ξ₂, η₂) - G₁₂ (0, 0)))
        (G₁₂ (ξ₃, η₃) - G₁₂ (0, 0))
      have h3 := abs_sub (G₁₂ (ξ₁, η₁) - G₁₂ (0, 0)) (G₁₂ (ξ₂, η₂) - G₁₂ (0, 0))
      linarith
    linarith [le_abs_self ((G₁₂ (ξ₁, η₁) - G₁₂ (0, 0)) - (G₁₂ (ξ₂, η₂) - G₁₂ (0, 0)) -
      (G₁₂ (ξ₃, η₃) - G₁₂ (0, 0)) + (G₁₂ (ξ₄, η₄) - G₁₂ (0, 0)))]
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp hsq

/-- Convergence of the kernel difference quotients `t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1)`
to `dirDerivKer H y v` in `H` along `𝓝[≠] (0 : ℝ)`. -/
theorem tendsto_dirDerivKer (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    (y v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (dirDerivKer H y v)) :=
  tendsto_nhds_limUnder (CompleteSpace.complete (cauchy_dirDerivKer_quotient H hk y v))

/-- Pointwise evaluation formula for `dirDerivKer`:
`dirDerivKer H y v x = fderiv ℝ (fun z ↦ kernel H x z 1) y v`. -/
@[simp, grind =]
theorem dirDerivKer_apply (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    (y v x : E) :
    dirDerivKer H y v x = fderiv ℝ (fun z ↦ kernel H x z 1) y v := by
  have hev : Tendsto (fun t : ℝ ↦ (t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1)) x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dirDerivKer H y v x)) := by
    simpa only [Function.comp_def, eval_apply] using
      ((eval H x).continuous.tendsto _).comp (tendsto_dirDerivKer H hk y v)
  have hdiff : DifferentiableAt ℝ (fun z ↦ kernel H x z 1) y :=
    ((hk.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable (by norm_num)) y
  have hline : HasDerivAt (fun t : ℝ ↦ kernel H x (y + t • v) 1)
      (fderiv ℝ (fun z ↦ kernel H x z 1) y v) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    convert hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hlin (by simp); rfl
  have hslope : Tendsto (fun t : ℝ ↦ (t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1)) x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ (fun z ↦ kernel H x z 1) y v)) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hline).congr fun t ↦ ?_
    simp [kerFun_apply, smul_eq_mul]
  exact tendsto_nhds_unique hev hslope

variable {H} in
/-- **Directional derivative reproducing property**: every `f : H` is directionally differentiable
at `y` along `v` with derivative `⟪f, dirDerivKer H y v⟫_ℝ`. -/
theorem hasDerivAt_eval_dirDerivKer (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    (y v : E) (f : H) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • v)) ⟪f, dirDerivKer H y v⟫_ℝ 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have htend : Tendsto (fun t : ℝ ↦ ⟪f, t⁻¹ • (kerFun H (y + t • v) 1 - kerFun H y 1)⟫_ℝ)
      (𝓝[≠] (0 : ℝ)) (𝓝 ⟪f, dirDerivKer H y v⟫_ℝ) :=
    ((innerSL ℝ f).continuous.tendsto _).comp (tendsto_dirDerivKer H hk y v)
  refine htend.congr fun t ↦ ?_
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inner_smul_right, inner_sub_right,
    inner_kerFun, RCLike.inner_apply, starRingEnd_apply, star_trivial, one_mul]

/-- **Mixed second-derivative inner product identity** for `dirDerivKer`:
`⟪dirDerivKer H y v, dirDerivKer H x u⟫_ℝ` equals
`fderiv ℝ (fun a ↦ fderiv ℝ (fun b ↦ kernel H a b 1) y v) x u`. -/
theorem inner_dirDerivKer (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    (y v x u : E) :
    ⟪dirDerivKer H y v, dirDerivKer H x u⟫_ℝ =
      fderiv ℝ (fun a ↦ fderiv ℝ (fun b ↦ kernel H a b 1) y v) x u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ dirDerivKer H y v (x + t • u))
      ⟪dirDerivKer H y v, dirDerivKer H x u⟫_ℝ 0 :=
    hasDerivAt_eval_dirDerivKer hk x u (dirDerivKer H y v)
  have h1' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fun b ↦ kernel H (x + t • u) b 1) y v)
      ⟪dirDerivKer H y v, dirDerivKer H x u⟫_ℝ 0 := by
    simpa [dirDerivKer_apply H hk] using h1
  let K : E × E → ℝ := fun p ↦ kernel H p.1 p.2 1
  have hF_eq (a : E) : fderiv ℝ (fun b ↦ K (a, b)) y v = fderiv ℝ K (a, y) (0, v) := by
    have hK_diff : DifferentiableAt ℝ K (a, y) := (hk.differentiable (by norm_num)) (a, y)
    have hr := hK_diff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right a y)
    rw [show (fun b ↦ K (a, b)) = K ∘ Prod.mk a from rfl, hr.fderiv]
    rfl
  have hF_diff : DifferentiableAt ℝ (fun a ↦ fderiv ℝ K (a, y) (0, v)) x := by
    have hcd : ContDiff ℝ 1 (fun a : E ↦ fderiv ℝ K (a, y) (0, v)) :=
      ((hk.fderiv_right (m := 1) (by norm_num)).comp
        (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
    exact (hcd.differentiable (by norm_num)) x
  have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fun b ↦ kernel H (x + t • u) b 1) y v)
      (fderiv ℝ (fun a ↦ fderiv ℝ (fun b ↦ kernel H a b 1) y v) x u) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hF_diff' : DifferentiableAt ℝ (fun a ↦ fderiv ℝ (fun b ↦ kernel H a b 1) y v) x := by
      simpa only [← hF_eq] using hF_diff
    convert hF_diff'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hlin (by simp); rfl
  exact h1'.unique h2

private lemma inner_dirDerivKer_eq_sndFDeriv
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (y v x u : E) :
    ⟪dirDerivKer H y v, dirDerivKer H x u⟫_ℝ =
      (fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1)) (x, y) (u, 0)) (0, v) := by
  let K : E × E → ℝ := fun p ↦ kernel H p.1 p.2 1
  rw [inner_dirDerivKer H hk]
  have hF_eq : (fun a ↦ fderiv ℝ (fun b ↦ K (a, b)) y v) = fun a ↦ fderiv ℝ K (a, y) (0, v) := by
    ext a
    have hK_diff : DifferentiableAt ℝ K (a, y) := (hk.differentiable (by norm_num)) (a, y)
    have hr := hK_diff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right a y)
    rw [show (fun b ↦ K (a, b)) = K ∘ Prod.mk a from rfl, hr.fderiv]
    rfl
  rw [hF_eq]
  have hK1_diff : DifferentiableAt ℝ (fderiv ℝ K) (x, y) :=
    ((hk.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) (x, y)
  have hcomp : HasFDerivAt (fun a : E ↦ fderiv ℝ K (a, y))
      ((fderiv ℝ (fderiv ℝ K) (x, y)).comp (.inl ℝ E E)) x :=
    hK1_diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
  have happ : HasFDerivAt (fun a : E ↦ fderiv ℝ K (a, y) (0, v))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), v)).comp
        ((fderiv ℝ (fderiv ℝ K) (x, y)).comp (.inl ℝ E E))) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : E), v)).hasFDerivAt.comp x hcomp
  rw [happ.fderiv]
  rfl

/-- The directional derivative kernel map `v ↦ dirDerivKer H y v` bundled as a continuous linear
operator `E →L[ℝ] H`. -/
def dirDerivKerCLM (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (y : E) :
    E →L[ℝ] H :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ dirDerivKer H y v
       map_add' := fun v₁ v₂ ↦ RKHS.ext fun x ↦ by
         simp [dirDerivKer_apply H hk]
       map_smul' := fun c v ↦ RKHS.ext fun x ↦ by
         simp [dirDerivKer_apply H hk] } : E →ₗ[ℝ] H)
    √‖fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1)) (y, y)‖
    fun v ↦ by
      have hsq : ‖dirDerivKer H y v‖ ^ 2 ≤
          ‖fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1)) (y, y)‖ * ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_dirDerivKer_eq_sndFDeriv H hk]
        calc (fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1)) (y, y) (v, 0)) (0, v)
            ≤ ‖(fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1))
                (y, y) (v, 0)) (0, v)‖ := le_abs_self _
          _ ≤ ‖fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1))
                (y, y) (v, 0)‖ * ‖((0 : E), v)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1)) (y, y)‖ *
                ‖(v, (0 : E))‖) * ‖((0 : E), v)‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1)) (y, y)‖ * ‖v‖ ^ 2 := by
              simp [Prod.norm_def, sq, mul_assoc]
      have hsq' : ‖dirDerivKer H y v‖ ^ 2 ≤
          (√‖fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1)) (y, y)‖ * ‖v‖) ^ 2 := by
        rwa [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq'

/-- Definitional unfolding of `RKHS.dirDerivKerCLM` on vectors. -/
theorem dirDerivKerCLM_def (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (y : E) :
    (dirDerivKerCLM H hk y : E → H) = fun v ↦ dirDerivKer H y v := by
  ext v
  simp [dirDerivKerCLM]

/-- Applying `RKHS.dirDerivKerCLM` to `v` evaluates to `RKHS.dirDerivKer H y v`. -/
@[simp, grind =]
theorem dirDerivKerCLM_apply (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    (y v : E) : dirDerivKerCLM H hk y v = dirDerivKer H y v := by
  simp [dirDerivKerCLM]

/-- Operator-norm continuity of `y ↦ dirDerivKerCLM H hk y : E → (E →L[ℝ] H)`. -/
theorem continuous_dirDerivKerCLM (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) :
    Continuous (dirDerivKerCLM H hk) := by
  let B : E × E → (E × E) →L[ℝ] ((E × E) →L[ℝ] ℝ) :=
    fderiv ℝ (fderiv ℝ (fun p : E × E ↦ kernel H p.1 p.2 1))
  have hB_cont : Continuous B :=
    (hk.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Δ : E → (E × E) →L[ℝ] ((E × E) →L[ℝ] ℝ) :=
    fun y ↦ B (y, y) - B (y₀, y) - B (y, y₀) + B (y₀, y₀)
  have hΔ_tend : Tendsto (fun y ↦ √‖Δ y‖) (𝓝 y₀) (𝓝 0) := by
    have h0 : Δ y₀ = 0 := by simp [Δ]
    have hΔ_cont : Continuous Δ :=
      ((hB_cont.comp (continuous_id.prodMk continuous_id)).sub
        (hB_cont.comp (continuous_const.prodMk continuous_id))).sub
        (hB_cont.comp (continuous_id.prodMk continuous_const)) |>.add continuous_const
    simpa [h0] using (hΔ_cont.norm.sqrt).tendsto y₀
  filter_upwards [hΔ_tend.eventually (gt_mem_nhds hε)] with y hy
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hy
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq : ‖(dirDerivKerCLM H hk y - dirDerivKerCLM H hk y₀) v‖ ^ 2 ≤
      ‖Δ y‖ * ‖v‖ ^ 2 := by
    rw [sub_apply, dirDerivKerCLM_apply, dirDerivKerCLM_apply,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_dirDerivKer_eq_sndFDeriv H hk, inner_dirDerivKer_eq_sndFDeriv H hk,
      inner_dirDerivKer_eq_sndFDeriv H hk, inner_dirDerivKer_eq_sndFDeriv H hk]
    have hΔ_eq :
        (B (y, y) (v, 0)) (0, v) - (B (y₀, y) (v, 0)) (0, v) -
            ((B (y, y₀) (v, 0)) (0, v) - (B (y₀, y₀) (v, 0)) (0, v)) =
          (Δ y (v, 0)) (0, v) := by
      dsimp only [Δ]
      simp only [add_apply, sub_apply]
      ring
    rw [hΔ_eq]
    calc (Δ y (v, 0)) (0, v)
        ≤ ‖(Δ y (v, 0)) (0, v)‖ := le_abs_self _
      _ ≤ ‖Δ y (v, 0)‖ * ‖((0 : E), v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖Δ y‖ * ‖(v, (0 : E))‖) * ‖((0 : E), v)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖Δ y‖ * ‖v‖ ^ 2 := by simp [Prod.norm_def, sq, mul_assoc]
  have hsq' : ‖(dirDerivKerCLM H hk y - dirDerivKerCLM H hk y₀) v‖ ^ 2 ≤
      (√‖Δ y‖ * ‖v‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq'

variable {H} in
/-- **Fr\'echet differentiability of functions in a $C^2$ real scalar RKHS**: every `f : H` is
Fr\'echet differentiable at every `y : E` with derivative
`(innerSL ℝ f).comp (dirDerivKerCLM H hk y)`. -/
theorem hasFDerivAt_rkhs (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    (f : H) (y : E) :
    HasFDerivAt (⇑f) ((innerSL ℝ f).comp (dirDerivKerCLM H hk y)) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (dirDerivKerCLM H hk) y :=
    (continuous_dirDerivKerCLM H hk).continuousAt
  have hc_pos : 0 < c / (‖f‖ + 1) := by positivity
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (c / (‖f‖ + 1)) hc_pos
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  let φ : ℝ → ℝ := fun t ↦ f (y + t • h)
  have hφ_deriv (t : ℝ) : HasDerivAt φ ⟪f, dirDerivKer H (y + t • h) h⟫_ℝ t := by
    have h0 := hasDerivAt_eval_dirDerivKer hk (y + t • h) h f
    have hshift : (fun s : ℝ ↦ f ((y + t • h) + s • h)) ∘ (fun u : ℝ ↦ u - t) = φ := by
      ext u
      dsimp only [Function.comp_def, φ]
      rw [add_assoc, ← add_smul, add_sub_cancel]
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hc := h0.scomp_of_eq t hsub (sub_self t).symm
    simpa [hshift] using hc
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one
    (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_deriv t)
  have hdiff_eq :
      f (y + h) - f y - ((innerSL ℝ f).comp (dirDerivKerCLM H hk y)) h =
        ⟪f, (dirDerivKerCLM H hk (y + θ • h) - dirDerivKerCLM H hk y) h⟫_ℝ := by
    have hmvt : f (y + h) - f y = ⟪f, dirDerivKer H (y + θ • h) h⟫_ℝ := by
      have : (φ 1 - φ 0) / (1 - 0) = φ 1 - φ 0 := by ring
      simpa [φ, this] using hslope.symm
    rw [hmvt, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      sub_apply, dirDerivKerCLM_apply, dirDerivKerCLM_apply, inner_sub_right]
  have hdist : dist (y + θ • h) y < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1.le]
    calc θ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hθ.2.le (norm_nonneg _)
      _ = ‖h‖ := one_mul _
      _ < δ := hh_norm
  have hclm_bound : ‖dirDerivKerCLM H hk (y + θ • h) - dirDerivKerCLM H hk y‖ ≤
      c / (‖f‖ + 1) := by
    rw [← dist_eq_norm]
    exact (hδ_ball hdist).le
  rw [hdiff_eq]
  calc ‖⟪f, (dirDerivKerCLM H hk (y + θ • h) - dirDerivKerCLM H hk y) h⟫_ℝ‖
      ≤ ‖f‖ * ‖(dirDerivKerCLM H hk (y + θ • h) - dirDerivKerCLM H hk y) h‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖dirDerivKerCLM H hk (y + θ • h) - dirDerivKerCLM H hk y‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖f‖ * ((c / (‖f‖ + 1)) * ‖h‖) := by
        gcongr
    _ = (‖f‖ / (‖f‖ + 1)) * (c * ‖h‖) := by ring
    _ ≤ 1 * (c * ‖h‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc.le (norm_nonneg _))
        exact (div_le_one (by positivity)).mpr (by linarith)
    _ = c * ‖h‖ := one_mul _

variable {H} in
/-- Fr\'echet derivative operator formula
`fderiv ℝ (⇑f) y = (innerSL ℝ f).comp (dirDerivKerCLM H hk y)` for `f : H`. -/
theorem fderiv_rkhs (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    (f : H) (y : E) :
    fderiv ℝ (⇑f) y = (innerSL ℝ f).comp (dirDerivKerCLM H hk y) :=
  (hasFDerivAt_rkhs hk f y).fderiv

variable {H} in
/-- **Fr\'echet derivative reproducing formula**: `fderiv ℝ (⇑f) y v = ⟪f, dirDerivKer H y v⟫_ℝ`
for all `f : H` and `y, v : E`. -/
theorem fderiv_rkhs_apply (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    (f : H) (y v : E) :
    fderiv ℝ (⇑f) y v = ⟪f, dirDerivKer H y v⟫_ℝ := by
  rw [fderiv_rkhs hk f y, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    dirDerivKerCLM_apply]

variable {H} in
/-- Every element `f : H` of a $C^2$ real scalar RKHS is continuously differentiable
(`ContDiff ℝ 1`). -/
theorem contDiff_one_rkhs (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (f : H) :
    ContDiff ℝ 1 (⇑f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_rkhs hk f y).differentiableAt, ?_⟩
  have heq : fderiv ℝ (⇑f) = fun y ↦ (innerSL ℝ f).comp (dirDerivKerCLM H hk y) :=
    funext (fderiv_rkhs hk f)
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E H ℝ (innerSL ℝ f)).continuous).comp
    (continuous_dirDerivKerCLM H hk)

end DirDeriv

/-! ### Section 3: Derivative Gram Kernel and Derivative Representer Theorem -/

section DerivKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H E ℝ]

/-- The mixed derivative Gram kernel operator `derivKernel H hk x y : E →L[ℝ] E`, characterized by
`⟪derivKernel H hk x y v, u⟫_ℝ = ⟪dirDerivKer H y v, dirDerivKer H x u⟫_ℝ`. -/
def derivKernel (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (x y : E) :
    E →L[ℝ] E :=
  (dirDerivKerCLM H hk x).adjoint.comp (dirDerivKerCLM H hk y)

/-- Definitional unfolding of `RKHS.derivKernel`. -/
theorem derivKernel_def (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (x y : E) :
    derivKernel H hk x y = (dirDerivKerCLM H hk x).adjoint.comp (dirDerivKerCLM H hk y) := by
  rfl

/-- Mixed derivative kernel inner-product identity:
`⟪derivKernel H hk x y v, u⟫_ℝ = ⟪dirDerivKer H y v, dirDerivKer H x u⟫_ℝ`. -/
@[simp, grind =]
theorem inner_derivKernel (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    (x y v u : E) :
    ⟪derivKernel H hk x y v, u⟫_ℝ = ⟪dirDerivKer H y v, dirDerivKer H x u⟫_ℝ := by
  rw [derivKernel_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, dirDerivKerCLM_apply, dirDerivKerCLM_apply]

/-- The operator-valued derivative Gram kernel `Matrix.of (derivKernel H hk)` is positive
semidefinite. -/
theorem posSemidef_derivKernel (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) :
    (Matrix.of (derivKernel H hk)).PosSemidef :=
  posSemidef_of_adjoint_comp (dirDerivKerCLM H hk) fun _ _ ↦ rfl

end DerivKernel

section DerivSampleSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H E ℝ]

/-- Finite-sample directional derivative kernel subspace
`⨆ i, range (dirDerivKerCLM H hk (x i))` in `H`. -/
def derivSampleSubspace (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} (x : ι → E) : Submodule ℝ H :=
  ⨆ i : ι, LinearMap.range (dirDerivKerCLM H hk (x i)).toLinearMap

/-- Definitional unfolding of `RKHS.derivSampleSubspace`. -/
theorem derivSampleSubspace_def (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} (x : ι → E) :
    derivSampleSubspace H hk x =
      ⨆ i : ι, LinearMap.range (dirDerivKerCLM H hk (x i)).toLinearMap := by
  rfl

/-- Each directional derivative kernel vector `dirDerivKer H (x i) v` belongs to
`derivSampleSubspace H hk x`. -/
theorem dirDerivKer_mem_derivSampleSubspace
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} (x : ι → E) (i : ι) (v : E) :
    dirDerivKer H (x i) v ∈ derivSampleSubspace H hk x :=
  Submodule.mem_iSup_of_mem i ⟨v, dirDerivKerCLM_apply H hk (x i) v⟩

/-- Every finite linear combination `∑ i, dirDerivKer H (x i) (c i)` belongs to
`derivSampleSubspace H hk x`. -/
theorem sum_dirDerivKer_mem_derivSampleSubspace
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → E) :
    ∑ i, dirDerivKer H (x i) (c i) ∈ derivSampleSubspace H hk x :=
  Submodule.sum_mem _ fun i _ ↦ dirDerivKer_mem_derivSampleSubspace H hk x i (c i)

variable {H} in
/-- Every element of `derivSampleSubspace H hk x` over a `Fintype` index set is a finite sum
`∑ i, dirDerivKer H (x i) (c i)`. -/
theorem exists_coeffs_of_mem_derivSampleSubspace
    {hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)}
    {ι : Type*} [Fintype ι] {x : ι → E} {f : H} (hf : f ∈ derivSampleSubspace H hk x) :
    ∃ c : ι → E, f = ∑ i, dirDerivKer H (x i) (c i) := by
  classical
  let S : Submodule ℝ H :=
    { carrier := {f : H | ∃ c : ι → E, f = ∑ i, dirDerivKer H (x i) (c i)}
      zero_mem' := ⟨0, by
        simp only [Pi.zero_apply, ← dirDerivKerCLM_apply H hk, map_zero, Finset.sum_const_zero]⟩
      add_mem' := by
        rintro f₁ f₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨c₁ + c₂, ?_⟩
        simp only [Pi.add_apply, ← dirDerivKerCLM_apply H hk, map_add, Finset.sum_add_distrib]
      smul_mem' := by
        rintro a f ⟨c, rfl⟩
        refine ⟨a • c, ?_⟩
        simp only [Pi.smul_apply, ← dirDerivKerCLM_apply H hk, map_smul, Finset.smul_sum] }
  have hle : derivSampleSubspace H hk x ≤ S := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨Pi.single i v, ?_⟩
    simp only [← dirDerivKerCLM_apply H hk]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    rfl
  exact hle hf

variable {H} in
/-- Membership characterization of `derivSampleSubspace H hk x` as finite sums of directional
derivative kernel vectors. -/
theorem mem_derivSampleSubspace_iff
    {hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)}
    {ι : Type*} [Fintype ι] {x : ι → E} {f : H} :
    f ∈ derivSampleSubspace H hk x ↔ ∃ c : ι → E, f = ∑ i, dirDerivKer H (x i) (c i) :=
  ⟨exists_coeffs_of_mem_derivSampleSubspace,
    fun ⟨c, hc⟩ ↦ hc ▸ sum_dirDerivKer_mem_derivSampleSubspace H hk x c⟩

/-- For a finite index type `ι` and finite-dimensional `E`, `derivSampleSubspace H hk x` is
finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalDerivSampleSubspace
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) :
    FiniteDimensional ℝ (derivSampleSubspace H hk x) := by
  rw [derivSampleSubspace_def]
  infer_instance

/-- For a finite index type `ι` and finite-dimensional `E`, `derivSampleSubspace H hk x` is closed
in `H`. -/
instance instIsClosedDerivSampleSubspace
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) :
    IsClosed (derivSampleSubspace H hk x : Set H) :=
  Submodule.isClosed_of_finiteDimensional (derivSampleSubspace H hk x)

/-- For a finite index type `ι` and finite-dimensional `E`, `derivSampleSubspace H hk x` is a
complete subspace of `H`. -/
instance instCompleteSpaceDerivSampleSubspace
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) :
    CompleteSpace (derivSampleSubspace H hk x) :=
  FiniteDimensional.completeSpace ℝ (derivSampleSubspace H hk x)

/-- Orthogonal projection of `f : H` onto the derivative sample subspace
`derivSampleSubspace H hk x`. -/
def derivSampleProj (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) (f : H) : H :=
  (derivSampleSubspace H hk x).starProjection f

/-- Definitional unfolding of `RKHS.derivSampleProj`. -/
theorem derivSampleProj_def (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) (f : H) :
    derivSampleProj H hk x f = (derivSampleSubspace H hk x).starProjection f := by
  rfl

section DerivProjAPI

variable {H}

/-- The projection `derivSampleProj H hk x f` belongs to `derivSampleSubspace H hk x`. -/
theorem derivSampleProj_mem (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) (f : H) :
    derivSampleProj H hk x f ∈ derivSampleSubspace H hk x :=
  (derivSampleSubspace H hk x).starProjection_apply_mem f

/-- Orthogonal projection onto `derivSampleSubspace H hk x` preserves the directional Fr\'echet
derivative `(fderiv ℝ (⇑f) (x i)) v` at every sample point `x i`. -/
theorem fderiv_derivSampleProj_apply (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) (f : H) (i : ι) (v : E) :
    fderiv ℝ (⇑(derivSampleProj H hk x f)) (x i) v = fderiv ℝ (⇑f) (x i) v := by
  rw [fderiv_rkhs_apply hk, fderiv_rkhs_apply hk]
  have horth : ⟪f - derivSampleProj H hk x f, dirDerivKer H (x i) v⟫_ℝ = 0 := by
    rw [derivSampleProj_def]
    exact (derivSampleSubspace H hk x).starProjection_inner_eq_zero f _
      (dirDerivKer_mem_derivSampleSubspace H hk x i v)
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth.symm

/-- Orthogonal projection onto `derivSampleSubspace H hk x` preserves the Fr\'echet derivative
`fderiv ℝ (⇑f) (x i)` at every sample point `x i`. -/
@[simp]
theorem fderiv_derivSampleProj (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) (f : H) (i : ι) :
    fderiv ℝ (⇑(derivSampleProj H hk x f)) (x i) = fderiv ℝ (⇑f) (x i) :=
  ContinuousLinearMap.ext (fderiv_derivSampleProj_apply hk x f i)

/-- Orthogonal projection onto `derivSampleSubspace H hk x` does not increase `‖f‖`. -/
theorem norm_derivSampleProj_le (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) (f : H) :
    ‖derivSampleProj H hk x f‖ ≤ ‖f‖ :=
  (derivSampleSubspace H hk x).norm_starProjection_apply_le f

end DerivProjAPI

/-- **Derivative RKHS representer theorem**: for a continuous loss
`L : (ι → (E →L[ℝ] ℝ)) → ℝ` bounded below and a continuous penalty `r : ℝ → ℝ` monotone on
`[0, ∞)` with `Tendsto r atTop atTop`, the derivative-regularized objective
`fun f : H ↦ L (fun i ↦ fderiv ℝ (⇑f) (x i)) + r ‖f‖` attains a global minimum at some
`f₀ ∈ derivSampleSubspace H hk x`. -/
theorem exists_isMinOn_derivSampleSubspace
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] (x : ι → E)
    {L : (ι → (E →L[ℝ] ℝ)) → ℝ} (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {r : ℝ → ℝ} (hr_cont : Continuous r) (hr_mono : MonotoneOn r (Set.Ici 0))
    (hr_tendsto : Tendsto r atTop atTop) :
    ∃ f₀ ∈ derivSampleSubspace H hk x,
      IsMinOn (fun f : H ↦ L (fun i ↦ fderiv ℝ (⇑f) (x i)) + r ‖f‖) Set.univ f₀ := by
  refine exists_isMinOn_of_finiteDimensional_proj (derivSampleSubspace H hk x)
    (fun f i ↦ fderiv ℝ (⇑f) (x i)) ?_ (fun f ↦ funext fun i ↦ fderiv_derivSampleProj hk x f i)
    hL_cont hL_bdd hr_cont hr_mono hr_tendsto
  refine continuous_pi fun i ↦ ?_
  have heq : (fun u : derivSampleSubspace H hk x ↦ fderiv ℝ (⇑(u : H)) (x i)) =
      fun u : derivSampleSubspace H hk x ↦
        (innerSL ℝ (u : H)).comp (dirDerivKerCLM H hk (x i)) :=
    funext fun u ↦ fderiv_rkhs hk (u : H) (x i)
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E H ℝ).flip (dirDerivKerCLM H hk (x i))).continuous.comp
    ((innerSL ℝ (E := H)).continuous.comp continuous_subtypeVal)

end DerivSampleSubspace

section DerivNormSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H E ℝ]

/-- Squared-norm quadratic form for a finite sum `∑ i, dirDerivKer H (x i) (c i)` in terms of
the mixed derivative Gram kernel `RKHS.derivKernel`. -/
theorem norm_sq_sum_dirDerivKer (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1))
    {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → E) :
    ‖∑ i, dirDerivKer H (x i) (c i)‖ ^ 2 =
      ∑ i, ∑ j, ⟪derivKernel H hk (x i) (x j) (c j), c i⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (inner_derivKernel H hk (x i) (x j) (c j) (c i)).symm

end DerivNormSq

end RKHS
