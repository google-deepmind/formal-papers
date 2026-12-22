module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.Norm

/-!
# Gaussian Lipschitz Concentration, Milman's Section Theorem, and Dvoretzky's Theorem

This module develops Milman's probabilistic Gaussian theory of almost-Euclidean sections in high-
and infinite-dimensional real normed spaces, building on `TauCeti`'s Gaussian Lipschitz
concentration (`TauCeti.Probability.Distributions.Gaussian.Concentration`), logarithmic Gaussian
seminorm expectations (`TauCeti.Probability.Distributions.Gaussian.Norm`), John's maximal-volume
ellipsoid decomposition (`TauCeti.Analysis.InnerProductSpace.JohnEllipsoid`), volumetric sphere
covering bounds (`TauCeti.Analysis.Normed.Module.CoveringNumber`), sphere net norm propagation
(`TauCeti.Analysis.Normed.Operator.Basic`), and Banach–Mazur finite representability
(`TauCeti.Analysis.Normed.Module.FinitelyRepresentable`).

## Main declarations

* `LipschitzWith.integrable_stdGaussian`: every real-valued Lipschitz observable on a
  finite-dimensional real inner product space is integrable under `ProbabilityTheory.stdGaussian`.
* `TauCeti.Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le_of_lipschitz`:
  Gaussian concentration `γ_E {x | t ≤ |f x - 𝔼 f|} ≤ 2 exp (-2 t² / (π² K²))` for arbitrary
  `K`-Lipschitz observables (`0 < K`, `0 ≤ t`), delegating to
  `LipschitzWith.measureReal_stdGaussian_setOf_le_abs_sub_integral_le`.
* `TauCeti.Probability.measureReal_stdGaussian_setOf_mul_lt_abs_sub_integral_le_of_lipschitz`:
  scale-free strict-tail Gaussian concentration
  `γ_E {x | K * s < |f x - 𝔼 f|} ≤ 2 exp (-2 s² / π²)` across all `K : ℝ≥0` and `0 ≤ s`.
* `TauCeti.Probability.measureReal_stdGaussian_setOf_mul_le_abs_norm_comp_sub_integral_le`:
  Gaussian concentration of `x ↦ ‖J x‖` around its Gaussian expectation `M = ∫ x, ‖J x‖ ∂γ_E`
  for any bounded linear operator `J : E →L[ℝ] F` into a real seminormed space.
* `TauCeti.Probability.exists_almost_euclidean_section_of_lt_one`: **Milman's Gaussian random
  operator theorem** producing `S : EuclideanSpace ℝ (Fin k) →L[ℝ] E` such that `J.comp S` has
  two-sided Euclidean distortion `1 ± ε` whenever the sphere-covering Gaussian union bound is `< 1`.
* `ContinuousLinearEquiv.IsMaxVolumeEllipsoid.exists_orthonormal_one_half_le_norm_apply`:
  **Dvoretzky–Rogers orthonormal contact lemma** extracting `m` orthonormal vectors in John's
  position with `‖J (v j)‖ ≥ 1 / 2` whenever `4 * m ≤ finrank ℝ E`.
* `TauCeti.dvoretzkyDimBound`, `TauCeti.dvoretzkyDimBound_def`, `TauCeti.dvoretzkyDimBound_pos`:
  explicit quantitative dimension threshold `N_Dv(k, ε)` for Dvoretzky's theorem.
* `TauCeti.exists_almost_euclidean_embedding_of_le_finrank`,
  `TauCeti.exists_submodule_banachMazurDist_lt_of_le_finrank`: **quantitative finite-dimensional
  Dvoretzky's theorem** and its Banach–Mazur subspace corollary.
* `TauCeti.exists_almost_euclidean_embedding_of_not_finiteDimensional`,
  `TauCeti.exists_submodule_banachMazurDist_lt_of_not_finiteDimensional`: infinite-dimensional
  almost-Euclidean embeddings and `k`-dimensional subspaces at Banach–Mazur distance `< 1 + ε`.
* `TauCeti.finitelyRepresentable_of_innerProductSpace`, `TauCeti.finitelyRepresentable_lp_two`:
  **Dvoretzky's finite representability theorem** that every real inner product space (and in
  particular `ℓ₂(ℕ, ℝ)`) is finitely representable in every infinite-dimensional real normed space.
* `TauCeti.finitelyRepresentable_lp_two_lp_one`,
  `TauCeti.not_finitelyRepresentable_lp_two_real`: concrete `[Nontrivial]` positive and negative
  finite-representability witnesses (`ℓ₂(ℕ, ℝ)` in `ℓ₁(ℕ, ℝ)`, and `ℓ₂(ℕ, ℝ)` not in `ℝ`).

## References

* Daniele Iannotti, Gianluca Esposito, Lorenzo Campos Venuti, Alioscia Hamma, *Entanglement and
  Stabilizer entropies of random bipartite pure quantum states*, arXiv:2501.19261 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Gaussian concentration for arbitrary Lipschitz observables -/

section LipschitzIntegrable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {K : ℝ≥0}

/-- Every real-valued `K`-Lipschitz observable on a finite-dimensional real inner product space `E`
is integrable with respect to `stdGaussian E`. -/
theorem LipschitzWith.integrable_stdGaussian (hf : LipschitzWith K f) :
    Integrable f (stdGaussian E) := by
  refine ((integrable_const |f 0|).add
      (IsGaussian.integrable_id.norm.const_mul (K : ℝ))).mono'
    hf.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |f x| = |f 0 + (f x - f 0)| := by ring_nf
    _ ≤ |f 0| + |f x - f 0| := abs_add_le _ _
    _ ≤ |f 0| + (K : ℝ) * ‖x‖ := by
      gcongr
      simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul x 0

end LipschitzIntegrable

namespace TauCeti.Probability

section StdGaussianLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {K : ℝ≥0}

/-- **Gaussian concentration for Lipschitz observables.** For any `K`-Lipschitz function
`f : E → ℝ` (`0 < K`) on a finite-dimensional real inner product space `E` and any `t ≥ 0`,
the standard Gaussian tail around the mean `𝔼 f = ∫ y, f y ∂stdGaussian E` satisfies
`(stdGaussian E).real {x | t ≤ |f x - 𝔼 f|} ≤ 2 * exp (-2 * t ^ 2 / (π ^ 2 * K ^ 2))`. -/
theorem measureReal_stdGaussian_setOf_le_abs_sub_integral_le_of_lipschitz
    (hf : LipschitzWith K f) (_hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | t ≤ |f x - ∫ y, f y ∂stdGaussian E|} ≤
      2 * exp (-2 * t ^ 2 / (π ^ 2 * (K : ℝ) ^ 2)) :=
  hf.measureReal_stdGaussian_setOf_le_abs_sub_integral_le ht

/-- **Scale-free Gaussian concentration for Lipschitz observables.** For any `K : ℝ≥0`, any
`K`-Lipschitz function `f : E → ℝ` on a finite-dimensional real inner product space `E`, and any
`s ≥ 0`, `(stdGaussian E).real {x | K * s < |f x - 𝔼 f|} ≤ 2 * exp (-2 * s ^ 2 / π ^ 2)`. -/
theorem measureReal_stdGaussian_setOf_mul_lt_abs_sub_integral_le_of_lipschitz
    (hf : LipschitzWith K f) {s : ℝ} (hs : 0 ≤ s) :
    (stdGaussian E).real {x | (K : ℝ) * s < |f x - ∫ y, f y ∂stdGaussian E|} ≤
      2 * exp (-2 * s ^ 2 / π ^ 2) := by
  rcases eq_or_ne K 0 with rfl | hK0_ne
  · have hconst : ∀ x, f x = f 0 := fun x ↦ by
      have := hf.dist_le_mul x 0
      simpa [Real.dist_eq, sub_eq_zero] using this
    have hempty : {x | ((0 : ℝ≥0) : ℝ) * s < |f x - ∫ y, f y ∂stdGaussian E|} = ∅ := by
      ext x
      simp [hconst]
    rw [hempty, measureReal_empty]
    positivity
  · have hsub : {x | (K : ℝ) * s < |f x - ∫ y, f y ∂stdGaussian E|} ⊆
        {x | (K : ℝ) * s ≤ |f x - ∫ y, f y ∂stdGaussian E|} := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx ⊢
      exact le_of_lt hx
    have hK0 : (K : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hK0_ne
    have heq : -2 * ((K : ℝ) * s) ^ 2 / (π ^ 2 * (K : ℝ) ^ 2) = -2 * s ^ 2 / π ^ 2 := by
      field_simp [hK0]
    calc (stdGaussian E).real {x | (K : ℝ) * s < |f x - ∫ y, f y ∂stdGaussian E|}
        ≤ (stdGaussian E).real {x | (K : ℝ) * s ≤ |f x - ∫ y, f y ∂stdGaussian E|} :=
          measureReal_mono hsub
      _ ≤ 2 * exp (-2 * ((K : ℝ) * s) ^ 2 / (π ^ 2 * (K : ℝ) ^ 2)) :=
          hf.measureReal_stdGaussian_setOf_le_abs_sub_integral_le (mul_nonneg K.coe_nonneg hs)
      _ = 2 * exp (-2 * s ^ 2 / π ^ 2) := by rw [heq]

end StdGaussianLipschitz

/-! ### Operator-norm Gaussian concentration and Milman's Gaussian random operator theorem -/

section Milman

/-- Pushforward of `stdGaussian` along a coisometry (a bounded linear map whose adjoint is an
isometry) between finite-dimensional real inner product spaces is again `stdGaussian`. -/
private lemma map_coisometry_stdGaussian {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Φ : W →L[ℝ] E) (hΦ : ∀ x : E, ‖Φ.adjoint x‖ = ‖x‖) :
    (stdGaussian W).map Φ = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFun_eq_charFunDual_toDualMap]
  have hcomp : (InnerProductSpace.toDualMap ℝ E z).comp Φ = innerSL ℝ (Φ.adjoint z) := by
    ext w
    simp [InnerProductSpace.toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hcomp, charFunDual_stdGaussian, charFunDual_stdGaussian]
  simp [hΦ z]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Gaussian concentration for operator-induced seminorms.** Let `J : E →L[ℝ] F` be a continuous
linear map from a finite-dimensional real inner product space `E` into a real seminormed space `F`
with `‖J‖ ≤ L` (`0 < L`), and put `M = ∫ y, ‖J y‖ ∂stdGaussian E`. For every `δ > 0`,
`(stdGaussian E).real {x | δ * M ≤ |‖J x‖ - M|} ≤ 2 * exp (-2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2))`.
-/
theorem measureReal_stdGaussian_setOf_mul_le_abs_norm_comp_sub_integral_le
    (J : E →L[ℝ] F) {L : ℝ} (hJL : ‖J‖ ≤ L) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussian E).real
        {x | δ * (∫ y, ‖J y‖ ∂stdGaussian E) ≤ |‖J x‖ - ∫ y, ‖J y‖ ∂stdGaussian E|} ≤
      2 * exp (-2 * δ ^ 2 * (∫ y, ‖J y‖ ∂stdGaussian E) ^ 2 / (π ^ 2 * L ^ 2)) := by
  set M := ∫ y, ‖J y‖ ∂stdGaussian E
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  let Lnn : ℝ≥0 := ⟨L, hL.le⟩
  have hlip : LipschitzWith Lnn (fun x : E ↦ ‖J x‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact (abs_norm_sub_norm_le (J x) (J y)).trans
        ((map_sub J x y).symm ▸ J.le_of_opNorm_le hJL (x - y))
  have hcoe : (Lnn : ℝ) = L := rfl
  have heq : -2 * (δ * M) ^ 2 / (π ^ 2 * (Lnn : ℝ) ^ 2) =
      -2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2) := by
    rw [hcoe]
    ring
  rw [← heq]
  exact hlip.measureReal_stdGaussian_setOf_le_abs_sub_integral_le (mul_nonneg hδ.le hM)

/-- **Milman's Gaussian random operator theorem.** Let `J : E →L[ℝ] F` be a continuous linear map
from a finite-dimensional real inner product space `E` into a real seminormed space `F` with
`‖J‖ ≤ L` (`0 < L`), let `k : ℕ` and `0 < ε`, and put `δ = min ε 1 / 6` and
`M = ∫ x, ‖J x‖ ∂stdGaussian E`. Whenever
`2 * (1 + 2 / δ) ^ k * exp (-2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2)) < 1`,
there exists a continuous linear map `S : EuclideanSpace ℝ (Fin k) →L[ℝ] E` such that `J.comp S`
obeys `(1 - ε) * ‖a‖ ≤ ‖(J.comp S) a‖ ≤ (1 + ε) * ‖a‖` for all `a : EuclideanSpace ℝ (Fin k)`. -/
theorem exists_almost_euclidean_section_of_lt_one
    (J : E →L[ℝ] F) {L : ℝ} (hJL : ‖J‖ ≤ L) (hL : 0 < L)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hprob : 2 * (1 + 2 / (min ε 1 / 6)) ^ k *
      exp (-2 * (min ε 1 / 6) ^ 2 * (∫ x, ‖J x‖ ∂stdGaussian E) ^ 2 / (π ^ 2 * L ^ 2)) < 1) :
    ∃ S : EuclideanSpace ℝ (Fin k) →L[ℝ] E,
      ∀ a : EuclideanSpace ℝ (Fin k),
        (1 - ε) * ‖a‖ ≤ ‖(J.comp S) a‖ ∧ ‖(J.comp S) a‖ ≤ (1 + ε) * ‖a‖ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨0, fun a ↦ ?_⟩
    have ha : a = 0 := Subsingleton.elim a 0
    simp [ha]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  set δ := min ε 1 / 6
  set M := ∫ x, ‖J x‖ ∂stdGaussian E
  have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
  have hδ_pos : 0 < δ := div_pos hmin_pos (by norm_num)
  have hδ_le : δ ≤ 1 / 6 := by
    dsimp [δ]
    linarith [min_le_right ε 1]
  have h3δ_le : 3 * δ ≤ ε := by
    dsimp [δ]
    linarith [min_le_left ε 1]
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hM_ne : M ≠ 0 := by
    intro hM0
    rw [hM0] at hprob
    have h1 : (1 : ℝ) < (1 + 2 / δ) ^ k :=
      one_lt_pow₀ (by linarith [div_pos two_pos hδ_pos]) hk_pos.ne'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      exp_zero, mul_one] at hprob
    linarith
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg hM_ne.symm
  have hcont_η : ContinuousAt (fun t : ℝ ↦
      2 * (1 + 2 / t) ^ k * exp (-2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2))) δ := by
    refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
    exact (continuousAt_const.add (continuousAt_const.div continuousAt_id hδ_pos.ne')).pow k
  have hev : ∀ᶠ t in 𝓝[<] δ,
      2 * (1 + 2 / t) ^ k * exp (-2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2)) < 1 :=
    nhdsWithin_le_nhds (hcont_η.eventually (gt_mem_nhds hprob))
  have hpos_ev : ∀ᶠ t in 𝓝[<] δ, 0 < t :=
    nhdsWithin_le_nhds (lt_mem_nhds hδ_pos)
  have hnhds_lt : (𝓝[<] δ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
  obtain ⟨ηr, ⟨⟨hprob_η, hη_pos⟩, hη_lt⟩⟩ := (hev.and hpos_ev |>.and self_mem_nhdsWithin).exists
  let η : ℝ≥0 := ⟨ηr, hη_pos.le⟩
  have hη_ne : η ≠ 0 := NNReal.coe_ne_zero.mp hη_pos.ne'
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin k)) hη_ne
  rw [finrank_euclideanSpace_fin] at hN_card
  let W := PiLp 2 (fun _ : Fin k ↦ E)
  let Φ : EuclideanSpace ℝ (Fin k) → W →L[ℝ] E := fun a ↦
    ∑ j : Fin k, a j • PiLp.proj 2 (fun _ : Fin k ↦ E) j
  have hΦ_apply : ∀ (a : EuclideanSpace ℝ (Fin k)) (g : W), Φ a g = ∑ j : Fin k, a j • g j := by
    intro a g
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    rfl
  have hΦ_adj : ∀ a : EuclideanSpace ℝ (Fin k), ‖a‖ = 1 → ∀ x : E, ‖(Φ a).adjoint x‖ = ‖x‖ := by
    intro a ha x
    have hadj_eq : (Φ a).adjoint x = WithLp.toLp 2 (fun j : Fin k ↦ a j • x) := by
      apply ext_inner_left ℝ
      intro g
      rw [ContinuousLinearMap.adjoint_inner_right, hΦ_apply, sum_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    rw [hadj_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul,
      ← EuclideanSpace.real_norm_sq_eq, ha, one_pow, one_mul]
  let bad : EuclideanSpace ℝ (Fin k) → Set W :=
    fun a ↦ {g : W | δ * M ≤ |‖J (Φ a g)‖ - M|}
  have hbad_prob : ∀ a ∈ N, (stdGaussian W).real (bad a) ≤
      2 * exp (-2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2)) := by
    intro a haN
    have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub haN)
    have hmap := map_coisometry_stdGaussian (Φ a) (hΦ_adj a ha1)
    have hpre : bad a = (Φ a) ⁻¹' {x : E | δ * M ≤ |‖J x‖ - M|} := rfl
    have hmeasE : MeasurableSet {x : E | δ * M ≤ |‖J x‖ - M|} :=
      (isClosed_le continuous_const (by fun_prop)).measurableSet
    have hreal : (stdGaussian W).real (bad a) =
        (stdGaussian E).real {x : E | δ * M ≤ |‖J x‖ - M|} := by
      rw [← hmap, hpre, Measure.real, Measure.real, Measure.map_apply (Φ a).measurable hmeasE]
    rw [hreal]
    exact measureReal_stdGaussian_setOf_mul_le_abs_norm_comp_sub_integral_le J hJL hL hδ_pos
  have hunion_lt : (stdGaussian W).real (⋃ a ∈ N, bad a) < 1 := by
    calc (stdGaussian W).real (⋃ a ∈ N, bad a)
        ≤ ∑ a ∈ N, (stdGaussian W).real (bad a) := measureReal_biUnion_finset_le N bad
      _ ≤ ∑ _a ∈ N, 2 * exp (-2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2)) :=
          Finset.sum_le_sum hbad_prob
      _ = (N.card : ℝ) * (2 * exp (-2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + 2 / (η : ℝ)) ^ k * (2 * exp (-2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2))) :=
          mul_le_mul_of_nonneg_right hN_card (by positivity)
      _ = 2 * (1 + 2 / ηr) ^ k * exp (-2 * δ ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2)) := by
          change (1 + 2 / ηr) ^ k * _ = _
          ring
      _ < 1 := hprob_η
  have hcompl_ne : (univ \ ⋃ a ∈ N, bad a).Nonempty := by
    by_contra hempty
    have hsub_univ : (univ : Set W) ⊆ ⋃ a ∈ N, bad a := fun x hx ↦ by
      by_contra hx'
      exact hempty ⟨x, hx, hx'⟩
    have h1 : (1 : ℝ) ≤ (stdGaussian W).real (⋃ a ∈ N, bad a) := by
      rw [← probReal_univ (μ := stdGaussian W)]
      exact measureReal_mono hsub_univ (measure_ne_top _ _)
    linarith
  obtain ⟨g, -, hg_not_bad⟩ := hcompl_ne
  simp only [mem_iUnion, not_exists] at hg_not_bad
  let S : EuclideanSpace ℝ (Fin k) →L[ℝ] E :=
    M⁻¹ • ∑ j : Fin k, (EuclideanSpace.proj j).smulRight (g j)
  have hS_apply : ∀ a : EuclideanSpace ℝ (Fin k), S a = M⁻¹ • Φ a g := fun a ↦ by
    rw [hΦ_apply]
    simp [S, sum_apply]
  have hnear : ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 →
      ∃ v ∈ (N : Set (EuclideanSpace ℝ (Fin k))), ‖w - v‖ < δ := by
    intro w hw
    have hw_cov := isCover_iff_subset_iUnion_closedBall.mp hN_cov (mem_sphere_zero_iff_norm.mpr hw)
    simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hw_cov
    obtain ⟨v, hvN, hwv⟩ := hw_cov
    exact ⟨v, hvN, hwv.trans_lt hη_lt⟩
  have hnet_bounds : ∀ v ∈ (N : Set (EuclideanSpace ℝ (Fin k))),
      1 - δ < ‖(J.comp S) v‖ ∧ ‖(J.comp S) v‖ < 1 + δ := by
    intro v hvN
    have hv_good : |‖J (Φ v g)‖ - M| < δ * M := lt_of_not_ge (hg_not_bad v hvN)
    rw [abs_sub_lt_iff] at hv_good
    have hJSv : ‖(J.comp S) v‖ = M⁻¹ * ‖J (Φ v g)‖ := by
      rw [ContinuousLinearMap.comp_apply, hS_apply v, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hM_pos)]
    rw [hJSv]
    constructor
    · rw [lt_inv_mul_iff₀ hM_pos]
      linarith [hv_good.2]
    · rw [inv_mul_lt_iff₀ hM_pos]
      linarith [hv_good.1]
  have hbounds := (J.comp S).norm_apply_bounds_of_net hnear
    (fun v hv ↦ (hnet_bounds v hv).1) (fun v hv ↦ (hnet_bounds v hv).2) hδ_le
  refine ⟨S, fun a ↦ ⟨?_, ?_⟩⟩
  · calc (1 - ε) * ‖a‖ ≤ (1 - 3 * δ) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
      _ ≤ ‖(J.comp S) a‖ := hbounds.1 a
  · calc ‖(J.comp S) a‖ ≤ (1 + 3 * δ) * ‖a‖ := hbounds.2 a
      _ ≤ (1 + ε) * ‖a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)

end Milman

end TauCeti.Probability

/-! ### Dvoretzky–Rogers orthonormal contact extraction from John's ellipsoid -/

namespace ContinuousLinearEquiv.IsMaxVolumeEllipsoid

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {J : E ≃L[ℝ] F}

private lemma exists_orthonormal_one_half_le_norm_apply_aux (hJ : J.IsMaxVolumeEllipsoid) :
    ∀ m : ℕ, 4 * m ≤ finrank ℝ E →
      ∃ v : Fin m → E, Orthonormal ℝ v ∧ ∀ j : Fin m, (1 / 2 : ℝ) ≤ ‖J (v j)‖
  | 0, _ => ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩, fun j ↦ j.elim0⟩
  | k + 1, hk => by
    have hk_le : 4 * k ≤ finrank ℝ E := by omega
    obtain ⟨v, hv_orth, hv_norm⟩ := exists_orthonormal_one_half_le_norm_apply_aux hJ k hk_le
    obtain ⟨N, u, c, hu, hc, hcsum, hid⟩ := hJ.exists_sum_rankOne_eq_id
    set n := finrank ℝ E
    let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    let V : Submodule ℝ E := Sᗮ
    have hS_dim : finrank ℝ S = k := by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
    have hV_dim : finrank ℝ V = n - k := by
      have hortho : finrank ℝ S + finrank ℝ V = n := Submodule.finrank_add_finrank_orthogonal S
      omega
    let w := stdOrthonormalBasis ℝ V
    have hparseval (r : Fin N) : ‖V.starProjection (u r)‖ ^ 2 = ∑ s, ⟪u r, (w s : E)⟫ ^ 2 := by
      have hproj : V.starProjection (u r) = (V.orthogonalProjectionOnto (u r) : E) := rfl
      rw [hproj, Submodule.norm_coe, ← w.sum_sq_inner_right (V.orthogonalProjectionOnto (u r))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hinner : ⟪w s, V.orthogonalProjectionOnto (u r)⟫ = ⟪(w s : E), u r⟫ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (w s) (u r)
      rw [hinner, real_inner_comm]
    have hjohn_w (s : Fin (finrank ℝ V)) : ∑ r, c r * ⟪u r, (w s : E)⟫ ^ 2 = 1 := by
      have hid_w := congrArg (fun A : E →L[ℝ] E ↦ ⟪(w s : E), A (w s : E)⟫) hid
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, rankOne_apply,
        ContinuousLinearMap.id_apply, inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq,
        Submodule.norm_coe, w.norm_eq_one, one_pow] at hid_w
      rw [← hid_w]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_comm (w s : E) (u r)]
      dsimp
      ring
    have hsum_proj : ∑ r, c r * ‖V.starProjection (u r)‖ ^ 2 = (n - k : ℕ) := by
      simp_rw [hparseval, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hjohn_w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, hV_dim]
    have hexists_r : ∃ r : Fin N, (3 / 4 : ℝ) < ‖V.starProjection (u r)‖ ^ 2 := by
      by_contra! hle
      have hbound : ∑ r, c r * ‖V.starProjection (u r)‖ ^ 2 ≤ (3 / 4 : ℝ) * n := by
        calc ∑ r, c r * ‖V.starProjection (u r)‖ ^ 2
            ≤ ∑ r, c r * (3 / 4 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hle r) (hc r).le
          _ = (∑ r, c r) * (3 / 4 : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = (3 / 4 : ℝ) * n := by rw [hcsum, mul_comm]
      rw [hsum_proj] at hbound
      have hnk : (3 / 4 : ℝ) * n < ((n - k : ℕ) : ℝ) := by
        have hk4 : 4 * (k + 1) ≤ n := hk
        have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]
        have hk_cast : 4 * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hk4
        linarith
      linarith
    obtain ⟨r₀, hr₀⟩ := hexists_r
    set p : E := V.starProjection (u r₀)
    have hp_mem : p ∈ V := V.starProjection_apply_mem (u r₀)
    have hp_pos : 0 < ‖p‖ := by
      by_contra! hp0
      have hpz : ‖p‖ = 0 := le_antisymm hp0 (norm_nonneg _)
      rw [hpz] at hr₀
      norm_num at hr₀
    have hpyth : ‖u r₀ - p‖ ^ 2 + ‖p‖ ^ 2 = 1 := by
      have h1 : u r₀ - p ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (u r₀)
      have horth : ⟪u r₀ - p, p⟫ = 0 := by
        rw [real_inner_comm]
        exact h1 p hp_mem
      have hsum_eq : (u r₀ - p) + p = u r₀ := sub_add_cancel _ _
      have := norm_add_sq_real (u r₀ - p) p
      rw [hsum_eq, (hu r₀).1, horth] at this
      linarith
    have hp_le_one : ‖p‖ ≤ 1 := by
      have hsq : ‖p‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖u r₀ - p‖]
      nlinarith [norm_nonneg p]
    have hrem_lt : ‖u r₀ - p‖ < 1 / 2 := by
      have hsq : ‖u r₀ - p‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (u r₀ - p)]
    let v_last : E := ‖p‖⁻¹ • p
    have hv_last_norm : ‖v_last‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
    have hv_last_J : (1 / 2 : ℝ) ≤ ‖J v_last‖ := by
      have hJp : (1 / 2 : ℝ) ≤ ‖J p‖ := by
        have htri : ‖J (u r₀)‖ ≤ ‖J p‖ + ‖J (u r₀ - p)‖ := by
          calc ‖J (u r₀)‖ = ‖J p + J (u r₀ - p)‖ := by rw [← map_add, add_sub_cancel]
            _ ≤ ‖J p‖ + ‖J (u r₀ - p)‖ := norm_add_le _ _
        have hJrem : ‖J (u r₀ - p)‖ ≤ ‖u r₀ - p‖ := by
          simpa using (J : E →L[ℝ] F).le_of_opNorm_le hJ.norm_le_one (u r₀ - p)
        rw [(hu r₀).2] at htri
        linarith
      have hJvl : ‖J v_last‖ = ‖p‖⁻¹ * ‖J p‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos)]
      have h1_le_inv : 1 ≤ ‖p‖⁻¹ := one_le_inv₀ hp_pos |>.mpr hp_le_one
      calc (1 / 2 : ℝ) = 1 * (1 / 2) := (one_mul _).symm
        _ ≤ ‖p‖⁻¹ * ‖J p‖ := mul_le_mul h1_le_inv hJp (by norm_num) (inv_pos.mpr hp_pos).le
        _ = ‖J v_last‖ := hJvl.symm
    refine ⟨Fin.snoc v v_last, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [Fin.snoc_last, hv_last_norm]
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne', ↓reduceIte]
        have hvj : v j' ∈ S := Submodule.subset_span (Set.mem_range_self j')
        have hvl_mem : v_last ∈ V := V.smul_mem _ hp_mem
        rw [real_inner_comm]
        exact hvl_mem (v j') hvj
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last i').ne, ↓reduceIte]
        have hvi : v i' ∈ S := Submodule.subset_span (Set.mem_range_self i')
        have hvl_mem : v_last ∈ V := V.smul_mem _ hp_mem
        exact hvl_mem (v i') hvi
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        exact orthonormal_iff_ite.mp hv_orth i' j'
    · intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa [Fin.snoc_last] using hv_last_J
      · simpa [Fin.snoc_castSucc] using hv_norm j'

/-- **Dvoretzky–Rogers orthonormal contact lemma.** For a maximal-volume ellipsoid `J : E ≃L[ℝ] F`
from a finite-dimensional real inner product space `E` into a real normed space `F`, whenever
`4 * m ≤ finrank ℝ E`, there exists an orthonormal family `v : Fin m → E` satisfying
`1 / 2 ≤ ‖J (v j)‖` for all `j : Fin m`. -/
theorem exists_orthonormal_one_half_le_norm_apply (hJ : J.IsMaxVolumeEllipsoid) {m : ℕ}
    (hm : 4 * m ≤ finrank ℝ E) :
    ∃ v : Fin m → E, Orthonormal ℝ v ∧ ∀ j : Fin m, (1 / 2 : ℝ) ≤ ‖J (v j)‖ :=
  exists_orthonormal_one_half_le_norm_apply_aux hJ m hm

end ContinuousLinearEquiv.IsMaxVolumeEllipsoid

/-! ### Quantitative finite-dimensional and infinite-dimensional Dvoretzky's theorem -/

namespace TauCeti

/-- Explicit quantitative dimension threshold `N_Dv(k, ε)` for finite-dimensional Dvoretzky's
theorem: a real normed space of dimension at least `dvoretzkyDimBound k ε` admits a
`k`-dimensional linear embedding of `EuclideanSpace ℝ (Fin k)` with distortion `1 ± ε`. -/
def dvoretzkyDimBound (k : ℕ) (ε : ℝ) : ℕ :=
  4 * ⌈exp ((2048 * π ^ 2 / (min ε 1 / 6) ^ 2) *
    (log 2 + (k : ℝ) * log (1 + 2 / (min ε 1 / 6)) + 1))⌉₊

/-- Defining formula for `TauCeti.dvoretzkyDimBound`. -/
theorem dvoretzkyDimBound_def (k : ℕ) (ε : ℝ) :
    dvoretzkyDimBound k ε =
      4 * ⌈exp ((2048 * π ^ 2 / (min ε 1 / 6) ^ 2) *
        (log 2 + (k : ℝ) * log (1 + 2 / (min ε 1 / 6)) + 1))⌉₊ :=
  (rfl)

/-- The Dvoretzky dimension threshold `dvoretzkyDimBound k ε` is strictly positive for all `k : ℕ`
and `ε : ℝ`. -/
theorem dvoretzkyDimBound_pos (k : ℕ) (ε : ℝ) : 0 < dvoretzkyDimBound k ε := by
  rw [dvoretzkyDimBound_def]
  exact Nat.mul_pos (by norm_num) (Nat.ceil_pos.mpr (exp_pos _))

/-- Inner-product preservation for synthesis along an orthonormal family `v : Fin m → E`. -/
private lemma inner_synthesis_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {v : Fin m → E} (hv : Orthonormal ℝ v)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪∑ i, x i • v i, ∑ j, y j • v j⟫ = ⟪x, y⟫ := by
  rw [sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sum]
  have hsum : ∑ j : Fin m, ⟪v i, y j • v j⟫ = y i := by
    have hterm : ∀ j ∈ Finset.univ, ⟪v i, y j • v j⟫ = if i = j then y j else 0 := by
      intro j _
      rw [real_inner_smul_right, orthonormal_iff_ite.mp hv i j]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq Finset.univ i (fun j ↦ y j),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  rw [hsum]
  change x i * y i = y i * x i
  ring

/-- Constructs a `k`-dimensional subspace `G ≤ X` at Banach–Mazur distance `< 1 + ε` from
`EuclideanSpace ℝ (Fin k)` out of an embedding with two-sided distortion `1 ± ε / (ε + 3)`. -/
private lemma exists_submodule_banachMazurDist_lt_of_embedding {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] X)
    (hT : ∀ a : EuclideanSpace ℝ (Fin k),
      (1 - ε / (ε + 3)) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε / (ε + 3)) * ‖a‖) :
    ∃ G : Submodule ℝ X, FiniteDimensional ℝ G ∧ finrank ℝ G = k ∧
      Nonempty (EuclideanSpace ℝ (Fin k) ≃L[ℝ] G) ∧
      banachMazurDist ℝ (EuclideanSpace ℝ (Fin k)) G < 1 + ε := by
  set δ := ε / (ε + 3)
  have hδ : 0 < δ := by positivity
  have hδε : δ * (ε + 3) = ε := div_mul_cancel₀ _ (by positivity)
  have hδ1 : 0 < 1 - δ := by nlinarith
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun a ha ↦ norm_eq_zero.mp ?_
    have := (hT a).1
    rw [ha, norm_zero] at this
    nlinarith [norm_nonneg a]
  let G : Submodule ℝ X := LinearMap.range (T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] X)
  let e₀ : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] G :=
    LinearEquiv.ofInjective (T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] X) hinj
  have hG_dim : finrank ℝ G = k := by
    rw [← e₀.finrank_eq, finrank_euclideanSpace_fin]
  have he (a : EuclideanSpace ℝ (Fin k)) : ‖e₀ a‖ = ‖T a‖ := by
    simp [e₀, G, ← Submodule.norm_coe]
  have hto (a : EuclideanSpace ℝ (Fin k)) : ‖e₀ a‖ ≤ (1 + δ) * ‖a‖ := by
    simpa [he] using (hT a).2
  have hinv (y : G) : ‖e₀.symm y‖ ≤ (1 - δ)⁻¹ * ‖y‖ := by
    obtain ⟨a, rfl⟩ := e₀.surjective y
    simpa [he, le_inv_mul_iff₀ hδ1] using (hT a).1
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] G :=
    e₀.toContinuousLinearEquivOfBounds (1 + δ) (1 - δ)⁻¹ hto hinv
  refine ⟨G, e₀.finiteDimensional, hG_dim, ⟨e⟩, (banachMazurDist_le e).trans_lt ?_⟩
  have h₁ : ‖(e : EuclideanSpace ℝ (Fin k) →L[ℝ] G)‖ ≤ 1 + δ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hto
  have h₂ : ‖(e.symm : G →L[ℝ] EuclideanSpace ℝ (Fin k))‖ ≤ (1 - δ)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hinv
  calc ‖(e : EuclideanSpace ℝ (Fin k) →L[ℝ] G)‖ *
        ‖(e.symm : G →L[ℝ] EuclideanSpace ℝ (Fin k))‖
      ≤ (1 + δ) * (1 - δ)⁻¹ := by gcongr
    _ < 1 + ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hδ1]
      nlinarith

section FiniteDimensionalDvoretzky

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Quantitative finite-dimensional Dvoretzky's theorem.** For any `k : ℕ`, `0 < ε`, and any
finite-dimensional real normed space `F` with `dvoretzkyDimBound k ε ≤ finrank ℝ F`, there exists a
continuous linear embedding `T : EuclideanSpace ℝ (Fin k) →L[ℝ] F` satisfying
`(1 - ε) * ‖a‖ ≤ ‖T a‖ ≤ (1 + ε) * ‖a‖` for all `a : EuclideanSpace ℝ (Fin k)`. -/
theorem exists_almost_euclidean_embedding_of_le_finrank (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hdim : dvoretzkyDimBound k ε ≤ finrank ℝ F) :
    ∃ T : EuclideanSpace ℝ (Fin k) →L[ℝ] F,
      ∀ a : EuclideanSpace ℝ (Fin k),
        (1 - ε) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * ‖a‖ := by
  set n := finrank ℝ F
  set m := n / 4
  have hm4 : 4 * m ≤ n := Nat.mul_div_le n 4
  set δ := min ε 1 / 6
  have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
  have hδ_pos : 0 < δ := div_pos hmin_pos (by norm_num)
  set A := (2048 * π ^ 2 / δ ^ 2) * (log 2 + (k : ℝ) * log (1 + 2 / δ) + 1)
  have hm_ge : ⌈exp A⌉₊ ≤ m := by
    have h1 : 4 * ⌈exp A⌉₊ ≤ n := by
      simpa only [dvoretzkyDimBound_def] using hdim
    omega
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.mpr (exp_pos A)) hm_ge
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  obtain ⟨J, hJ⟩ := exists_isMaxVolumeEllipsoid
    (E := EuclideanSpace ℝ (Fin n)) (F := F) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  obtain ⟨v, hv_orth, hv_norm⟩ := hJ.exists_orthonormal_one_half_le_norm_apply
    (m := m) (by rw [finrank_euclideanSpace_fin]; exact hm4)
  let b_std := EuclideanSpace.basisFun (Fin m) ℝ
  let Φ : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.isometryOfInner
      ((Fintype.linearCombination ℝ v).comp
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap)
      (fun x y ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          WithLp.linearEquiv_apply, Fintype.linearCombination_apply]
        exact inner_synthesis_orthonormal hv_orth x y)
  let J₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] F :=
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] F).comp Φ.toContinuousLinearMap
  have hJ₀_norm : ‖J₀‖ ≤ 1 := by
    calc ‖J₀‖ ≤ ‖(J : EuclideanSpace ℝ (Fin n) →L[ℝ] F)‖ * ‖Φ.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 :=
          mul_le_mul hJ.norm_le_one Φ.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hJ₀_basis : ∀ j : Fin m, (1 / 2 : ℝ) ≤ ‖J₀ (b_std j)‖ := by
    intro j
    have hΦ_bj : Φ (b_std j) = v j := by
      simp [Φ, b_std, EuclideanSpace.basisFun_apply, Fintype.linearCombination_apply]
    simpa [J₀, hΦ_bj] using hv_norm j
  have hM₀_ge : (1 / 2 : ℝ) * √(log (finrank ℝ (EuclideanSpace ℝ (Fin m)))) / 32 ≤
      ∫ x, ‖J₀ x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
    J₀.toLinearMap.mul_sqrt_log_finrank_div_le_integral_norm_comp_stdGaussian b_std
      (by norm_num) hJ₀_basis
  rw [finrank_euclideanSpace_fin] at hM₀_ge
  set M₀ := ∫ x, ‖J₀ x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m))
  have hA_nonneg : 0 ≤ A := by
    have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hlog_net : 0 ≤ log (1 + 2 / δ) := log_nonneg (by linarith [div_pos two_pos hδ_pos])
    positivity
  have hexp_le_m : exp A ≤ (m : ℝ) := (Nat.le_ceil (exp A)).trans (Nat.cast_le.mpr hm_ge)
  have hA_le_logm : A ≤ log (m : ℝ) := by
    rw [← log_exp A]
    exact log_le_log (exp_pos A) hexp_le_m
  have hlogm_nonneg : 0 ≤ log (m : ℝ) := hA_nonneg.trans hA_le_logm
  have hM₀_sq : log (m : ℝ) / 4096 ≤ M₀ ^ 2 := by
    have h1 : √(log (m : ℝ)) / 64 ≤ M₀ := by linarith
    have h2 : (√(log (m : ℝ)) / 64) ^ 2 ≤ M₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rwa [div_pow, sq_sqrt hlogm_nonneg, show (64 : ℝ) ^ 2 = 4096 by norm_num] at h2
  have hexp_bound : log 2 + (k : ℝ) * log (1 + 2 / δ) + 1 ≤
      2 * δ ^ 2 * M₀ ^ 2 / (π ^ 2 * 1 ^ 2) := by
    have hπ_pos : 0 < π ^ 2 := sq_pos_of_pos pi_pos
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hstep1 : (2 * δ ^ 2 / π ^ 2) * (log (m : ℝ) / 4096) ≤
        2 * δ ^ 2 * M₀ ^ 2 / (π ^ 2 * 1 ^ 2) := by
      have := mul_le_mul_of_nonneg_left hM₀_sq (by positivity : 0 ≤ 2 * δ ^ 2 / π ^ 2)
      linarith [show (2 * δ ^ 2 / π ^ 2) * M₀ ^ 2 = 2 * δ ^ 2 * M₀ ^ 2 / (π ^ 2 * 1 ^ 2) by ring]
    have hstep2 : log 2 + (k : ℝ) * log (1 + 2 / δ) + 1 ≤
        (2 * δ ^ 2 / π ^ 2) * (log (m : ℝ) / 4096) := by
      have := mul_le_mul_of_nonneg_left hA_le_logm (by positivity : 0 ≤ δ ^ 2 / (2048 * π ^ 2))
      have hlhs : (δ ^ 2 / (2048 * π ^ 2)) * A = log 2 + (k : ℝ) * log (1 + 2 / δ) + 1 := by
        dsimp [A]
        field_simp [hδ2_pos.ne', hπ_pos.ne']
      have hrhs : (δ ^ 2 / (2048 * π ^ 2)) * log (m : ℝ) =
          (2 * δ ^ 2 / π ^ 2) * (log (m : ℝ) / 4096) := by
        field_simp [hπ_pos.ne']
        ring
      linarith
    linarith
  have hprob : 2 * (1 + 2 / δ) ^ k * exp (-2 * δ ^ 2 * M₀ ^ 2 / (π ^ 2 * 1 ^ 2)) < 1 := by
    have hnet_pos : 0 < 1 + 2 / δ := by linarith [div_pos two_pos hδ_pos]
    have hrew : 2 * (1 + 2 / δ) ^ k = exp (log 2 + (k : ℝ) * log (1 + 2 / δ)) := by
      rw [exp_add, exp_log two_pos, mul_comm (k : ℝ), exp_mul, exp_log hnet_pos, rpow_natCast]
    rw [hrew, ← exp_add]
    have hneg :
        log 2 + (k : ℝ) * log (1 + 2 / δ) + (-2 * δ ^ 2 * M₀ ^ 2 / (π ^ 2 * 1 ^ 2)) < 0 := by
      have heq : -2 * δ ^ 2 * M₀ ^ 2 / (π ^ 2 * 1 ^ 2) =
          -(2 * δ ^ 2 * M₀ ^ 2 / (π ^ 2 * 1 ^ 2)) := by ring
      rw [heq]
      linarith
    exact exp_lt_one_iff.mpr hneg
  obtain ⟨S, hS⟩ :=
    Probability.exists_almost_euclidean_section_of_lt_one J₀ hJ₀_norm one_pos k hε hprob
  exact ⟨J₀.comp S, hS⟩

/-- **Banach–Mazur subspace form of quantitative finite-dimensional Dvoretzky's theorem.** For any
`k : ℕ`, `0 < ε`, and any finite-dimensional real normed space `F` with
`dvoretzkyDimBound k (ε / (ε + 3)) ≤ finrank ℝ F`, there exists a `k`-dimensional subspace `G ≤ F`
linearly isomorphic to `EuclideanSpace ℝ (Fin k)` satisfying
`banachMazurDist ℝ (EuclideanSpace ℝ (Fin k)) G < 1 + ε`. -/
theorem exists_submodule_banachMazurDist_lt_of_le_finrank (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hdim : dvoretzkyDimBound k (ε / (ε + 3)) ≤ finrank ℝ F) :
    ∃ G : Submodule ℝ F, finrank ℝ G = k ∧
      Nonempty (EuclideanSpace ℝ (Fin k) ≃L[ℝ] G) ∧
      banachMazurDist ℝ (EuclideanSpace ℝ (Fin k)) G < 1 + ε := by
  obtain ⟨T, hT⟩ := exists_almost_euclidean_embedding_of_le_finrank (F := F) k
    (div_pos hε (by positivity)) hdim
  obtain ⟨G, _, hG_dim, hEquiv, hdist⟩ := exists_submodule_banachMazurDist_lt_of_embedding hε T hT
  exact ⟨G, hG_dim, hEquiv, hdist⟩

end FiniteDimensionalDvoretzky

/-! ### Infinite-dimensional Dvoretzky's theorem and finite representability -/

section InfiniteDimensionalDvoretzky

/-- Every infinite-dimensional real vector space contains a finite-dimensional subspace of any
prescribed natural dimension `n`. -/
private lemma exists_submodule_finrank_eq_of_not_finiteDimensional {X : Type*}
    [AddCommGroup X] [Module ℝ X] (hX : ¬FiniteDimensional ℝ X) (n : ℕ) :
    ∃ F : Submodule ℝ X, FiniteDimensional ℝ F ∧ finrank ℝ F = n := by
  have hrank : (n : Cardinal) ≤ Module.rank ℝ X := by
    refine Cardinal.natCast_lt_aleph0.le.trans ?_
    by_contra! hlt
    exact hX (Module.rank_lt_aleph0_iff.mp hlt)
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
  refine ⟨Submodule.span ℝ (Set.range f),
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f), ?_⟩
  rw [finrank_span_eq_card hf, Fintype.card_fin]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Infinite-dimensional Dvoretzky's theorem (embedding form).** In any infinite-dimensional real
normed space `X` (without assuming completeness), for every `k : ℕ` and `0 < ε` there exists a
continuous linear map `T : EuclideanSpace ℝ (Fin k) →L[ℝ] X` satisfying
`(1 - ε) * ‖a‖ ≤ ‖T a‖ ≤ (1 + ε) * ‖a‖` for all `a : EuclideanSpace ℝ (Fin k)`. -/
theorem exists_almost_euclidean_embedding_of_not_finiteDimensional
    (hX : ¬FiniteDimensional ℝ X) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : EuclideanSpace ℝ (Fin k) →L[ℝ] X,
      ∀ a : EuclideanSpace ℝ (Fin k),
        (1 - ε) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * ‖a‖ := by
  obtain ⟨F, hF_fin, hF_dim⟩ :=
    exists_submodule_finrank_eq_of_not_finiteDimensional hX (dvoretzkyDimBound k ε)
  obtain ⟨T₀, hT₀⟩ :=
    exists_almost_euclidean_embedding_of_le_finrank (F := F) k hε hF_dim.ge
  refine ⟨F.subtypeL.comp T₀, fun a ↦ ?_⟩
  simpa [Submodule.subtypeL_apply, Submodule.norm_coe] using hT₀ a

/-- **Infinite-dimensional Dvoretzky's theorem (Banach–Mazur subspace form).** Every
infinite-dimensional real normed space `X` contains, for every `k : ℕ` and `0 < ε`, a
finite-dimensional linear subspace `G ≤ X` of dimension `finrank ℝ G = k` linearly isomorphic to
`EuclideanSpace ℝ (Fin k)` with `banachMazurDist ℝ (EuclideanSpace ℝ (Fin k)) G < 1 + ε`. -/
theorem exists_submodule_banachMazurDist_lt_of_not_finiteDimensional
    (hX : ¬FiniteDimensional ℝ X) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Submodule ℝ X, FiniteDimensional ℝ G ∧ finrank ℝ G = k ∧
      Nonempty (EuclideanSpace ℝ (Fin k) ≃L[ℝ] G) ∧
      banachMazurDist ℝ (EuclideanSpace ℝ (Fin k)) G < 1 + ε := by
  obtain ⟨T, hT⟩ := exists_almost_euclidean_embedding_of_not_finiteDimensional hX k
    (ε := ε / (ε + 3)) (div_pos hε (by positivity))
  exact exists_submodule_banachMazurDist_lt_of_embedding hε T hT

end InfiniteDimensionalDvoretzky

section FiniteRepresentability

/-- **Dvoretzky's finite representability theorem.** Every real inner product space `H` is finitely
representable in every infinite-dimensional real normed space `X` (without assuming completeness of
either `H` or `X`). -/
theorem finitelyRepresentable_of_innerProductSpace {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬FiniteDimensional ℝ X) :
    FinitelyRepresentable ℝ H X := by
  rw [finitelyRepresentable_iff]
  intro S hS ε hε
  let U : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ S)) := (stdOrthonormalBasis ℝ S).repr
  obtain ⟨T, hT⟩ := exists_almost_euclidean_embedding_of_not_finiteDimensional hX (finrank ℝ S) hε
  refine ⟨T.comp U.toContinuousLinearEquiv.toContinuousLinearMap, fun x ↦ ?_⟩
  have hUx : ‖U x‖ = ‖x‖ := U.norm_map x
  simpa [hUx] using hT (U x)

/-- The sequence space `ℓ₂(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`) is finitely representable in every
infinite-dimensional real normed space `X`. -/
theorem finitelyRepresentable_lp_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ¬FiniteDimensional ℝ X) :
    FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) 2) X :=
  finitelyRepresentable_of_innerProductSpace hX

end FiniteRepresentability

/-! ### Concrete non-vacuity and separation witnesses on `ℓ_p(ℕ, ℝ)` -/

section Witnesses

/-- Every real sequence space `lp (fun _ : ℕ ↦ ℝ) p` is infinite-dimensional over `ℝ`. -/
private lemma not_finiteDimensional_lp {p : ℝ≥0∞} :
    ¬FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) p) := by
  intro hfin
  let evalLM (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) p →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hli : LinearIndependent ℝ (fun i : ℕ ↦ lp.single p i (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hi_eval := congrArg (evalLM i) hg
    rw [map_sum, map_zero] at hi_eval
    have hsum : ∑ j ∈ s, evalLM i (g j • lp.single p j (1 : ℝ)) = g i := by
      have hterm : ∀ j ∈ s, evalLM i (g j • lp.single p j (1 : ℝ)) = if i = j then g j else 0 := by
        intro j _
        change g j * (Pi.single j (1 : ℝ) : ℕ → ℝ) i = if i = j then g j else 0
        rcases eq_or_ne i j with rfl | hij
        · simp
        · rw [Pi.single_eq_of_ne hij, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i g,
        ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    rwa [← hsum]
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- No infinite-dimensional real normed space is finitely representable in a finite-dimensional real
normed space. -/
private lemma not_finitelyRepresentable_of_not_finiteDimensional_of_finiteDimensional
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hE : ¬FiniteDimensional ℝ E) :
    ¬FinitelyRepresentable ℝ E F := by
  intro hFR
  obtain ⟨S, hS_fin, hS_dim⟩ :=
    exists_submodule_finrank_eq_of_not_finiteDimensional hE (finrank ℝ F + 1)
  obtain ⟨T, hT⟩ := finitelyRepresentable_iff.mp hFR S hS_fin (1 / 2) (by norm_num)
  have hinj : Function.Injective (T : S →ₗ[ℝ] F) := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx ↦ norm_eq_zero.mp ?_
    have := (hT x).1
    rw [hx, norm_zero] at this
    nlinarith [norm_nonneg x]
  have hle : finrank ℝ S ≤ finrank ℝ F := LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-- Positive `[Nontrivial]` witness: `ℓ₂(ℕ, ℝ)` is finitely representable in `ℓ₁(ℕ, ℝ)`. -/
theorem finitelyRepresentable_lp_two_lp_one :
    FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 1) :=
  finitelyRepresentable_lp_two not_finiteDimensional_lp

/-- Negative `[Nontrivial]` witness: `ℓ₂(ℕ, ℝ)` is not finitely representable in the
finite-dimensional real normed space `ℝ`. -/
theorem not_finitelyRepresentable_lp_two_real :
    ¬FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ :=
  not_finitelyRepresentable_of_not_finiteDimensional_of_finiteDimensional not_finiteDimensional_lp

end Witnesses

end TauCeti

end
