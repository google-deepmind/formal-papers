module

public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.SymbolicDynamics.Chacon
public import PaperLib.Dynamics.SymbolicDynamics.Toeplitz

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Measure-Theoretic Weak Mixing of the Chacón Subshift

This module proves that the unique shift-invariant Borel probability measure on the binary Chacón
subshift `Dynamics.chaconSubshift` is measure-theoretically weakly mixing
(`Dynamics.isWeaklyMixing_chaconSubshift`), together with the general invertible Koopman
point-spectrum criterion for weak mixing on probability spaces and non-Toeplitz / discrete-spectrum
separation consequences:

1. **Koopman point-spectrum criterion for weak mixing
   (`Ergodic.isWeaklyMixing_of_koopmanPointSpectrum_subset_singleton`)**:
   If `T : X → X` is an ergodic probability-preserving transformation admitting a measure-preserving
   almost-everywhere inverse `S : X → X` (`T ∘ S =ᵐ[μ] id`), and every measurable Koopman
   eigenfunction of `T` has eigenvalue `1` (`koopmanPointSpectrum T μ ⊆ {1}`), then `T` is weakly
   mixing (`IsWeaklyMixing T μ`). The proof constructs the Hilbert–Schmidt Riesz operator
   `hsKernelOp K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` associated with any `(Prod.map T T)`-invariant centered
   bounded kernel `K ∈ Lp ℂ 2 (μ.prod μ)` via `InnerProductSpace.toDual` and `TauCeti`'s
   `Lp.prodMul` + `HilbertBasis.prod`, proves compactness from finite-rank approximations along the
   product Hilbert basis, applies the spectral theorem for compact self-adjoint operators
   (`ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero`,
   `ContinuousLinearMap.finite_dimensional_eigenspace`) and complex triangularizability
   (`Module.End.exists_eigenvalue`) to extract a Koopman eigenvector on any nonzero eigenspace of
   `(hsKernelOp K)† ∘ (hsKernelOp K)`, and concludes `Ergodic (Prod.map T T) (μ.prod μ)`.
2. **Trivial Koopman point spectrum and weak mixing of `chaconSubshift`**:
   Approximating any unit-modulus Koopman eigenfunction `f` of `chaconSubshift.restrictShift 1` in
   `L²` by continuous cylinder observables on `[-M, M]` and comparing Copy 1 vs Copy 2 (shift `h_n`)
   against Copy 2 vs Copy 3 (shift `h_n + 1` across the `[true]` spacer) in
   `chaconWord (n + 1) = B_n ++ B_n ++ [true] ++ B_n`, we obtain both `c ^ h_n → 1` and
   `c ^ (h_n + 1) → 1`, forcing `c = 1` (`eq_one_of_isKoopmanEigenfunction_chaconSubshift`,
   `koopmanPointSpectrum_chaconSubshift_eq_singleton`). Applying the Hilbert–Schmidt criterion
   yields `isWeaklyMixing_chaconSubshift` and `ergodic_prod_self_chaconSubshift`.
3. **Absence of discrete spectrum and non-Toeplitz separation**:
   Because `chaconSubshift` is infinite and minimal, its unique invariant probability measure gives
   nontrivial mass `(0, 1)` to `[true]` at coordinate `0`, so `chaconSubshift` fails to have
   discrete spectrum (`not_hasDiscreteSpectrum_chaconSubshift`). Moreover, no point of
   `chaconSubshift` is a Toeplitz point (`not_isToeplitzPoint_of_mem_chaconSubshift`,
   `not_isToeplitz_chaconSubshift`), providing a canonical strictly ergodic, zero-entropy, weakly
   mixing subshift (`exists_nontrivial_strictlyErgodic_isWeaklyMixing_zeroEntropy`).

## Main declarations

- `MeasureTheory.Ergodic.isWeaklyMixing_of_koopmanPointSpectrum_subset_singleton`
- `MeasureTheory.Ergodic.isWeaklyMixing_iff_koopmanPointSpectrum_eq_singleton`
- `Dynamics.eq_one_of_isKoopmanEigenfunction_chaconSubshift`
- `Dynamics.koopmanPointSpectrum_chaconSubshift_eq_singleton`
- `Dynamics.isWeaklyMixing_chaconSubshift`
- `Dynamics.ergodic_prod_self_chaconSubshift`
- `Dynamics.not_hasDiscreteSpectrum_chaconSubshift`
- `Dynamics.not_isToeplitzPoint_of_mem_chaconSubshift`, `Dynamics.not_isToeplitz_chaconSubshift`
- `Dynamics.exists_nontrivial_strictlyErgodic_isWeaklyMixing_zeroEntropy`
-/

@[expose] public section

open ComplexConjugate ENNReal Filter Function InnerProductSpace MeasureTheory
  SymbolicDynamics.FullShift Topology

namespace MeasureTheory

/-! ### 1. Hilbert–Schmidt Koopman Criterion for Weak Mixing of Invertible Transformations -/

section KoopmanWeakMixingCriterion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Continuous linear functional `v ↦ ⟪K, Lp.prodMul v (star u)⟫_ℂ` on `Lp ℂ 2 μ` induced by a
square-integrable kernel `K : Lp ℂ 2 (μ.prod μ)` and a vector `u : Lp ℂ 2 μ`. -/
private noncomputable def hsFunctional (K : Lp ℂ 2 (μ.prod μ)) (u : Lp ℂ 2 μ) :
    Lp ℂ 2 μ →L[ℂ] ℂ :=
  (innerSL ℂ K).comp ((Lp.prodMulL ℂ).flip (star u))

omit [IsProbabilityMeasure μ] in
private lemma hsFunctional_apply (K : Lp ℂ 2 (μ.prod μ)) (u v : Lp ℂ 2 μ) :
    hsFunctional K u v = ⟪K, Lp.prodMul v (star u)⟫_ℂ := by
  simp [hsFunctional]

private lemma norm_hsFunctional_apply_le (K : Lp ℂ 2 (μ.prod μ)) (u v : Lp ℂ 2 μ) :
    ‖hsFunctional K u v‖ ≤ ‖K‖ * ‖u‖ * ‖v‖ := by
  rw [hsFunctional_apply]
  calc
    ‖⟪K, Lp.prodMul v (star u)⟫_ℂ‖ ≤ ‖K‖ * ‖Lp.prodMul v (star u)‖ := norm_inner_le_norm _ _
    _ = ‖K‖ * (‖v‖ * ‖star u‖) := by rw [Lp.norm_prodMul]
    _ = ‖K‖ * ‖u‖ * ‖v‖ := by rw [norm_star]; ring

/-- Hilbert–Schmidt integral operator `hsKernelOp K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` characterized by
`⟪hsKernelOp K u, v⟫_ℂ = ⟪K, Lp.prodMul v (star u)⟫_ℂ` for all `u, v : Lp ℂ 2 μ`. -/
private noncomputable def hsKernelOp (K : Lp ℂ 2 (μ.prod μ)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun u := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm (hsFunctional K u)
      map_add' u₁ u₂ := by
        have hfun : hsFunctional K (u₁ + u₂) = hsFunctional K u₁ + hsFunctional K u₂ := by
          ext v
          simp [hsFunctional_apply, star_add, Lp.prodMul_add_right, inner_add_right]
        rw [hfun, map_add]
      map_smul' c u := by
        have hfun : hsFunctional K (c • u) = starRingEnd ℂ c • hsFunctional K u := by
          ext v
          simp [hsFunctional_apply, star_smul, Lp.prodMul_smul_right, inner_smul_right]
        rw [RingHom.id_apply, hfun, LinearIsometryEquiv.map_smulₛₗ]
        simp }
    ‖K‖ fun u ↦ by
      change ‖(InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm (hsFunctional K u)‖ ≤ ‖K‖ * ‖u‖
      rw [LinearIsometryEquiv.norm_map]
      exact (hsFunctional K u).opNorm_le_bound (mul_nonneg (norm_nonneg K) (norm_nonneg u))
        (norm_hsFunctional_apply_le K u)

private lemma inner_left_hsKernelOp (K : Lp ℂ 2 (μ.prod μ)) (u v : Lp ℂ 2 μ) :
    ⟪hsKernelOp K u, v⟫_ℂ = ⟪K, Lp.prodMul v (star u)⟫_ℂ := by
  change ⟪(InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm (hsFunctional K u), v⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply, hsFunctional_apply]

private lemma inner_right_hsKernelOp (K : Lp ℂ 2 (μ.prod μ)) (u v : Lp ℂ 2 μ) :
    ⟪v, hsKernelOp K u⟫_ℂ = ⟪Lp.prodMul v (star u), K⟫_ℂ := by
  rw [← inner_conj_symm, inner_left_hsKernelOp, inner_conj_symm]

private lemma norm_hsKernelOp_le (K : Lp ℂ 2 (μ.prod μ)) : ‖hsKernelOp K‖ ≤ ‖K‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg K) _

private lemma hsKernelOp_sub (K₁ K₂ : Lp ℂ 2 (μ.prod μ)) :
    hsKernelOp (K₁ - K₂) = hsKernelOp K₁ - hsKernelOp K₂ := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [sub_apply, inner_sub_left, inner_left_hsKernelOp, inner_left_hsKernelOp,
    inner_left_hsKernelOp, inner_sub_left]

private lemma hsKernelOp_prodMul (a b : Lp ℂ 2 μ) :
    hsKernelOp (Lp.prodMul a b) = (innerSL ℂ (star b)).smulRight a := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [inner_left_hsKernelOp, Lp.inner_prodMul, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_smul_left]
  have hstar : ⟪b, star u⟫_ℂ = conj ⟪star b, u⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star b, Lp.coeFn_star u] with x hbx hux
    simp [hbx, hux, mul_comm]
  rw [hstar, mul_comm]

private lemma isCompactOperator_hsKernelOp (K : Lp ℂ 2 (μ.prod μ)) :
    IsCompactOperator (hsKernelOp K) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  let B := b.prod b
  have hclosed : IsClosed {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  let S : Submodule ℂ (Lp ℂ 2 (μ.prod μ)) :=
    Submodule.span ℂ (Set.range fun ij : ι × ι ↦ B ij)
  have hmem_span : ∀ G ∈ S, IsCompactOperator (hsKernelOp G) := by
    intro G hG
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hG
    · rintro _ ⟨ij, rfl⟩
      dsimp only
      rw [show B ij = Lp.prodMul (b ij.1) (b ij.2) from HilbertBasis.prod_apply b b ij,
        hsKernelOp_prodMul]
      refine LinearMap.HasFiniteRange.isCompactOperator ?_
      have hle : LinearMap.range (((innerSL ℂ (star (b ij.2))).smulRight (b ij.1)).toLinearMap) ≤
          Submodule.span ℂ ({b ij.1} : Set (Lp ℂ 2 μ)) := by
        rintro w ⟨u, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨⟪star (b ij.2), u⟫_ℂ, by simp⟩
      have hfd_span : FiniteDimensional ℂ (Submodule.span ℂ ({b ij.1} : Set (Lp ℂ 2 μ))) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
      have : FiniteDimensional ℂ
          (LinearMap.range (((innerSL ℂ (star (b ij.2))).smulRight (b ij.1)).toLinearMap)) :=
        Submodule.finiteDimensional_of_le hle
      exact Submodule.FG.of_finite
    · have h0 : hsKernelOp (0 : Lp ℂ 2 (μ.prod μ)) = 0 := by
        simpa using hsKernelOp_sub (0 : Lp ℂ 2 (μ.prod μ)) 0
      rw [h0]
      exact isCompactOperator_zero
    · intro G₁ G₂ _ _ h₁ h₂
      have hadd : hsKernelOp (G₁ + G₂) = hsKernelOp G₁ + hsKernelOp G₂ := by
        have h := hsKernelOp_sub (G₁ + G₂) G₂
        rw [add_sub_cancel_right] at h
        exact eq_add_of_sub_eq h.symm
      rw [hadd]
      exact h₁.add h₂
    · intro c G _ hG'
      have hsmul : hsKernelOp (c • G) = c • hsKernelOp G := by
        refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
        rw [smul_apply, inner_smul_left, inner_left_hsKernelOp, inner_left_hsKernelOp,
          inner_smul_left]
      rw [hsmul]
      exact hG'.smul c
  have hdense : Dense (S : Set (Lp ℂ 2 (μ.prod μ))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr B.dense_span
  refine (Metric.mem_of_closed' hclosed).mpr fun ε hε ↦ ?_
  obtain ⟨G, hGS, hdist⟩ := Metric.mem_closure_iff.mp (hdense K) ε hε
  refine ⟨hsKernelOp G, hmem_span G hGS, ?_⟩
  rw [dist_eq_norm, ← hsKernelOp_sub]
  exact (norm_hsKernelOp_le (K - G)).trans_lt (by rwa [← dist_eq_norm])

/-- **Koopman point-spectrum criterion for weak mixing.** Let `T : X → X` be an ergodic
probability-preserving map admitting a measure-preserving almost-everywhere right inverse `S`
(`T ∘ S =ᵐ[μ] id`). If `koopmanPointSpectrum T μ ⊆ {1}`, then `IsWeaklyMixing T μ`. -/
theorem Ergodic.isWeaklyMixing_of_koopmanPointSpectrum_subset_singleton
    {T S : X → X} (hT : Ergodic T μ) (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id)
    (hspec : koopmanPointSpectrum T μ ⊆ {1}) :
    IsWeaklyMixing T μ := by
  have hmp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  have hmp_prod : MeasurePreserving (Prod.map T T) (μ.prod μ) (μ.prod μ) := hmp.prod hmp
  rw [hmp.isWeaklyMixing_iff_ergodic_prod_self]
  refine Ergodic.of_preimage_eq hmp_prod fun E hE hE_inv ↦ ?_
  let g : X × X → ℂ := E.indicator 1
  have hg_meas : Measurable g := measurable_const.indicator hE
  have hg_inv : ∀ p : X × X, g (Prod.map T T p) = g p := fun p ↦ by
    have hp : Prod.map T T p ∈ E ↔ p ∈ E := by
      change p ∈ Prod.map T T ⁻¹' E ↔ p ∈ E; rw [hE_inv]
    by_cases h : p ∈ E
    · simp [g, h, hp.mpr h]
    · simp [g, h, mt hp.mp h]
  have hg_bound : ∀ p, ‖g p‖ ≤ 1 := fun p ↦ by
    by_cases h : p ∈ E <;> simp [g, h]
  let m : X → ℂ := fun x ↦ ∫ y, g (x, y) ∂μ
  have hm_sm : StronglyMeasurable m := hg_meas.stronglyMeasurable.integral_prod_right'
  have hg_slice_meas : ∀ z : X, Measurable (fun y : X ↦ g (z, y)) := fun z ↦
    hg_meas.comp ((measurable_const (a := z)).prodMk measurable_id)
  have hm_inv : m ∘ T = m := funext fun x ↦ by
    dsimp [m, Function.comp_apply]
    have hmap : ∫ y, g (T x, y) ∂μ = ∫ y, g (T x, T y) ∂μ := by
      have h1 := integral_map hmp.aemeasurable (f := fun y ↦ g (T x, y))
        (by rw [hmp.map_eq]; exact (hg_slice_meas (T x)).aestronglyMeasurable)
      rwa [hmp.map_eq] at h1
    rw [hmap]
    exact integral_congr_ae (.of_forall fun y ↦ hg_inv (x, y))
  obtain ⟨c₀, hc₀⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hm_sm.aestronglyMeasurable
    (Eventually.of_forall (congrFun hm_inv))
  let h_fn : X × X → ℂ := fun p ↦ g p - c₀
  have hh_meas : Measurable h_fn := hg_meas.sub measurable_const
  have hh_inv : ∀ p : X × X, h_fn (Prod.map T T p) = h_fn p := fun p ↦ by
    dsimp [h_fn]; rw [hg_inv]
  have hc₀_le : ‖c₀‖ ≤ 1 := by
    obtain ⟨x₀, hx₀⟩ := hc₀.exists
    dsimp [Function.const] at hx₀
    rw [← hx₀]
    calc
      ‖∫ y, g (x₀, y) ∂μ‖ ≤ ∫ y, ‖g (x₀, y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono (Integrable.of_bound (hg_slice_meas x₀).aestronglyMeasurable.norm 1
          (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg_bound _))
          (integrable_const 1) fun y ↦ hg_bound (x₀, y)
      _ = 1 := by simp
  have hh_memLp : MemLp h_fn 2 (μ.prod μ) :=
    MemLp.of_bound hh_meas.aestronglyMeasurable 2 (.of_forall fun p ↦ by
      dsimp [h_fn]
      exact (norm_sub_le _ _).trans (by linarith [hg_bound p]))
  let H : Lp ℂ 2 (μ.prod μ) := hh_memLp.toLp h_fn
  have hH_coe : ⇑H =ᵐ[μ.prod μ] h_fn := hh_memLp.coeFn_toLp
  have hrow_zero : ∀ᵐ x ∂μ, ∫ y, h_fn (x, y) ∂μ = 0 := by
    filter_upwards [hc₀] with x hx
    dsimp [h_fn, Function.const] at hx ⊢
    have hint_g : Integrable (fun y ↦ g (x, y)) μ :=
      Integrable.of_bound (hg_slice_meas x).aestronglyMeasurable 1
        (.of_forall fun y ↦ hg_bound (x, y))
    rw [integral_sub hint_g (integrable_const c₀), integral_const]
    simpa [m, smul_eq_mul] using sub_eq_zero.mpr hx
  let u₁ : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)
  have hu₁_coe : (⇑u₁ : X → ℂ) =ᵐ[μ] Function.const X 1 :=
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ Set.univ) (c := (1 : ℂ))).trans (.of_forall fun _ ↦ by simp)
  have hH_u₁ : hsKernelOp H u₁ = 0 := by
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [inner_zero_left, inner_left_hsKernelOp, L2.inner_def]
    have hprod_int : Integrable (fun p : X × X ↦ conj (h_fn p) * v p.1) (μ.prod μ) := by
      have hm1 : MemLp (fun p : X × X ↦ conj (h_fn p)) 2 (μ.prod μ) :=
        MemLp.of_bound (Complex.continuous_conj.comp_aestronglyMeasurable
          hh_meas.aestronglyMeasurable) 2 (.of_forall fun p ↦ by
            rw [Complex.norm_conj]; dsimp [h_fn]
            exact (norm_sub_le _ _).trans (by linarith [hg_bound p]))
      have hm2 : MemLp (fun p : X × X ↦ v p.1) 2 (μ.prod μ) := by
        simpa [one_mul] using (Lp.memLp v).mul_prod
          (memLp_const (1 : ℂ) : MemLp (fun _ : X ↦ (1 : ℂ)) 2 μ)
      exact hm1.integrable_mul hm2
    have hae_eq : (fun p : X × X ↦ ⟪H p, Lp.prodMul v (star u₁) p⟫_ℂ) =ᵐ[μ.prod μ]
        fun p : X × X ↦ conj (h_fn p) * v p.1 := by
      filter_upwards [hH_coe, Lp.coeFn_prodMul v (star u₁),
        Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (Lp.coeFn_star u₁),
        Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hu₁_coe] with p hpH hpm hps hp1
      rw [hpH, hpm, hps, Pi.star_apply, hp1]
      simp [mul_comm]
    rw [integral_congr_ae hae_eq, integral_prod _ hprod_int]
    have hx_zero : ∀ᵐ x ∂μ, ∫ y, conj (h_fn (x, y)) * v x ∂μ = 0 := by
      filter_upwards [hrow_zero] with x hx
      rw [integral_mul_const, integral_conj, hx, map_zero, zero_mul]
    rw [integral_congr_ae hx_zero, integral_zero]
  let U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢEquiv ℂ hmp hS hTS
  have hU_comm : ∀ w : Lp ℂ 2 μ, hsKernelOp H (U w) = U (hsKernelOp H w) := fun w ↦ by
    refine ext_inner_right ℂ fun z ↦ ?_
    have h1 : ⟪U (hsKernelOp H w), z⟫_ℂ = ⟪hsKernelOp H w, U.symm z⟫_ℂ := by
      simpa using U.inner_map_map (hsKernelOp H w) (U.symm z)
    rw [h1, inner_left_hsKernelOp, inner_left_hsKernelOp]
    have hS_prod : MeasurePreserving (Prod.map S S) (μ.prod μ) (μ.prod μ) := hS.prod hS
    have hTS_prod : Prod.map T T ∘ Prod.map S S =ᵐ[μ.prod μ] id := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hTS,
        Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hTS] with p hp1 hp2
      exact Prod.ext hp1 hp2
    let UP : Lp ℂ 2 (μ.prod μ) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod μ) :=
      Lp.compMeasurePreservingₗᵢEquiv ℂ hmp_prod hS_prod hTS_prod
    have hUP_H : UP H = H := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp_prod hS_prod hTS_prod H,
        hmp_prod.quasiMeasurePreserving.ae_eq_comp hH_coe, hH_coe] with p hp1 hp2 hp3
      exact hp1.trans (hp2.trans ((hh_inv p).trans hp3.symm))
    have hUP_prod : UP.symm (Lp.prodMul z (star (U w))) = Lp.prodMul (U.symm z) (star w) := by
      have hUW : UP (Lp.prodMul (U.symm z) (star w)) = Lp.prodMul z (star (U w)) := by
        have hzz : ⇑z =ᵐ[μ] (⇑(U.symm z)) ∘ T := by
          have h := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp hS hTS (U.symm z)
          change ⇑(U (U.symm z)) =ᵐ[μ] ⇑(U.symm z) ∘ T at h
          rwa [U.apply_symm_apply] at h
        apply Lp.ext
        filter_upwards [
          Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp_prod hS_prod hTS_prod
            (Lp.prodMul (U.symm z) (star w)),
          hmp_prod.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul (U.symm z) (star w)),
          Lp.coeFn_prodMul z (star (U w)),
          Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hzz,
          Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (Lp.coeFn_star (U w)),
          Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
            (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp hS hTS w),
          Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
            (hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star w))] with
          p hpUP hpm1 hpm2 hpz hpsu hpuw hpsw
        rw [hpUP, hpm1, hpm2]
        dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd] at hpz hpuw hpsw ⊢
        rw [← hpz, hpsw, Pi.star_apply, hpsu, Pi.star_apply]
        have hpuw' : (⇑(U w)) p.2 = (⇑w) (T p.2) := hpuw
        rw [hpuw']
      rw [← hUW, UP.symm_apply_apply]
    calc
      ⟪H, Lp.prodMul z (star (U w))⟫_ℂ
          = ⟪UP H, Lp.prodMul z (star (U w))⟫_ℂ := by rw [hUP_H]
      _ = ⟪H, UP.symm (Lp.prodMul z (star (U w)))⟫_ℂ := by
            simpa using UP.inner_map_map H (UP.symm (Lp.prodMul z (star (U w))))
      _ = ⟪H, Lp.prodMul (U.symm z) (star w)⟫_ℂ := by rw [hUP_prod]
  let A_op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := hsKernelOp H
  let B_op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ContinuousLinearMap.adjoint A_op ∘L A_op
  have hB_comp : IsCompactOperator B_op :=
    (isCompactOperator_hsKernelOp H).clm_comp (ContinuousLinearMap.adjoint A_op)
  have hB_symm : B_op.IsSymmetric := fun x y ↦ by
    dsimp [B_op]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hU_adj_comm : ∀ w : Lp ℂ 2 μ,
      ContinuousLinearMap.adjoint A_op (U w) = U (ContinuousLinearMap.adjoint A_op w) := fun w ↦ by
    refine ext_inner_left ℂ fun z ↦ ?_
    calc
      ⟪z, ContinuousLinearMap.adjoint A_op (U w)⟫_ℂ
          = ⟪A_op z, U w⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A_op z (U w)
      _ = ⟪U.symm (A_op z), w⟫_ℂ := by
            simpa using U.inner_map_map (U.symm (A_op z)) w
      _ = ⟪A_op (U.symm z), w⟫_ℂ := by
            have h := hU_comm (U.symm z)
            rw [U.apply_symm_apply] at h
            rw [h, U.symm_apply_apply]
      _ = ⟪U.symm z, ContinuousLinearMap.adjoint A_op w⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right A_op (U.symm z) w).symm
      _ = ⟪z, U (ContinuousLinearMap.adjoint A_op w)⟫_ℂ := by
            simpa using (U.inner_map_map (U.symm z) (ContinuousLinearMap.adjoint A_op w)).symm
  have hB_U_comm : ∀ w : Lp ℂ 2 μ, B_op (U w) = U (B_op w) := fun w ↦ by
    dsimp [B_op]; rw [hU_comm, hU_adj_comm]
  have hB_u₁ : B_op u₁ = 0 := by dsimp [B_op, A_op]; rw [hH_u₁, map_zero]
  have hB_zero : B_op = 0 := by
    refine (B_op.eq_zero_of_forall_hasEigenvalue_eq_zero hB_comp hB_symm).mp fun c hc ↦ ?_
    by_contra hc_ne
    let V : Submodule ℂ (Lp ℂ 2 μ) := Module.End.eigenspace B_op.toLinearMap c
    have hV_fd : FiniteDimensional ℂ V := B_op.finite_dimensional_eigenspace hB_comp c hc_ne
    have hV_nt : Nontrivial V := by
      obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
      exact ⟨⟨0, V.zero_mem⟩, ⟨w, hw.1⟩, fun h ↦ hw.2 (Subtype.mk_eq_mk.mp h).symm⟩
    have hU_maps : ∀ w ∈ V, U w ∈ V := fun w hw ↦ by
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      change B_op (U w) = c • U w
      rw [hB_U_comm]
      exact (U.map_smul c w).symm ▸ congrArg U hw
    let UV : Module.End ℂ V :=
      { toFun w := ⟨U w.val, hU_maps w.val w.property⟩
        map_add' w₁ w₂ := Subtype.ext (U.map_add w₁.val w₂.val)
        map_smul' a w := Subtype.ext (U.map_smul a w.val) }
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue UV
    obtain ⟨w, hw_eig⟩ := hlam.exists_hasEigenvector
    have hw_ne : (w : Lp ℂ 2 μ) ≠ 0 := fun h0 ↦ hw_eig.2 (Subtype.ext h0)
    have hw_U : Lp.compMeasurePreservingₗᵢ ℂ T hmp w.val = lam • w.val := by
      have h1 : (UV w : Lp ℂ 2 μ) = lam • w.val := congrArg Subtype.val hw_eig.apply_eq_smul
      simpa [UV, U] using h1
    have hkf : IsKoopmanEigenfunction T μ lam w.val :=
      hmp.isKoopmanEigenfunction_of_koopman_smul hw_ne hw_U
    have hlam1 : lam = 1 := Set.mem_singleton_iff.mp (hspec hkf.mem_koopmanPointSpectrum)
    rw [hlam1, one_smul] at hw_U
    have hw_const_kf : IsKoopmanEigenfunction T μ 1 u₁ := by
      refine (isKoopmanEigenfunction_const_one T (IsProbabilityMeasure.ne_zero μ)).congr_ae
        hmp.quasiMeasurePreserving hu₁_coe.symm
    have hw_kf1 : IsKoopmanEigenfunction T μ 1 w.val := hlam1 ▸ hkf
    obtain ⟨a, _, ha_ae⟩ :=
      Ergodic.exists_smul_of_isKoopmanEigenfunction_of_isFiniteMeasure hT hw_const_kf hw_kf1
    have hw_eq_u₁ : w.val = a • u₁ := Lp.ext <| ha_ae.trans (Lp.coeFn_smul a u₁).symm
    have hBw : B_op w.val = c • w.val := Module.End.mem_eigenspace_iff.mp w.property
    rw [hw_eq_u₁, map_smul, hB_u₁, smul_zero] at hBw
    rw [← hw_eq_u₁] at hBw
    exact hc_ne ((smul_eq_zero.mp hBw.symm).resolve_right hw_ne)
  have hA_zero : A_op = 0 := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h0 : ⟪B_op w, w⟫_ℂ = 0 := by rw [hB_zero]; simp
    dsimp [B_op] at h0
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at h0
    exact h0
  have hH_orth : ∀ (F G : Lp ℂ 2 μ), ⟪Lp.prodMul F G, H⟫_ℂ = 0 := fun F G ↦ by
    have h1 := inner_right_hsKernelOp H (star G) F
    rw [star_star, show hsKernelOp H = A_op from rfl, hA_zero, zero_apply, inner_zero_right] at h1
    exact h1.symm
  have hH_ae_zero : ⇑H =ᵐ[μ.prod μ] 0 :=
    Lp.ae_eq_zero_of_forall_setIntegral_eq_zero H (by norm_num)
      (fun s _ hs' ↦ integrableOn_Lp_of_measure_ne_top H one_le_two hs'.ne)
      (fun s hs hs' ↦ TauCeti.setIntegral_eq_zero_of_forall_inner hH_orth s hs hs')
  have hh_ae_zero : h_fn =ᵐ[μ.prod μ] 0 := hH_coe.symm.trans hH_ae_zero
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_cases hc₀_zero : c₀ = 0
  · refine Or.inr ?_
    filter_upwards [hh_ae_zero] with p hp hpE
    dsimp [h_fn, g] at hp
    rw [Set.indicator_of_mem hpE, Pi.one_apply, hc₀_zero, sub_zero] at hp
    exact one_ne_zero hp
  · refine Or.inl ?_
    have hc₀_one : c₀ = 1 := by
      obtain ⟨p₁, hp₁⟩ := hh_ae_zero.exists
      dsimp [h_fn, g] at hp₁
      by_cases hp₁E : p₁ ∈ E
      · rw [Set.indicator_of_mem hp₁E, Pi.one_apply] at hp₁
        exact (sub_eq_zero.mp hp₁).symm
      · rw [Set.indicator_of_notMem hp₁E, zero_sub, neg_eq_zero] at hp₁
        exact (hc₀_zero hp₁).elim
    filter_upwards [hh_ae_zero] with p hp
    by_contra hpE
    dsimp [h_fn, g] at hp
    rw [Set.indicator_of_notMem hpE, hc₀_one, zero_sub] at hp
    exact neg_ne_zero.mpr one_ne_zero hp

/-- **Spectral characterization of weak mixing for invertible ergodic probability-preserving
systems.** For an ergodic probability-preserving map `T` admitting a measure-preserving
almost-everywhere right inverse `S`, `T` is weakly mixing if and only if
`koopmanPointSpectrum T μ = {1}`. -/
theorem Ergodic.isWeaklyMixing_iff_koopmanPointSpectrum_eq_singleton
    {T S : X → X} (hT : Ergodic T μ) (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id) :
    IsWeaklyMixing T μ ↔ koopmanPointSpectrum T μ = {1} :=
  ⟨fun hwm ↦ hwm.koopmanPointSpectrum_eq_singleton (IsProbabilityMeasure.ne_zero μ),
   fun hspec ↦ hT.isWeaklyMixing_of_koopmanPointSpectrum_subset_singleton hS hTS hspec.le⟩

end KoopmanWeakMixingCriterion

end MeasureTheory

namespace Dynamics

/-! ### 2. Cylinder Approximation, Return-Time Argument, and Weak Mixing of `chaconSubshift` -/

section ChaconWeakMixing

private lemma continuous_window_lift {α : Type*} [TopologicalSpace α] (M : ℕ)
    (Φ : List Bool → α) :
    Continuous (fun x : chaconSubshift ↦ Φ (InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1))) :=
  IsLocallyConstant.continuous <|
    (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
      Filter.mem_of_superset
        (((isOpen_cylinder (Finset.Ico (-(M : ℤ)) (-(M : ℤ) + ((2 * M +
            1 : ℕ) : ℤ))) x.val).preimage
          continuous_subtypeVal).mem_nhds fun _ _ ↦ rfl)
        fun y hy ↦ congrArg Φ <|
          List.ext_getElem (by simp) fun k hk _ ↦ by
            rw [InfiniteWord.length_biSlice] at hk
            rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
            exact hy _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private def chaconWindowIndicator (M : ℕ) (u : List Bool) : C(chaconSubshift, ℂ) where
  toFun x := if InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1) = u then 1 else 0
  continuous_toFun := continuous_window_lift M fun v ↦ if v = u then 1 else 0

/-- Every continuous `ℂ`-valued observable on `chaconSubshift` can be uniformly approximated within
any `ε > 0` by a continuous function depending only on the symmetric window `[-M, M]`. -/
private lemma exists_window_approx_continuousMap (F : C(chaconSubshift, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (Φ : List Bool → ℂ),
      ∀ x : chaconSubshift,
        ‖F x - Φ (InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1))‖ < ε := by
  let A : StarSubalgebra ℂ C(chaconSubshift, ℂ) :=
    StarAlgebra.adjoin ℂ
      {g : C(chaconSubshift, ℂ) | ∃ (M : ℕ) (u : List Bool), g = chaconWindowIndicator M u}
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, x.val k ≠ y.val k := by
      by_contra h; push Not at h; exact hxy (Subtype.ext (funext h))
    let M : ℕ := k.natAbs
    let u : List Bool := InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1)
    refine ⟨chaconWindowIndicator M u,
      ⟨chaconWindowIndicator M u, StarAlgebra.subset_adjoin ℂ _ ⟨M, u, rfl⟩, rfl⟩, ?_⟩
    have hx_eq : chaconWindowIndicator M u x = 1 := by simp [chaconWindowIndicator, u]
    have hy_ne : InfiniteWord.biSlice y.val (-(M : ℤ)) (2 * M + 1) ≠ u := by
      intro heq
      let idx : ℕ := (k + (M : ℤ)).toNat
      have hidx_lt : idx < 2 * M + 1 := by dsimp [idx, M]; omega
      have hget : (InfiniteWord.biSlice y.val (-(M : ℤ)) (2 * M + 1))[idx]'(by
          rw [InfiniteWord.length_biSlice]; exact hidx_lt) =
          u[idx]'(by dsimp [u]; rw [InfiniteWord.length_biSlice]; exact hidx_lt) := by
        simp_rw [heq]
      dsimp only [u] at hget
      rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hget
      have hcoord : -(M : ℤ) + (idx : ℤ) = k := by dsimp [idx, M]; omega
      rw [hcoord] at hget
      exact hk hget.symm
    have hy_eq : chaconWindowIndicator M u y = 0 := by simp [chaconWindowIndicator, hy_ne]
    rw [hx_eq, hy_eq]; exact one_ne_zero
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem_cl : F ∈ closure (A : Set C(chaconSubshift, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, htop]; trivial
  obtain ⟨G, hGA, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl ε hε
  suffices hlocal : ∀ H ∈ A, ∃ M : ℕ, ∀ x y : chaconSubshift,
      InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1) =
        InfiniteWord.biSlice y.val (-(M : ℤ)) (2 * M + 1) → H x = H y by
    obtain ⟨M, hM⟩ := hlocal G hGA
    classical
    let Φ : List Bool → ℂ := fun u ↦
      if h : ∃ z : chaconSubshift, InfiniteWord.biSlice z.val (-(M : ℤ)) (2 * M + 1) = u then
        G h.choose
      else 0
    refine ⟨M, Φ, fun x ↦ ?_⟩
    have hex : ∃ z : chaconSubshift,
        InfiniteWord.biSlice z.val (-(M : ℤ)) (2 * M + 1) =
          InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1) := ⟨x, rfl⟩
    have hGx : Φ (InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1)) = G x := by
      simp only [Φ, hex, ↓reduceDIte]
      exact hM hex.choose x hex.choose_spec
    rw [hGx, ← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist x).trans_lt hdist
  have slice_mono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ∀ {x y : chaconSubshift},
      InfiniteWord.biSlice x.val (-(M₂ : ℤ)) (2 * M₂ + 1) =
        InfiniteWord.biSlice y.val (-(M₂ : ℤ)) (2 * M₂ + 1) →
      InfiniteWord.biSlice x.val (-(M₁ : ℤ)) (2 * M₁ + 1) =
        InfiniteWord.biSlice y.val (-(M₁ : ℤ)) (2 * M₁ + 1) := by
    intro M₁ M₂ hle x y heq
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    rw [InfiniteWord.length_biSlice] at hk
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
    let j : ℕ := k + (M₂ - M₁)
    have hj : j < 2 * M₂ + 1 := by omega
    have h1 : (InfiniteWord.biSlice x.val (-(M₂ : ℤ)) (2 * M₂ + 1))[j]'(by
        rw [InfiniteWord.length_biSlice]; exact hj) =
        (InfiniteWord.biSlice y.val (-(M₂ : ℤ)) (2 * M₂ + 1))[j]'(by
          rw [InfiniteWord.length_biSlice]; exact hj) := by
      simp_rw [heq]
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at h1
    have hcoord : -(M₂ : ℤ) + (j : ℤ) = -(M₁ : ℤ) + (k : ℤ) := by dsimp [j]; omega
    rwa [hcoord] at h1
  intro H hHA
  refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ hHA
  · rintro _ ⟨M, u, rfl⟩
    exact ⟨M, fun x y hxy ↦ by simp [chaconWindowIndicator, hxy]⟩
  · exact fun _ ↦ ⟨0, fun _ _ _ ↦ rfl⟩
  · intro f₁ f₂ _ _ ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    exact ⟨max M₁ M₂, fun x y hxy ↦ by
      simp [h₁ x y (slice_mono (le_max_left _ _) hxy),
        h₂ x y (slice_mono (le_max_right _ _) hxy)]⟩
  · intro f₁ f₂ _ _ ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    exact ⟨max M₁ M₂, fun x y hxy ↦ by
      simp [h₁ x y (slice_mono (le_max_left _ _) hxy),
        h₂ x y (slice_mono (le_max_right _ _) hxy)]⟩
  · intro f _ ⟨M, hM⟩
    exact ⟨M, fun x y hxy ↦ by simp [hM x y hxy]⟩

/-- Continuous clopen indicator of the return-match event
`{x ∈ chaconSubshift | biSlice x (-M) (2M+1) = biSlice x (s - M) (2M+1)}`. -/
private def chaconMatchEvent (M s : ℕ) : C(chaconSubshift, ℝ) where
  toFun x :=
    if InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1) =
        InfiniteWord.biSlice x.val ((s : ℤ) - (M : ℤ)) (2 * M + 1) then 1 else 0
  continuous_toFun := by
    let B : ℕ := s + 2 * M + 1
    refine IsLocallyConstant.continuous <|
      (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
        Filter.mem_of_superset
          (((isOpen_cylinder (Finset.Ico (-(M : ℤ)) (-(M : ℤ) + (B : ℤ))) x.val).preimage
            continuous_subtypeVal).mem_nhds fun _ _ ↦ rfl)
          fun y hy ↦ ?_
    have hleft : InfiniteWord.biSlice y.val (-(M : ℤ)) (2 * M + 1) =
        InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1) :=
      List.ext_getElem (by simp) fun k hk _ ↦ by
        rw [InfiniteWord.length_biSlice] at hk
        rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
        exact hy _ (Finset.mem_Ico.mpr ⟨by omega, by dsimp [B]; omega⟩)
    have hright : InfiniteWord.biSlice y.val ((s : ℤ) - (M : ℤ)) (2 * M + 1) =
        InfiniteWord.biSlice x.val ((s : ℤ) - (M : ℤ)) (2 * M + 1) :=
      List.ext_getElem (by simp) fun k hk _ ↦ by
        rw [InfiniteWord.length_biSlice] at hk
        rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
        exact hy _ (Finset.mem_Ico.mpr ⟨by omega, by dsimp [B]; omega⟩)
    dsimp; rw [hleft, hright]

/-- Common Birkhoff tile-sum lower bound `≥ 1 / 5` on `∫ chaconMatchEvent M s ∂μ` whenever every
level-`(n + 1)` tile `w = chaconWord (n + 1)` contains a window `[offset + M, offset + (h - M))`
of match positions inside `[0, w.length)`. -/
private lemma integral_chaconMatchEvent_ge_of_offset {M n s offset : ℕ}
    (hn : 20 * (M + 1) ≤ (chaconWord n).length)
    (hoff : offset + (chaconWord n).length ≤ (chaconWord (n + 1)).length)
    (hmatch_in_w : ∀ (p j : ℕ), M ≤ j → j + M < (chaconWord n).length →
      InfiniteWord.biSlice chaconSeq (p : ℤ) (chaconWord (n + 1)).length = chaconWord (n + 1) →
      chaconMatchEvent M s ((chaconSubshift.restrictShift 1)^[p + offset + j]
        ⟨chaconSeq, chaconSeq_mem_chaconSubshift⟩) = 1) :
    (1 / 5 : ℝ) ≤
      ∫ x, chaconMatchEvent M s x ∂isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure := by
  set h : ℕ := (chaconWord n).length
  set μ := isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure
  let w : List Bool := chaconWord (n + 1)
  have hw_len : w.length = 3 * h + 1 := chaconWord_length_succ n
  let x₀ : chaconSubshift := ⟨chaconSeq, chaconSeq_mem_chaconSubshift⟩
  have hbirk_ge : ∀ k : ℕ,
      ((3 ^ k * (h - 2 * M) : ℕ) : ℝ) ≤
        birkhoffSum (chaconSubshift.restrictShift 1) (chaconMatchEvent M s)
          (chaconWord (n + 1 + k)).length x₀ := by
    intro k
    set N_k : ℕ := (chaconWord (n + 1 + k)).length
    suffices htile_sum : ∀ (L : List (List Bool)),
        (∀ u ∈ L, u = w ∨ u = w ++ [true]) →
        ∀ q : ℕ, q + L.flatten.length ≤ N_k →
        InfiniteWord.biSlice chaconSeq (q : ℤ) L.flatten.length = L.flatten →
        L.length * (h - 2 * M) ≤
          ((Finset.Ico q (q + L.flatten.length)).filter fun idx ↦
            chaconMatchEvent M s ((chaconSubshift.restrictShift 1)^[idx] x₀) = 1).card by
      have h0 := htile_sum (chaconFullTiles (n + 1) k)
        (fun _ hu ↦ mem_chaconFullTiles_cases hu) 0
        (by simp [N_k])
        (by rw [flatten_chaconFullTiles]; exact biSlice_chaconSeq_zero (n + 1 + k))
      rw [length_chaconFullTiles, flatten_chaconFullTiles, zero_add] at h0
      have hcard_le :
          (((Finset.Ico 0 N_k).filter fun idx ↦
              chaconMatchEvent M s ((chaconSubshift.restrictShift 1)^[idx] x₀) = 1).card : ℝ) ≤
            birkhoffSum (chaconSubshift.restrictShift 1) (chaconMatchEvent M s) N_k x₀ := by
        rw [Nat.Ico_zero_eq_range, Finset.card_filter, Nat.cast_sum, birkhoffSum]
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        by_cases h1 : chaconMatchEvent M s ((chaconSubshift.restrictShift 1)^[idx] x₀) = 1
        · simp [h1]
        · simp only [h1, ↓reduceIte, Nat.cast_zero]
          dsimp [chaconMatchEvent]; split_ifs <;> norm_num
      exact (Nat.cast_le.mpr h0).trans hcard_le
    intro L hL
    induction L with
    | nil => intro q _ _; simp
    | cons u rest ih =>
      intro q hq_le hq_slice
      rw [List.flatten_cons, List.length_append] at hq_le hq_slice ⊢
      have hu_pref : w <+: u := by
        rcases hL u List.mem_cons_self with rfl | rfl
        · exact List.prefix_refl _
        · exact List.prefix_append _ _
      have hw_le_u : w.length ≤ u.length := hu_pref.length_le
      have hslice_w : InfiniteWord.biSlice chaconSeq (q : ℤ) w.length = w := by
        obtain ⟨rem, rfl⟩ := hu_pref
        have ht := congrArg (List.take w.length) hq_slice
        rwa [InfiniteWord.biSlice_take,
          Nat.min_eq_left (by simp only [List.length_append]; omega), List.append_assoc,
          List.take_append_of_le_length le_rfl, List.take_length] at ht
      have hslice_rest : InfiniteWord.biSlice chaconSeq ((q + u.length : ℕ) : ℤ)
          rest.flatten.length = rest.flatten := by
        have hd := congrArg (List.drop u.length) hq_slice
        rw [InfiniteWord.biSlice_drop, List.drop_append_of_le_length le_rfl, List.drop_length,
          List.nil_append] at hd
        simpa [Nat.add_sub_cancel_left, add_comm] using hd
      let J : Finset ℕ := Finset.Ico (q + offset + M) (q + offset + (h - M))
      have hJ_sub : J ⊆ (Finset.Ico q (q + u.length)).filter fun idx ↦
          chaconMatchEvent M s ((chaconSubshift.restrictShift 1)^[idx] x₀) = 1 := by
        intro idx hidx
        rw [Finset.mem_Ico] at hidx
        rw [Finset.mem_filter, Finset.mem_Ico]
        have hwu : (chaconWord (n + 1)).length ≤ u.length := hw_le_u
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hidx_eq : idx = q + offset + (idx - (q + offset)) := by omega
        rw [hidx_eq]
        exact hmatch_in_w q (idx - (q + offset)) (by omega) (by omega) hslice_w
      have hJ_card : h - 2 * M ≤ J.card := by
        dsimp [J]; rw [Nat.card_Ico]; omega
      have hsplit : Finset.Ico q (q + (u.length + rest.flatten.length)) =
          Finset.Ico q (q + u.length) ∪
            Finset.Ico (q + u.length) (q + u.length + rest.flatten.length) := by
        rw [← add_assoc]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right q u.length)
          (Nat.le_add_right (q + u.length) rest.flatten.length)).symm
      have hdisj : Disjoint (Finset.Ico q (q + u.length))
          (Finset.Ico (q + u.length) (q + u.length + rest.flatten.length)) :=
        Finset.Ico_disjoint_Ico_consecutive _ _ _
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        List.length_cons, Nat.add_one_mul, add_comm _ (h - 2 * M)]
      exact add_le_add (hJ_card.trans (Finset.card_le_card hJ_sub))
        (ih (fun z hz ↦ hL z (List.mem_cons_of_mem _ hz)) (q + u.length)
          (by omega) hslice_rest)
  have hlen_le : ∀ k : ℕ, (chaconWord (n + 1 + k)).length + 1 ≤ 3 ^ k * (3 * h + 2) := fun k ↦ by
    induction k with
    | zero => rw [Nat.add_zero, pow_zero, one_mul, chaconWord_length_succ]
    | succ k ih =>
      have hrec : (chaconWord (n + 1 + (k + 1))).length =
          3 * (chaconWord (n + 1 + k)).length + 1 := by
        rw [← Nat.add_assoc]; exact chaconWord_length_succ (n + 1 + k)
      rw [hrec, pow_succ, mul_comm (3 ^ k) 3, mul_assoc]
      have hstep := Nat.mul_le_mul_left 3 ih
      omega
  have havg_ge : ∀ k : ℕ,
      (1 / 5 : ℝ) ≤ birkhoffAverage ℝ (chaconSubshift.restrictShift 1) (chaconMatchEvent M s)
        (chaconWord (n + 1 + k)).length x₀ := fun k ↦ by
    set N_k : ℕ := (chaconWord (n + 1 + k)).length
    have hNk_pos : (0 : ℝ) < (N_k : ℝ) := Nat.cast_pos.mpr (chaconWord_length_pos _)
    have hNk_le : (N_k : ℝ) ≤ (3 : ℝ) ^ k * (3 * (h : ℝ) + 2) := by
      have hle : N_k ≤ 3 ^ k * (3 * h + 2) := Nat.le_of_succ_le (hlen_le k)
      exact_mod_cast hle
    have hsum_k : (3 : ℝ) ^ k * ((h : ℝ) - 2 * (M : ℝ)) ≤
        birkhoffSum (chaconSubshift.restrictShift 1) (chaconMatchEvent M s) N_k x₀ := by
      have hcast : (((3 ^ k * (h - 2 * M) : ℕ) : ℝ)) =
          (3 : ℝ) ^ k * ((h : ℝ) - 2 * (M : ℝ)) := by
        have h2M : 2 * M ≤ h := by omega
        push_cast [Nat.cast_sub h2M]; ring
      rw [← hcast]
      exact hbirk_ge k
    rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hNk_pos]
    have hfive : (1 / 5 : ℝ) * (3 * (h : ℝ) + 2) ≤ (h : ℝ) - 2 * (M : ℝ) := by
      have hh_real : 20 * ((M : ℝ) + 1) ≤ (h : ℝ) := by exact_mod_cast hn
      linarith
    calc
      (1 / 5 : ℝ) * (N_k : ℝ)
          ≤ (1 / 5 : ℝ) * ((3 : ℝ) ^ k * (3 * (h : ℝ) + 2)) := by gcongr
      _ = (3 : ℝ) ^ k * ((1 / 5 : ℝ) * (3 * (h : ℝ) + 2)) := by ring
      _ ≤ (3 : ℝ) ^ k * ((h : ℝ) - 2 * (M : ℝ)) := by gcongr
      _ ≤ birkhoffSum (chaconSubshift.restrictShift 1) (chaconMatchEvent M s) N_k x₀ := hsum_k
  have htend_unif :=
    isUniquelyErgodic_chaconSubshift.tendstoUniformly_birkhoffAverage_integral
      (chaconSubshift.continuous_restrictShift 1) (chaconMatchEvent M s)
  have htend_pt : Tendsto
      (fun N : ℕ ↦ birkhoffAverage ℝ (chaconSubshift.restrictShift 1) (chaconMatchEvent M s) N x₀)
      atTop (𝓝 (∫ x, chaconMatchEvent M s x ∂μ)) := htend_unif.tendsto_at x₀
  have hsubseq_atTop : Tendsto (fun k : ℕ ↦ (chaconWord (n + 1 + k)).length) atTop atTop :=
    chaconWord_length_strictMono.tendsto_atTop.comp
      ((tendsto_add_atTop_iff_nat (n + 1)).mpr tendsto_id |>.congr fun k ↦ add_comm k (n + 1))
  exact ge_of_tendsto (htend_pt.comp hsubseq_atTop) (Eventually.of_forall havg_ge)

/-- Lower bound `≥ 1 / 5` on the `uniqueErgodicMeasure`-integral of the level-`n` Copy-1/Copy-2
match event `chaconMatchEvent M (chaconWord n).length` whenever `20 * (M + 1) ≤ h_n`. -/
private lemma integral_chaconMatchEvent_copy12_ge {M n : ℕ}
    (hn : 20 * (M + 1) ≤ (chaconWord n).length) :
    (1 / 5 : ℝ) ≤
      ∫ x, chaconMatchEvent M (chaconWord n).length x
        ∂isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure := by
  set h : ℕ := (chaconWord n).length
  let w : List Bool := chaconWord (n + 1)
  have hw_len : w.length = 3 * h + 1 := chaconWord_length_succ n
  refine integral_chaconMatchEvent_ge_of_offset (offset := 0) hn
    (by rw [chaconWord_length_succ]; omega) fun p j hj1 hj2 hslice ↦ ?_
  have hget_seq : ∀ r : ℕ, (hr : r < 3 * h + 1) →
      chaconSeq ((p + r : ℕ) : ℤ) = w[r]'(hw_len ▸ hr) := fun r hr ↦ by
    have h2 := congrArg (fun l : List Bool ↦ l[r]?) hslice
    rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; exact hw_len ▸ hr),
      List.getElem?_eq_getElem (hw_len ▸ hr), Option.some.injEq,
      InfiniteWord.getElem_biSlice] at h2
    rwa [Nat.cast_add]
  have hcopy12 : ∀ q : ℕ, (hq : q < h) →
      w[q]'(by rw [hw_len]; omega) = w[h + q]'(by rw [hw_len]; omega) := fun q hq ↦ by
    dsimp [w]
    have hlen12 : (chaconWord n ++ chaconWord n).length = 2 * h := by
      simp only [List.length_append, h]; omega
    have hlen12t : (chaconWord n ++ chaconWord n ++ [true]).length = 2 * h + 1 := by
      simp only [List.length_append, List.length_singleton, h]; omega
    have hL : (chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n)[q]'(by
        simp only [List.length_append, List.length_singleton]; omega) = (chaconWord n)[q]'hq := by
      rw [List.getElem_append_left (by rw [hlen12t]; omega),
        List.getElem_append_left (by rw [hlen12]; omega), List.getElem_append_left hq]
    have hR : (chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n)[h + q]'(by
        simp only [List.length_append, List.length_singleton]; omega) = (chaconWord n)[q]'hq := by
      rw [List.getElem_append_left (by rw [hlen12t]; omega),
        List.getElem_append_left (by rw [hlen12]; omega),
        List.getElem_append_right (Nat.le_add_right h q)]
      congr 1; omega
    exact hL.trans hR.symm
  dsimp [chaconMatchEvent]
  rw [Subshift.coe_restrictShift_iterate]
  refine ite_eq_left_iff.mpr fun hne ↦
    (hne <| List.ext_getElem (by simp only [InfiniteWord.length_biSlice]) fun t ht _ ↦ ?_).elim
  rw [InfiniteWord.length_biSlice] at ht
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice, shift_apply, shift_apply]
  have hc1 : ((p + j : ℕ) : ℤ) + (-(M : ℤ) + (t : ℤ)) = ((p + (j - M + t) : ℕ) : ℤ) := by omega
  have hc2 : ((p + j : ℕ) : ℤ) + ((h : ℤ) - (M : ℤ) + (t : ℤ)) =
      ((p + (h + (j - M + t)) : ℕ) : ℤ) := by omega
  rw [hc1, hc2]
  change chaconSeq ((p + (j - M + t) : ℕ) : ℤ) = chaconSeq ((p + (h + (j - M + t)) : ℕ) : ℤ)
  rw [hget_seq (j - M + t) (by omega), hget_seq (h + (j - M + t)) (by omega)]
  exact hcopy12 (j - M + t) (by omega)

/-- Lower bound `≥ 1 / 5` on the `uniqueErgodicMeasure`-integral of the level-`n` Copy-2/Copy-3
spacer match event `chaconMatchEvent M ((chaconWord n).length + 1)` whenever
`20 * (M + 1) ≤ h_n`. -/
private lemma integral_chaconMatchEvent_copy23_ge {M n : ℕ}
    (hn : 20 * (M + 1) ≤ (chaconWord n).length) :
    (1 / 5 : ℝ) ≤
      ∫ x, chaconMatchEvent M ((chaconWord n).length + 1) x
        ∂isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure := by
  set h : ℕ := (chaconWord n).length
  let w : List Bool := chaconWord (n + 1)
  have hw_len : w.length = 3 * h + 1 := chaconWord_length_succ n
  refine integral_chaconMatchEvent_ge_of_offset (offset := h) hn
    (by rw [chaconWord_length_succ]; omega) fun p j hj1 hj2 hslice ↦ ?_
  have hget_seq : ∀ r : ℕ, (hr : r < 3 * h + 1) →
      chaconSeq ((p + r : ℕ) : ℤ) = w[r]'(hw_len ▸ hr) := fun r hr ↦ by
    have h2 := congrArg (fun l : List Bool ↦ l[r]?) hslice
    rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; exact hw_len ▸ hr),
      List.getElem?_eq_getElem (hw_len ▸ hr), Option.some.injEq,
      InfiniteWord.getElem_biSlice] at h2
    rwa [Nat.cast_add]
  have hcopy23 : ∀ q : ℕ, (hq : q < h) →
      w[h + q]'(by rw [hw_len]; omega) = w[2 * h + 1 + q]'(by rw [hw_len]; omega) := fun q hq ↦ by
    dsimp [w]
    have hlen12 : (chaconWord n ++ chaconWord n).length = 2 * h := by
      simp only [List.length_append, h]; omega
    have hlen12t : (chaconWord n ++ chaconWord n ++ [true]).length = 2 * h + 1 := by
      simp only [List.length_append, List.length_singleton, h]; omega
    have hL : (chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n)[h + q]'(by
        simp only [List.length_append, List.length_singleton]; omega) = (chaconWord n)[q]'hq := by
      rw [List.getElem_append_left (by rw [hlen12t]; omega),
        List.getElem_append_left (by rw [hlen12]; omega),
        List.getElem_append_right (Nat.le_add_right h q)]
      congr 1; omega
    have hR : (chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n)[2 * h + 1 + q]'(by
        simp only [List.length_append, List.length_singleton]; omega) = (chaconWord n)[q]'hq := by
      rw [List.getElem_append_right (by rw [hlen12t]; omega)]
      congr 1; rw [hlen12t]; omega
    exact hL.trans hR.symm
  dsimp [chaconMatchEvent]
  rw [Subshift.coe_restrictShift_iterate]
  refine ite_eq_left_iff.mpr fun hne ↦
    (hne <| List.ext_getElem (by simp only [InfiniteWord.length_biSlice]) fun t ht _ ↦ ?_).elim
  rw [InfiniteWord.length_biSlice] at ht
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice, shift_apply, shift_apply]
  have hc1 : ((p + h + j : ℕ) : ℤ) + (-(M : ℤ) + (t : ℤ)) =
      ((p + (h + (j - M + t)) : ℕ) : ℤ) := by omega
  have hc2 : ((p + h + j : ℕ) : ℤ) + (((h : ℤ) + 1) - (M : ℤ) + (t : ℤ)) =
      ((p + (2 * h + 1 + (j - M + t)) : ℕ) : ℤ) := by omega
  rw [hc1, hc2]
  change chaconSeq ((p + (h + (j - M + t)) : ℕ) : ℤ) =
    chaconSeq ((p + (2 * h + 1 + (j - M + t)) : ℕ) : ℤ)
  rw [hget_seq (h + (j - M + t)) (by omega), hget_seq (2 * h + 1 + (j - M + t)) (by omega)]
  exact hcopy23 (j - M + t) (by omega)

private lemma isKoopmanEigenfunction_iterate {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ) {c : ℂ} {f : X → ℂ}
    (hf : IsKoopmanEigenfunction T μ c f) :
    ∀ s : ℕ, f ∘ T^[s] =ᵐ[μ] fun x ↦ c ^ s * f x
  | 0 => Eventually.of_forall fun x ↦ by simp
  | s + 1 => by
    have ih := isKoopmanEigenfunction_iterate hT hf s
    have hcomp : f ∘ T^[s + 1] = (f ∘ T^[s]) ∘ T := by ext x; simp
    rw [hcomp]
    refine (hT.ae_eq_comp ih).trans ?_
    filter_upwards [hf.comp_ae_eq] with x hx
    dsimp [Function.comp_apply] at hx ⊢
    rw [hx, pow_succ]; ring

/-- Key quantitative return-time bound: if `‖g x‖ =ᵐ[μ] 1`, `g ∘ σ^[s] =ᵐ[μ] c^s • g`, and `ψ`
depends only on `[-M, M]` with `∫ ‖g - ψ‖ ∂μ ≤ η`, then
`(∫ chaconMatchEvent M s ∂μ) * ‖c ^ s - 1‖ ≤ 2 * η`. -/
private lemma mul_norm_pow_sub_one_le_of_matchEvent {c : ℂ} {g : chaconSubshift → ℂ}
    (hg_asm : AEStronglyMeasurable g isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure)
    (hg_norm : (fun x ↦ ‖g x‖) =ᵐ[isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure]
      Function.const chaconSubshift 1)
    {M s : ℕ}
    (hg_iter : g ∘ (chaconSubshift.restrictShift 1)^[s]
        =ᵐ[isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure] fun x ↦ c ^ s * g x)
    (Φ : List Bool → ℂ) {η : ℝ}
    (hη : ∫ x, ‖g x - Φ (InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1))‖
        ∂isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure ≤ η) :
    (∫ x, chaconMatchEvent M s x ∂isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure) *
        ‖c ^ s - 1‖ ≤ 2 * η := by
  set μ := isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure
  have : IsProbabilityMeasure μ :=
    isUniquelyErgodic_chaconSubshift.isProbabilityMeasure_uniqueErgodicMeasure
  set σ := chaconSubshift.restrictShift 1
  have hσ : MeasurePreserving σ μ μ :=
    isUniquelyErgodic_chaconSubshift.measurePreserving_uniqueErgodicMeasure
  have hσs : MeasurePreserving (σ^[s]) μ μ := hσ.iterate s
  let ψ : chaconSubshift → ℂ := fun x ↦ Φ (InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1))
  have hψ_cont : Continuous ψ := continuous_window_lift M Φ
  have hg_int : Integrable (fun x ↦ ‖g x - ψ x‖) μ := by
    have hg_mem : Integrable g μ :=
      Integrable.of_bound hg_asm 1 (hg_norm.mono fun _ hx ↦ hx.le)
    have hψ_int : Integrable ψ μ := hψ_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace ψ)
    exact (hg_mem.sub hψ_int).norm
  have hg_shift_int : Integrable (fun x ↦ ‖g (σ^[s] x) - ψ (σ^[s] x)‖) μ :=
    hσs.integrable_comp_of_integrable hg_int
  have hint_shift_eq : ∫ x, ‖g (σ^[s] x) - ψ (σ^[s] x)‖ ∂μ = ∫ x, ‖g x - ψ x‖ ∂μ := by
    have hmap := integral_map hσs.aemeasurable (f := fun x ↦ ‖g x - ψ x‖)
      (by rw [hσs.map_eq]; exact hg_int.aestronglyMeasurable)
    rw [hσs.map_eq] at hmap
    exact hmap.symm
  have hpointwise : ∀ᵐ x ∂μ,
      chaconMatchEvent M s x * ‖c ^ s - 1‖ ≤
        ‖g (σ^[s] x) - ψ (σ^[s] x)‖ + ‖g x - ψ x‖ := by
    filter_upwards [hg_norm, hg_iter] with x hnorm hiter
    dsimp [Function.const] at hnorm
    dsimp [Function.comp_apply] at hiter
    dsimp [chaconMatchEvent]
    split_ifs with hmatch
    · rw [one_mul]
      have hψ_eq : ψ (σ^[s] x) = ψ x := by
        dsimp [ψ]
        congr 1
        refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
        rw [InfiniteWord.length_biSlice] at hk
        have h2 : (InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1))[k]'(by
            rw [InfiniteWord.length_biSlice]; exact hk) =
            (InfiniteWord.biSlice x.val ((s : ℤ) - (M : ℤ)) (2 * M + 1))[k]'(by
              rw [InfiniteWord.length_biSlice]; exact hk) := by simp_rw [hmatch]
        rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at h2
        rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice,
          Subshift.coe_restrictShift_iterate, shift_apply]
        have hcoord : (s : ℤ) + (-(M : ℤ) + (k : ℤ)) = (s : ℤ) - (M : ℤ) + (k : ℤ) := by omega
        rw [hcoord, ← h2]
      calc
        ‖c ^ s - 1‖ = ‖c ^ s - 1‖ * ‖g x‖ := by rw [hnorm, mul_one]
        _ = ‖(c ^ s - 1) * g x‖ := (norm_mul _ _).symm
        _ = ‖c ^ s * g x - g x‖ := by ring_nf
        _ = ‖g (σ^[s] x) - g x‖ := by rw [← hiter]
        _ = ‖(g (σ^[s] x) - ψ (σ^[s] x)) + (ψ x - g x)‖ := by rw [hψ_eq]; ring_nf
        _ ≤ ‖g (σ^[s] x) - ψ (σ^[s] x)‖ + ‖ψ x - g x‖ := norm_add_le _ _
        _ = ‖g (σ^[s] x) - ψ (σ^[s] x)‖ + ‖g x - ψ x‖ := by rw [norm_sub_rev (ψ x) (g x)]
    · rw [zero_mul]; positivity
  have hint_match : Integrable (fun x ↦ chaconMatchEvent M s x * ‖c ^ s - 1‖) μ :=
    ((chaconMatchEvent M s).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const _
  calc
    (∫ x, chaconMatchEvent M s x ∂μ) * ‖c ^ s - 1‖
        = ∫ x, chaconMatchEvent M s x * ‖c ^ s - 1‖ ∂μ := (integral_mul_const _ _).symm
    _ ≤ ∫ x, (‖g (σ^[s] x) - ψ (σ^[s] x)‖ + ‖g x - ψ x‖) ∂μ :=
          integral_mono_ae hint_match (hg_shift_int.add hg_int) hpointwise
    _ = (∫ x, ‖g (σ^[s] x) - ψ (σ^[s] x)‖ ∂μ) + ∫ x, ‖g x - ψ x‖ ∂μ :=
          integral_add hg_shift_int hg_int
    _ = 2 * ∫ x, ‖g x - ψ x‖ ∂μ := by rw [hint_shift_eq]; ring
    _ ≤ 2 * η := by linarith

/-- **Trivial Koopman eigenvalues on the Chacón subshift.** Every measurable Koopman eigenfunction
of `chaconSubshift.restrictShift 1` with respect to its unique invariant probability measure has
eigenvalue `1`. -/
theorem eq_one_of_isKoopmanEigenfunction_chaconSubshift {c : ℂ} {f : chaconSubshift → ℂ}
    (hf : IsKoopmanEigenfunction (chaconSubshift.restrictShift 1)
      isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure c f) :
    c = 1 := by
  set μ := isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure
  have : IsProbabilityMeasure μ :=
    isUniquelyErgodic_chaconSubshift.isProbabilityMeasure_uniqueErgodicMeasure
  set σ := chaconSubshift.restrictShift 1
  have herg : Ergodic σ μ := isUniquelyErgodic_chaconSubshift.ergodic_uniqueErgodicMeasure
  have hσ : MeasurePreserving σ μ μ := herg.toMeasurePreserving
  obtain ⟨r, hr_pos, hr_norm⟩ := Ergodic.ae_norm_eq_const_of_isFiniteMeasure herg hf
  let g : chaconSubshift → ℂ := fun x ↦ (r : ℂ)⁻¹ * f x
  have hg_kf : IsKoopmanEigenfunction σ μ c g := by
    have hr_ne : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    rw [isKoopmanEigenfunction_iff]
    refine ⟨hf.aestronglyMeasurable.const_smul (r : ℂ)⁻¹, fun h0 ↦ hf.not_ae_eq_zero ?_, ?_⟩
    · filter_upwards [h0] with x hx
      exact (mul_eq_zero.mp hx).resolve_left hr_ne
    · filter_upwards [hf.comp_ae_eq] with x hx
      dsimp [g, Function.comp_apply] at hx ⊢
      rw [hx]; ring
  have hg_norm : (fun x ↦ ‖g x‖) =ᵐ[μ] Function.const chaconSubshift 1 := by
    filter_upwards [hr_norm] with x hx
    dsimp [g, Function.const] at hx ⊢
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hr_pos.le, hx, inv_mul_cancel₀ hr_pos.ne']
  have hg_memLp : MemLp g 2 μ :=
    MemLp.of_bound hg_kf.aestronglyMeasurable 1 (hg_norm.mono fun _ hx ↦ hx.le)
  -- For any `η > 0`, approximate `g` in `L²(μ)` (hence in `L¹(μ)`) by a continuous window function:
  have hex_approx : ∀ η : ℝ, 0 < η →
      ∃ (M : ℕ) (Φ : List Bool → ℂ),
        ∫ x, ‖g x - Φ (InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1))‖ ∂μ ≤ η := by
    intro η hη
    have hd : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ :
        C(chaconSubshift, ℂ) →L[ℂ] Lp ℂ 2 μ) :=
      ContinuousMap.toLp_denseRange (E := ℂ) (μ := μ) (𝕜 := ℂ) ENNReal.ofNat_ne_top
    obtain ⟨_, ⟨F, rfl⟩, hF_dist⟩ :=
      Metric.mem_closure_iff.mp (hd (hg_memLp.toLp g)) (η / 2) (half_pos hη)
    obtain ⟨M, Φ, hMΦ⟩ := exists_window_approx_continuousMap F (half_pos hη)
    refine ⟨M, Φ, ?_⟩
    let ψ : chaconSubshift → ℂ := fun x ↦ Φ (InfiniteWord.biSlice x.val (-(M : ℤ)) (2 * M + 1))
    have hψ_cont : Continuous ψ := continuous_window_lift M Φ
    have hint_gF : ∫ x, ‖g x - F x‖ ∂μ ≤ η / 2 := by
      let diffLp : Lp ℂ 2 μ := hg_memLp.toLp g - ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ F
      have hae_sub : (fun x ↦ g x - F x) =ᵐ[μ] ⇑diffLp := by
        filter_upwards [hg_memLp.coeFn_toLp,
          ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) μ F,
          Lp.coeFn_sub (hg_memLp.toLp g) (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ F)] with x h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2]
      have hL1_le_L2 : eLpNorm (⇑diffLp) 1 μ ≤ eLpNorm (⇑diffLp) 2 μ := by
        simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
          (Lp.aestronglyMeasurable diffLp)
      have hint : ∫ x, ‖g x - F x‖ ∂μ = (eLpNorm (⇑diffLp) 1 μ).toReal := by
        rw [integral_congr_ae (hae_sub.mono fun x hx ↦ congrArg norm hx),
          eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable diffLp)]
        exact integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable diffLp)
      rw [hint]
      calc
        (eLpNorm (⇑diffLp) 1 μ).toReal
            ≤ (eLpNorm (⇑diffLp) 2 μ).toReal :=
              ENNReal.toReal_mono (Lp.eLpNorm_ne_top diffLp) hL1_le_L2
        _ = ‖diffLp‖ := (Lp.norm_def diffLp).symm
        _ = dist (hg_memLp.toLp g) (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ F) := (dist_eq_norm _ _).symm
        _ ≤ η / 2 := hF_dist.le
    have hint_Fψ : ∫ x, ‖F x - ψ x‖ ∂μ ≤ η / 2 := by
      calc
        ∫ x, ‖F x - ψ x‖ ∂μ ≤ ∫ _, (η / 2 : ℝ) ∂μ :=
          integral_mono ((F.continuous.sub hψ_cont).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun x ↦ (hMΦ x).le
        _ = η / 2 := by simp
    have hgF_int : Integrable (fun x ↦ ‖g x - F x‖) μ :=
      ((hg_memLp.integrable one_le_two).sub (F.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).norm
    have hFψ_int : Integrable (fun x ↦ ‖F x - ψ x‖) μ :=
      (F.continuous.sub hψ_cont).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hgψ_int : Integrable (fun x ↦ ‖g x - ψ x‖) μ :=
      ((hg_memLp.integrable one_le_two).sub (hψ_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).norm
    calc
      ∫ x, ‖g x - ψ x‖ ∂μ ≤ ∫ x, (‖g x - F x‖ + ‖F x - ψ x‖) ∂μ :=
        integral_mono hgψ_int (hgF_int.add hFψ_int) fun x ↦ by
          simpa using norm_sub_le_norm_sub_add_norm_sub (g x) (F x) (ψ x)
      _ = (∫ x, ‖g x - F x‖ ∂μ) + ∫ x, ‖F x - ψ x‖ ∂μ := integral_add hgF_int hFψ_int
      _ ≤ η / 2 + η / 2 := add_le_add hint_gF hint_Fψ
      _ = η := add_halves η
  have htend_hn : Tendsto (fun n : ℕ ↦ c ^ (chaconWord n).length) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, Φ, hMΦ⟩ := hex_approx (ε / 20) (by positivity)
    refine ⟨20 * (M + 1), fun n hn ↦ ?_⟩
    have hn_len : 20 * (M + 1) ≤ (chaconWord n).length :=
      hn.trans ((Nat.le_succ n).trans (add_one_le_chaconWord_length n))
    have h1 := integral_chaconMatchEvent_copy12_ge hn_len
    have h2 := mul_norm_pow_sub_one_le_of_matchEvent hg_kf.aestronglyMeasurable hg_norm
      (isKoopmanEigenfunction_iterate hσ.quasiMeasurePreserving hg_kf (chaconWord n).length) Φ hMΦ
    have h3 : (1 / 5 : ℝ) * ‖c ^ (chaconWord n).length - 1‖ ≤
        (∫ x, chaconMatchEvent M (chaconWord n).length x ∂μ) * ‖c ^ (chaconWord n).length - 1‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [dist_eq_norm]
    linarith
  have htend_hn1 : Tendsto (fun n : ℕ ↦ c ^ ((chaconWord n).length + 1)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, Φ, hMΦ⟩ := hex_approx (ε / 20) (by positivity)
    refine ⟨20 * (M + 1), fun n hn ↦ ?_⟩
    have hn_len : 20 * (M + 1) ≤ (chaconWord n).length :=
      hn.trans ((Nat.le_succ n).trans (add_one_le_chaconWord_length n))
    have h1 := integral_chaconMatchEvent_copy23_ge hn_len
    have h2 := mul_norm_pow_sub_one_le_of_matchEvent hg_kf.aestronglyMeasurable hg_norm
      (isKoopmanEigenfunction_iterate hσ.quasiMeasurePreserving hg_kf ((chaconWord n).length + 1))
      Φ hMΦ
    have h3 : (1 / 5 : ℝ) * ‖c ^ ((chaconWord n).length + 1) - 1‖ ≤
        (∫ x, chaconMatchEvent M ((chaconWord n).length + 1) x ∂μ) *
          ‖c ^ ((chaconWord n).length + 1) - 1‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [dist_eq_norm]
    linarith
  have htend_mul : Tendsto (fun n : ℕ ↦ c ^ ((chaconWord n).length + 1)) atTop (𝓝 c) := by
    simpa [pow_succ, one_mul] using htend_hn.mul_const c
  exact tendsto_nhds_unique htend_mul htend_hn1

/-- **Koopman point spectrum of the Chacón subshift.** The measurable Koopman point spectrum of
`chaconSubshift.restrictShift 1` with respect to its unique invariant probability measure is
`{1}`. -/
@[simp]
theorem koopmanPointSpectrum_chaconSubshift_eq_singleton :
    koopmanPointSpectrum (chaconSubshift.restrictShift 1)
      isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure = {1} := by
  have : IsProbabilityMeasure isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure :=
    isUniquelyErgodic_chaconSubshift.isProbabilityMeasure_uniqueErgodicMeasure
  refine Set.Subset.antisymm (fun _ hc ↦ ?_) ?_
  · obtain ⟨_, hf⟩ := mem_koopmanPointSpectrum_iff.mp hc
    exact Set.mem_singleton_iff.mpr (eq_one_of_isKoopmanEigenfunction_chaconSubshift hf)
  · exact Set.singleton_subset_iff.mpr
      (one_mem_koopmanPointSpectrum _
        (IsProbabilityMeasure.ne_zero isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure))

/-- **Measure-theoretic weak mixing of the Chacón subshift.** The unique shift-invariant Borel
probability measure on `chaconSubshift` is weakly mixing under `chaconSubshift.restrictShift 1`. -/
theorem isWeaklyMixing_chaconSubshift :
    IsWeaklyMixing (chaconSubshift.restrictShift 1)
      isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure := by
  set μ := isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure
  have : IsProbabilityMeasure μ :=
    isUniquelyErgodic_chaconSubshift.isProbabilityMeasure_uniqueErgodicMeasure
  set σ := chaconSubshift.restrictShift 1
  let τ := chaconSubshift.restrictShift (-1)
  have hσ_cont : Continuous σ := chaconSubshift.continuous_restrictShift 1
  have hτ_cont : Continuous τ := chaconSubshift.continuous_restrictShift (-1)
  have herg : Ergodic σ μ := isUniquelyErgodic_chaconSubshift.ergodic_uniqueErgodicMeasure
  have hστ_id : ∀ x : chaconSubshift, σ (τ x) = x := fun x ↦ by
    dsimp [σ, τ]
    rw [← Subshift.restrictShift_add]
    norm_num
  have hτσ_id : ∀ x : chaconSubshift, τ (σ x) = x := fun x ↦ by
    dsimp [σ, τ]
    rw [← Subshift.restrictShift_add]
    norm_num
  have hτ_mp : MeasurePreserving τ μ μ := by
    have hσ_mp : MeasurePreserving σ μ μ := herg.toMeasurePreserving
    refine ⟨hτ_cont.measurable, ?_⟩
    calc
      Measure.map τ μ = Measure.map τ (Measure.map σ μ) := by rw [hσ_mp.map_eq]
      _ = Measure.map (τ ∘ σ) μ := Measure.map_map hτ_cont.measurable hσ_cont.measurable
      _ = Measure.map id μ := by rw [show τ ∘ σ = id from funext hτσ_id]
      _ = μ := Measure.map_id
  exact herg.isWeaklyMixing_of_koopmanPointSpectrum_subset_singleton hτ_mp
    (Eventually.of_forall hστ_id) koopmanPointSpectrum_chaconSubshift_eq_singleton.le

/-- **Cartesian-square ergodicity of the Chacón subshift.** The diagonal product shift
`Prod.map (chaconSubshift.restrictShift 1) (chaconSubshift.restrictShift 1)` is ergodic with respect
to `μ.prod μ`. -/
theorem ergodic_prod_self_chaconSubshift :
    Ergodic (Prod.map (chaconSubshift.restrictShift 1) (chaconSubshift.restrictShift 1))
      (isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure.prod
        isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure) := by
  have : IsProbabilityMeasure isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure :=
    isUniquelyErgodic_chaconSubshift.isProbabilityMeasure_uniqueErgodicMeasure
  exact (isWeaklyMixing_chaconSubshift.measurePreserving.isWeaklyMixing_iff_ergodic_prod_self).mp
    isWeaklyMixing_chaconSubshift

end ChaconWeakMixing

/-! ### 3. Absence of Discrete Spectrum, Non-Toeplitz Separation, and Canonical Witnesses -/

section SeparationAndWitnesses

/-- Non-triviality of the Chacón subshift (`Nontrivial chaconSubshift`), following from its
infiniteness. -/
instance nontrivial_chaconSubshift : Nontrivial chaconSubshift :=
  Infinite.instNontrivial chaconSubshift

/-- **Absence of discrete spectrum on the Chacón subshift.** Because `chaconSubshift` is minimal and
nontrivial (hence every nonempty clopen cylinder has strictly positive, non-full invariant measure)
and weakly mixing, `chaconSubshift.restrictShift 1` does not have discrete spectrum. -/
theorem not_hasDiscreteSpectrum_chaconSubshift :
    ¬ HasDiscreteSpectrum (chaconSubshift.restrictShift 1)
      isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure := by
  set μ := isUniquelyErgodic_chaconSubshift.uniqueErgodicMeasure
  have : IsProbabilityMeasure μ :=
    isUniquelyErgodic_chaconSubshift.isProbabilityMeasure_uniqueErgodicMeasure
  refine isWeaklyMixing_chaconSubshift.not_hasDiscreteSpectrum_of_exists_measurableSet ?_
  let A : Set chaconSubshift := {x : chaconSubshift | x.val 0 = true}
  have hA_open : IsOpen A := by
    have hclosed_false : IsClosed {x : chaconSubshift | x.val 0 = false} :=
      isClosed_eq ((continuous_apply (0 : ℤ)).comp continuous_subtypeVal) continuous_const
    convert hclosed_false.isOpen_compl using 1
    ext x; simp [A]
  have hA_closed : IsClosed A := isClosed_eq ((continuous_apply 0).comp continuous_subtypeVal)
    continuous_const
  have hpos_of_open : ∀ {U : Set chaconSubshift}, IsOpen U → U.Nonempty → μ U ≠ 0 := by
    intro U hU ⟨xU, hxU⟩ h0
    let σ := chaconSubshift.restrictShift 1
    have hσ_cont : Continuous σ := chaconSubshift.continuous_restrictShift 1
    have hσ_mp : MeasurePreserving σ μ μ :=
      isUniquelyErgodic_chaconSubshift.measurePreserving_uniqueErgodicMeasure
    have hcover : (⋃ k : ℕ, σ^[k] ⁻¹' U) = Set.univ := by
      ext y; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      have horb_dense : Dense (Set.range fun k : ℕ ↦ σ^[k] y) := by
        have hmin := isMinimalSubset_chaconSubshift
        let C : Set chaconSubshift := closure (Set.range fun k : ℕ ↦ σ^[k] y)
        have hmaps : Set.MapsTo σ (Set.range fun k : ℕ ↦ σ^[k] y)
            (Set.range fun k : ℕ ↦ σ^[k] y) := by
          rintro _ ⟨k, rfl⟩
          exact ⟨k + 1, Function.iterate_succ_apply' σ k y⟩
        have hC_inv : Set.MapsTo σ C C := hmaps.closure hσ_cont
        have hC_eq : C = Set.univ :=
          hmin.2.2.2 C (Set.subset_univ C) ⟨y, subset_closure ⟨0, rfl⟩⟩ isClosed_closure hC_inv
        exact dense_iff_closure_eq.mpr hC_eq
      obtain ⟨_, ⟨hxU', k, rfl⟩⟩ := horb_dense.inter_open_nonempty U hU ⟨xU, hxU⟩
      exact ⟨k, hxU'⟩
    have huniv_zero : μ Set.univ = 0 := by
      rw [← hcover]
      refine measure_iUnion_null fun k ↦ ?_
      rw [(hσ_mp.iterate k).measure_preimage hU.measurableSet.nullMeasurableSet]
      exact h0
    exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.mp huniv_zero)
  have hA_ne : A.Nonempty := by
    refine ⟨⟨shift 2 chaconSeq, chaconSubshift.mapsTo 2 chaconSeq_mem_chaconSubshift⟩, ?_⟩
    change shift 2 chaconSeq 0 = true
    rw [shift_apply, add_zero]
    have h1 := chaconSeq_natCast_eq (n := 1) (k := 2) (by decide)
    simpa [chaconWord_one] using h1
  have hAc_ne : Aᶜ.Nonempty := by
    refine ⟨⟨chaconSeq, chaconSeq_mem_chaconSubshift⟩, ?_⟩
    intro h0_true
    change chaconSeq 0 = true at h0_true
    have h0 := chaconSeq_natCast_eq (n := 0) (k := 0) (by decide)
    rw [Nat.cast_zero] at h0
    rw [h0] at h0_true
    simp [chaconWord_zero] at h0_true
  exact ⟨A, hA_open.measurableSet, hpos_of_open hA_open hA_ne,
    hpos_of_open hA_closed.isOpen_compl hAc_ne⟩

/-- **No configuration in `chaconSubshift` is a Toeplitz point.** Under the recursion
`chaconWord (m + 1) = B_m ++ B_m ++ [true] ++ B_m`, the set of residue classes modulo any `p > 0`
occupied by each symbol `b ∈ Bool` inside `chaconWord m` is closed under `+ 0`, `+ h_m`, and
`+ (2 * h_m + 1)` from level `m` to `m + 1`, hence reaches `Finset.univ : Finset (ZMod p)` by level
`p + 1`, preventing any arithmetic progression `k * p` in `x ∈ chaconSubshift` from being
monochromatic. -/
theorem not_isToeplitzPoint_of_mem_chaconSubshift {x : ℤ → Bool} (hx : x ∈ chaconSubshift) :
    ¬ IsToeplitzPoint x := by
  intro htoep
  obtain ⟨p, hp_pos, hper⟩ := htoep 0
  have : NeZero p := ⟨hp_pos.ne'⟩
  let b₁ : Bool := !(x 0)
  let resSet : ℕ → Finset (ZMod p) := fun m ↦
    Finset.univ.filter fun r : ZMod p ↦
      ∃ j : ℕ, ∃ hj : j < (chaconWord m).length, (j : ZMod p) = r ∧ (chaconWord m)[j]'hj = b₁
  have hres1_ne : (resSet 1).Nonempty := by
    cases hb₁ : b₁
    · refine ⟨(0 : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by decide, by simp, ?_⟩⟩
      simp [hb₁]
    · refine ⟨(2 : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, 2, by decide, rfl, ?_⟩⟩
      rw [hb₁]; decide
  have hstep : ∀ m : ℕ, ∀ r ∈ resSet m,
      r ∈ resSet (m + 1) ∧
      r + ((chaconWord m).length : ZMod p) ∈ resSet (m + 1) ∧
      r + ((2 * (chaconWord m).length + 1 : ℕ) : ZMod p) ∈ resSet (m + 1) := by
    intro m r hr
    obtain ⟨_, j, hj, rfl, hjb⟩ := Finset.mem_filter.mp hr
    set hm : ℕ := (chaconWord m).length
    have hlen12 : (chaconWord m ++ chaconWord m).length = 2 * hm := by
      simp [List.length_append, hm]; omega
    have hlen12t : (chaconWord m ++ chaconWord m ++ [true]).length = 2 * hm + 1 := by
      simp [List.length_append, hm]; omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j,
        by rw [chaconWord_length_succ]; omega, rfl, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j + hm,
        by rw [chaconWord_length_succ]; omega, by push_cast; ring, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j + (2 * hm + 1),
        by rw [chaconWord_length_succ]; omega, by push_cast; ring, ?_⟩⟩
    · simp only [chaconWord_succ]
      rw [List.getElem_append_left (by rw [hlen12t]; omega),
        List.getElem_append_left (by rw [hlen12]; omega), List.getElem_append_left hj]
      exact hjb
    · simp only [chaconWord_succ]
      rw [List.getElem_append_left (by rw [hlen12t]; omega),
        List.getElem_append_left (by rw [hlen12]; omega),
        List.getElem_append_right (Nat.le_add_left hm j)]
      convert hjb using 2; omega
    · simp only [chaconWord_succ]
      rw [List.getElem_append_right (by rw [hlen12t]; omega)]
      convert hjb using 2; rw [hlen12t]; omega
  have hsub : ∀ m : ℕ, resSet m ⊆ resSet (m + 1) := fun m r hr ↦ (hstep m r hr).1
  have hstab_univ : ∀ m : ℕ, (resSet m).Nonempty → resSet m = resSet (m + 1) →
      resSet m = Finset.univ := by
    intro m ⟨r₀, hr₀⟩ heq
    have hadd_h : ∀ r ∈ resSet m, r + ((chaconWord m).length : ZMod p) ∈ resSet m := fun r hr ↦ by
      rw [heq]; exact (hstep m r hr).2.1
    have hadd_2h1 : ∀ r ∈ resSet m,
        r + ((2 * (chaconWord m).length + 1 : ℕ) : ZMod p) ∈ resSet m := fun r hr ↦ by
      rw [heq]; exact (hstep m r hr).2.2
    have hadd_mul_h : ∀ (t : ℕ), ∀ r ∈ resSet m,
        r + (t : ZMod p) * ((chaconWord m).length : ZMod p) ∈ resSet m := by
      intro t
      induction t with
      | zero => intro r hr; simpa using hr
      | succ t ih =>
        intro r hr
        have h1 := hadd_h _ (ih r hr)
        convert h1 using 1; push_cast; ring
    have hadd_one : ∀ r ∈ resSet m, r + 1 ∈ resSet m := by
      intro r hr
      have h1 := hadd_2h1 _ (hadd_mul_h (2 * p - 2) r hr)
      have h2p : (2 * p - 2) + 2 = 2 * p := by omega
      have halg : r + ((2 * p - 2 : ℕ) : ZMod p) * ((chaconWord m).length : ZMod p) +
          ((2 * (chaconWord m).length + 1 : ℕ) : ZMod p) = r + 1 := by
        calc
          r + ((2 * p - 2 : ℕ) : ZMod p) * ((chaconWord m).length : ZMod p) +
              ((2 * (chaconWord m).length + 1 : ℕ) : ZMod p)
              = r + (((2 * p - 2) + 2 : ℕ) : ZMod p) * ((chaconWord m).length : ZMod p) + 1 := by
                push_cast; ring
          _ = r + ((2 * p : ℕ) : ZMod p) * ((chaconWord m).length : ZMod p) + 1 := by rw [h2p]
          _ = r + 1 := by simp
      rwa [halg] at h1
    have hadd_nat : ∀ k : ℕ, r₀ + (k : ZMod p) ∈ resSet m := by
      intro k
      induction k with
      | zero => simpa using hr₀
      | succ k ih =>
        have h1 := hadd_one _ ih
        convert h1 using 1; push_cast; ring
    ext z
    simp only [Finset.mem_univ, iff_true]
    have hz : z = r₀ + ((z - r₀).val : ZMod p) := by simp
    rw [hz]; exact hadd_nat (z - r₀).val
  have hres_univ : resSet (p + 1) = Finset.univ := by
    have hne : ∀ k : ℕ, (resSet (k + 1)).Nonempty := by
      intro k
      induction k with
      | zero => exact hres1_ne
      | succ k ih => exact ih.mono (hsub (k + 1))
    -- For every `k`, either `resSet (k + 1) = Finset.univ` or cardinality grows strictly:
    have hgrow : ∀ k : ℕ, k + 1 ≤ (resSet (k + 1)).card ∨ resSet (k + 1) = Finset.univ := by
      intro k
      induction k with
      | zero => exact Or.inl (Finset.card_pos.mpr hres1_ne)
      | succ k ih =>
        rcases ih with hcard | huniv
        · by_cases heq : resSet (k + 1) = resSet (k + 1 + 1)
          · exact Or.inr (heq ▸ hstab_univ (k + 1) (hne k) heq)
          · have hssub : resSet (k + 1) ⊂ resSet (k + 1 + 1) :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsub (k + 1), heq⟩
            have hlt := Finset.card_lt_card hssub
            exact Or.inl (by omega)
        · exact Or.inr (Finset.eq_univ_of_forall fun z ↦ hsub (k + 1) (huniv ▸ Finset.mem_univ z))
    rcases hgrow p with hcard | huniv
    · have hle : (resSet (p + 1)).card ≤ p := by
        simpa [ZMod.card p] using Finset.card_le_univ (resSet (p + 1))
      omega
    · exact huniv
  -- Now `chaconWord (p + 1)` occurs in `x` at some `q : ℤ` by minimality of `chaconSubshift`:
  have hlang_x : InfiniteWord.biLanguage x = chaconFactorSet := by
    rw [← biLanguage_chaconSubshift]
    exact ((Subshift.isMinimalSubset_restrictShift_iff_biLanguage_eq chaconSubshift).mp
      isMinimalSubset_chaconSubshift).2 x hx
  have hmem_word : chaconWord (p + 1) ∈ InfiniteWord.biLanguage x := by
    rw [hlang_x, mem_chaconFactorSet_iff]
    exact ⟨p + 1, List.infix_refl _⟩
  obtain ⟨q, hq_slice⟩ := hmem_word
  have hmem_neg_q : (-(q : ZMod p)) ∈ resSet (p + 1) := by rw [hres_univ]; exact Finset.mem_univ _
  obtain ⟨_, j, hj, hj_mod, hj_val⟩ := Finset.mem_filter.mp hmem_neg_q
  have hmod_zero : ((q + (j : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast; rw [hj_mod]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (q + (j : ℤ)) p).mp hmod_zero
  have hx_qj_eq_x0 : x (q + (j : ℤ)) = x 0 := by
    have hqj : q + (j : ℤ) = 0 + k * (p : ℤ) := by linarith
    rw [hqj]
    exact hper k
  have hx_qj_eq_b₁ : x (q + (j : ℤ)) = b₁ := by
    have h2 : (InfiniteWord.biSlice x q (chaconWord (p + 1)).length)[j]'(by
        rw [InfiniteWord.length_biSlice]; exact hj) = (chaconWord (p + 1))[j]'hj := by
      simp_rw [hq_slice]
    rw [InfiniteWord.getElem_biSlice] at h2
    exact h2.trans hj_val
  have hcontra : x 0 = !(x 0) := hx_qj_eq_x0.symm.trans hx_qj_eq_b₁
  cases x 0 <;> simp at hcontra

/-- **The Chacón subshift is not a Toeplitz subshift.** -/
theorem not_isToeplitz_chaconSubshift : ¬ chaconSubshift.IsToeplitz := by
  rintro ⟨x, hx_mem, hx_toep, _⟩
  exact not_isToeplitzPoint_of_mem_chaconSubshift hx_mem hx_toep

/-- **Canonical separation witness**: `chaconSubshift` is a nontrivial (`Infinite`), strictly
ergodic, zero-entropy, non-Toeplitz binary subshift whose unique invariant Borel probability measure
is weakly mixing and does not have discrete spectrum. -/
theorem exists_nontrivial_strictlyErgodic_isWeaklyMixing_zeroEntropy :
    ∃ (X : Subshift Bool ℤ) (hUE : IsUniquelyErgodic (X.restrictShift 1)),
      Infinite X ∧
      IsStrictlyErgodic (X.restrictShift 1) ∧
      coverEntropy (X.restrictShift 1) Set.univ = 0 ∧
      IsWeaklyMixing (X.restrictShift 1) hUE.uniqueErgodicMeasure ∧
      ¬ HasDiscreteSpectrum (X.restrictShift 1) hUE.uniqueErgodicMeasure ∧
      ¬ X.IsToeplitz :=
  ⟨chaconSubshift, isUniquelyErgodic_chaconSubshift, inferInstance,
    isStrictlyErgodic_chaconSubshift, coverEntropy_chaconSubshift_eq_zero,
    isWeaklyMixing_chaconSubshift, not_hasDiscreteSpectrum_chaconSubshift,
    not_isToeplitz_chaconSubshift⟩

end SeparationAndWitnesses

end Dynamics
