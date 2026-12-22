module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Simplicial `L^2` Projection, Stability, and `W^{k+1,∞}` Approximation

Develops the simplicial `L^2` polynomial projection and supremum-norm estimates on nondegenerate
`d`-simplices `T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d` (`[NeZero d]`):

1. **Mean-free polynomial `L^∞` min/max bound**: simplex-uniform bound
   `supNormOn T.closedInterior q ≤ C(d, k) * sSup (q '' T.closedInterior)` for mean-zero
   polynomials.
2. **Simplicial `L^2` projection**: `simplexL2Proj`, `simplexL2ProjLp`, `L^2`/`L^∞`/`H^1`
   stability, `W^{k+1,∞}` approximation via Taylor remainder, and higher-order derivative
   vanishing for polynomials.
-/

@[expose] public section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient Pointwise RealInnerProductSpace Topology
/-! ### 5. Mean-Free Polynomial $L^\infty$ Min/Max Bound -/

section MeanZeroPolynomialSup

variable {d : ℕ}

/-- **Mean-free polynomial $L^\infty$ supremum bound**: there exists `C > 0` depending only on `d`
and `k` (independent of `T`) such that every polynomial `q ∈ Module.polyFunSubmodule E k` with
`∫ x in T.closedInterior, q x = 0` satisfies
`supNormOn T.closedInterior q ≤ C * sSup (q '' T.closedInterior)`. -/
theorem exists_supNormOn_le_mul_sSup_of_integral_zero [NeZero d] (k : ℕ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      {q : EuclideanSpace ℝ (Fin d) → ℝ},
      q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
      ∫ x in T.closedInterior, q x = 0 →
      supNormOn T.closedInterior q ≤ C * sSup (q '' T.closedInterior) := by
  let KHat := (refSimplex d).closedInterior
  have hK_comp : IsCompact KHat := isCompact_closedInterior (refSimplex d)
  have hK_int : (interior KHat).Nonempty := nonempty_interior_closedInterior (refSimplex d)
  have hK_ne : KHat.Nonempty := hK_int.mono interior_subset
  have _ : CompactSpace KHat := isCompact_iff_compactSpace.mp hK_comp
  let P := Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k
  let meanLM : P →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ∫ u in KHat, p.val u
      map_add' := fun p₁ p₂ ↦ integral_add
        ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          p₁.property).1.continuous.continuousOn.integrableOn_compact hK_comp)
        ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          p₂.property).1.continuous.continuousOn.integrableOn_compact hK_comp)
      map_smul' := fun c p ↦ by
        change ∫ u in KHat, c * p.val u = c * ∫ u in KHat, p.val u
        exact integral_const_mul c _ }
  let P₀ : Submodule ℝ P := LinearMap.ker meanLM
  have _ : Module.Free ℝ P₀ := Module.Free.of_divisionRing ℝ P₀
  let n₀ := Module.finrank ℝ P₀
  let e : (Fin n₀ → ℝ) ≃ₗ[ℝ] P₀ := (Module.finBasis ℝ P₀).equivFun.symm
  let ιVal : (Fin n₀ → ℝ) →ₗ[ℝ] C(KHat, ℝ) :=
    (polyFunRestrictLM k KHat).comp (P₀.subtype.comp e.toLinearMap)
  let M : ℝ := 1 + ∑ i : Fin n₀, ‖ιVal (Pi.single i 1)‖
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ v : Fin n₀ → ℝ, ‖ιVal v‖ ≤ M * ‖v‖ := fun v ↦ by
    have hv_sum : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc ‖ιVal v‖
        = ‖∑ i, v i • ιVal (Pi.single i 1)‖ := by
          conv_lhs => rw [hv_sum, map_sum]; simp only [map_smul]
      _ ≤ ∑ i, ‖v i • ιVal (Pi.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖v‖ * ‖ιVal (Pi.single i 1)‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _)
      _ = (∑ i, ‖ιVal (Pi.single i 1)‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
  let Φ : (Fin n₀ → ℝ) → ℝ := fun v ↦ sSup ((e v).val.val '' KHat)
  have hΦ_lip : ∀ v₁ v₂ : Fin n₀ → ℝ, |Φ v₁ - Φ v₂| ≤ M * ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
    have hbdd₁ := (hK_comp.image
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (e v₁).val.property).1.continuous).bddAbove
    have hbdd₂ := (hK_comp.image
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (e v₂).val.property).1.continuous).bddAbove
    have hdiff_le : ∀ u ∈ KHat, |(e v₁).val.val u - (e v₂).val.val u| ≤ M * ‖v₁ - v₂‖ :=
        fun u hu ↦ by
      have h1 : |(e v₁).val.val u - (e v₂).val.val u| = ‖ιVal (v₁ - v₂) ⟨u, hu⟩‖ := by
        rw [Real.norm_eq_abs]; simp [ιVal, map_sub]
      rw [h1]
      exact (ContinuousMap.norm_coe_le_norm (ιVal (v₁ - v₂)) ⟨u, hu⟩).trans (hM_bound (v₁ - v₂))
    have h12 : Φ v₁ ≤ Φ v₂ + M * ‖v₁ - v₂‖ :=
      csSup_le (hK_ne.image _) fun _ ⟨u, hu, hy⟩ ↦ by
        subst hy; linarith [(abs_le.mp (hdiff_le u hu)).2, le_csSup hbdd₂ ⟨u, hu, rfl⟩]
    have h21 : Φ v₂ ≤ Φ v₁ + M * ‖v₁ - v₂‖ :=
      csSup_le (hK_ne.image _) fun _ ⟨u, hu, hy⟩ ↦ by
        subst hy; linarith [(abs_le.mp (hdiff_le u hu)).1, le_csSup hbdd₁ ⟨u, hu, rfl⟩]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hΦ_cont : Continuous Φ := (LipschitzWith.of_dist_le_mul (K := ⟨M, hM_pos.le⟩)
    fun v₁ v₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hΦ_lip v₁ v₂).continuous
  have hC_ref : ∃ C > 0, ∀ (r : EuclideanSpace ℝ (Fin d) → ℝ),
      r ∈ P → ∫ u in KHat, r u = 0 → supNormOn KHat r ≤ C * sSup (r '' KHat) := by
    by_cases hn : n₀ = 0
    · refine ⟨1, zero_lt_one, fun r hr hmean ↦ ?_⟩
      have hv0 : e.symm ⟨⟨r, hr⟩, hmean⟩ = 0 := by ext i; exact Fin.elim0 (hn ▸ i)
      have hr0 : r = 0 := congrArg (fun z : P₀ ↦ z.val.val)
        ((e.apply_symm_apply ⟨⟨r, hr⟩, hmean⟩).symm.trans (by rw [hv0, map_zero]))
      subst hr0
      have himg : (0 : EuclideanSpace ℝ (Fin d) → ℝ) '' KHat = {0} := by ext y; simp [hK_ne]
      rw [himg, csSup_singleton, mul_zero]
      exact supNormOn_le_of_forall hK_ne fun _ _ ↦ by simp
    · have hpos_n : 0 < n₀ := Nat.pos_of_ne_zero hn
      obtain ⟨v_min, hv_sphere, hv_min⟩ :=
        (isCompact_sphere (0 : Fin n₀ → ℝ) 1).exists_isMinOn
          ⟨Pi.single ⟨0, hpos_n⟩ 1, by simp [Pi.norm_single]⟩ hΦ_cont.continuousOn
      have hr_ne : (e v_min).val.val ≠ 0 := fun h0 ↦ by
        have hv0 : v_min = 0 := e.injective (Subtype.ext (Subtype.ext (by simpa using h0)))
        simp [hv0] at hv_sphere
      have hΦ_pos : 0 < Φ v_min := by
        by_contra hle; push Not at hle
        have hr_le : ∀ u ∈ KHat, (e v_min).val.val u ≤ 0 := fun u hu ↦
          (le_csSup (hK_comp.image (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (e v_min).val.property).1.continuous).bddAbove ⟨u, hu, rfl⟩).trans hle
        have hzero_int : ∀ u ∈ interior KHat, (e v_min).val.val u = 0 := fun u₀ hu₀ ↦ by
          by_contra hnz
          let c₀ : ℝ := (e v_min).val.val u₀ / 2
          have hc₀_neg : c₀ < 0 := by
            dsimp only [c₀]; linarith [lt_of_le_of_ne (hr_le u₀ (interior_subset hu₀)) hnz]
          let U : Set (EuclideanSpace ℝ (Fin d)) := interior KHat ∩ {u | (e v_min).val.val u < c₀}
          have hU_open : IsOpen U := isOpen_interior.inter <| isOpen_lt
            (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (e v_min).val.property).1.continuous continuous_const
          have hU_sub : U ⊆ KHat := Set.inter_subset_left.trans interior_subset
          have hU_pos : 0 < volume.real U :=
            ENNReal.toReal_pos (hU_open.measure_pos volume
                ⟨u₀, hu₀, show (e v_min).val.val u₀ < c₀ by
                  dsimp only [c₀] at hc₀_neg ⊢; linarith⟩).ne'
              (ne_top_of_le_ne_top hK_comp.measure_lt_top.ne (measure_mono hU_sub))
          have hint_r : IntegrableOn (e v_min).val.val KHat volume :=
            (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (e v_min).val.property).1.continuous.continuousOn.integrableOn_compact hK_comp
          have hU_int : ∫ u in U, (e v_min).val.val u ≤ c₀ * volume.real U := by
            rw [show c₀ * volume.real U = ∫ _ in U, c₀ by
              rw [setIntegral_const, smul_eq_mul, mul_comm]]
            exact setIntegral_mono_on (hint_r.mono_set hU_sub)
              (integrableOn_const
                (ne_top_of_le_ne_top hK_comp.measure_lt_top.ne (measure_mono hU_sub)))
              hU_open.measurableSet fun _ hu ↦ le_of_lt hu.2
          have hdiff_sub : ∫ u in KHat \ U, (e v_min).val.val u ≤ 0 :=
            setIntegral_nonpos ((isClosed_closedInterior _).measurableSet.diff
              hU_open.measurableSet) fun _ hu ↦ hr_le _ hu.1
          have hsplit : ∫ u in KHat, (e v_min).val.val u =
              (∫ u in U, (e v_min).val.val u) + ∫ u in KHat \ U, (e v_min).val.val u := by
            rw [← setIntegral_union disjoint_sdiff_self_right
              ((isClosed_closedInterior _).measurableSet.diff hU_open.measurableSet)
              (hint_r.mono_set hU_sub) (hint_r.mono_set Set.sdiff_subset),
              Set.union_sdiff_cancel hU_sub]
          have hmean0 : ∫ u in KHat, (e v_min).val.val u = 0 := (e v_min).property
          have hsum_neg : (∫ u in U, (e v_min).val.val u) +
              ∫ u in KHat \ U, (e v_min).val.val u < 0 :=
            add_lt_of_lt_of_nonpos
              (hU_int.trans_lt (mul_neg_of_neg_of_pos hc₀_neg hU_pos)) hdiff_sub
          exact absurd hmean0 (by rw [hsplit]; exact hsum_neg.ne)
        exact hr_ne (polyFunSubmodule_eq_zero_of_eqOn_zero (by rwa [interior_interior])
          (e v_min).val.property hzero_int)
      refine ⟨M * (Φ v_min)⁻¹, mul_pos hM_pos (inv_pos.mpr hΦ_pos), fun r hr hmean ↦ ?_⟩
      let v : Fin n₀ → ℝ := e.symm ⟨⟨r, hr⟩, hmean⟩
      have hev : e v = ⟨⟨r, hr⟩, hmean⟩ := e.apply_symm_apply _
      have hsup_eq : supNormOn KHat r = ‖ιVal v‖ := by
        have hev_sub : P₀.subtype (e v) = ⟨r, hr⟩ := congrArg P₀.subtype hev
        calc supNormOn KHat r
            = ‖polyFunRestrictLM k KHat ⟨r, hr⟩‖ :=
              supNormOn_eq_norm_continuousMap (polyFunRestrictLM k KHat ⟨r, hr⟩) fun _ ↦ rfl
          _ = ‖polyFunRestrictLM k KHat (P₀.subtype (e v))‖ := by rw [hev_sub]
          _ = ‖ιVal v‖ := rfl
      have hΦ_eq : Φ v = sSup (r '' KHat) := by dsimp only [Φ]; rw [hev]
      rw [hsup_eq, ← hΦ_eq]
      by_cases hv0 : v = 0
      · have hΦ_zero : Φ 0 = 0 := by
          dsimp only [Φ]; rw [map_zero]
          change sSup ((fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) '' KHat) = 0
          simp [hK_ne]
        rw [hv0, map_zero, norm_zero, hΦ_zero, mul_zero]
      · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hmin_w : Φ v_min ≤ Φ (‖v‖⁻¹ • v) := isMinOn_iff.mp hv_min _
          (by simp [norm_smul, inv_mul_cancel₀ hvn_pos.ne'])
        have hΦ_w : Φ (‖v‖⁻¹ • v) = ‖v‖⁻¹ * Φ v := by
          dsimp only [Φ]
          have himg : (e (‖v‖⁻¹ • v)).val.val '' KHat = ‖v‖⁻¹ • ((e v).val.val '' KHat) := by
            ext z; constructor
            · rintro ⟨u, hu, rfl⟩; refine ⟨(e v).val.val u, ⟨u, hu, rfl⟩, ?_⟩; rw [map_smul]; rfl
            · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; refine ⟨u, hu, ?_⟩; rw [map_smul]; rfl
          rw [himg, Real.sSup_smul_of_nonneg (inv_nonneg.mpr hvn_pos.le)]; rfl
        rw [hΦ_w] at hmin_w
        have hv_le : ‖v‖ ≤ (Φ v_min)⁻¹ * Φ v := by
          have hmul := mul_le_mul_of_nonneg_left hmin_w hvn_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hvn_pos.ne', one_mul] at hmul
          exact (le_inv_mul_iff₀ hΦ_pos).mpr (by rwa [mul_comm])
        exact (hM_bound v).trans (by
          calc M * ‖v‖ ≤ M * ((Φ v_min)⁻¹ * Φ v) := mul_le_mul_of_nonneg_left hv_le hM_pos.le
            _ = M * (Φ v_min)⁻¹ * Φ v := by ring)
  obtain ⟨C, hC_pos, hC⟩ := hC_ref
  refine ⟨C, hC_pos, fun T {q} hq hmean ↦ ?_⟩
  let A := simplexChart T
  have hmean_r : ∫ u in KHat, (q ∘ A) u = 0 := by
    have heq := setIntegral_closedInterior_eq_det_simplexChart_mul T q
    rw [hmean] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (abs_det_simplexChart_pos T).ne'
  rw [← image_closedInterior_simplexChart T, supNormOn_image_comp A KHat q, Set.image_image]
  exact hC (q ∘ A) (comp_affineEquiv_mem_polyFunSubmodule A hq) hmean_r

/-- **Mean-free polynomial $L^\infty$ infimum bound**: symmetric counterpart
`supNormOn T.closedInterior q ≤ C * (- sInf (q '' T.closedInterior))`
for mean-zero polynomials. -/
theorem exists_supNormOn_le_mul_neg_sInf_of_integral_zero [NeZero d] (k : ℕ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      {q : EuclideanSpace ℝ (Fin d) → ℝ},
      q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
      ∫ x in T.closedInterior, q x = 0 →
      supNormOn T.closedInterior q ≤ C * (-sInf (q '' T.closedInterior)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_supNormOn_le_mul_sSup_of_integral_zero (d := d) k
  refine ⟨C, hC_pos, fun T {q} hq hmean ↦ ?_⟩
  have hneg_mean : ∫ x in T.closedInterior, (-q) x = 0 := by
    change ∫ x in T.closedInterior, -q x = 0; rw [integral_neg, hmean, neg_zero]
  have hbound := hC T (Submodule.neg_mem _ hq) hneg_mean
  have hsup_neg : supNormOn T.closedInterior (-q) = supNormOn T.closedInterior q := by
    simp only [supNormOn_def, Pi.neg_apply, abs_neg]
  have hsSup_neg : sSup ((-q) '' T.closedInterior) = -sInf (q '' T.closedInterior) := by
    have himg : (-q) '' T.closedInterior = -(q '' T.closedInterior) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp⟩
      · rintro ⟨x, hx, hxy⟩; exact ⟨x, hx, by change -q x = y; linarith⟩
    rw [himg, Real.sSup_neg]
  rwa [hsup_neg, hsSup_neg] at hbound

end MeanZeroPolynomialSup

/-! ### 6. Simplicial $L^2$ Projection and Bramble–Hilbert Approximation -/

section SimplicialL2Projection

variable {d : ℕ}

private lemma integrableOn_mul_poly
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f T.closedInterior volume)
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    IntegrableOn (fun x ↦ f x * q x) T.closedInterior volume := by
  have hqc := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedInterior T).exists_bound_of_continuousOn hqc.continuousOn
  have hbdd : ∀ᵐ x ∂volume.restrict T.closedInterior, ‖q x‖ ≤ M :=
    (ae_restrict_iff' (isClosed_closedInterior T).measurableSet).mpr
      (Eventually.of_forall fun x hx ↦ hM x hx)
  have h : Integrable (fun x ↦ q x * f x) (volume.restrict T.closedInterior) :=
    hf.bdd_mul hqc.aestronglyMeasurable hbdd
  simpa only [IntegrableOn, mul_comm] using h

/-- Simplicial $L^2(T)$-orthogonal projection onto
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`.
Returns `0` when `f` is not `IntegrableOn` `T.closedInterior`. -/
noncomputable def simplexL2Proj [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  classical
  exact if hf : IntegrableOn f T.closedInterior volume then
    l2RieszRepLM volume k (isCompact_closedInterior T) (nonempty_interior_closedInterior T)
      { toFun := fun q ↦ ∫ x in T.closedInterior, f x * q.val x
        map_add' := fun q₁ q₂ ↦ by
          simpa [mul_add] using integral_add (integrableOn_mul_poly T hf q₁.property)
            (integrableOn_mul_poly T hf q₂.property)
        map_smul' := fun c q ↦ by
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          simpa [mul_left_comm] using integral_const_mul c _ }
  else 0

theorem simplexL2Proj_def [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : IntegrableOn f T.closedInterior volume) :
    simplexL2Proj T k f =
      l2RieszRepLM volume k (isCompact_closedInterior T) (nonempty_interior_closedInterior T)
        { toFun := fun q ↦ ∫ x in T.closedInterior, f x * q.val x
          map_add' := fun q₁ q₂ ↦ by
            simpa [mul_add] using integral_add (integrableOn_mul_poly T hf q₁.property)
              (integrableOn_mul_poly T hf q₂.property)
          map_smul' := fun c q ↦ by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            simpa [mul_left_comm] using integral_const_mul c _ } := by
  classical simp [simplexL2Proj, hf]

/-- Variational characterization of `simplexL2Proj T k f`. -/
theorem setIntegral_simplexL2Proj_mul [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f T.closedInterior volume)
    (v : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ∫ x in T.closedInterior, (simplexL2Proj T k f).val x * v.val x =
      ∫ x in T.closedInterior, f x * v.val x := by
  rw [simplexL2Proj_def T k f hf, setIntegral_l2RieszRepLM_mul]
  rfl

/-- Uniqueness characterization of `simplexL2Proj T k f`. -/
theorem simplexL2Proj_eq_of_var [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f T.closedInterior volume)
    {π : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k}
    (hπ : ∀ v : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
      ∫ x in T.closedInterior, π.val x * v.val x = ∫ x in T.closedInterior, f x * v.val x) :
    π = simplexL2Proj T k f := by
  rw [simplexL2Proj_def T k f hf]
  exact l2RieszRepLM_unique volume k (isCompact_closedInterior T)
    (nonempty_interior_closedInterior T) hπ

/-- `simplexL2Proj T k` reproduces polynomials of degree at most `k`. -/
theorem simplexL2Proj_of_mem [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    simplexL2Proj T k p = ⟨p, hp⟩ := by
  have hpi : IntegrableOn p T.closedInterior volume :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hp).1.continuous.continuousOn.integrableOn_compact (isCompact_closedInterior T)
  exact (simplexL2Proj_eq_of_var T k hpi fun _ ↦ rfl).symm

/-- Local mass conservation `∫_T simplexL2Proj T k f = ∫_T f`. -/
theorem setIntegral_simplexL2Proj_eq [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f T.closedInterior volume) :
    ∫ x in T.closedInterior, (simplexL2Proj T k f).val x = ∫ x in T.closedInterior, f x := by
  simpa using setIntegral_simplexL2Proj_mul T k hf
    ⟨fun _ ↦ (1 : ℝ), const_mem_polyFunSubmodule k 1⟩

theorem simplexL2Proj_sub_const [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f T.closedInterior volume) (c : ℝ) :
    (simplexL2Proj T k (fun x ↦ f x - c)).val = fun x ↦ (simplexL2Proj T k f).val x - c := by
  have hsub_int : IntegrableOn (fun x ↦ f x - c) T.closedInterior volume :=
    hf.sub (integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne)
  let π : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
    simplexL2Proj T k f - ⟨fun _ ↦ c, const_mem_polyFunSubmodule k c⟩
  have hπ : π = simplexL2Proj T k (fun x ↦ f x - c) :=
    simplexL2Proj_eq_of_var T k hsub_int fun v ↦ by
      have hf1 := integrableOn_mul_poly T hf v.property
      have hπ1 := integrableOn_mul_poly T
        ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (simplexL2Proj T k f).property).1.continuous.continuousOn.integrableOn_compact
          (isCompact_closedInterior T)) v.property
      have hc1 : IntegrableOn (fun x ↦ c * v.val x) T.closedInterior volume :=
        integrableOn_mul_poly T
          (continuous_const.continuousOn.integrableOn_compact
              (isCompact_closedInterior T)) v.property
      have hlhs : (fun x ↦ π.val x * v.val x) =
          fun x ↦ (simplexL2Proj T k f).val x * v.val x - c * v.val x := by
        ext x; simp [π, sub_mul]
      have hrhs : (fun x ↦ (f x - c) * v.val x) = fun x ↦ f x * v.val x - c * v.val x := by
        ext x; ring
      rw [hlhs, hrhs, integral_sub hπ1 hc1, integral_sub hf1 hc1,
        setIntegral_simplexL2Proj_mul T k hf v]
  exact congrArg Subtype.val hπ.symm

/-- **$L^2$ stability of `simplexL2Proj T k`**: `‖Π_T f‖_{L^2(T)} ≤ ‖f‖_{L^2(T)}`. -/
theorem sqrt_setIntegral_simplexL2Proj_sq_le [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict T.closedInterior)) :
    Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T k f).val x) ^ 2) ≤
      Real.sqrt (∫ x in T.closedInterior, (f x) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T).measure_lt_top⟩
  have hf_int : IntegrableOn f T.closedInterior volume := hf.integrable one_le_two
  let π := simplexL2Proj T k f
  have hπ_mem : MemLp π.val 2 (volume.restrict T.closedInterior) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      π.property).1.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_closedInterior T)
      (isClosed_closedInterior T).measurableSet subset_rfl 2
  have hvar := setIntegral_simplexL2Proj_mul T k hf_int π
  have hsq : ∫ x in T.closedInterior, (π.val x) ^ 2 =
      ∫ x in T.closedInterior, f x * π.val x := by simpa [sq] using hvar
  have hcs : ∫ x in T.closedInterior, |f x| * |π.val x| ≤
      Real.sqrt (∫ x in T.closedInterior, (f x) ^ 2) *
        Real.sqrt (∫ x in T.closedInterior, (π.val x) ^ 2) := by
    have hhc : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
    have hfa : MemLp (fun x ↦ |f x|) 2 (volume.restrict T.closedInterior) := by
      simpa only [Real.norm_eq_abs] using hf.norm
    have hπa : MemLp (fun x ↦ |π.val x|) 2 (volume.restrict T.closedInterior) := by
      simpa only [Real.norm_eq_abs] using hπ_mem.norm
    simpa [Real.rpow_two, one_div, Real.sqrt_eq_rpow] using
      MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        (μ := volume.restrict T.closedInterior) hhc
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (by simpa using hfa) (by simpa using hπa)
  have hle_abs : ∫ x in T.closedInterior, f x * π.val x ≤
      ∫ x in T.closedInterior, |f x| * |π.val x| :=
    integral_mono (integrableOn_mul_poly T hf_int π.property)
      (by simpa only [abs_mul] using (integrableOn_mul_poly T hf_int π.property).abs)
      fun x ↦ (abs_mul (f x) (π.val x)) ▸ le_abs_self _
  have hprod : Real.sqrt (∫ x in T.closedInterior, (π.val x) ^ 2) *
        Real.sqrt (∫ x in T.closedInterior, (π.val x) ^ 2) ≤
      Real.sqrt (∫ x in T.closedInterior, (f x) ^ 2) *
        Real.sqrt (∫ x in T.closedInterior, (π.val x) ^ 2) := by
    conv_lhs => rw [Real.mul_self_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), hsq]
    exact hle_abs.trans hcs
  by_cases h0 : Real.sqrt (∫ x in T.closedInterior, (π.val x) ^ 2) = 0
  · rw [h0]; exact Real.sqrt_nonneg _
  · exact le_of_mul_le_mul_right hprod (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0))

/-- **$L^\infty$ stability of `simplexL2Proj T k`** (uniform across all nondegenerate simplices
`T`, independent of shape regularity). -/
theorem exists_supNormOn_simplexL2Proj_le [NeZero d] (k : ℕ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}, 0 ≤ M →
      IntegrableOn f T.closedInterior volume → (∀ x ∈ T.closedInterior, |f x| ≤ M) →
      supNormOn T.closedInterior (simplexL2Proj T k f).val ≤ C * M := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_abs_l2Proj_polyFunSubmodule_affine_le
    (E := EuclideanSpace ℝ (Fin d)) volume k
    (isClosed_closedInterior (refSimplex d)).measurableSet
    (isCompact_closedInterior (refSimplex d)) (nonempty_interior_closedInterior (refSimplex d))
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun T {f M} hM hf hbdd ↦ ?_⟩
  have hvar : ∀ v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
      ∫ y in (simplexChart T) '' (refSimplex d).closedInterior,
          (simplexL2Proj T k f).val y * v y =
        ∫ y in (simplexChart T) '' (refSimplex d).closedInterior, f y * v y := by
    intro v hv
    rw [image_closedInterior_simplexChart T]
    exact setIntegral_simplexL2Proj_mul T k hf ⟨v, hv⟩
  refine supNormOn_le_of_forall ((nonempty_interior_closedInterior T).mono interior_subset)
    fun x hx ↦ ?_
  have hpt := hC₀ (simplexChart T) hM
    (fun y hy ↦ hbdd y ((image_closedInterior_simplexChart T).symm ▸ hy))
    (simplexL2Proj T k f).property hvar x ((image_closedInterior_simplexChart T).symm ▸ hx)
  exact hpt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)

/-- **$H^1$ stability of `simplexL2Proj T k`** on shape-regular `d`-simplices. -/
theorem exists_fderiv_simplexL2Proj_le [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      IsShapeRegularSimplex T σ →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 1 f →
      Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ (simplexL2Proj T k f).val x‖ ^ 2) ≤
        C * Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ f x‖ ^ 2) := by
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_simplicial_poly_fderiv_l2_inverse (d := d) k σ
  let σ₀ : ℝ := max σ 2
  refine ⟨C_inv * σ₀ ^ d, mul_pos hCinv_pos (pow_pos (by positivity) d), fun T hσ {f} hf ↦ ?_⟩
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hf_int : IntegrableOn f T.closedInterior volume :=
    hf.continuous.continuousOn.integrableOn_compact (isCompact_closedInterior T)
  let c : ℝ := ⨍ y in T.closedInterior, f y
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - c
  have hg_mem : MemLp g 2 (volume.restrict T.closedInterior) :=
    (hf.continuous.sub continuous_const).continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_closedInterior T) (isClosed_closedInterior T).measurableSet subset_rfl 2
  have hfd_eq : fderiv ℝ (simplexL2Proj T k f).val = fderiv ℝ (simplexL2Proj T k g).val := by
    ext x v
    have hsub := simplexL2Proj_sub_const T k hf_int c
    rw [show g = fun y ↦ f y - c from rfl, hsub]
    have hdiff := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (simplexL2Proj T k f).property).1 x
    have hfd_sub : fderiv ℝ (fun y ↦ (simplexL2Proj T k f).val y - c) x =
        fderiv ℝ (simplexL2Proj T k f).val x := by
      have hsub_f := fderiv_sub hdiff (differentiableAt_const c)
      simpa [Pi.sub_def] using hsub_f
    rw [hfd_sub]
  have h1 : Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ (simplexL2Proj T k g).val x‖ ^ 2) ≤
      C_inv * (Metric.diam T.closedInterior)⁻¹ *
        Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T k g).val x) ^ 2) :=
    hCinv T hσ (simplexL2Proj T k g).property
  have h2 : Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T k g).val x) ^ 2) ≤
      Real.sqrt (∫ x in T.closedInterior, (g x) ^ 2) :=
    sqrt_setIntegral_simplexL2Proj_sq_le T k hg_mem
  have h3 : Real.sqrt (∫ x in T.closedInterior, (g x) ^ 2) ≤
      σ₀ ^ d * Metric.diam T.closedInterior *
        Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ f x‖ ^ 2) := by
    have hσ₀_reg : IsShapeRegularSimplex T σ₀ :=
      le_trans hσ (mul_le_mul_of_nonneg_right (le_max_left σ 2) (simplexInradius_pos T).le)
    have hpw := setIntegral_sub_setAverage_sq_le_simplex hσ₀_reg hf
    have hsq := Real.sqrt_le_sqrt hpw
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsq
  rw [hfd_eq]
  calc Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ (simplexL2Proj T k g).val x‖ ^ 2)
      ≤ C_inv * (Metric.diam T.closedInterior)⁻¹ *
          Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T k g).val x) ^ 2) := h1
    _ ≤ C_inv * (Metric.diam T.closedInterior)⁻¹ *
          Real.sqrt (∫ x in T.closedInterior, (g x) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ C_inv * (Metric.diam T.closedInterior)⁻¹ *
          (σ₀ ^ d * Metric.diam T.closedInterior *
            Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ f x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C_inv * σ₀ ^ d * Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ f x‖ ^ 2) := by
        field_simp [hdiam_pos.ne']

/-- The `L²`-projection `simplexL2Proj T k u` is in `L²(T)`. -/
theorem memLp_simplexL2Proj [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (k : ℕ) (u : Lp ℝ 2 (volume.restrict T.closedInterior)) :
    MemLp (simplexL2Proj T k u).val 2 (volume.restrict T.closedInterior) :=
  (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
    (simplexL2Proj T k u).property).1.continuous.continuousOn.memLp_restrict_of_subset_isCompact
    (isCompact_closedInterior T) (isClosed_closedInterior T).measurableSet subset_rfl 2

/-- Simplicial $L^2$-projection as a bounded linear contraction on
`Lp ℝ 2 (volume.restrict T.closedInterior)`. -/
noncomputable def simplexL2ProjLp [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ) :
    Lp ℝ 2 (volume.restrict T.closedInterior) →L[ℝ] Lp ℝ 2 (volume.restrict T.closedInterior) :=
  let toLpFun (u : Lp ℝ 2 (volume.restrict T.closedInterior)) :
      Lp ℝ 2 (volume.restrict T.closedInterior) :=
    (memLp_simplexL2Proj T k u).toLp (simplexL2Proj T k u).val
  have hlin : ∀ (u : Lp ℝ 2 (volume.restrict T.closedInterior)) (c : ℝ)
      (v : Lp ℝ 2 (volume.restrict T.closedInterior)),
      toLpFun (u + v) = toLpFun u + toLpFun v ∧ toLpFun (c • u) = c • toLpFun u := by
    intro u c v
    have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T).measure_lt_top⟩
    have hu : IntegrableOn u T.closedInterior volume := (Lp.memLp u).integrable one_le_two
    have hv : IntegrableOn v T.closedInterior volume := (Lp.memLp v).integrable one_le_two
    have huv : IntegrableOn (u + v : Lp ℝ 2 (volume.restrict T.closedInterior))
        T.closedInterior volume := (Lp.memLp (u + v)).integrable one_le_two
    have hcu : IntegrableOn (c • u : Lp ℝ 2 (volume.restrict T.closedInterior))
        T.closedInterior volume := (Lp.memLp (c • u)).integrable one_le_two
    have hadd_poly : simplexL2Proj T k u + simplexL2Proj T k v =
        simplexL2Proj T k (u + v : Lp ℝ 2 (volume.restrict T.closedInterior)) :=
      simplexL2Proj_eq_of_var T k huv fun q ↦ by
        have h1 : IntegrableOn (fun x ↦ (simplexL2Proj T k u).val x * q.val x)
            T.closedInterior volume :=
          integrableOn_mul_poly T ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (simplexL2Proj T k u).property).1.continuous.continuousOn.integrableOn_compact
            (isCompact_closedInterior T)) q.property
        have h2 : IntegrableOn (fun x ↦ (simplexL2Proj T k v).val x * q.val x)
            T.closedInterior volume :=
          integrableOn_mul_poly T ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (simplexL2Proj T k v).property).1.continuous.continuousOn.integrableOn_compact
            (isCompact_closedInterior T)) q.property
        have hL : (fun x ↦ (simplexL2Proj T k u + simplexL2Proj T k v).val x * q.val x) =
            fun x ↦ (simplexL2Proj T k u).val x * q.val x +
                (simplexL2Proj T k v).val x * q.val x := by
          ext x; simp [add_mul]
        have hR : ∫ x in T.closedInterior, (u + v : Lp ℝ 2 (volume.restrict T.closedInterior)) x *
            q.val x = ∫ x in T.closedInterior, u x * q.val x + v x * q.val x :=
          integral_congr_ae ((Lp.coeFn_add u v).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.add_apply, add_mul])
        rw [hL, integral_add h1 h2, hR,
          integral_add (integrableOn_mul_poly T hu q.property)
              (integrableOn_mul_poly T hv q.property),
          setIntegral_simplexL2Proj_mul T k hu q, setIntegral_simplexL2Proj_mul T k hv q]
    have hsmul_poly : c • simplexL2Proj T k u =
        simplexL2Proj T k (c • u : Lp ℝ 2 (volume.restrict T.closedInterior)) :=
      simplexL2Proj_eq_of_var T k hcu fun q ↦ by
        have hL : (fun x ↦ (c • simplexL2Proj T k u).val x * q.val x) =
            fun x ↦ c * ((simplexL2Proj T k u).val x * q.val x) := by
          ext x; simp [mul_assoc]
        have hR : ∫ x in T.closedInterior, (c • u : Lp ℝ 2 (volume.restrict T.closedInterior)) x *
            q.val x = ∫ x in T.closedInterior, c * (u x * q.val x) :=
          integral_congr_ae ((Lp.coeFn_smul c u).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])
        rw [hL, integral_const_mul, hR, integral_const_mul,
          setIntegral_simplexL2Proj_mul T k hu q]
    have h1_uv : (toLpFun (u + v) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict T.closedInterior]
        (simplexL2Proj T k (u + v : Lp ℝ 2 (volume.restrict T.closedInterior))).val :=
      MemLp.coeFn_toLp (memLp_simplexL2Proj T k (u + v))
    have h1_cu : (toLpFun (c • u) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict T.closedInterior]
        (simplexL2Proj T k (c • u : Lp ℝ 2 (volume.restrict T.closedInterior))).val :=
      MemLp.coeFn_toLp (memLp_simplexL2Proj T k (c • u))
    have h1_u : (toLpFun u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict T.closedInterior] (simplexL2Proj T k u).val :=
      MemLp.coeFn_toLp (memLp_simplexL2Proj T k u)
    have h1_v : (toLpFun v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict T.closedInterior] (simplexL2Proj T k v).val :=
      MemLp.coeFn_toLp (memLp_simplexL2Proj T k v)
    refine ⟨Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [h1_uv, Lp.coeFn_add (toLpFun u) (toLpFun v), h1_u, h1_v] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4, ← hadd_poly]; rfl
    · filter_upwards [h1_cu, Lp.coeFn_smul c (toLpFun u), h1_u] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, ← hsmul_poly]; rfl
  LinearMap.mkContinuous
    { toFun := toLpFun
      map_add' := fun u v ↦ (hlin u 1 v).1
      map_smul' := fun c u ↦ (hlin u c u).2 }
    1 fun u ↦ by
      rw [one_mul]
      have hL : ‖toLpFun u‖ =
          Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T k u).val x) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
        congr 1
        exact integral_congr_ae ((MemLp.coeFn_toLp (memLp_simplexL2Proj T k u)).mono
          fun x hx ↦ by
            change ‖((memLp_simplexL2Proj T k u).toLp (simplexL2Proj T k u).val : _ → ℝ) x‖ ^ 2 = _
            rw [hx, Real.norm_eq_abs, sq_abs])
      have hR : ‖u‖ = Real.sqrt (∫ x in T.closedInterior, (u x) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp [Real.norm_eq_abs, sq_abs])
      change ‖toLpFun u‖ ≤ ‖u‖
      rw [hL, hR]
      exact sqrt_setIntegral_simplexL2Proj_sq_le T k (Lp.memLp u)

theorem simplexL2ProjLp_coeFn [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (k : ℕ) (u : Lp ℝ 2 (volume.restrict T.closedInterior)) :
    (simplexL2ProjLp T k u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict T.closedInterior]
      (simplexL2Proj T k u).val :=
  MemLp.coeFn_toLp (memLp_simplexL2Proj T k u)

theorem norm_simplexL2ProjLp_le [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (k : ℕ) (u : Lp ℝ 2 (volume.restrict T.closedInterior)) :
    ‖simplexL2ProjLp T k u‖ ≤ ‖u‖ := by
  have hL : ‖simplexL2ProjLp T k u‖ =
      Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T k u).val x) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    congr 1
    exact integral_congr_ae ((simplexL2ProjLp_coeFn T k u).mono
      fun x hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
  have hR : ‖u‖ = Real.sqrt (∫ x in T.closedInterior, (u x) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [Real.norm_eq_abs, sq_abs])
  rw [hL, hR]
  exact sqrt_setIntegral_simplexL2Proj_sq_le T k (Lp.memLp u)

/-- Diagonal evaluation `x ↦ L (fun _ ↦ x - x₀)` of an `i`-multilinear map belongs to
`polyFunSubmodule` of degree `k` (`i ≤ k`). -/
theorem continuousMultilinearMap_sub_diag_mem_polyFunSubmodule {i k : ℕ}
    (hik : i ≤ k)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ L (fun _ ↦ x - x₀)) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  have hx_dec : ∀ x : EuclideanSpace ℝ (Fin d),
      x - x₀ = ∑ j : Fin d, (x.ofLp j - x₀.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
    intro x; ext m; simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
  have hL_sum : (fun x : EuclideanSpace ℝ (Fin d) ↦ L (fun _ ↦ x - x₀)) =
      ∑ α : Fin i → Fin d,
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          L (fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) *
            ∏ r : Fin i, (x.ofLp (α r) - x₀.ofLp (α r))) := by
    ext x
    conv_lhs => rw [hx_dec x]
    change L.toMultilinearMap (fun _ ↦ ∑ j : Fin d, (x.ofLp j - x₀.ofLp j) •
      EuclideanSpace.single j (1 : ℝ)) = _
    rw [L.toMultilinearMap.map_sum]
    simp only [Finset.sum_apply, ContinuousMultilinearMap.coe_coe,
      MultilinearMap.map_smul_univ, smul_eq_mul, RingHom.id_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [mul_comm]
  rw [hL_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  let p : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (L (fun r ↦ EuclideanSpace.single (α r) (1 : ℝ))) *
      ∏ r : Fin i, (MvPolynomial.X (α r) - MvPolynomial.C (x₀.ofLp (α r)))
  have hprod_deg : ∀ s : Finset (Fin i),
      (∏ r ∈ s, (MvPolynomial.X (α r) - MvPolynomial.C (x₀.ofLp (α r)))).totalDegree ≤
        s.card := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
      rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr]
      have hlin : (MvPolynomial.X (α r) - MvPolynomial.C (x₀.ofLp (α r))).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg, ← map_neg MvPolynomial.C]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (by rw [MvPolynomial.totalDegree_X])
            (by rw [MvPolynomial.totalDegree_C]; omega))
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine ⟨p, ?_, fun x ↦ by simp [p]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  have hdeg : p.totalDegree ≤ i := by
    calc p.totalDegree
        ≤ (MvPolynomial.C (L (fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)))).totalDegree +
            (∏ r : Fin i,
              (MvPolynomial.X (α r) - MvPolynomial.C (x₀.ofLp (α r)))).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + (Finset.univ : Finset (Fin i)).card := by
          rw [MvPolynomial.totalDegree_C]
          exact add_le_add le_rfl (hprod_deg Finset.univ)
      _ = i := by simp
  exact hdeg.trans hik

/-- **$W^{k+1,\infty}$ approximation by `simplexL2Proj T k`** via Taylor remainder on the convex
simplex `T.closedInterior`. -/
theorem exists_supNormOn_sub_simplexL2Proj_le_iteratedFDeriv [NeZero d] (k : ℕ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ (k + 1) f T.closedInterior →
      supNormOn T.closedInterior (fun x ↦ f x - (simplexL2Proj T k f).val x) ≤
        C * (Metric.diam T.closedInterior) ^ (k + 1) *
          supNormOn T.closedInterior
            (fun x ↦ ‖iteratedFDerivWithin ℝ (k + 1) f T.closedInterior x‖) := by
  obtain ⟨C_proj, hCproj_pos, hCproj⟩ := exists_supNormOn_simplexL2Proj_le (d := d) k
  refine ⟨(1 + C_proj) / (k.factorial : ℝ), by positivity, fun T {f} hf ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin d) := simplexIncenter T
  have hx₀ : x₀ ∈ interior T.closedInterior :=
    interior_maximal (Metric.ball_subset_closedBall.trans
      (closedBall_simplexIncenter_subset_closedInterior T)) Metric.isOpen_ball
      (Metric.mem_ball_self (simplexInradius_pos T))
  have hconv_T : Convex ℝ T.closedInterior :=
    (closedInterior_eq_closedPolyhedron T).symm ▸ TauCeti.convex_closedPolyhedron _ _
  have hconv_int : Convex ℝ (interior T.closedInterior) :=
    (coe_simplexOpens T).symm ▸ convex_simplexOpens T
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ i ∈ Finset.range (k + 1), (i.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ i f x₀ (fun _ ↦ x - x₀)
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
    rw [show q = ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℝ)⁻¹ • (fun x ↦ iteratedFDeriv ℝ i f x₀ (fun _ ↦ x - x₀)) from by
      ext x; simp [q, Finset.sum_apply, smul_eq_mul]]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (continuousMultilinearMap_sub_diag_mem_polyFunSubmodule
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _ x₀)
  let M : ℝ := (Metric.diam T.closedInterior) ^ (k + 1) *
    supNormOn T.closedInterior (fun x ↦ ‖iteratedFDerivWithin ℝ (k + 1) f T.closedInterior x‖)
  have hM_nn : 0 ≤ M := mul_nonneg (pow_nonneg Metric.diam_nonneg _) (supNormOn_nonneg _)
  have hrem_int : ∀ x ∈ interior T.closedInterior, |f x - q x| ≤ M / (k.factorial : ℝ) := by
    intro x hx
    let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ + t • (x - x₀)
    let g : ℝ → ℝ := f ∘ φ
    let S : Set ℝ := φ ⁻¹' interior T.closedInterior
    have hS_open : IsOpen S :=
      isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hIcc_sub : Icc (0 : ℝ) 1 ⊆ S := fun t ht ↦ by
      have hmem : (1 - t) • x₀ + t • x ∈ interior T.closedInterior :=
        hconv_int hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [Set.mem_preimage]; dsimp only [φ]; rwa [heq]
    have hf_int_cd : ContDiffOn ℝ (k + 1) f (interior T.closedInterior) :=
      hf.mono interior_subset
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hg_S : ContDiffOn ℝ (k + 1) g S :=
      hf_int_cd.comp (hφ_cd.of_le (by simp)).contDiffOn (fun _ ht ↦ ht)
    have hg_Icc : ContDiffOn ℝ (k + 1) g (Icc 0 1) := hg_S.mono hIcc_sub
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (x - x₀)
    have hiter_eq : ∀ i ≤ k + 1, ∀ t ∈ Icc (0 : ℝ) 1,
        iteratedDerivWithin i g (Icc 0 1) t =
          iteratedFDeriv ℝ i f (φ t) (fun _ ↦ x - x₀) := by
      intro i hi t ht
      have hcd_at : ContDiffAt ℝ i g t :=
        (hg_S.of_le (by exact_mod_cast hi)).contDiffAt (hS_open.mem_nhds (hIcc_sub ht))
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcd_at ht,
        iteratedDeriv_eq_iteratedFDeriv]
      let U : Set (EuclideanSpace ℝ (Fin d)) :=
        (fun z ↦ z + x₀) ⁻¹' interior T.closedInterior
      have hU_open : IsOpen U := isOpen_interior.preimage (continuous_id.add continuous_const)
      have hLU : L ⁻¹' U = S := by
        ext s; simp only [Set.mem_preimage, S, U, L, φ, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, add_comm]
      have hfU : ContDiffOn ℝ (k + 1) (fun z ↦ f (z + x₀)) U :=
        hf_int_cd.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hz ↦ hz)
      have hg_comp : g = (fun z ↦ f (z + x₀)) ∘ L := by
        ext s; simp [g, φ, L, add_comm]
      have ht_LU : L t ∈ U := by rw [← Set.mem_preimage, hLU]; exact hIcc_sub ht
      have hcomp := L.iteratedFDerivWithin_comp_right hfU hU_open.uniqueDiffOn
        (hLU ▸ hS_open.uniqueDiffOn) ht_LU (by exact_mod_cast hi)
      rw [← hg_comp, hLU, iteratedFDerivWithin_of_isOpen i hS_open (hIcc_sub ht)] at hcomp
      rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have hU_eq : iteratedFDerivWithin ℝ i (fun z ↦ f (z + x₀)) U (L t) =
          iteratedFDeriv ℝ i f (φ t) := by
        rw [iteratedFDerivWithin_of_isOpen i hU_open ht_LU]
        ext w
        simp [iteratedFDeriv_comp_add_right, φ, L, add_comm]
      rw [hU_eq]
      congr 1; ext _; simp [L]
    have hq_eq : q x = taylorWithinEval g k (Icc 0 1) 0 1 := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hiter_eq i (Finset.mem_range.mp hi).le 0 (left_mem_Icc.mpr zero_le_one),
        show φ 0 = x₀ by simp [φ]]
      simp [smul_eq_mul]
    have hC_bound : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (k + 1) g (Icc 0 1) y‖ ≤ M := by
      intro y hy
      rw [hiter_eq (k + 1) le_rfl y hy, Real.norm_eq_abs]
      have hφy_int : φ y ∈ interior T.closedInterior := hIcc_sub hy
      have hφy_T : φ y ∈ T.closedInterior := interior_subset hφy_int
      have hwithin : iteratedFDeriv ℝ (k + 1) f (φ y) =
          iteratedFDerivWithin ℝ (k + 1) f T.closedInterior (φ y) :=
        (iteratedFDerivWithin_eq_iteratedFDeriv
          (uniqueDiffOn_convex hconv_T (nonempty_interior_closedInterior T))
          (hf_int_cd.contDiffAt (isOpen_interior.mem_nhds hφy_int)) hφy_T).symm
      have hbdd_deriv : BddAbove
          ((fun z ↦ |‖iteratedFDerivWithin ℝ (k + 1) f T.closedInterior z‖|) ''
            T.closedInterior) :=
        ((isCompact_closedInterior T).image_of_continuousOn
          ((hf.continuousOn_iteratedFDerivWithin (by simp)
            (uniqueDiffOn_convex hconv_T
              (nonempty_interior_closedInterior T))).norm.abs)).bddAbove
      have hnorm_deriv : ‖iteratedFDerivWithin ℝ (k + 1) f T.closedInterior (φ y)‖ ≤
          supNormOn T.closedInterior
            (fun z ↦ ‖iteratedFDerivWithin ℝ (k + 1) f T.closedInterior z‖) := by
        simpa [abs_of_nonneg (norm_nonneg _)] using abs_apply_le_supNormOn hbdd_deriv hφy_T
      have hdist : ‖x - x₀‖ ≤ Metric.diam T.closedInterior := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
          (interior_subset hx) (interior_subset hx₀)
      calc |iteratedFDeriv ℝ (k + 1) f (φ y) (fun _ ↦ x - x₀)|
          ≤ ‖iteratedFDeriv ℝ (k + 1) f (φ y)‖ * ∏ _r : Fin (k + 1), ‖x - x₀‖ := by
            simpa only [Real.norm_eq_abs] using
              ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (k + 1) f (φ y))
                (fun _ ↦ x - x₀)
        _ = ‖iteratedFDerivWithin ℝ (k + 1) f T.closedInterior (φ y)‖ * ‖x - x₀‖ ^ (k + 1) := by
            simp [hwithin]
        _ ≤ supNormOn T.closedInterior
              (fun z ↦ ‖iteratedFDerivWithin ℝ (k + 1) f T.closedInterior z‖) *
              (Metric.diam T.closedInterior) ^ (k + 1) :=
            mul_le_mul hnorm_deriv (pow_le_pow_left₀ (norm_nonneg _) hdist _) (by positivity)
              (supNormOn_nonneg _)
        _ = M := by ring
    have htay := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) hg_Icc
      (right_mem_Icc.mpr zero_le_one) hC_bound
    simpa [g, φ, hq_eq, Real.norm_eq_abs, div_eq_mul_inv] using htay
  have hrem_T : ∀ x ∈ T.closedInterior, |f x - q x| ≤ M / (k.factorial : ℝ) := by
    have hcont : ContinuousOn (fun z ↦ |f z - q z|) T.closedInterior :=
      (hf.continuousOn.sub (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        hq_mem).1.continuous.continuousOn).abs
    intro x hx
    have hclos : x ∈ closure (interior T.closedInterior) := by
      rw [closure_interior_closedInterior T]; exact hx
    have : (𝓝[interior T.closedInterior] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclos
    exact le_of_tendsto
      ((hcont.continuousWithinAt hx).mono_left (nhdsWithin_mono _ interior_subset))
      (eventually_nhdsWithin_of_forall hrem_int)
  have hf_int : IntegrableOn f T.closedInterior volume :=
    hf.continuousOn.integrableOn_compact (isCompact_closedInterior T)
  have hq_int : IntegrableOn q T.closedInterior volume :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hq_mem).1.continuous.continuousOn.integrableOn_compact (isCompact_closedInterior T)
  have hπ_int : IntegrableOn (simplexL2Proj T k f).val T.closedInterior volume :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (simplexL2Proj T k f).property).1.continuous.continuousOn.integrableOn_compact
      (isCompact_closedInterior T)
  have hsub_int : IntegrableOn (fun x ↦ f x - q x) T.closedInterior volume := hf_int.sub hq_int
  have hproj_sub : simplexL2Proj T k f - ⟨q, hq_mem⟩ = simplexL2Proj T k (fun x ↦ f x - q x) :=
    simplexL2Proj_eq_of_var T k hsub_int fun v ↦ by
      have hl : (fun x ↦ (simplexL2Proj T k f - ⟨q, hq_mem⟩).val x * v.val x) =
          fun x ↦ (simplexL2Proj T k f).val x * v.val x - q x * v.val x := by
        ext x; simp [sub_mul]
      have hr : (fun x ↦ (f x - q x) * v.val x) = fun x ↦ f x * v.val x - q x * v.val x := by
        ext x; ring
      rw [hl, hr,
        integral_sub (integrableOn_mul_poly T hπ_int v.property)
            (integrableOn_mul_poly T hq_int v.property),
        integral_sub (integrableOn_mul_poly T hf_int v.property)
            (integrableOn_mul_poly T hq_int v.property),
        setIntegral_simplexL2Proj_mul T k hf_int v]
  have hproj_bound := hCproj T (by positivity) hsub_int hrem_T
  refine supNormOn_le_of_forall ((nonempty_interior_closedInterior T).mono interior_subset)
    fun x hx ↦ ?_
  have hbdd_err : BddAbove ((fun z ↦ |(simplexL2Proj T k (fun y ↦ f y - q y)).val z|) ''
      T.closedInterior) :=
    (isCompact_closedInterior T).image
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (simplexL2Proj T k (fun y ↦ f y - q y)).property).1.continuous.abs |>.bddAbove
  have hpx : |(simplexL2Proj T k (fun y ↦ f y - q y)).val x| ≤ C_proj * (M / (k.factorial : ℝ)) :=
    (abs_apply_le_supNormOn hbdd_err hx).trans hproj_bound
  have heq : f x - (simplexL2Proj T k f).val x =
      (f x - q x) - (simplexL2Proj T k (fun y ↦ f y - q y)).val x := by
    have h := congrArg (fun p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k ↦ p.val x)
      hproj_sub
    change (simplexL2Proj T k f).val x - q x =
      (simplexL2Proj T k (fun y ↦ f y - q y)).val x at h
    linarith
  rw [heq]
  calc |(f x - q x) - (simplexL2Proj T k (fun y ↦ f y - q y)).val x|
      ≤ |f x - q x| + |(simplexL2Proj T k (fun y ↦ f y - q y)).val x| := abs_sub _ _
    _ ≤ M / (k.factorial : ℝ) + C_proj * (M / (k.factorial : ℝ)) := add_le_add (hrem_T x hx) hpx
    _ = ((1 + C_proj) / (k.factorial : ℝ)) *
          (Metric.diam T.closedInterior) ^ (k + 1) *
          supNormOn T.closedInterior
            (fun z ↦ ‖iteratedFDerivWithin ℝ (k + 1) f T.closedInterior z‖) := by
        dsimp only [M]; ring

/-- Symmetry of `iteratedFDeriv` under coordinate permutations on an open set. -/
theorem iteratedFDeriv_comp_perm_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) :
    ∀ {m : ℕ} {f : E → F}, ContDiffOn ℝ m f U → ∀ {x : E}, x ∈ U →
      ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E),
        iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v
  | 0, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, σ, v => by
    have hσ : σ = Equiv.refl _ := Subsingleton.elim _ _
    subst hσ; rfl
  | m + 2, f, hf, x, hx, σ, v => by
    have htail : ∀ (τ : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 2) → E),
        iteratedFDeriv ℝ (m + 2) f x (Fin.cons (w 0) ((Fin.tail w) ∘ τ)) =
          iteratedFDeriv ℝ (m + 2) f x (Fin.cons (w 0) (Fin.tail w)) := by
      intro τ w
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
        (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
          (m := m + 1) (by exact_mod_cast Nat.lt_succ_self (m + 1))
      have hev : (fun y ↦ iteratedFDeriv ℝ (m + 1) f y ((Fin.tail w) ∘ τ)) =ᶠ[nhds x]
          (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.tail w)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact iteratedFDeriv_comp_perm_of_contDiffOn hU
          (hf.of_le (by exact_mod_cast Nat.le_succ (m + 1))) hy τ (Fin.tail w)
      rw [hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left']
      simp only [Fin.cons_zero, Fin.tail_cons, hev.fderiv_eq]
    have hswap01 : ∀ w : Fin (m + 2) → E,
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro w
      let u : Fin m → E := fun i ↦ w i.succ.succ
      let g : E → F := fun y ↦ iteratedFDeriv ℝ m f y u
      have hg_cd : ContDiffAt ℝ 2 g x :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F u).contDiff.contDiffAt.comp x
          ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (by norm_cast; omega))
      have hstep : ∀ a b : E,
          iteratedFDeriv ℝ (m + 2) f x (Fin.cons a (Fin.cons b u)) =
            fderiv ℝ (fderiv ℝ g) x a b := by
        intro a b
        have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
          (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
            (m := m + 1) (by exact_mod_cast Nat.lt_succ_self (m + 1))
        rw [hdiff1.iteratedFDeriv_succ_apply_left']
        simp only [Fin.cons_zero, Fin.tail_cons]
        have hev : (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.cons b u)) =ᶠ[nhds x]
            (fun y ↦ fderiv ℝ g y b) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          have hdiff0 : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) y :=
            (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
              (m := m) (by exact_mod_cast (by omega : m < m + 2))
          rw [hdiff0.iteratedFDeriv_succ_apply_left']
          simp only [Fin.cons_zero, Fin.tail_cons, g]
        rw [hev.fderiv_eq, fderiv_clm_apply
          ((hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
          (differentiableAt_const b)]
        simp
      have hw : w = Fin.cons (w 0) (Fin.cons (w 1) u) := by
        ext i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
      have hw' : w ∘ Equiv.swap 0 1 = Fin.cons (w 1) (Fin.cons (w 0) u) := by
        ext i; refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun k ↦ ?_) j) i
        have h1 : (k.succ.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
        have h2 : (k.succ.succ : Fin (m + 2)) ≠ 1 :=
          fun h ↦ Fin.succ_ne_zero k (Fin.succ_injective _ h)
        change w (Equiv.swap 0 1 k.succ.succ) = u k
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hw', hstep (w 1) (w 0), (hg_cd.isSymmSndFDerivAt (by simp)) (w 1) (w 0),
        ← hstep (w 0) (w 1), ← hw]
    have hswap0 : ∀ (b' : Fin (m + 1)) (w : Fin (m + 2) → E),
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap 0 b'.succ) =
          iteratedFDeriv ℝ (m + 2) f x w := by
      intro b' w
      have hsucc : ∀ w' : Fin (m + 2) → E,
          iteratedFDeriv ℝ (m + 2) f x (w' ∘ Equiv.swap (Fin.succ 0 : Fin (m + 2)) b'.succ) =
            iteratedFDeriv ℝ (m + 2) f x w' := by
        intro w'
        have heq : w' ∘ Equiv.swap (Fin.succ 0 : Fin (m + 2)) b'.succ =
            Fin.cons (w' 0) ((Fin.tail w') ∘ Equiv.swap (0 : Fin (m + 1)) b') := by
          funext i; cases i using Fin.cases with
          | zero =>
            simp only [Function.comp_apply, Fin.cons_zero]
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm (Fin.succ_ne_zero b').symm]
          | succ j =>
            change w' (Equiv.swap (Fin.succ 0) b'.succ j.succ) = w' (Equiv.swap 0 b' j).succ
            rw [Function.Injective.map_swap (Fin.succ_injective (m + 1))]
        rw [heq]; exact htail (Equiv.swap 0 b') w'
      by_cases hb0 : b' = 0
      · subst hb0; exact hswap01 w
      · have hne : (Fin.succ 0 : Fin (m + 2)) ≠ b'.succ :=
          fun h ↦ hb0 (Fin.succ_injective (m + 1) h).symm
        have hcomp : w ∘ Equiv.swap (0 : Fin (m + 2)) b'.succ =
            ((w ∘ Equiv.swap (Fin.succ 0) b'.succ) ∘ Equiv.swap 0 1) ∘
              Equiv.swap (Fin.succ 0) b'.succ := by
          funext i; simp only [Function.comp_apply]
          by_cases h0 : i = 0
          · subst h0
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm (Fin.succ_ne_zero b').symm,
              Equiv.swap_apply_left, show (1 : Fin (m + 2)) = Fin.succ 0 from rfl,
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h1 : i = Fin.succ 0
            · subst h1
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0) hne, Equiv.swap_apply_left,
                show (1 : Fin (m + 2)) = Fin.succ 0 from rfl,
                Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b') hne.symm,
                Equiv.swap_apply_right]
            · by_cases hb : i = b'.succ
              · subst hb
                rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
                  show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm
                    (Fin.succ_ne_zero b').symm]
              · rw [Equiv.swap_apply_of_ne_of_ne h0 hb, Equiv.swap_apply_of_ne_of_ne h1 hb,
                  show (1 : Fin (m + 2)) = Fin.succ 0 from rfl,
                  Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h1 hb]
        rw [hcomp, hsucc, hswap01, hsucc]
    have hswap : ∀ (a b : Fin (m + 2)) (w : Fin (m + 2) → E),
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap a b) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro a b w
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp
        | succ b' => exact hswap0 b' w
      | succ a' =>
        cases b using Fin.cases with
        | zero => rw [Equiv.swap_comm]; exact hswap0 a' w
        | succ b' =>
          have heq : w ∘ Equiv.swap a'.succ b'.succ =
              Fin.cons (w 0) ((Fin.tail w) ∘ Equiv.swap a' b') := by
            funext i; cases i using Fin.cases with
            | zero =>
              simp only [Function.comp_apply, Fin.cons_zero]
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a').symm
                (Fin.succ_ne_zero b').symm]
            | succ j =>
              change w (Equiv.swap a'.succ b'.succ j.succ) = w (Equiv.swap a' b' j).succ
              rw [Function.Injective.map_swap (Fin.succ_injective (m + 1))]
          rw [heq]; exact htail (Equiv.swap a' b') w
    induction σ using Equiv.Perm.swap_induction_on generalizing v with
    | one => rfl
    | swap_mul ρ a b _ ih =>
      have hcomp : v ∘ (Equiv.swap a b * ρ) = (v ∘ Equiv.swap a b) ∘ ρ := rfl
      rw [hcomp, ih, hswap a b v]

/-- The `m`-th and `(m+1)`-st Fréchet derivatives of `y ↦ (m!)⁻¹ A (y, …, y)` for
symmetric `A`. -/
theorem iteratedFDeriv_homog_poly {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (hAsymm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin d)),
      A (v ∘ σ) = A v) :
    (∀ x, iteratedFDeriv ℝ m (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) x = A) ∧
    (∀ x, iteratedFDeriv ℝ (m + 1) (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) x = 0) := by
  have hdiag_mem : (fun y ↦ A (fun _ ↦ y)) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m := by
    simpa using continuousMultilinearMap_sub_diag_mem_polyFunSubmodule (d := d) (i := m) (k := m)
      le_rfl A 0
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ A (fun _ ↦ y)) :=
    (analyticOnNhd_of_mem_polyFunSubmodule hdiag_mem).contDiff
  have hm : ∀ x, iteratedFDeriv ℝ m (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) x = A := by
    intro x; ext v
    have hsmul : (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) =
        (m.factorial : ℝ)⁻¹ • (fun y ↦ A (fun _ ↦ y)) := rfl
    rw [hsmul]
    change (iteratedFDeriv ℝ m ((m.factorial : ℝ)⁻¹ • fun y ↦ A (fun _ ↦ y)) x) v = A v
    rw [iteratedFDeriv_const_smul_apply ((hcd.of_le (by simp)).contDiffAt), smul_apply,
      ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
    have hsum : ∑ σ : Equiv.Perm (Fin m), A (fun i ↦ v (σ i)) = (m.factorial : ℝ) * A v := by
      have hconst : ∀ σ : Equiv.Perm (Fin m), A (fun i ↦ v (σ i)) = A v := fun σ ↦ hAsymm σ v
      simp [hconst, Fintype.card_perm, Fintype.card_fin]
    rw [hsum, smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  refine ⟨hm, fun x ↦ ?_⟩
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
  have hfun : iteratedFDeriv ℝ m (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) =
      Function.const _ A := funext hm
  rw [hfun, fderiv_const]; ext; simp

private lemma iteratedFDeriv_monomial_eq_zero {d : ℕ} :
    ∀ {m : ℕ} {α : Fin d → ℕ}, (∑ i : Fin d, α i) ≤ m →
      ∀ x, iteratedFDeriv ℝ (m + 1)
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (y.ofLp i) ^ (α i)) x = 0
  | 0, α, hα, x => by
    have h0 : ∀ i, α i = 0 := fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hα)
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (y.ofLp i) ^ (α i)) =
        fun _ ↦ (1 : ℝ) := funext fun y ↦ by simp [h0]
    rw [hfun, iteratedFDeriv_const_of_ne (by omega : 0 + 1 ≠ 0)]; simp
  | m + 1, α, hα, x => by
    ext w
    rw [iteratedFDeriv_succ_apply_right, zero_apply]
    let v := w (Fin.last (m + 1))
    have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (z.ofLp i) ^ (α i)) y v) =
        ∑ j : Fin d, (v.ofLp j * (α j : ℝ)) •
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            ∏ i : Fin d, (y.ofLp i) ^ (Function.update α j (α j - 1) i)) := by
      ext y
      have hcoord : ∀ i : Fin d,
          HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z.ofLp i) ^ (α i))
          (((α i : ℝ) * (y.ofLp i) ^ (α i - 1)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)) y := fun i ↦ by
        simpa [smul_eq_mul] using
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt).pow (α i)
      have hprod := HasFDerivAt.finsetProd (u := Finset.univ) fun i _ ↦ hcoord i
      rw [hprod.fderiv]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (∏ i ∈ Finset.univ.erase j, (y.ofLp i) ^ (α i)) *
          ((α j : ℝ) * (y.ofLp j) ^ (α j - 1) * v.ofLp j) = _
      by_cases hj : α j = 0
      · simp [hj]
      · have hprod_upd : (∏ i ∈ Finset.univ.erase j, (y.ofLp i) ^ (α i)) *
            ((α j : ℝ) * (y.ofLp j) ^ (α j - 1) * v.ofLp j) =
            v.ofLp j * (α j : ℝ) *
              ∏ i : Fin d, (y.ofLp i) ^ (Function.update α j (α j - 1) i) := by
          symm
          rw [← Finset.mul_prod_erase Finset.univ
              (fun i ↦ (y.ofLp i) ^ (Function.update α j (α j - 1) i)) (Finset.mem_univ j),
            Function.update_self,
            Finset.prod_congr rfl fun i hi ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
          ring
        exact hprod_upd
    have hcomp : iteratedFDeriv ℝ (m + 1)
        (fun y ↦ fderiv ℝ (fun z ↦ ∏ i, (z.ofLp i) ^ (α i)) y) x (Fin.init w) v =
        iteratedFDeriv ℝ (m + 1)
          (fun y ↦ fderiv ℝ (fun z ↦ ∏ i, (z.ofLp i) ^ (α i)) y v) x (Fin.init w) := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞)
          (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (z.ofLp i) ^ (α i)) :=
        contDiff_prod fun i _ ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff (n := (⊤ : ℕ∞))).pow (α i)
      have hfd_cd : ContDiff ℝ (⊤ : ℕ∞)
          (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (z.ofLp i) ^ (α i))) :=
        hcd.fderiv_right (by simp)
      have hev_f : (fun y ↦ fderiv ℝ (fun z ↦ ∏ i, (z.ofLp i) ^ (α i)) y v) =
          (ContinuousLinearMap.apply ℝ ℝ v) ∘
            (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ i, (z.ofLp i) ^ (α i))) := rfl
      rw [hev_f, (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
        ((hfd_cd.of_le (by simp)).contDiffAt : ContDiffAt ℝ (m + 1) _ x) le_rfl]
      rfl
    rw [hcomp, hev]
    have hcd_upd : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (y.ofLp i) ^ (Function.update α j (α j - 1) i)) := fun j ↦
      contDiff_prod fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff (n := (⊤ : ℕ∞))).pow _
    have hsum_zero : iteratedFDeriv ℝ (m + 1)
        (∑ j : Fin d, (v.ofLp j * (α j : ℝ)) •
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            ∏ i : Fin d, (y.ofLp i) ^ (Function.update α j (α j - 1) i))) x = 0 := by
      have hsum_fn : (∑ j : Fin d, (v.ofLp j * (α j : ℝ)) •
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            ∏ i : Fin d, (y.ofLp i) ^ (Function.update α j (α j - 1) i))) =
          ∑ j : Fin d, fun y : EuclideanSpace ℝ (Fin d) ↦
            (v.ofLp j * (α j : ℝ)) •
              (∏ i : Fin d, (y.ofLp i) ^ (Function.update α j (α j - 1) i)) := by
        ext y; simp
      rw [hsum_fn, iteratedFDeriv_sum_apply fun j _ ↦
        (((hcd_upd j).of_le (by simp)).const_smul _).contDiffAt]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change iteratedFDeriv ℝ (m + 1) ((v.ofLp j * (α j : ℝ)) •
        fun y : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (y.ofLp i) ^ (Function.update α j (α j - 1) i)) x = 0
      rw [iteratedFDeriv_const_smul_apply ((hcd_upd j).of_le (by simp)).contDiffAt]
      by_cases hj : α j = 0
      · simp [hj]
      · have hdeg : (∑ i : Fin d, Function.update α j (α j - 1) i) ≤ m := by
          have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
          have h2 := Finset.add_sum_erase Finset.univ (Function.update α j (α j - 1))
            (Finset.mem_univ j)
          have her : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j - 1) i =
              ∑ i ∈ Finset.univ.erase j, α i :=
            Finset.sum_congr rfl fun i hi ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hi) (α j - 1) α
          rw [Function.update_self, her] at h2
          omega
        rw [iteratedFDeriv_monomial_eq_zero hdeg x, smul_zero]
    rw [hsum_zero, zero_apply]

/-- Any polynomial in `polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m` has vanishing `(m+1)`-st
Fréchet derivative. -/
theorem iteratedFDeriv_eq_zero_of_mem_polyFunSubmodule {m : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ (m + 1) q x = 0 := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff] at hq
  rcases hq with ⟨p, hp, hqp⟩
  rw [MvPolynomial.mem_restrictTotalDegree] at hp
  have hp_eq : q = ∑ s ∈ p.support, fun y : EuclideanSpace ℝ (Fin d) ↦
      (p.coeff s) • ∏ i : Fin d, (y.ofLp i) ^ (s i) := by
    ext y; rw [hqp y, MvPolynomial.eval_eq']
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hp_eq]
  have hcd : ∀ s ∈ p.support, ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (p.coeff s) • ∏ i : Fin d, (y.ofLp i) ^ (s i)) :=
    fun s _ ↦ (contDiff_prod fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff
        (n := (⊤ : ℕ∞))).pow (s i)).const_smul _
  rw [iteratedFDeriv_sum_apply fun s hs ↦ ((hcd s hs).of_le (by simp)).contDiffAt]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs_deg : (∑ i : Fin d, s i) ≤ m := by
    calc (∑ i : Fin d, s i)
        = s.sum (fun _ n ↦ n) := by simp [Finsupp.sum_fintype]
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
      _ ≤ m := hp
  have hcd_s : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (y.ofLp i) ^ (s i)) :=
    contDiff_prod fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff (n := (⊤ : ℕ∞))).pow (s i)
  change iteratedFDeriv ℝ (m + 1) ((p.coeff s) •
    fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (y.ofLp i) ^ (s i)) x = 0
  rw [iteratedFDeriv_const_smul_apply (hcd_s.of_le (by simp)).contDiffAt,
    iteratedFDeriv_monomial_eq_zero hs_deg x, smul_zero]


end SimplicialL2Projection

end FiniteElement
