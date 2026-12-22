module

public import PaperLib.Analysis.Fourier.NazarovJaming.PolarSection

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.EMetricSpace.Diam

/-!
# Mean-Width Nazarov–Jaming Uncertainty Principle and General Dimension Transfer

This module completes the proof of the higher-dimensional Nazarov–Jaming quantitative uncertainty
principle (Nazarov 1993; Jaming 2007) under standard Lean axioms by combining the measure-product
bound from `PaperLib.Analysis.Fourier.NazarovJaming.MeasureProduct` and the polar-coordinate
line-section bounds from `PaperLib.Analysis.Fourier.NazarovJaming.PolarSection` with Jaming's
directional slicing and Fourier involution arguments.

## Main results

* `PaperLib.nazarov_jaming_uncertainty_proof`: the full Nazarov–Jaming quantitative uncertainty
  principle on any nontrivial finite-dimensional real inner product space `E`, with all three
  exponent terms `m(A) * m(B)`, `m(A)^(1/d) * w(B)`, and `m(B)^(1/d) * w(A)`.

## References

* F. L. Nazarov, *Local estimates for exponential polynomials and their applications to
  inequalities of the uncertainty principle type*, Algebra i Analiz **5** (1993), no. 4, 3–66;
  English transl. in St. Petersburg Math. J. **5** (1994), no. 4, 663–717.
* P. Jaming, *Nazarov's uncertainty principles in higher dimension*, J. Approx. Theory **149**
  (2007), no. 1, 30–41. DOI: `10.1016/j.jat.2007.04.005`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace PaperLib

/-! ### Section 4: Directional slicing and mean-width Nazarov–Jaming inequality -/

section MeanWidthEuclidean

/-- Weighted exponential Jensen inequality: if `w ≥ 0` and `∫ t * w ≤ a * ∫ w`, then
`exp (-a) * ∫ w ≤ ∫ exp (-t) * w`. -/
private lemma exp_neg_mul_integral_le_mw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w t : α → ℝ} (a : ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w μ)
    (htw_int : Integrable (fun x ↦ t x * w x) μ)
    (hexp_int : Integrable (fun x ↦ Real.exp (-t x) * w x) μ)
    (havg : ∫ x, t x * w x ∂μ ≤ a * ∫ x, w x ∂μ) :
    Real.exp (-a) * ∫ x, w x ∂μ ≤ ∫ x, Real.exp (-t x) * w x ∂μ := by
  have hpt : ∀ x, Real.exp (-a) * ((1 + a) * w x - t x * w x) ≤ Real.exp (-t x) * w x := by
    intro x
    have h1 := Real.add_one_le_exp (a - t x)
    have h2 : Real.exp (-a) * Real.exp (a - t x) = Real.exp (-t x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-a) * (a - t x + 1) ≤ Real.exp (-t x) := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a)).le
    have h4 := mul_le_mul_of_nonneg_right h3 (hw_nn x)
    nlinarith
  have hlin_int : Integrable (fun x ↦ Real.exp (-a) * ((1 + a) * w x - t x * w x)) μ :=
    ((hw_int.const_mul (1 + a)).sub htw_int).const_mul (Real.exp (-a))
  have hint := integral_mono hlin_int hexp_int hpt
  rw [integral_const_mul, integral_sub (hw_int.const_mul (1 + a)) htw_int,
    integral_const_mul] at hint
  have hpos := (Real.exp_pos (-a)).le
  nlinarith

/-- One-sided mean-width Nazarov–Jaming inequality for bounded, amplitude-clipped frequency
functions `h` supported in `B` on `EuclideanSpace ℝ (Fin (m + 1))`. -/
private lemma nazarov_jaming_meanWidth_clipped {m : ℕ}
    (C₁ : ℝ) (hC₁ : 1 ≤ C₁)
    (h1D : ∀ {A₁ B₁ : Set ℝ}, MeasurableSet A₁ → MeasurableSet B₁ →
      volume A₁ ≠ ⊤ → volume B₁ ≠ ⊤ →
      ∀ f : Lp (α := ℝ) ℂ 2 volume,
        (∀ᵐ ξ ∂volume, ξ ∉ B₁ → (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ = 0) →
        ∫ x : ℝ, ‖f x‖ ^ 2 ≤
          C₁ * Real.exp (C₁ * (volume A₁ * volume B₁).toReal) * ∫ x in A₁ᶜ, ‖f x‖ ^ 2)
    {A B : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hA_meas : MeasurableSet A) (hA_fin : volume A ≠ ⊤)
    (hwB_fin : (∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) ≠ ⊤)
    {R M : ℝ} (hR : 0 ≤ R) (_hM : 0 ≤ M)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℂ}
    (hh_meas : Measurable h)
    (hh_suppB : ∀ ξ ∉ B, h ξ = 0)
    (hh_suppBall : ∀ ξ, R < ‖ξ‖ → h ξ = 0)
    (hh_bdd : ∀ ξ, ‖h ξ‖ ≤ M) :
    let wB : ℝ≥0∞ := ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))
    ∫ x, ‖(𝓕⁻ h) x‖ ^ 2 ≤
      C₁ * Real.exp (4 * C₁ * polarConst (m + 1) *
        (volume A ^ (1 / ((m + 1 : ℕ) : ℝ)) * wB).toReal) *
        ∫ x in Aᶜ, ‖(𝓕⁻ h) x‖ ^ 2 := by
  intro wB
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let σ := TauCeti.Probability.uniformSphereMeasure E
  have hfinrank : Module.finrank ℝ E = m + 1 := finrank_euclideanSpace_fin
  -- Integrability and L² membership of h and g = 𝓕⁻ h
  have hh_int : Integrable h volume := by
    have hfin_ball : volume (Metric.closedBall (0 : E) R) < ⊤ :=
      measure_closedBall_lt_top
    have hbound : Integrable ((Metric.closedBall (0 : E) R).indicator (fun _ ↦ M)) volume :=
      (integrableOn_const (C := M) hfin_ball.ne).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    refine hbound.mono' hh_meas.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R
    · rw [Set.indicator_of_mem hξ]; exact hh_bdd ξ
    · have hgt : R < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
      rw [hh_suppBall ξ hgt, norm_zero, Set.indicator_of_notMem hξ]
  have hh_memLp : MemLp h 2 volume := by
    have hfin_ball : volume (Metric.closedBall (0 : E) R) < ⊤ :=
      measure_closedBall_lt_top
    refine (memLp_indicator_const 2 (s := Metric.closedBall (0 : E) R)
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet M
      (Or.inr hfin_ball.ne)).mono' hh_meas.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R
    · rw [Set.indicator_of_mem hξ]; exact hh_bdd ξ
    · have hgt : R < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
      rw [hh_suppBall ξ hgt, norm_zero, Set.indicator_of_notMem hξ]
  let g : E → ℂ := 𝓕⁻ h
  have hg_cont : Continuous g := hh_int.continuous_fourierInv
  have hg_sq_int : Integrable (fun x : E ↦ ‖g x‖ ^ 2) volume := by
    have hinv_ae := coeFn_fourierInv_toLp hh_int hh_memLp
    have h1 := (Lp.memLp ((Lp.fourierTransformₗᵢ E ℂ).symm
      (hh_memLp.toLp h))).norm.integrable_sq
    exact h1.congr (by filter_upwards [hinv_ae] with x hx; rw [hx])
  -- Markov's inequality on the unit sphere: U = {u | ediam_u(B) ≤ 2 * wB} has σ U ≥ 1/2
  let dB : sphere (0 : E) 1 → ℝ≥0∞ := fun u ↦ Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' B)
  have hdB_meas : Measurable dB := measurable_ediam_proj B
  let U : Set (sphere (0 : E) 1) := {u | dB u ≤ 2 * wB}
  have hU_meas : MeasurableSet U := measurableSet_le hdB_meas measurable_const
  have hU_ge : (1 / 2 : ℝ≥0∞) ≤ σ U := by
    by_cases hw0 : wB = 0
    · have hae : ∀ᵐ u ∂σ, dB u = 0 := (lintegral_eq_zero_iff hdB_meas).mp hw0
      have hUc_zero : σ Uᶜ = 0 := by
        rw [show Uᶜ = {u | ¬ dB u ≤ 2 * wB} from rfl, ← ae_iff]
        filter_upwards [hae] with u hu
        rw [hu, hw0, mul_zero]
      have hU_one : σ U = 1 := by
        have h := measure_add_measure_compl (μ := σ) hU_meas
        rw [hUc_zero, add_zero, measure_univ] at h
        exact h
      rw [hU_one]
      exact ENNReal.div_le_of_le_mul (by norm_num)
    · have hmarkov : (2 * wB) * σ {u | 2 * wB < dB u} ≤ wB := by
        have h1 : (2 * wB) * σ {u | 2 * wB ≤ dB u} ≤ ∫⁻ u, dB u ∂σ :=
          mul_meas_ge_le_lintegral₀ hdB_meas.aemeasurable (2 * wB)
        have hsub : {u | 2 * wB < dB u} ⊆ {u | 2 * wB ≤ dB u} := by
          intro u hu; change 2 * wB < dB u at hu; exact le_of_lt hu
        have hmono : (2 * wB) * σ {u | 2 * wB < dB u} ≤ (2 * wB) * σ {u | 2 * wB ≤ dB u} :=
          mul_le_mul_right (measure_mono hsub) _
        exact hmono.trans h1
      have hUc_eq : Uᶜ = {u | 2 * wB < dB u} := by ext u; simp [U]
      rw [← hUc_eq] at hmarkov
      have hUc_le : σ Uᶜ ≤ 1 / 2 := by
        have h2w_ne0 : 2 * wB ≠ 0 := mul_ne_zero two_ne_zero hw0
        have h2w_ne_top : 2 * wB ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hwB_fin
        have hdiv : σ Uᶜ ≤ wB / (2 * wB) :=
          (ENNReal.le_div_iff_mul_le (Or.inl h2w_ne0) (Or.inl h2w_ne_top)).mpr
            (by rw [mul_comm]; exact hmarkov)
        have hsimp : wB / (2 * wB) = 1 / 2 := by
          rw [ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
            mul_assoc, ENNReal.inv_mul_cancel hw0 hwB_fin, mul_one, one_div]
        rwa [hsimp] at hdiv
      have hadd := measure_add_measure_compl (μ := σ) hU_meas
      rw [measure_univ] at hadd
      have h1 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
        rw [← two_mul, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
      by_contra hlt
      rw [not_le] at hlt
      have hUc_fin : σ Uᶜ ≠ ⊤ := (measure_ne_top σ Uᶜ)
      have hsum_lt := ENNReal.add_lt_add_of_lt_of_le hUc_fin hlt hUc_le
      rw [hadd, h1] at hsum_lt
      exact lt_irrefl 1 hsum_lt
  have hU_pos : 0 < (σ U).toReal := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top σ U)
    have hpos : (0 : ℝ≥0∞) < 1 / 2 := by
      rw [one_div]; exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
    exact (lt_of_lt_of_le hpos hU_ge).ne'
  -- Step 1: For EVERY u ∈ U, prove the directional weighted inequality on E
  let t : E × sphere (0 : E) 1 → ℝ := fun p ↦
    C₁ * (lineSectionLen A p.1 p.2).toReal * (2 * wB.toReal)
  have ht_meas : Measurable t :=
    (measurable_const.mul ((measurable_lineSectionLen hA_meas).ennreal_toReal)).mul measurable_const
  have ht_nn : ∀ p, 0 ≤ t p := fun p ↦ by
    dsimp only [t]
    have : 0 ≤ C₁ := by linarith
    positivity
  have hslice_u : ∀ u ∈ U,
      ∫ x : E, Real.exp (-t (x, u)) * ‖g x‖ ^ 2 ≤ C₁ * ∫ x in Aᶜ, ‖g x‖ ^ 2 := by
    intro u hu
    -- Build orthonormal basis b of E with b 0 = u.val
    have hu_orth : Orthonormal ℝ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict
        fun _ ↦ u.val) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : i.val = 0 := i.property
      have hj : j.val = 0 := j.property
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      subst hij
      simp only [Set.domRestrict_apply, ↓reduceIte, real_inner_self_eq_norm_sq]
      have hnorm : ‖u.val‖ = 1 := by simp
      rw [hnorm, one_pow]
    obtain ⟨b, hb⟩ := hu_orth.exists_orthonormalBasis_extension_of_card_eq
      (by simp [E])
    have hb0 : b 0 = u.val := hb 0 rfl
    -- Measure-preserving slicing map Ψ : ℝ × (Fin m → ℝ) → E
    let eFin : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    let Ψ : ℝ × (Fin m → ℝ) → E := fun p ↦ b.repr.symm (WithLp.toLp 2 (eFin p))
    have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume :=
      b.repr.symm.measurePreserving.comp
        ((PiLp.volume_preserving_toLp (Fin (m + 1))).comp
          (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm)
    have hΨ_emb : MeasurableEmbedding Ψ :=
      b.repr.symm.toHomeomorph.measurableEmbedding.comp
        ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toContinuousLinearEquiv.symm.toHomeomorph
          |>.measurableEmbedding.comp eFin.measurableEmbedding)
    have hΨ_inner : ∀ (s t' : ℝ) (y η : Fin m → ℝ),
        ⟪Ψ (s, y), Ψ (t', η)⟫_ℝ = s * t' + ∑ i : Fin m, y i * η i := by
      intro s t' y η
      dsimp only [Ψ]
      rw [b.repr.symm.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_succ, eFin,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp [mul_comm]
    have hΨ_u_inner : ∀ (t' : ℝ) (η : Fin m → ℝ), ⟪u.val, Ψ (t', η)⟫_ℝ = t' := by
      intro t' η
      have hu_eq : u.val = Ψ (1, 0) := by
        dsimp only [Ψ, eFin]
        rw [← hb0, ← b.repr.symm_apply_apply (b 0)]
        congr 1
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp [b.repr_self]
        · simp [b.repr_self, Fin.succ_ne_zero]
      rw [hu_eq, hΨ_inner]
      simp
    have hΨ_add_u : ∀ (s r : ℝ) (y : Fin m → ℝ), Ψ (s, y) + r • u.val = Ψ (s + r, y) := by
      intro s r y
      have hu_eq : u.val = Ψ (1, 0) := by
        dsimp only [Ψ, eFin]
        rw [← hb0, ← b.repr.symm_apply_apply (b 0)]
        congr 1
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp [b.repr_self]
        · simp [b.repr_self, Fin.succ_ne_zero]
      rw [hu_eq]
      dsimp only [Ψ]
      rw [← map_smul, ← map_add]
      congr 1
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [eFin]
      · simp [eFin]
    have hΨ_norm_sq : ∀ (t' : ℝ) (η : Fin m → ℝ),
        ‖Ψ (t', η)‖ ^ 2 = t' ^ 2 + ∑ i : Fin m, (η i) ^ 2 := by
      intro t' η
      rw [← real_inner_self_eq_norm_sq, hΨ_inner]
      simp [sq]
    -- Measurable interval Iu enclosing the projection of B along u
    have hdB_fin : dB u ≠ ⊤ :=
      ((hu : dB u ≤ 2 * wB).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hwB_fin.lt_top)).ne
    obtain ⟨Iu, hIu_meas, hIu_sub, hIu_vol⟩ :=
      exists_measurable_superset_volume_eq_ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' B) hdB_fin
    have hIu_fin : volume Iu ≠ ⊤ := by rwa [hIu_vol]
    -- Define slices A_{u, y} and partial Fourier transform H_{u, y}
    let Ay : (Fin m → ℝ) → Set ℝ := fun y ↦ {s : ℝ | Ψ (s, y) ∈ A}
    have hAy_meas : ∀ y, MeasurableSet (Ay y) := fun y ↦
      hA_meas.preimage (hΨ_emb.measurable.comp (measurable_id.prodMk measurable_const))
    have hAy_len : ∀ s y, lineSectionLen A (Ψ (s, y)) u = volume (Ay y) := by
      intro s y
      rw [lineSectionLen_def]
      have hset : {r : ℝ | Ψ (s, y) + r • u.val ∈ A} = (fun r : ℝ ↦ r + s) ⁻¹' Ay y := by
        ext r; simp only [Ay, mem_ofPred_eq, mem_preimage, hΨ_add_u, add_comm]
      rw [hset]
      exact (measurePreserving_add_right volume s).measure_preimage (hAy_meas y).nullMeasurableSet
    -- For a.e. y, volume (Ay y) ≠ ⊤
    have hAy_ae_fin : ∀ᵐ y : Fin m → ℝ ∂volume, volume (Ay y) ≠ ⊤ := by
      have hint_Ay : ∫⁻ y : Fin m → ℝ, volume (Ay y) = volume A := by
        have h1 : volume A = ∫⁻ p : ℝ × (Fin m → ℝ),
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Ψ p) ∂(volume.prod volume) := by
          rw [hΨ_mp.lintegral_comp_emb hΨ_emb, lintegral_indicator hA_meas,
            setLIntegral_const, one_mul]
        rw [h1, lintegral_prod_symm]
        · refine lintegral_congr fun y ↦ ?_
          have hind : (fun s : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Ψ (s, y))) =
              (Ay y).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext s; by_cases hs : Ψ (s, y) ∈ A <;> simp [Ay, hs]
          rw [hind, lintegral_indicator (hAy_meas y), setLIntegral_const, one_mul]
        · exact ((measurable_const.indicator hA_meas).comp hΨ_emb.measurable).aemeasurable
      have hmeas_Ay : Measurable (fun y : Fin m → ℝ ↦ volume (Ay y)) := by
        have heq : (fun y : Fin m → ℝ ↦ volume (Ay y)) =
            fun y ↦ ∫⁻ s : ℝ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Ψ (s, y)) := by
          ext y
          have hind : (fun s : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Ψ (s, y))) =
              (Ay y).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext s; by_cases hs : Ψ (s, y) ∈ A <;> simp [Ay, hs]
          rw [hind, lintegral_indicator (hAy_meas y), setLIntegral_const, one_mul]
        rw [heq]
        exact ((measurable_const.indicator hA_meas).comp
          (hΨ_emb.measurable.comp measurable_swap)).lintegral_prod_right'
      filter_upwards [ae_lt_top hmeas_Ay (by rw [hint_Ay]; exact hA_fin)] with y hy
      exact hy.ne
    -- For every y with volume (Ay y) ≠ ⊤, apply 1D Nazarov–Jaming to the slice s ↦ g (Ψ (s, y))
    have h1D_y : ∀ y : Fin m → ℝ, volume (Ay y) ≠ ⊤ →
        ∫ s : ℝ, Real.exp (-t (Ψ (s, y), u)) * ‖g (Ψ (s, y))‖ ^ 2 ≤
          C₁ * ∫ s in (Ay y)ᶜ, ‖g (Ψ (s, y))‖ ^ 2 := by
      intro y hAy_fin
      let Hy : ℝ → ℂ := fun t' ↦
        ∫ η : Fin m → ℝ,
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin m, (η i : ℂ) * (y i : ℂ)) *
            h (Ψ (t', η))
      -- Support of Hy in Iu and in [-R, R], and uniform bound
      have hHy_suppIu : ∀ t' ∉ Iu, Hy t' = 0 := by
        intro t' ht'
        dsimp only [Hy]
        have hzero : ∀ η : Fin m → ℝ, h (Ψ (t', η)) = 0 := fun η ↦ by
          refine hh_suppB (Ψ (t', η)) fun hmem ↦ ht' (hIu_sub ⟨Ψ (t', η), hmem, hΨ_u_inner t' η⟩)
        simp [hzero]
      have hHy_suppR : ∀ t' : ℝ, R < |t'| → Hy t' = 0 := by
        intro t' ht'
        dsimp only [Hy]
        have hzero : ∀ η : Fin m → ℝ, h (Ψ (t', η)) = 0 := fun η ↦ by
          refine hh_suppBall (Ψ (t', η)) ?_
          have hsq : R ^ 2 < ‖Ψ (t', η)‖ ^ 2 := by
            rw [hΨ_norm_sq]
            have h1 : R ^ 2 < t' ^ 2 := by
              rw [← sq_abs t']
              exact pow_lt_pow_left₀ ht' hR (by norm_num)
            have h2 : 0 ≤ ∑ i : Fin m, (η i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            linarith
          nlinarith [norm_nonneg (Ψ (t', η))]
        simp [hzero]
      have hHy_bdd : ∀ t' : ℝ, ‖Hy t'‖ ≤ M * (2 * R) ^ m := by
        intro t'
        let Qm : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-R) R
        have hQm_meas : MeasurableSet Qm := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
        have hQm_vol : volume Qm = ENNReal.ofReal ((2 * R) ^ m) := by
          rw [volume_pi_pi]
          simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by positivity)]
        have hsupp_η : ∀ η ∉ Qm,
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin m, (η i : ℂ) * (y i : ℂ)) *
              h (Ψ (t', η)) = 0 := by
          intro η hη
          have hex : ∃ i : Fin m, R < |η i| := by
            by_contra hall
            push Not at hall
            exact hη fun i _ ↦ abs_le.mp (hall i)
          obtain ⟨i, hi⟩ := hex
          have hnorm_gt : R < ‖Ψ (t', η)‖ := by
            have hsq : R ^ 2 < ‖Ψ (t', η)‖ ^ 2 := by
              rw [hΨ_norm_sq]
              have h1 : R ^ 2 < (η i) ^ 2 := by
                rw [← sq_abs (η i)]
                exact pow_lt_pow_left₀ hi hR (by norm_num)
              have h2 : (η i) ^ 2 ≤ ∑ j : Fin m, (η j) ^ 2 :=
                Finset.single_le_sum (fun j _ ↦ sq_nonneg (η j)) (Finset.mem_univ i)
              nlinarith [sq_nonneg t']
            nlinarith [norm_nonneg (Ψ (t', η))]
          rw [hh_suppBall _ hnorm_gt, mul_zero]
        have hpt_le : ∀ η : Fin m → ℝ,
            ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin m, (η i : ℂ) * (y i : ℂ)) *
              h (Ψ (t', η))‖ ≤ Qm.indicator (fun _ ↦ M) η := by
          intro η
          by_cases hη : η ∈ Qm
          · rw [Set.indicator_of_mem hη, norm_mul]
            have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin m, (η i : ℂ) * (y i : ℂ))‖ = 1 := by
              have harg : 2 * Real.pi * Complex.I * ∑ i : Fin m, (η i : ℂ) * (y i : ℂ) =
                  ((2 * Real.pi * ∑ i : Fin m, η i * y i : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [hexp1, one_mul]
            exact hh_bdd _
          · rw [hsupp_η η hη, norm_zero, Set.indicator_of_notMem hη]
        have hQm_int : Integrable (Qm.indicator (fun _ : Fin m → ℝ ↦ M)) volume :=
          (integrableOn_const (by rw [hQm_vol]; exact ENNReal.ofReal_ne_top)).integrable_indicator
            hQm_meas
        have hmeas_η : Measurable (fun η : Fin m → ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin m, (η i : ℂ) * (y i : ℂ)) *
              h (Ψ (t', η))) := by
          refine (Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)).mul
            (hh_meas.comp (hΨ_emb.measurable.comp (measurable_const.prodMk measurable_id)))
          exact Finset.measurable_sum Finset.univ fun i _ ↦
            (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)).mul measurable_const
        calc
          ‖Hy t'‖ ≤ ∫ η : Fin m → ℝ,
              ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin m, (η i : ℂ) * (y i : ℂ)) *
                h (Ψ (t', η))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ η : Fin m → ℝ, Qm.indicator (fun _ ↦ M) η :=
              integral_mono (hQm_int.mono' hmeas_η.aestronglyMeasurable
                (Eventually.of_forall hpt_le)).norm hQm_int hpt_le
          _ = M * (2 * R) ^ m := by
              rw [integral_indicator hQm_meas, setIntegral_const, smul_eq_mul,
                Measure.real, hQm_vol, ENNReal.toReal_ofReal (by positivity), mul_comm]
      have hHy_meas : StronglyMeasurable Hy := by
        have hjoint : StronglyMeasurable (fun p : ℝ × (Fin m → ℝ) ↦
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin m, (p.2 i : ℂ) * (y i : ℂ)) *
              h (Ψ p)) := by
          refine ((Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)).mul
            (hh_meas.comp hΨ_emb.measurable)).stronglyMeasurable
          exact Finset.measurable_sum Finset.univ fun i _ ↦
            (Complex.continuous_ofReal.measurable.comp
              ((measurable_pi_apply i).comp measurable_snd)).mul measurable_const
        exact hjoint.integral_prod_right
      have hHy_int : Integrable Hy volume := by
        have hI_fin : volume (Set.Icc (-R) R) ≠ ⊤ := by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
        refine ((integrableOn_const (C := M * (2 * R) ^ m) hI_fin).integrable_indicator
          measurableSet_Icc).mono' hHy_meas.aestronglyMeasurable (Eventually.of_forall fun t' ↦ ?_)
        by_cases ht' : t' ∈ Set.Icc (-R) R
        · rw [Set.indicator_of_mem ht']; exact hHy_bdd t'
        · have hgt : R < |t'| := by rwa [Set.mem_Icc, ← abs_le, not_le] at ht'
          rw [hHy_suppR t' hgt, norm_zero, Set.indicator_of_notMem ht']
      have hHy_memLp : MemLp Hy 2 volume := by
        have hI_fin : volume (Set.Icc (-R) R) ≠ ⊤ := by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
        refine (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (M * (2 * R) ^ m)
          (Or.inr hI_fin)).mono' hHy_meas.aestronglyMeasurable (Eventually.of_forall fun t' ↦ ?_)
        by_cases ht' : t' ∈ Set.Icc (-R) R
        · rw [Set.indicator_of_mem ht']; exact hHy_bdd t'
        · have hgt : R < |t'| := by rwa [Set.mem_Icc, ← abs_le, not_le] at ht'
          rw [hHy_suppR t' hgt, norm_zero, Set.indicator_of_notMem ht']
      -- Show (𝓕⁻ Hy) s = g (Ψ (s, y)) for every s : ℝ
      have hinv_Hy : ∀ s : ℝ, (𝓕⁻ Hy) s = g (Ψ (s, y)) := by
        intro s
        dsimp only [g]
        rw [Real.fourierInv_eq', Real.fourierInv_eq']
        have hsub_Ψ :
            ∫ ξ : E, Complex.exp (((2 * Real.pi * ⟪ξ, Ψ (s, y)⟫_ℝ : ℝ) : ℂ) * Complex.I) • h ξ =
            ∫ p : ℝ × (Fin m → ℝ),
              Complex.exp (((2 * Real.pi * ⟪Ψ p, Ψ (s, y)⟫_ℝ : ℝ) : ℂ) * Complex.I) • h (Ψ p)
              ∂(volume.prod volume) :=
          (hΨ_mp.integral_comp hΨ_emb (fun ξ : E ↦
            Complex.exp (((2 * Real.pi * ⟪ξ, Ψ (s, y)⟫_ℝ : ℝ) : ℂ) * Complex.I) • h ξ)).symm
        rw [hsub_Ψ]
        have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
            Complex.exp (((2 * Real.pi * ⟪Ψ p, Ψ (s, y)⟫_ℝ : ℝ) : ℂ) * Complex.I) • h (Ψ p))
            (volume.prod volume) := by
          have hintE : Integrable (fun ξ : E ↦
              Complex.exp (((2 * Real.pi * ⟪ξ, Ψ (s, y)⟫_ℝ : ℝ) : ℂ) * Complex.I) • h ξ)
              volume := by
            refine hh_int.norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
            · refine (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                (continuous_const.mul (continuous_id.inner continuous_const))).mul
                continuous_const)).measurable).smul hh_meas).aestronglyMeasurable
            · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact hΨ_mp.integrable_comp_of_integrable hintE
        rw [integral_prod _ hprod_int]
        refine integral_congr_ae (Eventually.of_forall fun t' ↦ ?_)
        dsimp only [Hy]
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
        dsimp only
        rw [smul_eq_mul, hΨ_inner t' s η y, ← mul_assoc, ← Complex.exp_add]
        congr 2
        simp only [RCLike.inner_apply, conj_trivial]
        push_cast; ring
      -- Apply 1D Nazarov–Jaming to Gy = 𝓕⁻(Hy) in L²(ℝ)
      let Gy : Lp (α := ℝ) ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hHy_memLp.toLp Hy)
      have hGy_ae : (Gy : ℝ → ℂ) =ᵐ[volume] fun s ↦ g (Ψ (s, y)) := by
        have h1 := coeFn_fourierInv_toLp hHy_int hHy_memLp
        filter_upwards [h1] with s hs
        rw [hs, hinv_Hy s]
      have hGy_supp : ∀ᵐ ξ ∂volume, ξ ∉ Iu → (Lp.fourierTransformₗᵢ ℝ ℂ Gy) ξ = 0 := by
        rw [show Lp.fourierTransformₗᵢ ℝ ℂ Gy = hHy_memLp.toLp Hy from
          (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _]
        filter_upwards [hHy_memLp.coeFn_toLp] with ξ hξ hnot
        rw [hξ, hHy_suppIu ξ hnot]
      have h1D_app := h1D (hAy_meas y) hIu_meas hAy_fin hIu_fin Gy hGy_supp
      have hlhs_Gy : ∫ s : ℝ, ‖Gy s‖ ^ 2 = ∫ s : ℝ, ‖g (Ψ (s, y))‖ ^ 2 :=
        integral_congr_ae (by filter_upwards [hGy_ae] with s hs; rw [hs])
      have hrhs_Gy : ∫ s in (Ay y)ᶜ, ‖Gy s‖ ^ 2 = ∫ s in (Ay y)ᶜ, ‖g (Ψ (s, y))‖ ^ 2 :=
        setIntegral_congr_ae (hAy_meas y).compl (by filter_upwards [hGy_ae] with s hs _; rw [hs])
      rw [hlhs_Gy, hrhs_Gy] at h1D_app
      have hconst_le :
          (volume (Ay y) * volume Iu).toReal ≤ (volume (Ay y)).toReal * (2 * wB.toReal) := by
        rw [ENNReal.toReal_mul, hIu_vol]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hwB_fin) hu
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h1
      have hexp_le :
          Real.exp (-(C₁ * (volume (Ay y)).toReal * (2 * wB.toReal))) *
            Real.exp (C₁ * (volume (Ay y) * volume Iu).toReal) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have hC₁_nn : 0 ≤ C₁ := by linarith
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left h1D_app
        (Real.exp_pos (-(C₁ * (volume (Ay y)).toReal * (2 * wB.toReal)))).le
      have hconst_out :
          ∫ s : ℝ, Real.exp (-t (Ψ (s, y), u)) * ‖g (Ψ (s, y))‖ ^ 2 =
            Real.exp (-(C₁ * (volume (Ay y)).toReal * (2 * wB.toReal))) *
              ∫ s : ℝ, ‖g (Ψ (s, y))‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [t]; rw [hAy_len s y]
      rw [hconst_out]
      refine hmul.trans ?_
      have hAc_nn : 0 ≤ ∫ s in (Ay y)ᶜ, ‖g (Ψ (s, y))‖ ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hrearr :
          Real.exp (-(C₁ * (volume (Ay y)).toReal * (2 * wB.toReal))) *
            (C₁ * Real.exp (C₁ * (volume (Ay y) * volume Iu).toReal) *
              ∫ s in (Ay y)ᶜ, ‖g (Ψ (s, y))‖ ^ 2) =
          (Real.exp (-(C₁ * (volume (Ay y)).toReal * (2 * wB.toReal))) *
            Real.exp (C₁ * (volume (Ay y) * volume Iu).toReal)) *
            (C₁ * ∫ s in (Ay y)ᶜ, ‖g (Ψ (s, y))‖ ^ 2) := by ring
      rw [hrearr]
      have hC₁Ac_nn : 0 ≤ C₁ * ∫ s in (Ay y)ᶜ, ‖g (Ψ (s, y))‖ ^ 2 :=
        mul_nonneg (by linarith) hAc_nn
      nlinarith
    -- Integrate h1D_y over y : Fin m → ℝ and undo Ψ via Fubini
    have hL_int : Integrable (fun x : E ↦ Real.exp (-t (x, u)) * ‖g x‖ ^ 2) volume := by
      refine hg_sq_int.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact ((Real.continuous_exp.measurable.comp
          (ht_meas.comp (measurable_id.prodMk measurable_const)).neg).mul
          (hg_cont.measurable.norm.pow_const 2)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        have hle1 : Real.exp (-t (x, u)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht_nn (x, u)))
        nlinarith [sq_nonneg ‖g x‖]
    have hR_int : Integrable (fun x : E ↦ (Aᶜ).indicator (fun z ↦ ‖g z‖ ^ 2) x) volume :=
      hg_sq_int.indicator hA_meas.compl
    have hL_fub :
        ∫ x : E, Real.exp (-t (x, u)) * ‖g x‖ ^ 2 =
          ∫ y : Fin m → ℝ, ∫ s : ℝ, Real.exp (-t (Ψ (s, y), u)) * ‖g (Ψ (s, y))‖ ^ 2 := by
      rw [← hΨ_mp.integral_comp hΨ_emb (fun x : E ↦ Real.exp (-t (x, u)) * ‖g x‖ ^ 2)]
      exact integral_prod_symm (fun p : ℝ × (Fin m → ℝ) ↦ Real.exp (-t (Ψ p, u)) * ‖g (Ψ p)‖ ^ 2)
        (hΨ_mp.integrable_comp_of_integrable hL_int)
    have hR_fub :
        ∫ x in Aᶜ, ‖g x‖ ^ 2 =
          ∫ y : Fin m → ℝ, ∫ s in (Ay y)ᶜ, ‖g (Ψ (s, y))‖ ^ 2 := by
      rw [← integral_indicator hA_meas.compl,
        ← hΨ_mp.integral_comp hΨ_emb (fun x : E ↦ (Aᶜ).indicator (fun z ↦ ‖g z‖ ^ 2) x),
        integral_prod_symm (fun p : ℝ × (Fin m → ℝ) ↦ (Aᶜ).indicator (fun z ↦ ‖g z‖ ^ 2) (Ψ p))
          (hΨ_mp.integrable_comp_of_integrable hR_int)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← integral_indicator (hAy_meas y).compl]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : Ψ (s, y) ∈ A <;> simp [Ay, hs]
    rw [hL_fub, hR_fub, ← integral_const_mul]
    refine integral_mono_ae
      (hΨ_mp.integrable_comp_of_integrable hL_int).integral_prod_right
      ((hΨ_mp.integrable_comp_of_integrable hR_int).integral_prod_right.const_mul C₁ |>.congr
        (Eventually.of_forall fun y ↦ by
          dsimp only; congr 1
          rw [← integral_indicator (hAy_meas y).compl]
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          by_cases hs : Ψ (s, y) ∈ A <;> simp [Ay, hs]))
      (by filter_upwards [hAy_ae_fin] with y hy; exact h1D_y y hy)
  -- Step 2: Average over (x, u) ∈ E × U with μ = volume.prod (σ.restrict U) and apply Jensen
  let μ : Measure (E × sphere (0 : E) 1) := volume.prod (σ.restrict U)
  let w : E × sphere (0 : E) 1 → ℝ := fun p ↦ ‖g p.1‖ ^ 2
  have hw_nn : ∀ p, 0 ≤ w p := fun p ↦ sq_nonneg _
  have hw_int : Integrable w μ := by
    have h1 : Integrable (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) (σ.restrict U) :=
      integrable_const (1 : ℝ)
    simpa [w, μ] using hg_sq_int.mul_prod h1
  have hint_w : ∫ p, w p ∂μ = (σ U).toReal * ∫ x : E, ‖g x‖ ^ 2 := by
    rw [integral_prod _ hw_int]
    simp only [w, integral_const, Measure.restrict_apply_univ, smul_eq_mul, Measure.real]
    rw [integral_const_mul]
  let a : ℝ := 4 * C₁ * polarConst (m + 1) * (volume A ^ (1 / ((m + 1 : ℕ) : ℝ)) * wB).toReal
  -- Uniform x-slice bound on ∫ u in U, t (x, u) ∂σ
  have htx_bound : ∀ x : E,
      Integrable (fun u : sphere (0 : E) 1 ↦ t (x, u)) (σ.restrict U) ∧
        ∫ u in U, t (x, u) ∂σ ≤ a * (σ U).toReal := by
    intro x
    have hlint := lintegral_lineSectionLen_le hA_meas x
    rw [hfinrank] at hlint
    have hlint_fin : ∫⁻ u : sphere (0 : E) 1, lineSectionLen A x u ∂σ ≠ ⊤ := by
      refine (hlint.trans_lt ?_).ne
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_fin)
    have hline_meas : Measurable (fun u : sphere (0 : E) 1 ↦ lineSectionLen A x u) :=
      (measurable_lineSectionLen hA_meas).comp (measurable_const.prodMk measurable_id)
    have hline_int_all : Integrable (fun u : sphere (0 : E) 1 ↦ (lineSectionLen A x u).toReal) σ :=
      integrable_toReal_of_lintegral_ne_top hline_meas.aemeasurable hlint_fin
    have ht_int_x : Integrable (fun u : sphere (0 : E) 1 ↦ t (x, u)) (σ.restrict U) := by
      have heq : (fun u ↦ t (x, u)) =
          fun u ↦ (C₁ * (2 * wB.toReal)) * (lineSectionLen A x u).toReal := by
        ext u; dsimp only [t]; ring
      rw [heq]
      exact (hline_int_all.const_mul _).integrableOn
    refine ⟨ht_int_x, ?_⟩
    have heq : (fun u ↦ t (x, u)) =
        fun u ↦ (C₁ * (2 * wB.toReal)) * (lineSectionLen A x u).toReal := by
      ext u; dsimp only [t]; ring
    rw [heq, integral_const_mul]
    have hint_le_all :
        ∫ u in U, (lineSectionLen A x u).toReal ∂σ ≤
          ∫ u, (lineSectionLen A x u).toReal ∂σ :=
      setIntegral_le_integral hline_int_all (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have hall_le :
        ∫ u, (lineSectionLen A x u).toReal ∂σ ≤
          polarConst (m + 1) * (volume A ^ (1 / ((m + 1 : ℕ) : ℝ))).toReal := by
      have hae_fin : ∀ᵐ u ∂σ, lineSectionLen A x u ≠ ⊤ :=
        by filter_upwards [ae_lt_top hline_meas hlint_fin] with u hu; exact hu.ne
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hline_int_all.aestronglyMeasurable]
      have hcongr : ∫⁻ u, ENNReal.ofReal (lineSectionLen A x u).toReal ∂σ =
          ∫⁻ u, lineSectionLen A x u ∂σ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae_fin] with u hu
        exact ENNReal.ofReal_toReal hu
      rw [hcongr]
      have htoR := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_fin).ne) hlint
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (polarConst_pos (Nat.succ_pos m)).le] at htoR
    have hhalf : (1 : ℝ) ≤ 2 * (σ U).toReal := by
      have h1 := ENNReal.toReal_mono (measure_ne_top σ U) hU_ge
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h1
      linarith
    have hcoeff_nn : 0 ≤ C₁ * (2 * wB.toReal) := by
      have : 0 ≤ C₁ := by linarith
      positivity
    have hpc_nn : 0 ≤ polarConst (m + 1) * (volume A ^ (1 / ((m + 1 : ℕ) : ℝ))).toReal :=
      mul_nonneg (polarConst_pos (Nat.succ_pos m)).le ENNReal.toReal_nonneg
    have hprod :
        C₁ * (2 * wB.toReal) * ∫ u in U, (lineSectionLen A x u).toReal ∂σ ≤
          C₁ * (2 * wB.toReal) *
            (polarConst (m + 1) * (volume A ^ (1 / ((m + 1 : ℕ) : ℝ))).toReal) :=
      mul_le_mul_of_nonneg_left (hint_le_all.trans hall_le) hcoeff_nn
    have ha_eq : a = 4 * C₁ * polarConst (m + 1) *
        ((volume A ^ (1 / ((m + 1 : ℕ) : ℝ))).toReal * wB.toReal) := by
      dsimp only [a]; rw [ENNReal.toReal_mul]
    rw [ha_eq]
    refine hprod.trans ?_
    have hnn_rhs : 0 ≤ C₁ * (2 * wB.toReal) *
        (polarConst (m + 1) * (volume A ^ (1 / ((m + 1 : ℕ) : ℝ))).toReal) :=
      mul_nonneg hcoeff_nn hpc_nn
    have hstep2 := mul_le_mul_of_nonneg_left hhalf hnn_rhs
    linarith
  have htw_int : Integrable (fun p ↦ t p * w p) μ := by
    have htw_meas : Measurable (fun p : E × sphere (0 : E) 1 ↦ t p * w p) :=
      ht_meas.mul ((hg_cont.measurable.comp measurable_fst).norm.pow_const 2)
    rw [integrable_prod_iff htw_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ (htx_bound x).1.mul_const (‖g x‖ ^ 2), ?_⟩
    refine (hg_sq_int.const_mul (a * (σ U).toReal)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact htw_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : (fun u ↦ ‖t (x, u) * w (x, u)‖) = fun u ↦ t (x, u) * ‖g x‖ ^ 2 := by
        ext u; dsimp only [w]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht_nn (x, u)) (sq_nonneg _))]
      rw [heq, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (htx_bound x).2 (sq_nonneg _)
  have havg_t : ∫ p, t p * w p ∂μ ≤ a * ∫ p, w p ∂μ := by
    rw [integral_prod _ htw_int, hint_w]
    have hstep : ∫ x : E, (∫ u in U, t (x, u) * ‖g x‖ ^ 2 ∂σ) ≤
        ∫ x : E, (a * (σ U).toReal) * ‖g x‖ ^ 2 := by
      refine integral_mono ?_ (hg_sq_int.const_mul _) fun x ↦ ?_
      · exact htw_int.integral_prod_left
      · rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (htx_bound x).2 (sq_nonneg _)
    refine hstep.trans_eq ?_
    rw [integral_const_mul]; ring
  have hexp_int : Integrable (fun p ↦ Real.exp (-t p) * w p) μ := by
    refine hw_int.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact ((Real.continuous_exp.measurable.comp ht_meas.neg).mul
        ((hg_cont.measurable.comp measurable_fst).norm.pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hw_nn p))]
      have hle1 : Real.exp (-t p) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht_nn p))
      nlinarith [hw_nn p]
  have hjensen := exp_neg_mul_integral_le_mw a hw_nn hw_int htw_int hexp_int havg_t
  rw [hint_w] at hjensen
  have hrhs_avg :
      ∫ p, Real.exp (-t p) * w p ∂μ ≤ (σ U).toReal * (C₁ * ∫ x in Aᶜ, ‖g x‖ ^ 2) := by
    rw [integral_prod_symm _ hexp_int]
    have hbound_u : ∫ u in U, (∫ x : E, Real.exp (-t (x, u)) * ‖g x‖ ^ 2) ∂σ ≤
        ∫ _ in U, (C₁ * ∫ x in Aᶜ, ‖g x‖ ^ 2) ∂σ := by
      refine integral_mono_ae hexp_int.integral_prod_right (integrable_const _) ?_
      exact ae_restrict_of_forall_mem hU_meas fun u hu ↦ hslice_u u hu
    refine hbound_u.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real]
  have hcomb : Real.exp (-a) * ((σ U).toReal * ∫ x : E, ‖g x‖ ^ 2) ≤
      (σ U).toReal * (C₁ * ∫ x in Aᶜ, ‖g x‖ ^ 2) := hjensen.trans hrhs_avg
  have hcancel : Real.exp (-a) * ∫ x : E, ‖g x‖ ^ 2 ≤ C₁ * ∫ x in Aᶜ, ‖g x‖ ^ 2 := by
    nlinarith [hU_pos]
  have hfinal := mul_le_mul_of_nonneg_left hcancel (Real.exp_pos a).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hfinal
  dsimp only [a, g] at hfinal
  refine hfinal.trans_eq ?_
  ring

/-- **One-sided mean-width Nazarov–Jaming inequality on `EuclideanSpace ℝ (Fin d)`** (`d ≥ 1`). -/
private theorem nazarov_jaming_meanWidth_one_sided {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {A B : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet A → MeasurableSet B → volume A ≠ ⊤ →
        (∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≠ ⊤ →
        ∀ f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume,
          (∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ _ ℂ f) ξ = 0) →
          ∫ x, ‖f x‖ ^ 2 ≤
            C * Real.exp (C *
              (volume A ^ (1 / (d : ℝ)) *
                ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                  Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
                  ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).toReal) *
              ∫ x in Aᶜ, ‖f x‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨C₁, hC₁, h1D⟩ := nazarov_jaming_one_sided_real
  let C : ℝ := max C₁ (4 * C₁ * polarConst (m + 1))
  have hC : 1 ≤ C := le_trans hC₁ (le_max_left _ _)
  refine ⟨C, hC, fun {A B} hA_meas hB_meas hA_fin hwB_fin f hB_supp ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let wB : ℝ≥0∞ := ∫⁻ u : sphere (0 : E) 1,
    Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
    ∂TauCeti.Probability.uniformSphereMeasure E
  let F : Lp (α := E) ℂ 2 volume := Lp.fourierTransformₗᵢ E ℂ f
  let Fraw : E → ℂ := (Lp.aestronglyMeasurable F).mk F
  have hFraw_meas : Measurable Fraw := (Lp.aestronglyMeasurable F).stronglyMeasurable_mk.measurable
  have hFraw_ae : (F : E → ℂ) =ᵐ[volume] Fraw := (Lp.aestronglyMeasurable F).ae_eq_mk
  -- Bounded and amplitude-clipped truncation Bn n = B ∩ closedBall 0 n ∩ {ξ | ‖Fraw ξ‖ ≤ n}
  let Bn : ℕ → Set E := fun n ↦
    B ∩ Metric.closedBall (0 : E) (n : ℝ) ∩ {ξ : E | ‖Fraw ξ‖ ≤ (n : ℝ)}
  have hBn_meas : ∀ n, MeasurableSet (Bn n) := fun n ↦
    (hB_meas.inter Metric.isClosed_closedBall.measurableSet).inter
      (measurableSet_le hFraw_meas.norm measurable_const)
  let hn : ℕ → E → ℂ := fun n ↦ (Bn n).indicator Fraw
  have hhn_meas : ∀ n, Measurable (hn n) := fun n ↦ hFraw_meas.indicator (hBn_meas n)
  have hhn_memLp : ∀ n, MemLp (hn n) 2 volume := fun n ↦ by
    refine (Lp.memLp F).mono (hhn_meas n).aestronglyMeasurable ?_
    filter_upwards [hFraw_ae] with ξ hξ
    rw [hξ]
    dsimp only [hn]
    by_cases hmem : ξ ∈ Bn n
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
  have hhn_int : ∀ n, Integrable (hn n) volume := fun n ↦ by
    have hfin_ball : volume (Metric.closedBall (0 : E) (n : ℝ)) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    refine ((integrableOn_const (C := (n : ℝ)) hfin_ball).integrable_indicator
      Metric.isClosed_closedBall.measurableSet).mono' (hhn_meas n).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [hn]
    by_cases hmem : ξ ∈ Bn n
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1.2]
      exact hmem.2
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg n) ξ
  let fn : ℕ → Lp (α := E) ℂ 2 volume := fun n ↦
    (Lp.fourierTransformₗᵢ E ℂ).symm ((hhn_memLp n).toLp (hn n))
  let K : ℝ := C * Real.exp (C * (volume A ^ (1 / ((m + 1 : ℕ) : ℝ)) * wB).toReal)
  have hbound_n : ∀ n, ∫ x : E, ‖fn n x‖ ^ 2 ≤ K * ∫ x in Aᶜ, ‖fn n x‖ ^ 2 := by
    intro n
    have hinv_ae := coeFn_fourierInv_toLp (hhn_int n) (hhn_memLp n)
    have hclip := nazarov_jaming_meanWidth_clipped C₁ hC₁ h1D hA_meas hA_fin hwB_fin
      (Nat.cast_nonneg n) (Nat.cast_nonneg n) (hhn_meas n)
      (fun ξ hnot ↦ Set.indicator_of_notMem (fun (hmem : ξ ∈ Bn n) ↦ hnot hmem.1.1) _)
      (fun ξ hgt ↦ Set.indicator_of_notMem (fun (hmem : ξ ∈ Bn n) ↦ by
        have hle : ‖ξ‖ ≤ (n : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem.1.2
        linarith) _)
      (fun ξ ↦ by
        dsimp only [hn]
        by_cases hmem : ξ ∈ Bn n
        · rw [Set.indicator_of_mem hmem]; exact hmem.2
        · rw [Set.indicator_of_notMem hmem, norm_zero]; exact Nat.cast_nonneg n)
    have hlhs : ∫ x : E, ‖fn n x‖ ^ 2 = ∫ x : E, ‖(𝓕⁻ (hn n)) x‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hinv_ae] with x hx; rw [hx])
    have hrhs : ∫ x in Aᶜ, ‖fn n x‖ ^ 2 = ∫ x in Aᶜ, ‖(𝓕⁻ (hn n)) x‖ ^ 2 :=
      setIntegral_congr_ae hA_meas.compl (by filter_upwards [hinv_ae] with x hx _; rw [hx])
    rw [hlhs, hrhs]
    refine hclip.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (by linarith)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg
  -- Pass n → ∞ via DCT in L²
  have htend_norm : Tendsto (fun n ↦ ‖fn n - f‖) atTop (𝓝 0) := by
    have hnorm_eq : ∀ n, ‖fn n - f‖ ^ 2 = ∫ ξ : E, ‖hn n ξ - Fraw ξ‖ ^ 2 := by
      intro n
      have h1 : ‖fn n - f‖ = ‖(hhn_memLp n).toLp (hn n) - F‖ := by
        have hF : F = Lp.fourierTransformₗᵢ E ℂ f := rfl
        rw [← LinearIsometryEquiv.norm_map (Lp.fourierTransformₗᵢ E ℂ), map_sub]
        simp [fn, hF]
      rw [h1, norm_sq_Lp_eq_integral_gen]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hhn_memLp n).toLp (hn n)) F,
        (hhn_memLp n).coeFn_toLp, hFraw_ae] with ξ hsub hto hF
      rw [hsub, Pi.sub_apply, hto, hF]
    have htend_sq : Tendsto (fun n ↦ ∫ ξ : E, ‖hn n ξ - Fraw ξ‖ ^ 2) atTop (𝓝 0) := by
      have hdom : Integrable (fun ξ : E ↦ ‖Fraw ξ‖ ^ 2) volume :=
        (Lp.memLp F).norm.integrable_sq.congr
          (by filter_upwards [hFraw_ae] with ξ hξ; rw [hξ])
      have htend0 : Tendsto (fun n ↦ ∫ ξ : E, ‖hn n ξ - Fraw ξ‖ ^ 2) atTop
          (𝓝 (∫ _ : E, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖Fraw ξ‖ ^ 2)
          (fun n ↦ (((hhn_meas n).sub hFraw_meas).norm.pow_const 2).aestronglyMeasurable)
          hdom (fun n ↦ Eventually.of_forall fun ξ ↦ ?_) ?_
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          by_cases hmem : ξ ∈ Bn n
          · simp [hn, hmem]
          · simp [hn, hmem]
        · filter_upwards [hB_supp, hFraw_ae] with ξ hξB hξF
          by_cases hmemB : ξ ∈ B
          · refine tendsto_atTop_of_eventually_const (i₀ := max ⌈‖ξ‖⌉₊ ⌈‖Fraw ξ‖⌉₊) fun n hn_ge ↦ ?_
            have h1 : ‖ξ‖ ≤ (n : ℝ) :=
              (Nat.le_ceil ‖ξ‖).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn_ge))
            have h2 : ‖Fraw ξ‖ ≤ (n : ℝ) :=
              (Nat.le_ceil ‖Fraw ξ‖).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn_ge))
            have hball : ξ ∈ Metric.closedBall (0 : E) (n : ℝ) := by
              simpa [Metric.mem_closedBall, dist_zero_right] using h1
            have hmem : ξ ∈ Bn n := ⟨⟨hmemB, hball⟩, h2⟩
            simp [hn, hmem]
          · have hzero : Fraw ξ = 0 := hξF.symm.trans (hξB hmemB)
            refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
            have hnot : ξ ∉ Bn n := fun hmem ↦ hmemB hmem.1.1
            simp [hn, hnot, hzero]
      simpa using htend0
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖fn n - f‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) := by
      simp_rw [hnorm_eq]
      exact (Real.continuous_sqrt.tendsto 0).comp htend_sq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have htend_lhs : Tendsto (fun n ↦ ∫ x : E, ‖fn n x‖ ^ 2) atTop (𝓝 (∫ x : E, ‖f x‖ ^ 2)) := by
    simp_rw [← norm_sq_Lp_eq_integral_gen]
    have hnorm_lim : Tendsto (fun n ↦ ‖fn n‖) atTop (𝓝 ‖f‖) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ abs_norm_sub_norm_le (fn n) f) htend_norm)
    exact (continuous_pow 2).continuousAt.tendsto.comp hnorm_lim
  have htend_rhs : Tendsto (fun n ↦ ∫ x in Aᶜ, ‖fn n x‖ ^ 2) atTop (𝓝 (∫ x in Aᶜ, ‖f x‖ ^ 2)) := by
    have hdiff_le : ∀ n,
        ‖(∫ x in Aᶜ, ‖fn n x‖ ^ 2) - ∫ x in Aᶜ, ‖f x‖ ^ 2‖ ≤ ‖fn n - f‖ * (‖fn n‖ + ‖f‖) := by
      intro n
      rw [← integral_sub (Lp.memLp (fn n)).norm.integrable_sq.integrableOn
        (Lp.memLp f).norm.integrable_sq.integrableOn, Real.norm_eq_abs]
      have h1 : |∫ x in Aᶜ, (‖fn n x‖ ^ 2 - ‖f x‖ ^ 2)| ≤
          ∫ x in Aᶜ, |‖fn n x‖ ^ 2 - ‖f x‖ ^ 2| :=
        abs_integral_le_integral_abs
      have hpt : ∀ᵐ x : E ∂volume,
          |‖fn n x‖ ^ 2 - ‖f x‖ ^ 2| ≤ ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖) := by
        filter_upwards [Lp.coeFn_sub (fn n) f] with x hx
        rw [hx, Pi.sub_apply, show ‖fn n x‖ ^ 2 - ‖f x‖ ^ 2 =
            (‖fn n x‖ - ‖f x‖) * (‖fn n x‖ + ‖f x‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (fn n x) (f x))
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hint_prod : Integrable (fun x : E ↦ ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖)) volume :=
        (Lp.memLp (fn n - f)).norm.integrable_mul
          ((Lp.memLp (fn n)).norm.add (Lp.memLp f).norm)
      have h2 : ∫ x in Aᶜ, |‖fn n x‖ ^ 2 - ‖f x‖ ^ 2| ≤
          ∫ x : E, ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖) :=
        (integral_mono_ae
          ((Lp.memLp (fn n)).norm.integrable_sq.sub
            (Lp.memLp f).norm.integrable_sq).abs.integrableOn
          hint_prod.integrableOn (ae_restrict_of_ae hpt)).trans
          (setIntegral_le_integral hint_prod (Eventually.of_forall fun x ↦
            mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
      refine h1.trans (h2.trans ?_)
      have hcs : ∫ x : E, ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖) ≤
          (∫ x : E, ‖(fn n - f) x‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∫ x : E, (‖fn n x‖ + ‖f x‖) ^ 2) ^ (1 / 2 : ℝ) := by
        have hm1 : MemLp (fun x : E ↦ ‖(fn n - f) x‖) (ENNReal.ofReal 2) volume := by
          simpa using (Lp.memLp (fn n - f)).norm
        have hm2 : MemLp (fun x : E ↦ ‖fn n x‖ + ‖f x‖) (ENNReal.ofReal 2) volume := by
          have hadd := (Lp.memLp (fn n)).norm.add (Lp.memLp f).norm
          simpa [Pi.add_def] using hadd
        simpa [Real.rpow_two] using integral_mul_le_Lp_mul_Lq_of_nonneg
          Real.HolderConjugate.two_two
          (Eventually.of_forall fun x ↦ norm_nonneg ((fn n - f) x))
          (Eventually.of_forall fun x ↦ add_nonneg (norm_nonneg (fn n x)) (norm_nonneg (f x)))
          hm1 hm2
      refine hcs.trans ?_
      have hfac1 : (∫ x : E, ‖(fn n - f) x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖fn n - f‖ := by
        rw [← norm_sq_Lp_eq_integral_gen, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      have hfac2 : (∫ x : E, (‖fn n x‖ + ‖f x‖) ^ 2) ^ (1 / 2 : ℝ) ≤ ‖fn n‖ + ‖f‖ := by
        have hmink : eLpNorm (fun x : E ↦ ‖fn n x‖ + ‖f x‖) 2 volume ≤
            eLpNorm (fun x : E ↦ ‖fn n x‖) 2 volume + eLpNorm (fun x : E ↦ ‖f x‖) 2 volume :=
          eLpNorm_add_le (f := fun x ↦ ‖fn n x‖) (g := fun x ↦ ‖f x‖)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have htoR := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨(Lp.memLp (fn n)).norm.eLpNorm_lt_top.ne,
            (Lp.memLp f).norm.eLpNorm_lt_top.ne⟩) hmink
        rw [ENNReal.toReal_add (Lp.memLp (fn n)).norm.eLpNorm_lt_top.ne
          (Lp.memLp f).norm.eLpNorm_lt_top.ne] at htoR
        have hnorm_sum : (∫ x : E, (‖fn n x‖ + ‖f x‖) ^ 2) ^ (1 / 2 : ℝ) =
            (eLpNorm (fun x : E ↦ ‖fn n x‖ + ‖f x‖) 2 volume).toReal := by
          have hmem : MemLp (fun x : E ↦ ‖fn n x‖ + ‖f x‖) 2 volume :=
            (Lp.memLp (fn n)).norm.add (Lp.memLp f).norm
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hmem.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
          congr 1
          have hlint : ∫⁻ x : E, ‖‖fn n x‖ + ‖f x‖‖ₑ ^ (2 : ℝ) =
              ∫⁻ x : E, ENNReal.ofReal ((‖fn n x‖ + ‖f x‖) ^ 2) :=
            lintegral_congr fun x ↦ by
              rw [ENNReal.rpow_two, ENNReal.ofReal_pow (add_nonneg (norm_nonneg _) (norm_nonneg _)),
                Real.eNorm_eq_ofReal (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hnorm1 : (eLpNorm (fun x : E ↦ ‖fn n x‖) 2 volume).toReal = ‖fn n‖ := by
          rw [Lp.norm_def, eLpNorm_norm]; exact Lp.aestronglyMeasurable _
        have hnorm2 : (eLpNorm (fun x : E ↦ ‖f x‖) 2 volume).toReal = ‖f‖ := by
          rw [Lp.norm_def, eLpNorm_norm]; exact Lp.aestronglyMeasurable _
        rw [hnorm_sum, ← hnorm1, ← hnorm2]
        exact htoR
      rw [hfac1]
      exact mul_le_mul_of_nonneg_left hfac2 (norm_nonneg _)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le ?_)
    have hnorm_lim : Tendsto (fun n ↦ ‖fn n‖) atTop (𝓝 ‖f‖) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ abs_norm_sub_norm_le (fn n) f) htend_norm)
    simpa using htend_norm.mul (hnorm_lim.add tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto htend_lhs (htend_rhs.const_mul K) (Eventually.of_forall hbound_n)

/-- **Two-sided mean-width Nazarov–Jaming inequality on `EuclideanSpace ℝ (Fin d)`** (`d ≥ 1`). -/
private theorem nazarov_jaming_meanWidth_two_sided {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {A B : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet A → MeasurableSet B → volume A ≠ ⊤ →
        (∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≠ ⊤ →
        ∀ f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume,
          ∫ x, ‖f x‖ ^ 2 ≤
            C * Real.exp (C *
              (volume A ^ (1 / (d : ℝ)) *
                ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                  Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
                  ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).toReal) *
              ((∫ x in Aᶜ, ‖f x‖ ^ 2) +
                ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ _ ℂ f) ξ‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hone⟩ := nazarov_jaming_meanWidth_one_sided hd
  refine ⟨6 * C₁, by linarith, fun {A B} hA_meas hB_meas hA_fin hwB_fin f ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let wB : ℝ≥0∞ := ∫⁻ u : sphere (0 : E) 1,
    Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
    ∂TauCeti.Probability.uniformSphereMeasure E
  let F : Lp (α := E) ℂ 2 volume := Lp.fourierTransformₗᵢ E ℂ f
  have hFB_memLp : MemLp (B.indicator (F : E → ℂ)) 2 volume :=
    (Lp.memLp F).indicator hB_meas.nullMeasurableSet
  let FB : Lp (α := E) ℂ 2 volume := hFB_memLp.toLp _
  let FBc : Lp (α := E) ℂ 2 volume := F - FB
  let f1 : Lp (α := E) ℂ 2 volume := (Lp.fourierTransformₗᵢ E ℂ).symm FB
  let f2 : Lp (α := E) ℂ 2 volume := (Lp.fourierTransformₗᵢ E ℂ).symm FBc
  have hf_split : f = f1 + f2 := by
    have hF_eq : F = FB + FBc := by dsimp only [FBc]; abel
    simpa [F, f1, f2, map_add] using congrArg (Lp.fourierTransformₗᵢ E ℂ).symm hF_eq
  have hf1_supp : ∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ E ℂ f1) ξ = 0 := by
    rw [show Lp.fourierTransformₗᵢ E ℂ f1 = FB from (Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply FB]
    filter_upwards [hFB_memLp.coeFn_toLp] with ξ hξ hnot
    rw [hξ, Set.indicator_of_notMem hnot]
  have hf2_norm_sq : ‖f2‖ ^ 2 = ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2 := by
    rw [show ‖f2‖ = ‖FBc‖ from LinearIsometryEquiv.norm_map _ _,
      norm_sq_Lp_eq_integral_gen, ← integral_indicator hB_meas.compl]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub F FB, hFB_memLp.coeFn_toLp] with ξ hsub hFB
    rw [hsub, Pi.sub_apply, hFB]
    by_cases hξ : ξ ∈ B
    · rw [Set.indicator_of_mem hξ, sub_self, norm_zero, Set.indicator_of_notMem (by simpa using hξ)]
      norm_num
    · rw [Set.indicator_of_notMem hξ, sub_zero, Set.indicator_of_mem hξ]
  have h1 := hone hA_meas hB_meas hA_fin hwB_fin f1 hf1_supp
  let M : ℝ := (volume A ^ (1 / (d : ℝ)) * wB).toReal
  let K₁ : ℝ := C₁ * Real.exp (C₁ * M)
  have hK₁_ge : 1 ≤ K₁ := by
    have hexp : 1 ≤ Real.exp (C₁ * M) :=
      Real.one_le_exp (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
    dsimp only [K₁]; nlinarith
  have hAc_split : ∫ x in Aᶜ, ‖f1 x‖ ^ 2 ≤
      2 * (∫ x in Aᶜ, ‖f x‖ ^ 2) + 2 * ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2 := by
    have hpt : ∀ᵐ x ∂volume, ‖f1 x‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖f2 x‖ ^ 2 := by
      have hf1_eq : f1 = f - f2 := by rw [hf_split]; abel
      filter_upwards [hf1_eq ▸ Lp.coeFn_sub f f2] with x hx
      rw [hx, Pi.sub_apply]
      have htri : ‖f x - f2 x‖ ≤ ‖f x‖ + ‖f2 x‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖f x‖ - ‖f2 x‖), norm_nonneg (f x - f2 x),
        norm_nonneg (f x), norm_nonneg (f2 x)]
    have hle1 : ∫ x in Aᶜ, ‖f1 x‖ ^ 2 ≤ ∫ x in Aᶜ, (2 * ‖f x‖ ^ 2 + 2 * ‖f2 x‖ ^ 2) :=
      integral_mono_ae (Lp.memLp f1).norm.integrable_sq.integrableOn
        (((Lp.memLp f).norm.integrable_sq.const_mul 2).add
          ((Lp.memLp f2).norm.integrable_sq.const_mul 2)).integrableOn
        (ae_restrict_of_ae hpt)
    rw [integral_add ((Lp.memLp f).norm.integrable_sq.const_mul 2).integrableOn
      ((Lp.memLp f2).norm.integrable_sq.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at hle1
    have hf2_Ac : ∫ x in Aᶜ, ‖f2 x‖ ^ 2 ≤ ‖f2‖ ^ 2 := by
      rw [norm_sq_Lp_eq_integral_gen]
      exact setIntegral_le_integral (Lp.memLp f2).norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith [hf2_norm_sq]
  have hf_norm_le : ∫ x, ‖f x‖ ^ 2 ≤ 2 * (∫ x, ‖f1 x‖ ^ 2) + 2 * ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2 := by
    rw [← norm_sq_Lp_eq_integral_gen, ← norm_sq_Lp_eq_integral_gen, ← hf2_norm_sq, hf_split]
    have htri : ‖f1 + f2‖ ≤ ‖f1‖ + ‖f2‖ := norm_add_le f1 f2
    nlinarith [sq_nonneg (‖f1‖ - ‖f2‖), norm_nonneg (f1 + f2), norm_nonneg f1, norm_nonneg f2]
  have hK_le : 6 * K₁ ≤ 6 * C₁ * Real.exp (6 * C₁ * M) := by
    have hexp : Real.exp (C₁ * M) ≤ Real.exp (6 * C₁ * M) := by
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ M := ENNReal.toReal_nonneg
      nlinarith
    dsimp only [K₁]; nlinarith [Real.exp_pos (C₁ * M)]
  have hAc_nn : 0 ≤ ∫ x in Aᶜ, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hBc_nn : 0 ≤ ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb : ∫ x, ‖f x‖ ^ 2 ≤ 6 * K₁ * ((∫ x in Aᶜ, ‖f x‖ ^ 2) + ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2) := by
    nlinarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hK_le (add_nonneg hAc_nn hBc_nn))

end MeanWidthEuclidean

/-! ### Section 5: Fourier involution, min combination, and transfer to arbitrary `E` -/

section FullTheorem

/-- Full Nazarov–Jaming inequality on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
private theorem nazarov_jaming_euclidean {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {A B : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet A → MeasurableSet B → volume A ≠ ⊤ → volume B ≠ ⊤ →
        ∀ f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume,
          ∫ x, ‖f x‖ ^ 2 ≤
            C * Real.exp (C *
              (min (volume A * volume B)
                (min (volume A ^ (1 / (d : ℝ)) *
                    ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                      Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
                      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
                  (volume B ^ (1 / (d : ℝ)) *
                    ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                      Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' A)
                    ∂TauCeti.Probability.uniformSphereMeasure
                      (EuclideanSpace ℝ (Fin d))))).toReal) *
              ((∫ x in Aᶜ, ‖f x‖ ^ 2) +
                ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ _ ℂ f) ξ‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hmp⟩ := nazarov_jaming_measure_product hd
  obtain ⟨C₂, hC₂, hmw⟩ := nazarov_jaming_meanWidth_two_sided hd
  let C : ℝ := max C₁ C₂
  have hC : 1 ≤ C := le_trans hC₁ (le_max_left _ _)
  refine ⟨C, hC, fun {A B} hA_meas hB_meas hA_fin hB_fin f ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let wA : ℝ≥0∞ := ∫⁻ u : sphere (0 : E) 1,
    Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' A)
    ∂TauCeti.Probability.uniformSphereMeasure E
  let wB : ℝ≥0∞ := ∫⁻ u : sphere (0 : E) 1,
    Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' B)
    ∂TauCeti.Probability.uniformSphereMeasure E
  let t1 : ℝ≥0∞ := volume A * volume B
  let t2 : ℝ≥0∞ := volume A ^ (1 / (d : ℝ)) * wB
  let t3 : ℝ≥0∞ := volume B ^ (1 / (d : ℝ)) * wA
  let M : ℝ≥0∞ := min t1 (min t2 t3)
  have hM_fin : M ≠ ⊤ :=
    ((min_le_left t1 (min t2 t3)).trans_lt (ENNReal.mul_lt_top hA_fin.lt_top hB_fin.lt_top)).ne
  have hRHS_nn : 0 ≤ (∫ x in Aᶜ, ‖f x‖ ^ 2) + ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2 :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  -- Helper to lift any bound with constant C' ≤ C and exact exponent M
  have hlift : ∀ {C' : ℝ}, 1 ≤ C' → C' ≤ C →
      ∫ x, ‖f x‖ ^ 2 ≤ C' * Real.exp (C' * M.toReal) *
        ((∫ x in Aᶜ, ‖f x‖ ^ 2) + ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2) →
      ∫ x, ‖f x‖ ^ 2 ≤ C * Real.exp (C * M.toReal) *
        ((∫ x in Aᶜ, ‖f x‖ ^ 2) + ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2) := by
    intro C' hC' hle hbound
    refine hbound.trans (mul_le_mul_of_nonneg_right ?_ hRHS_nn)
    exact mul_le_mul hle
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg))
      (Real.exp_pos _).le (by linarith)
  -- Case split on which of t1, t2, t3 achieves the minimum M
  rcases le_total t1 (min t2 t3) with h1 | h23
  · have hM_eq : M = t1 := min_eq_left h1
    rw [show min t1 (min t2 t3) = M from rfl]
    refine hlift hC₁ (le_max_left C₁ C₂) ?_
    rw [hM_eq]
    exact hmp hA_meas hB_meas hA_fin hB_fin f
  · rcases le_total t2 t3 with h2 | h3
    · have hM_eq : M = t2 := by
        rw [show M = min t1 (min t2 t3) from rfl, min_eq_right h23, min_eq_left h2]
      by_cases hA0 : volume A = 0
      · have hrest : volume.restrict Aᶜ = (volume : Measure E) :=
          Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hA0))
        have hint_eq : ∫ x in Aᶜ, ‖f x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by rw [hrest]
        have hexp_ge : 1 ≤ Real.exp (C * M.toReal) :=
          Real.one_le_exp (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
        have hAc_nn : 0 ≤ ∫ x : E, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        have hBc_nn : 0 ≤ ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hCE : 1 ≤ C * Real.exp (C * M.toReal) :=
          one_le_mul_of_one_le_of_one_le hC hexp_ge
        change ∫ x : E, ‖f x‖ ^ 2 ≤
          C * Real.exp (C * M.toReal) *
            ((∫ x in Aᶜ, ‖f x‖ ^ 2) + ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2)
        rw [hint_eq]
        nlinarith
      · have hwB_fin : wB ≠ ⊤ := by
          intro hw_top
          have hrpow_ne0 : volume A ^ (1 / (d : ℝ)) ≠ 0 := by
            rw [ne_eq, ENNReal.rpow_eq_zero_iff]
            push Not
            exact ⟨fun h ↦ (hA0 h).elim, fun h ↦ (hA_fin h).elim⟩
          have ht2_top : t2 = ⊤ := by
            dsimp only [t2]; rw [hw_top, ENNReal.mul_top hrpow_ne0]
          exact hM_fin (hM_eq.trans ht2_top)
        refine hlift hC₂ (le_max_right C₁ C₂) ?_
        rw [hM_eq]
        exact hmw hA_meas hB_meas hA_fin hwB_fin f
    · have hM_eq : M = t3 := by
        rw [show M = min t1 (min t2 t3) from rfl, min_eq_right h23, min_eq_right h3]
      by_cases hB0 : volume B = 0
      · have hrest : volume.restrict Bᶜ = (volume : Measure E) :=
          Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hB0))
        have hint_eq : ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
          rw [hrest, ← norm_sq_Lp_eq_integral_gen, ← norm_sq_Lp_eq_integral_gen,
            (Lp.fourierTransformₗᵢ E ℂ).norm_map]
        have hexp_ge : 1 ≤ Real.exp (C * M.toReal) :=
          Real.one_le_exp (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
        have hCE : 1 ≤ C * Real.exp (C * M.toReal) :=
          one_le_mul_of_one_le_of_one_le hC hexp_ge
        have hA_nn : 0 ≤ ∫ x : E, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        have hAc_nn : 0 ≤ ∫ x in Aᶜ, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        change ∫ x : E, ‖f x‖ ^ 2 ≤
          C * Real.exp (C * M.toReal) *
            ((∫ x in Aᶜ, ‖f x‖ ^ 2) + ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2)
        rw [hint_eq]
        nlinarith
      · have hwA_fin : wA ≠ ⊤ := by
          intro hw_top
          have hrpow_ne0 : volume B ^ (1 / (d : ℝ)) ≠ 0 := by
            rw [ne_eq, ENNReal.rpow_eq_zero_iff]
            push Not
            exact ⟨fun h ↦ (hB0 h).elim, fun h ↦ (hB_fin h).elim⟩
          have ht3_top : t3 = ⊤ := by
            dsimp only [t3]; rw [hw_top, ENNReal.mul_top hrpow_ne0]
          exact hM_fin (hM_eq.trans ht3_top)
        -- Apply hmw to (B, -A, 𝓕 f) and use Fourier involution!
        let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
        let nA : Set E := negE ⁻¹' A
        have hnA_meas : MeasurableSet nA := hA_meas.preimage negE.continuous.measurable
        have hwnA : (∫⁻ u : sphere (0 : E) 1,
            Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' nA)
            ∂TauCeti.Probability.uniformSphereMeasure E) = wA := by
          refine lintegral_congr fun u ↦ ?_
          have himg : (fun x : E ↦ ⟪u.val, x⟫_ℝ) '' nA =
              Neg.neg '' ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' A) := by
            ext r
            simp only [nA, mem_image, mem_preimage, negE, LinearIsometryEquiv.coe_neg]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact ⟨⟪u.val, -x⟫_ℝ, ⟨-x, hx, rfl⟩, by rw [inner_neg_right, neg_neg]⟩
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
              exact ⟨-y, by simpa using hy, by rw [inner_neg_right]⟩
          rw [himg]
          refine le_antisymm ?_ ?_
          · rw [Metric.ediam_le_iff]
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            rw [edist_neg_neg]; exact Metric.edist_le_ediam_of_mem ha hb
          · rw [Metric.ediam_le_iff]
            intro a ha b hb
            rw [← edist_neg_neg]
            exact Metric.edist_le_ediam_of_mem ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        let g : Lp (α := E) ℂ 2 volume := Lp.fourierTransformₗᵢ E ℂ f
        have hinv := hmw hB_meas hnA_meas hB_fin (by rwa [hwnA]) g
        rw [hwnA] at hinv
        have hlhs_g : ∫ x : E, ‖g x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
          rw [← norm_sq_Lp_eq_integral_gen g, ← norm_sq_Lp_eq_integral_gen f]
          simp [g]
        have hrhs_g :
            ∫ ξ in nAᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ g) ξ‖ ^ 2 = ∫ x in Aᶜ, ‖f x‖ ^ 2 := by
          have hff := Lp_fourierTransform_fourierTransform f
          rw [show Lp.fourierTransformₗᵢ E ℂ g =
            Lp.compMeasurePreservingₗᵢ ℂ (- ·) negE.measurePreserving f from hff]
          have hae :
              (⇑(Lp.compMeasurePreservingₗᵢ ℂ (- ·) negE.measurePreserving f) : E → ℂ) =ᵐ[volume]
                fun ξ ↦ f (negE ξ) :=
            Lp.coeFn_compMeasurePreserving f negE.measurePreserving
          have h1 :
              ∫ ξ in nAᶜ, ‖(Lp.compMeasurePreservingₗᵢ ℂ (- ·) negE.measurePreserving f) ξ‖ ^ 2 =
              ∫ ξ in nAᶜ, ‖f (negE ξ)‖ ^ 2 :=
            setIntegral_congr_ae hnA_meas.compl (by filter_upwards [hae] with ξ hξ _; rw [hξ])
          rw [h1]
          exact negE.measurePreserving.setIntegral_preimage_emb
            negE.toHomeomorph.measurableEmbedding (fun x : E ↦ ‖f x‖ ^ 2) Aᶜ
        rw [hlhs_g, hrhs_g, add_comm] at hinv
        refine hlift hC₂ (le_max_right C₁ C₂) ?_
        rw [hM_eq]
        exact hinv

/-- **Nazarov–Jaming Quantitative Uncertainty Principle** on any nontrivial finite-dimensional
real inner product space `E`, proved unconditionally under standard Lean axioms. -/
theorem nazarov_jaming_uncertainty_proof
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {A B : Set E}, MeasurableSet A → MeasurableSet B → volume A ≠ ⊤ → volume B ≠ ⊤ →
        ∀ f : Lp (α := E) ℂ 2 volume,
          ∫ x : E, ‖f x‖ ^ 2 ≤
            C * Real.exp (C *
              (min (volume A * volume B)
                (min (volume A ^ (1 / (Module.finrank ℝ E : ℝ)) *
                    ∫⁻ u : sphere (0 : E) 1, Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' B)
                      ∂TauCeti.Probability.uniformSphereMeasure E)
                  (volume B ^ (1 / (Module.finrank ℝ E : ℝ)) *
                    ∫⁻ u : sphere (0 : E) 1, Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' A)
                      ∂TauCeti.Probability.uniformSphereMeasure E))).toReal) *
              ((∫ x in Aᶜ, ‖f x‖ ^ 2) +
                ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2) := by
  set d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨C, hC, heuc⟩ := nazarov_jaming_euclidean hd
  refine ⟨C, hC, fun {A B} hA_meas hB_meas hA_fin hB_fin f ↦ ?_⟩
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  have hmp_symm : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have hemb_symm : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  let A' : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' A
  let B' : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' B
  have hA'_meas : MeasurableSet A' := hA_meas.preimage e.symm.continuous.measurable
  have hB'_meas : MeasurableSet B' := hB_meas.preimage e.symm.continuous.measurable
  have hA'_vol : volume A' = volume A := hmp_symm.measure_preimage hA_meas.nullMeasurableSet
  have hB'_vol : volume B' = volume B := hmp_symm.measure_preimage hB_meas.nullMeasurableSet
  -- Transfer spherical mean widths along e.symm
  have hw_eq : ∀ S : Set E,
      (∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Metric.ediam ((fun x ↦ ⟪u.val, x⟫_ℝ) '' (e.symm ⁻¹' S))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ u : sphere (0 : E) 1, Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' S)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    intro S
    let eS : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : E) 1 :=
      Subtype.map e.symm fun v hv ↦ by simpa using hv
    have heS_meas : Measurable eS := e.symm.continuous.measurable.subtype_map _
    have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map eS =
        TauCeti.Probability.uniformSphereMeasure E := e.symm.map_uniformSphereMeasure
    rw [← hmap, lintegral_map (measurable_ediam_proj S) heS_meas]
    refine lintegral_congr fun u ↦ ?_
    congr 1
    ext r
    simp only [eS, Subtype.map, mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.symm x, hx, ?_⟩
      exact e.symm.inner_map_map u.val x
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e y, by simpa using hy, ?_⟩
      simpa using (e.symm.inner_map_map u.val (e y)).symm
  let f' : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume :=
    Lp.compMeasurePreservingₗᵢ ℂ e.symm hmp_symm f
  have hineq := heuc hA'_meas hB'_meas (by rwa [hA'_vol]) (by rwa [hB'_vol]) f'
  rw [hA'_vol, hB'_vol, hw_eq A, hw_eq B] at hineq
  have hlhs_eq : ∫ x, ‖f' x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
    rw [← norm_sq_Lp_eq_integral_gen f', ← norm_sq_Lp_eq_integral_gen f]
    simp [f']
  have hAc_eq : ∫ x in A'ᶜ, ‖f' x‖ ^ 2 = ∫ x in Aᶜ, ‖f x‖ ^ 2 := by
    have hae : (⇑f' : _ → ℂ) =ᵐ[volume] fun x ↦ f (e.symm x) :=
      Lp.coeFn_compMeasurePreserving f hmp_symm
    have h1 : ∫ x in A'ᶜ, ‖f' x‖ ^ 2 = ∫ x in A'ᶜ, ‖f (e.symm x)‖ ^ 2 :=
      setIntegral_congr_ae hA'_meas.compl (by filter_upwards [hae] with x hx _; rw [hx])
    rw [h1]
    exact hmp_symm.setIntegral_preimage_emb hemb_symm (fun y : E ↦ ‖f y‖ ^ 2) Aᶜ
  have hBc_eq :
      ∫ ξ in B'ᶜ, ‖(Lp.fourierTransformₗᵢ _ ℂ f') ξ‖ ^ 2 =
        ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2 := by
    rw [Lp_fourierTransform_comp_linearIsometry e.symm f]
    have hae :
        (⇑(Lp.compMeasurePreservingₗᵢ ℂ e.symm hmp_symm (Lp.fourierTransformₗᵢ E ℂ f)) : _ → ℂ)
          =ᵐ[volume] fun ξ ↦ (Lp.fourierTransformₗᵢ E ℂ f) (e.symm ξ) :=
      Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ E ℂ f) hmp_symm
    have h1 :
        ∫ ξ in B'ᶜ, ‖(Lp.compMeasurePreservingₗᵢ ℂ e.symm hmp_symm
          (Lp.fourierTransformₗᵢ E ℂ f)) ξ‖ ^ 2 =
        ∫ ξ in B'ᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) (e.symm ξ)‖ ^ 2 :=
      setIntegral_congr_ae hB'_meas.compl (by filter_upwards [hae] with ξ hξ _; rw [hξ])
    rw [h1]
    exact hmp_symm.setIntegral_preimage_emb hemb_symm
      (fun η : E ↦ ‖(Lp.fourierTransformₗᵢ E ℂ f) η‖ ^ 2) Bᶜ
  rwa [hlhs_eq, hAc_eq, hBc_eq] at hineq

end FullTheorem

end PaperLib
