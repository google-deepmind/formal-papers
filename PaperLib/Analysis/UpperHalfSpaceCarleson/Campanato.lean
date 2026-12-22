module

public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic
public import PaperLib.Analysis.UpperHalfSpaceCarleson.Defs
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.JohnNirenberg
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Square Campanato Equivalences, Canonical Regimes, and Sharp Non-Inclusion

This module develops the open-ball and double-integral variance characterizations, dilation scaling,
Morrey / `BMO` / Hölder identifications, subcritical collapse (`n + 2α < 0`), and sharp pairwise
non-inclusion (`0 ≤ n + 2α`) of the square Campanato spaces `ℒ_{2, n + 2α}(E)`.

## Main declarations

* `MeasureTheory.ball_ae_eq_closedBall`, `MeasureTheory.squareCampanatoSeminorm_sq_eq_iSup_ball`,
  `MeasureTheory.le_squareCampanatoSeminorm_sq_ball`,
  `MeasureTheory.ae_eq_const_of_squareCampanatoSeminorm_eq_zero`.
* `MeasureTheory.doubleIntegral_sub_sq_eq_two_mul_measureReal_mul_integral_sub_average`,
  `MeasureTheory.two_mul_measure_ball_mul_squareCampanatoSeminorm_sq_eq_doubleIntegral`.
* `MeasureTheory.squareCampanatoSeminorm_comp_smul`.
* `MeasureTheory.memSquareCampanato_iff_exists_holderWith_ae_eq`,
  `MeasureTheory.bmoSeminorm_le_mul_squareCampanatoSeminorm_zero`,
  `MeasureTheory.exists_squareCampanatoSeminorm_zero_le_mul_bmoSeminorm`,
  `MeasureTheory.memSquareCampanato_zero_iff_memBMO`,
  `MeasureTheory.squareCampanatoSeminorm_le_eMorreySeminorm`,
  `MeasureTheory.MemMorrey.memSquareCampanato`.
* `MeasureTheory.ae_eq_const_of_memSquareCampanato_of_add_two_mul_lt_zero`,
  `MeasureTheory.exists_memSquareCampanato_not_memSquareCampanato`.
-/
@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma ofReal_rpow_neg_mul_rpow {r a : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal (r ^ a) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, ENNReal.ofReal_one]

private lemma ennrpow_sq_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_sq {x a : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x ^ a) ^ (2 : ℝ) = ENNReal.ofReal (x ^ (2 * a)) := by
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.rpow_nonneg hx _),
    ← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx, mul_comm a, Nat.cast_ofNat]

private lemma map_smul_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : 0 < c) :
    (volume : Measure E).map (MeasurableEquiv.smul₀ c hc.ne') =
      ENNReal.ofReal (c ^ (-(finrank ℝ E : ℝ))) • (volume : Measure E) := by
  have h1 := Measure.map_addHaar_smul (volume : Measure E) hc.ne'
  have h2 : ENNReal.ofReal (|c| ^ finrank ℝ E)⁻¹ =
      ENNReal.ofReal (c ^ (-(finrank ℝ E : ℝ))) := by
    rw [abs_of_pos hc, ← Real.rpow_natCast c, Real.rpow_neg hc.le]
  simpa [MeasurableEquiv.coe_smul₀, h2] using h1

private lemma exists_mem_and_eq_of_ae {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : μ s ≠ 0) {f : X → α} {a : α} (h : f =ᵐ[μ] fun _ ↦ a) :
    ∃ x ∈ s, f x = a := by
  by_contra hne
  exact hs (measure_mono_null (fun x hx ↦ show f x ≠ a from fun hfa ↦ hne ⟨x, hx, hfa⟩) h)

private lemma integrableOn_sub_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs : μ s ≠ ⊤) {f : X → ℝ} (hf1 : IntegrableOn f s μ)
    (hf2 : IntegrableOn (fun x ↦ |f x| ^ 2) s μ) (c : ℝ) :
    IntegrableOn (fun x ↦ |f x - c| ^ 2) s μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x - c| ^ 2) (μ.restrict s) :=
    ((hf1.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2).congr
      (.of_forall fun _ ↦ rfl)
  refine ((hf2.const_mul 2).add (integrableOn_const hs (C := 2 * |c| ^ 2))).mono' hmeas
    (.of_forall fun x ↦ ?_)
  change ‖|f x - c| ^ 2‖ ≤ 2 * |f x| ^ 2 + 2 * |c| ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : |f x - c| ≤ |f x| + |c| := by simpa using abs_sub_le (f x) 0 c
  nlinarith [sq_nonneg (|f x| - |c|), abs_nonneg (f x - c)]

section OpenBallAndVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a nontrivial finite-dimensional inner product space, `ball x₀ r` and `closedBall x₀ r`
agree `volume`-almost everywhere because spheres have measure zero. -/
theorem ball_ae_eq_closedBall [Nontrivial E] (x₀ : E) (r : ℝ) :
    (ball x₀ r : Set E) =ᵐ[volume] closedBall x₀ r :=
  ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr ball_subset_closedBall]; simp,
    by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume x₀ r⟩

/-- Open-ball formulation of `squareCampanatoSeminorm ^ 2` on a nontrivial space. -/
theorem squareCampanatoSeminorm_sq_eq_iSup_ball [Nontrivial E] (α : ℝ) (f : E → ℝ) :
    squareCampanatoSeminorm α f ^ 2 =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal (r ^ (-((finrank ℝ E : ℝ) + 2 * α))) *
          ∫⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ ^ (2 : ℝ) := by
  have hrest (x₀ : E) (r : ℝ) :
      (volume : Measure E).restrict (ball x₀ r) = volume.restrict (closedBall x₀ r) :=
    Measure.restrict_congr_set (ball_ae_eq_closedBall x₀ r)
  refine le_antisymm (squareCampanatoSeminorm_sq_le_iff.mpr fun x₀ r hr ↦ ?_)
    (iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_)
  · rw [← hrest]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)
  · rw [hrest]; exact le_squareCampanatoSeminorm_sq x₀ hr

/-- Open-ball bound into `squareCampanatoSeminorm ^ 2`. -/
theorem le_squareCampanatoSeminorm_sq_ball [Nontrivial E] {α : ℝ} {f : E → ℝ} (x₀ : E) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-((finrank ℝ E : ℝ) + 2 * α))) *
      ∫⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ ^ (2 : ℝ) ≤
        squareCampanatoSeminorm α f ^ 2 := by
  rw [squareCampanatoSeminorm_sq_eq_iSup_ball]
  exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

/-- A locally integrable function with zero square Campanato seminorm is a.e. constant. -/
theorem ae_eq_const_of_squareCampanatoSeminorm_eq_zero [Nontrivial E] {α : ℝ} {f : E → ℝ}
    (hloc : LocallyIntegrable f volume) (h0 : squareCampanatoSeminorm α f = 0) :
    ∃ c : ℝ, f =ᵐ[volume] fun _ ↦ c := by
  have hbmo : TauCeti.bmoSeminorm f volume = 0 := by
    refine le_antisymm (TauCeti.bmoSeminorm_le_iff.mpr fun x₀ r ↦ ?_) zero_le
    rcases le_or_gt r 0 with hr | hr
    · simp [ball_eq_empty.mpr hr]
    have h2 := le_squareCampanatoSeminorm_sq_ball (α := α) (f := f) x₀ hr
    rw [h0, zero_pow two_ne_zero, nonpos_iff_eq_zero, mul_eq_zero] at h2
    have hlint : ∫⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ ^ (2 : ℝ) = 0 :=
      h2.resolve_left (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
    have hj := TauCeti.rpow_laverage_le_laverage_rpow (μ := volume.restrict (ball x₀ r))
      (u := fun y ↦ ‖f y - ⨍ z in ball x₀ r, f z‖ₑ) one_le_two
    have hj0 : (⨍⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ) ^ (2 : ℝ) ≤ 0 :=
      hj.trans_eq (by rw [setLAverage_eq, hlint, ENNReal.zero_div])
    rw [nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hj0
    exact (hj0.elim And.left fun h ↦ absurd h.2 (not_lt_of_gt two_pos)).le
  exact (TauCeti.bmoSeminorm_eq_zero_iff hloc).mp hbmo

/-- **Double-integral variance identity**: for `f ∈ L²(s)` on a finite-measure set `s`,
`∫_s ∫_s |f(x) - f(y)|² dy dx = 2 μ(s) ∫_s |f(x) - f_s|² dx`. -/
theorem doubleIntegral_sub_sq_eq_two_mul_measureReal_mul_integral_sub_average
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} (hs : μ s ≠ ⊤) {f : X → ℝ}
    (hf1 : IntegrableOn f s μ) (hf2 : IntegrableOn (fun x ↦ |f x| ^ 2) s μ) :
    ∫ x in s, ∫ y in s, |f x - f y| ^ 2 ∂μ ∂μ =
      2 * μ.real s * ∫ x in s, |f x - ⨍ z in s, f z ∂μ| ^ 2 ∂μ := by
  set c : ℝ := ⨍ z in s, f z ∂μ
  have hinner : ∀ x : X, ∫ y in s, |f x - f y| ^ 2 ∂μ =
      ∫ y in s, |f y - c| ^ 2 ∂μ + μ.real s * |f x - c| ^ 2 := fun x ↦ by
    have hsq : IntegrableOn (fun y ↦ ‖f y - f x‖ ^ 2) s μ := by
      simpa only [Real.norm_eq_abs] using integrableOn_sub_sq hs hf1 hf2 (f x)
    simpa only [Real.norm_eq_abs, abs_sub_comm (f x), sq_abs, mul_comm (|f x - c| ^ 2)] using
      TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add hs hf1 hsq
  simp_rw [hinner]
  rw [integral_add (integrableOn_const hs)
      ((integrableOn_sub_sq hs hf1 hf2 c).const_mul (μ.real s)),
    setIntegral_const, smul_eq_mul, integral_const_mul]
  ring

/-- **Double-integral characterization of `squareCampanatoSeminorm`**: for locally integrable `f`
on a nontrivial space `E`, `2 * volume (ball 0 1) * squareCampanatoSeminorm α f ^ 2` equals the
supremum of `r^{-2(n + α)} ∫_{B(x₀, r)} ∫_{B(x₀, r)} |f(x) - f(y)|² dy dx`. -/
theorem two_mul_measure_ball_mul_squareCampanatoSeminorm_sq_eq_doubleIntegral [Nontrivial E]
    (α : ℝ) {f : E → ℝ} (hf : LocallyIntegrable f volume) :
    2 * volume (ball (0 : E) 1) * squareCampanatoSeminorm α f ^ 2 =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal (r ^ (-2 * ((finrank ℝ E : ℝ) + α))) *
          ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ≥0∞ := volume (ball (0 : E) 1)
  have hball_eq : ∀ (x₀ : E) {r : ℝ}, 0 < r →
      2 * volume (ball x₀ r) * ∫⁻ x in ball x₀ r, ‖f x - ⨍ z in ball x₀ r, f z‖ₑ ^ (2 : ℝ) =
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ) := fun x₀ {r} hr ↦ by
    have hB0 : volume (ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
    have hBtop : volume (ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
    have hfi : IntegrableOn f (ball x₀ r) volume :=
      (hf.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
    have hsq_eq : ∀ a : ℝ, ‖a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|a| ^ 2) := fun a ↦ by
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    by_cases hL2 : IntegrableOn (fun x ↦ |f x| ^ 2) (ball x₀ r) volume
    · have hfc2 := integrableOn_sub_sq hBtop hfi hL2 (⨍ z in ball x₀ r, f z)
      have hinner_int (x : E) : IntegrableOn (fun y ↦ |f x - f y| ^ 2) (ball x₀ r) volume :=
        (integrableOn_sub_sq hBtop hfi hL2 (f x)).congr_fun
          (fun _ _ ↦ by rw [abs_sub_comm]) measurableSet_ball
      have houter_int :
          IntegrableOn (fun x ↦ ∫ y in ball x₀ r, |f x - f y| ^ 2) (ball x₀ r) volume := by
        have hprod : AEStronglyMeasurable (fun p : E × E ↦ |f p.1 - f p.2| ^ 2)
            ((volume.restrict (ball x₀ r)).prod (volume.restrict (ball x₀ r))) :=
          ((hfi.aestronglyMeasurable.comp_fst.sub hfi.aestronglyMeasurable.comp_snd).norm.pow 2
            |>.congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))
        refine ((hL2.const_mul (2 * volume.real (ball x₀ r))).add
          (integrableOn_const hBtop (C := 2 * ∫ y in ball x₀ r, |f y| ^ 2))).mono'
          hprod.integral_prod_right' (.of_forall fun x ↦ ?_)
        change ‖∫ y in ball x₀ r, |f x - f y| ^ 2‖ ≤
          2 * volume.real (ball x₀ r) * |f x| ^ 2 + 2 * ∫ y in ball x₀ r, |f y| ^ 2
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hdom : IntegrableOn (fun y ↦ 2 * |f x| ^ 2 + 2 * |f y| ^ 2) (ball x₀ r) volume :=
          (integrableOn_const hBtop).add (hL2.const_mul 2)
        calc ∫ y in ball x₀ r, |f x - f y| ^ 2
          _ ≤ ∫ y in ball x₀ r, (2 * |f x| ^ 2 + 2 * |f y| ^ 2) :=
              integral_mono (hinner_int x) hdom fun y ↦ by
                have h1 : |f x - f y| ≤ |f x| + |f y| := by simpa using abs_sub_le (f x) 0 (f y)
                nlinarith [sq_nonneg (|f x| - |f y|), abs_nonneg (f x - f y)]
          _ = 2 * volume.real (ball x₀ r) * |f x| ^ 2 + 2 * ∫ y in ball x₀ r, |f y| ^ 2 := by
              rw [integral_add (integrableOn_const hBtop) (hL2.const_mul 2), setIntegral_const,
                smul_eq_mul, integral_const_mul]; ring
      have hid :=
        doubleIntegral_sub_sq_eq_two_mul_measureReal_mul_integral_sub_average hBtop hfi hL2
      simp_rw [hsq_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal hfc2 (.of_forall fun _ ↦ sq_nonneg _),
        show (∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ENNReal.ofReal (|f x - f y| ^ 2)) =
            ENNReal.ofReal (∫ x in ball x₀ r, ∫ y in ball x₀ r, |f x - f y| ^ 2) by
          rw [ofReal_integral_eq_lintegral_ofReal houter_int
            (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
          exact lintegral_congr fun x ↦
            (ofReal_integral_eq_lintegral_ofReal (hinner_int x)
              (.of_forall fun _ ↦ sq_nonneg _)).symm,
        hid, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat, ofReal_measureReal]
    · have htop_const : ∀ c : ℝ, ∫⁻ y in ball x₀ r, ‖f y - c‖ₑ ^ (2 : ℝ) = ⊤ := fun c ↦ by
        by_contra hfin
        have hsub : IntegrableOn (fun y ↦ |f y - c| ^ 2) (ball x₀ r) volume :=
          ⟨((hfi.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2).congr
              (.of_forall fun _ ↦ rfl),
            (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr <| by
              simpa only [hsq_eq] using lt_top_iff_ne_top.mpr hfin⟩
        refine hL2 (((hsub.const_mul 2).add (integrableOn_const hBtop (C := 2 * |c| ^ 2))).mono'
          ((hfi.aestronglyMeasurable.norm.pow 2).congr
            (.of_forall fun _ ↦ rfl)) (.of_forall fun y ↦ ?_))
        change ‖|f y| ^ 2‖ ≤ 2 * |f y - c| ^ 2 + 2 * |c| ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : |f y| ≤ |f y - c| + |c| := by
          simpa only [sub_add_cancel] using abs_add_le (f y - c) c
        nlinarith [sq_nonneg (|f y - c| - |c|), abs_nonneg (f y)]
      have htop2 : ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ) = ⊤ := by
        simp_rw [fun x ↦ show ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ) = ⊤ by
          simpa only [eNorm_sub_rev] using htop_const (f x)]
        rw [setLIntegral_const, ENNReal.top_mul hB0]
      rw [htop_const _, htop2, ENNReal.mul_top (mul_ne_zero two_ne_zero hB0)]
  rw [squareCampanatoSeminorm_sq_eq_iSup_ball, ENNReal.mul_iSup]
  refine iSup_congr fun x₀ ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun hr ↦ ?_
  have hvol : volume (ball x₀ r) = ENNReal.ofReal (r ^ n) * ω := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hr, ← Real.rpow_natCast r]
  have hpow : ENNReal.ofReal (r ^ (-2 * (n + α))) * ENNReal.ofReal (r ^ n) =
      ENNReal.ofReal (r ^ (-(n + 2 * α))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]; congr 2; ring
  rw [← hball_eq x₀ hr, hvol, ← hpow]; ring

end OpenBallAndVariance

/-! ### Dilation scaling (`prop:uhc-campanato-equiv`) -/

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Scaling law for the square Campanato seminorm**: for `c > 0`,
`‖f(c • ·)‖_{ℒ_{2, n + 2α}} = c^α ‖f‖_{ℒ_{2, n + 2α}}`. -/
theorem squareCampanatoSeminorm_comp_smul (α : ℝ) {c : ℝ} (hc : 0 < c) (f : E → ℝ) :
    squareCampanatoSeminorm α (fun x ↦ f (c • x)) =
      ENNReal.ofReal (c ^ α) * squareCampanatoSeminorm α f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hsq : squareCampanatoSeminorm α (fun x ↦ f (c • x)) ^ 2 =
      ENNReal.ofReal (c ^ (2 * α)) * squareCampanatoSeminorm α f ^ 2 := by
    let e : E ≃ᵐ E := MeasurableEquiv.smul₀ c hc.ne'
    have hmap : (volume : Measure E).map e = ENNReal.ofReal (c ^ (-n)) • (volume : Measure E) :=
      map_smul_volume hc
    have ha0 : ENNReal.ofReal (c ^ (-n)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne'
    have hpre (x₀ : E) (r : ℝ) : e ⁻¹' closedBall (c • x₀) (c * r) = closedBall x₀ r := by
      ext x
      simp only [mem_preimage, mem_closedBall, dist_eq_norm, e, MeasurableEquiv.coe_smul₀,
        ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_le_mul_iff_right₀ hc]
    have hball : ∀ (x₀ : E) {r : ℝ}, 0 < r →
        ENNReal.ofReal (r ^ (-(n + 2 * α))) *
            ∫⁻ y in closedBall x₀ r, ‖f (c • y) - ⨍ z in closedBall x₀ r, f (c • z)‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (c ^ (2 * α)) * (ENNReal.ofReal ((c * r) ^ (-(n + 2 * α))) *
            ∫⁻ y in closedBall (c • x₀) (c * r),
              ‖f y - ⨍ z in closedBall (c • x₀) (c * r), f z‖ₑ ^ (2 : ℝ)) := fun x₀ {r} hr ↦ by
      have havg : ⨍ z in closedBall x₀ r, f (c • z) = ⨍ z in closedBall (c • x₀) (c * r), f z := by
        rw [← hpre x₀ r]
        exact TauCeti.setAverage_comp_preimage_of_map_eq_smul hmap ha0 ENNReal.ofReal_ne_top f _
      have hint : ∫⁻ y in closedBall x₀ r,
            ‖f (c • y) - ⨍ z in closedBall (c • x₀) (c * r), f z‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (c ^ (-n)) * ∫⁻ y in closedBall (c • x₀) (c * r),
            ‖f y - ⨍ z in closedBall (c • x₀) (c * r), f z‖ₑ ^ (2 : ℝ) := by
        rw [← hpre x₀ r]
        exact TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap
          (fun y ↦ ‖f y - ⨍ z in closedBall (c • x₀) (c * r), f z‖ₑ ^ (2 : ℝ)) _
      have hcoeff : ENNReal.ofReal (r ^ (-(n + 2 * α))) * ENNReal.ofReal (c ^ (-n)) =
          ENNReal.ofReal (c ^ (2 * α)) * ENNReal.ofReal ((c * r) ^ (-(n + 2 * α))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow hc.le hr.le]
        congr 1; rw [← mul_assoc, ← Real.rpow_add hc, mul_comm _ (r ^ _)]; congr 2; ring
      rw [havg, hint, ← mul_assoc, hcoeff, mul_assoc]
    refine le_antisymm (squareCampanatoSeminorm_sq_le_iff.mpr fun x₀ r hr ↦ by
      rw [hball x₀ hr]
      exact mul_le_mul_right (le_squareCampanatoSeminorm_sq (c • x₀) (mul_pos hc hr)) _) ?_
    have hc20 : ENNReal.ofReal (c ^ (2 * α)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne'
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hc20) (.inl ENNReal.ofReal_ne_top)]
    refine squareCampanatoSeminorm_sq_le_iff.mpr fun y₀ s hs ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (.inl hc20) (.inl ENNReal.ofReal_ne_top), mul_comm]
    have hstep := hball (c⁻¹ • y₀) (mul_pos (inv_pos.mpr hc) hs)
    rw [smul_inv_smul₀ hc.ne', mul_inv_cancel_left₀ hc.ne'] at hstep
    rw [← hstep]
    exact le_squareCampanatoSeminorm_sq (c⁻¹ • y₀) (mul_pos (inv_pos.mpr hc) hs)
  have h1 : (ENNReal.ofReal (c ^ α) * squareCampanatoSeminorm α f) ^ 2 =
      ENNReal.ofReal (c ^ (2 * α)) * squareCampanatoSeminorm α f ^ 2 := by
    rw [mul_pow, ← ENNReal.rpow_two (ENNReal.ofReal _), ofReal_rpow_sq hc.le]
  simpa only [ennrpow_sq_half] using congrArg (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) (hsq.trans h1.symm)

end Scaling

/-! ### Canonical space identifications (`prop:uhc-campanato-special`) -/

section Identifications

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Campanato–Hölder equivalence (`α > 0`)**: locally integrable `f` lies in `ℒ_{2, n + 2α}(E)`
iff it agrees `volume`-a.e. with a globally `α`-Hölder function on `E`. -/
theorem memSquareCampanato_iff_exists_holderWith_ae_eq {α : ℝ≥0} (hα : 0 < α) {f : E → ℝ}
    (hf : LocallyIntegrable f volume) :
    MemSquareCampanato (α : ℝ) f ↔ ∃ (K : ℝ≥0) (g : E → ℝ), HolderWith K α g ∧ f =ᵐ[volume] g := by
  have hcamp := TauCeti.MeasureTheory.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top
    (μ := (volume : Measure E)) (Ω := Set.univ) (p := 2) (c := 1) (f := f) hα one_le_two one_pos
    nullMeasurableSet_univ (by simpa using hf) (fun _ _ _ _ _ ↦ by simp)
  simp only [holderOnWith_univ, Measure.restrict_univ] at hcamp
  rw [memSquareCampanato_iff, and_iff_right hf, lt_top_iff_ne_top, hcamp,
    ← squareCampanatoSeminorm_sq]
  exact ⟨ENNReal.pow_ne_top, fun h htop ↦ h (by simp [htop])⟩

/-- **BMO bound by `ℒ_{2, n}`**: `‖f‖_{BMO} ≤ volume(B(0, 1))^{-1/2} ‖f‖_{ℒ_{2, n}}`. -/
theorem bmoSeminorm_le_mul_squareCampanatoSeminorm_zero [Nontrivial E] (f : E → ℝ) :
    TauCeti.bmoSeminorm f volume ≤
      volume (ball (0 : E) 1) ^ (-(1 / 2 : ℝ)) * squareCampanatoSeminorm 0 f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ≥0∞ := volume (ball (0 : E) 1)
  refine TauCeti.bmoSeminorm_le_iff.mpr fun x₀ r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.mpr hr]
  have hsq : (⨍⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ) ^ (2 : ℝ) ≤
      ω⁻¹ * squareCampanatoSeminorm 0 f ^ 2 := by
    calc (⨍⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ) ^ (2 : ℝ)
      _ ≤ ⨍⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ ^ (2 : ℝ) :=
          TauCeti.rpow_laverage_le_laverage_rpow one_le_two
      _ = (ENNReal.ofReal (r ^ n) * ω)⁻¹ *
            ∫⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ ^ (2 : ℝ) := by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul, Measure.addHaar_ball_of_pos volume x₀ hr,
            ← Real.rpow_natCast r]
      _ = ω⁻¹ * (ENNReal.ofReal (r ^ (-(n + 2 * 0))) *
            ∫⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ ^ (2 : ℝ)) := by
          have hrn_pos : 0 < r ^ n := Real.rpow_pos_of_pos hr _
          rw [ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr hrn_pos).ne')
              (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos hrn_pos,
            ← Real.rpow_neg hr.le, mul_zero, add_zero, mul_comm _ ω⁻¹, mul_assoc]
      _ ≤ ω⁻¹ * squareCampanatoSeminorm 0 f ^ 2 :=
          mul_le_mul_right (le_squareCampanatoSeminorm_sq_ball x₀ hr) _
  have h1 := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow,
    ← ENNReal.rpow_neg, ennrpow_sq_half] at h1
  exact h1

/-- **`ℒ_{2, n}` bound by `BMO` via John–Nirenberg** on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`). -/
theorem exists_squareCampanatoSeminorm_zero_le_mul_bmoSeminorm (n : ℕ) [NeZero n] :
    ∃ C : ℝ≥0, ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, LocallyIntegrable f volume →
      squareCampanatoSeminorm 0 f ≤ C * TauCeti.bmoSeminorm f volume := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow
    (ι := Fin n) (p := 2) two_pos
  set ω : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hωtop : ω ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨Real.toNNReal (Real.sqrt (ω.toReal * C₀)), fun {f} hf ↦ ?_⟩
  have hsq : squareCampanatoSeminorm 0 f ^ 2 ≤ ω * C₀ * TauCeti.bmoSeminorm f volume ^ 2 := by
    rw [squareCampanatoSeminorm_sq_eq_iSup_ball]
    refine iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_
    have hvol : volume (ball x₀ r) = ENNReal.ofReal (r ^ (n : ℝ)) * ω := by
      rw [Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
        ← Real.rpow_natCast r]
    have hmul : ∫⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ ^ (2 : ℝ) ≤
        volume (ball x₀ r) * ((C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm f volume ^ (2 : ℝ)) := by
      rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne]
      exact mul_le_mul_right (hC₀ hf x₀ r) _
    calc ENNReal.ofReal (r ^ (-((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 2 * 0))) *
          ∫⁻ y in ball x₀ r, ‖f y - ⨍ z in ball x₀ r, f z‖ₑ ^ (2 : ℝ)
      _ ≤ ENNReal.ofReal (r ^ (-(n : ℝ))) *
            (ENNReal.ofReal (r ^ (n : ℝ)) * ω *
              ((C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm f volume ^ (2 : ℝ))) := by
          rw [finrank_euclideanSpace_fin, mul_zero, add_zero, ← hvol]
          exact mul_le_mul_right hmul _
      _ = (ENNReal.ofReal (r ^ (-(n : ℝ))) * ENNReal.ofReal (r ^ (n : ℝ))) *
            (ω * C₀ * TauCeti.bmoSeminorm f volume ^ 2) := by rw [ENNReal.rpow_two]; ring
      _ = ω * C₀ * TauCeti.bmoSeminorm f volume ^ 2 := by rw [ofReal_rpow_neg_mul_rpow hr, one_mul]
  have h1 := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [ennrpow_sq_half, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half] at h1
  refine h1.trans_eq ?_; congr 1
  have hωC : ω * C₀ = ENNReal.ofReal (ω.toReal * C₀) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hωtop,
      ENNReal.ofReal_coe_nnreal]
  rw [hωC, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.sqrt_eq_rpow, ENNReal.ofReal]

/-- **Equivalence `ℒ_{2, n} = BMO`** on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`). -/
theorem memSquareCampanato_zero_iff_memBMO {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemSquareCampanato 0 f ↔ TauCeti.MemBMO f volume := by
  rw [memSquareCampanato_iff, TauCeti.memBMO_iff]
  refine ⟨fun ⟨hf, hfin⟩ ↦ ⟨hf, (bmoSeminorm_le_mul_squareCampanatoSeminorm_zero f).trans_lt ?_⟩,
    fun ⟨hf, hfin⟩ ↦ ?_⟩
  · have hω0 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
      (measure_ball_pos volume 0 one_pos).ne'
    have hpow : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (-(1 / 2 : ℝ)) < ⊤ := by
      rw [ENNReal.rpow_neg, ENNReal.inv_lt_top]
      exact ENNReal.rpow_pos (pos_iff_ne_zero.mpr hω0) measure_ball_lt_top.ne
    exact ENNReal.mul_lt_top hpow hfin
  · obtain ⟨C, hC⟩ := exists_squareCampanatoSeminorm_zero_le_mul_bmoSeminorm n
    exact ⟨hf, (hC hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)⟩

/-- **Morrey-to-Campanato embedding**: `‖f‖_{ℒ_{2, n + 2α}} ≤ 2 ‖f‖_{ℳ^{2, n + 2α}}`. -/
theorem squareCampanatoSeminorm_le_eMorreySeminorm (α : ℝ) {f : E → ℝ}
    (hf : LocallyIntegrable f volume) :
    squareCampanatoSeminorm α f ≤
      2 * eMorreySeminorm (volume : Measure E) 2 ((finrank ℝ E : ℝ) + 2 * α) f := by
  have hpow := campanatoSeminormPow_univ_le_eMorreySeminormPow (μ := (volume : Measure E))
    (p := 2) (lam := (finrank ℝ E : ℝ) + 2 * α) one_le_two hf
  rw [squareCampanatoSeminorm_def, eMorreySeminorm_def]
  refine (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- Every Morrey function in `ℳ^{2, n + 2α}(E)` belongs to `ℒ_{2, n + 2α}(E)`. -/
theorem MemMorrey.memSquareCampanato {α : ℝ} {f : E → ℝ}
    (hf : MemMorrey (volume : Measure E) 2 ((finrank ℝ E : ℝ) + 2 * α) f) :
    MemSquareCampanato α f := by
  have hloc : LocallyIntegrable f volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    set r : ℝ := max R 1
    have hr : 0 < r := by positivity
    have h1 : ENNReal.ofReal (r ^ (-((finrank ℝ E : ℝ) + 2 * α))) *
        ∫⁻ y in closedBall (0 : E) r, ‖f y‖ₑ ^ (2 : ℝ) < ⊤ :=
      (le_eMorreySeminormPow (0 : E) hr).trans_lt (hf.eMorreySeminormPow_lt_top two_pos)
    have hlint : ∫⁻ y in closedBall (0 : E) r, ‖f y‖ₑ ^ (2 : ℝ) < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'] at h1
        exact lt_irrefl ⊤ h1
    have hL2 : MemLp f 2 (volume.restrict (closedBall (0 : E) r)) :=
      (memLp_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num)
        (by norm_num) hf.1.restrict).mpr (by simpa using hlint)
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : E) r)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    exact IntegrableOn.mono_set (hL2.integrable one_le_two)
      (hR.trans (closedBall_subset_closedBall (le_max_left R 1)))
  exact ⟨hloc, (squareCampanatoSeminorm_le_eMorreySeminorm α hloc).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.2)⟩

end Identifications

/-! ### Sharp triviality (`n + 2α < 0`) and non-inclusion
(`prop:uhc-campanato-equiv`, `prop:uhc-campanato-special`) -/

section NonInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sub-critical triviality (`n + 2α < 0`)**: whenever `(finrank ℝ E : ℝ) + 2 * α < 0`, every
function in `ℒ_{2, n + 2α}(E)` is `volume`-almost everywhere constant. -/
theorem ae_eq_const_of_memSquareCampanato_of_add_two_mul_lt_zero {α : ℝ}
    (hα : (finrank ℝ E : ℝ) + 2 * α < 0) {f : E → ℝ} (hf : MemSquareCampanato α f) :
    ∃ c : ℝ, f =ᵐ[volume] fun _ ↦ c := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set M : ℝ≥0∞ := squareCampanatoSeminorm α f ^ 2
  have hM : M ≠ ⊤ := ENNReal.pow_ne_top hf.2.ne
  have hball0 : ∀ R : ℝ, 0 < R →
      ∫⁻ y in closedBall (0 : E) R, ‖f y - ⨍ z in closedBall (0 : E) R, f z‖ₑ ^ (2 : ℝ) = 0 := by
    intro R hR
    have hle : ∀ r : ℝ, R ≤ r →
        ∫⁻ y in closedBall (0 : E) R, ‖f y - ⨍ z in closedBall (0 : E) R, f z‖ₑ ^ (2 : ℝ) ≤
          4 * (ENNReal.ofReal (r ^ (n + 2 * α)) * M) := fun r hr ↦ by
      have hr0 : 0 < r := hR.trans_le hr
      have hcamp_r : ∫⁻ y in closedBall (0 : E) r,
            ‖f y - ⨍ z in closedBall (0 : E) r, f z‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (r ^ (n + 2 * α)) * M := by
        calc ∫⁻ y in closedBall (0 : E) r, ‖f y - ⨍ z in closedBall (0 : E) r, f z‖ₑ ^ (2 : ℝ)
          _ = ENNReal.ofReal (r ^ (n + 2 * α)) * (ENNReal.ofReal (r ^ (-(n + 2 * α))) *
                ∫⁻ y in closedBall (0 : E) r,
                  ‖f y - ⨍ z in closedBall (0 : E) r, f z‖ₑ ^ (2 : ℝ)) := by
              rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ (n + 2 * α))),
                ofReal_rpow_neg_mul_rpow hr0, one_mul]
          _ ≤ ENNReal.ofReal (r ^ (n + 2 * α)) * M :=
              mul_le_mul_right (le_squareCampanatoSeminorm_sq (0 : E) hr0) _
      have heLp_sq := ENNReal.rpow_le_rpow (TauCeti.eLpNorm_sub_setAverage_le
        (μ := (volume : Measure E)) (f := f) (s := closedBall (0 : E) R)
        measure_closedBall_lt_top.ne one_le_two (⨍ z in closedBall (0 : E) r, f z))
        (by norm_num : (0 : ℝ) ≤ 2)
      have heLp_eq (c : ℝ) : eLpNorm (fun x ↦ f x - c) 2 (volume.restrict (closedBall (0 : E) R)) =
          (∫⁻ y in closedBall (0 : E) R, ‖f y - c‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        simpa [one_div] using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (f := fun x ↦ f x - c)
          (by norm_num) (by norm_num)
          (hf.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const)
      rw [heLp_eq, heLp_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
        ENNReal.rpow_one, ENNReal.rpow_one, show (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 by norm_num] at heLp_sq
      exact heLp_sq.trans (mul_le_mul_right
        ((lintegral_mono_set (closedBall_subset_closedBall hr)).trans hcamp_r) 4)
    have htend : Tendsto (fun r : ℝ ↦ 4 * (ENNReal.ofReal (r ^ (n + 2 * α)) * M)) atTop (𝓝 0) := by
      have henn : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ (n + 2 * α))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp
            (tendsto_rpow_neg_atTop (neg_pos.mpr hα) |>.congr fun _ ↦ by rw [neg_neg])
      simpa only [zero_mul, mul_zero] using
        ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const henn (.inr hM)) (.inr (by norm_num))
    exact le_antisymm (ge_of_tendsto htend (eventually_ge_atTop R |>.mono hle)) zero_le
  have hbmo : TauCeti.bmoSeminorm f volume = 0 := by
    refine le_antisymm (TauCeti.bmoSeminorm_le_iff.mpr fun x₀ r ↦ ?_) zero_le
    rcases le_or_gt r 0 with hr | hr
    · simp [ball_eq_empty.mpr hr]
    set R : ℝ := ‖x₀‖ + r + 1
    have hsub : ball x₀ r ⊆ closedBall (0 : E) R := fun y hy ↦ by
      rw [mem_closedBall, dist_zero_right]
      have := norm_add_le (y - x₀) x₀; rw [sub_add_cancel] at this
      linarith [mem_ball.mp hy, dist_eq_norm y x₀]
    have hzeroR : ∀ᵐ y ∂volume.restrict (closedBall (0 : E) R),
        f y = ⨍ z in closedBall (0 : E) R, f z := by
      have hmeas : AEMeasurable (fun y ↦ ‖f y - ⨍ z in closedBall (0 : E) R, f z‖ₑ ^ (2 : ℝ))
          (volume.restrict (closedBall (0 : E) R)) :=
        (hf.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).eNorm.pow_const 2
      filter_upwards [(lintegral_eq_zero_iff' hmeas).mp (hball0 R (by positivity))] with y hy
      simp only [Pi.zero_apply, ENNReal.rpow_eq_zero_iff, not_lt_of_gt two_pos, and_false,
        or_false] at hy
      exact sub_eq_zero.mp (eNorm_eq_zero.mp hy.1)
    have hzeroB := ae_restrict_of_ae_restrict_of_subset hsub hzeroR
    rw [average_congr hzeroB,
      setAverage_const (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne,
      laverage_congr (g := fun _ ↦ (0 : ℝ≥0∞)) (hzeroB.mono fun y hy ↦ by simp [hy])]
    simp
  exact (TauCeti.bmoSeminorm_eq_zero_iff hf.1).mp hbmo

/-- Scaling obstruction: a non-a.e.-constant `γ`-homogeneous function cannot belong to
`ℒ_{2, n + 2β}(E)` for `β ≠ γ`. -/
private lemma not_memSquareCampanato_of_homogeneous [Nontrivial E] {γ β : ℝ} (hγβ : γ ≠ β)
    {f : E → ℝ} (hhom : ∀ {c : ℝ}, 0 < c → ∀ x : E, f (c • x) = c ^ γ * f x)
    (hnc : ¬ ∃ a : ℝ, f =ᵐ[volume] fun _ ↦ a) : ¬ MemSquareCampanato β f := by
  intro hmem
  have hpos : 0 < squareCampanatoSeminorm β f := by
    by_contra h0
    exact hnc (ae_eq_const_of_squareCampanatoSeminorm_eq_zero hmem.1
      (nonpos_iff_eq_zero.mp (not_lt.mp h0)))
  have hscale : squareCampanatoSeminorm β (fun x ↦ (2 : ℝ) ^ γ * f x) =
      ENNReal.ofReal ((2 : ℝ) ^ γ) * squareCampanatoSeminorm β f := by
    have hsq : squareCampanatoSeminorm β (fun x ↦ (2 : ℝ) ^ γ * f x) ^ 2 =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * γ)) * squareCampanatoSeminorm β f ^ 2 := by
      have hterm (x₀ : E) (r : ℝ) :
          ∫⁻ y in closedBall x₀ r,
              ‖(2 : ℝ) ^ γ * f y - ⨍ z in closedBall x₀ r, (2 : ℝ) ^ γ * f z‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal ((2 : ℝ) ^ (2 * γ)) *
              ∫⁻ y in closedBall x₀ r, ‖f y - ⨍ z in closedBall x₀ r, f z‖ₑ ^ (2 : ℝ) := by
        have havg : ⨍ z in closedBall x₀ r, (2 : ℝ) ^ γ * f z =
            (2 : ℝ) ^ γ * ⨍ z in closedBall x₀ r, f z := by
          simpa only [smul_eq_mul] using
            average_const_mul ((2 : ℝ) ^ γ) f (μ := volume.restrict (closedBall x₀ r))
        simp_rw [havg, ← mul_sub, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top)]
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg zero_le_two _), ofReal_rpow_sq zero_le_two]
      refine le_antisymm (squareCampanatoSeminorm_sq_le_iff.mpr fun x₀ r hr ↦ by
        rw [hterm, mul_left_comm]
        exact mul_le_mul_right (le_squareCampanatoSeminorm_sq x₀ hr) _) ?_
      have hc0 : ENNReal.ofReal ((2 : ℝ) ^ (2 * γ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hc0) (.inl ENNReal.ofReal_ne_top)]
      refine squareCampanatoSeminorm_sq_le_iff.mpr fun x₀ r hr ↦ ?_
      rw [ENNReal.le_div_iff_mul_le (.inl hc0) (.inl ENNReal.ofReal_ne_top), mul_comm,
        ← mul_left_comm, ← hterm]
      exact le_squareCampanatoSeminorm_sq x₀ hr
    have h1 : (ENNReal.ofReal ((2 : ℝ) ^ γ) * squareCampanatoSeminorm β f) ^ 2 =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * γ)) * squareCampanatoSeminorm β f ^ 2 := by
      rw [mul_pow, ← ENNReal.rpow_two (ENNReal.ofReal _), ofReal_rpow_sq zero_le_two]
    simpa only [ennrpow_sq_half] using congrArg (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) (hsq.trans h1.symm)
  have heq : squareCampanatoSeminorm β f * ENNReal.ofReal ((2 : ℝ) ^ γ) =
      squareCampanatoSeminorm β f * ENNReal.ofReal ((2 : ℝ) ^ β) := by
    rw [mul_comm, mul_comm (squareCampanatoSeminorm β f), ← hscale,
      ← show (fun x ↦ f ((2 : ℝ) • x)) = fun x ↦ (2 : ℝ) ^ γ * f x from funext (hhom two_pos),
      squareCampanatoSeminorm_comp_smul β two_pos f]
  have hreal_eq : (2 : ℝ) ^ γ = (2 : ℝ) ^ β :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp
      ((ENNReal.mul_right_inj hpos.ne' hmem.2.ne).mp heq)
  exact hγβ ((Real.rpow_right_inj two_pos one_lt_two.ne').mp hreal_eq)

/-- Helper: `x ↦ ‖x‖ ^ α` is not `volume`-a.e. constant on nontrivial `E` when `α ≠ 0`. -/
private lemma norm_rpow_not_ae_const [Nontrivial E] {α : ℝ} (hα : α ≠ 0) :
    ¬ ∃ a : ℝ, (fun x : E ↦ ‖x‖ ^ α) =ᵐ[volume] fun _ ↦ a := by
  rintro ⟨a, ha⟩
  obtain ⟨v, hv⟩ := exists_norm_eq (E := E) one_pos.le
  have hex {s t : ℝ} (hs : 0 < s) (hst : s < t) : ∃ x : E, s < ‖x‖ ∧ ‖x‖ < t ∧ ‖x‖ ^ α = a := by
    have hopen : IsOpen {x : E | s < ‖x‖ ∧ ‖x‖ < t} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hne : ({x : E | s < ‖x‖ ∧ ‖x‖ < t}).Nonempty :=
      ⟨((s + t) / 2) • v, by
        rw [Set.mem_ofPred_eq, norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith)]
        exact ⟨by linarith, by linarith⟩⟩
    obtain ⟨x, hx, hxa⟩ := exists_mem_and_eq_of_ae (hopen.measure_pos volume hne).ne' ha
    exact ⟨x, hx.1, hx.2, hxa⟩
  obtain ⟨x₁, hx₁l, hx₁u, hx₁a⟩ :=
    hex (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  obtain ⟨x₂, hx₂l, hx₂u, hx₂a⟩ := hex (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  have hnorm : ‖x₁‖ = ‖x₂‖ :=
    (Real.rpow_left_inj (by linarith) (by linarith) hα).mp (hx₁a.trans hx₂a.symm)
  linarith

/-- Helper: for `α < 0` with `0 < n + 2α`, `x ↦ ‖x‖ ^ α` lies in `ℳ^{2, n + 2α}(E)`. -/
private lemma memMorrey_norm_rpow [Nontrivial E] {α : ℝ} (hα_neg : α < 0)
    (hα_sub : 0 < (finrank ℝ E : ℝ) + 2 * α) :
    MemMorrey (volume : Measure E) 2 ((finrank ℝ E : ℝ) + 2 * α) (fun x : E ↦ ‖x‖ ^ α) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hC1 : ∫⁻ y in closedBall (0 : E) 1, ‖‖y‖ ^ α‖ₑ ^ (2 : ℝ) < ⊤ := by
    rw [← setLIntegral_congr (ball_ae_eq_closedBall (0 : E) 1)]
    have hint := TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume) (R := 1)
      (s := 2 * α) (by linarith)
    simpa only [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ofReal_rpow_sq (norm_nonneg _)] using
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp
        hint.hasFiniteIntegral
  set C₀ : ℝ≥0∞ := ∫⁻ y in closedBall (0 : E) 1, ‖‖y‖ ^ α‖ₑ ^ (2 : ℝ)
  have hzero_ball {r : ℝ} (hr : 0 < r) :
      ∫⁻ y in closedBall (0 : E) r, ‖‖y‖ ^ α‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (r ^ (n + 2 * α)) * C₀ := by
    let e : E ≃ᵐ E := MeasurableEquiv.smul₀ r hr.ne'
    have hpre : e ⁻¹' closedBall (0 : E) r = closedBall (0 : E) 1 := by
      ext y; simp only [mem_preimage, mem_closedBall, dist_zero_right, e, MeasurableEquiv.coe_smul₀,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hch := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul (map_smul_volume hr)
      (fun y : E ↦ ‖‖y‖ ^ α‖ₑ ^ (2 : ℝ)) (closedBall (0 : E) r)
    rw [hpre] at hch
    have hleft : ∫⁻ x in closedBall (0 : E) 1, ‖‖e x‖ ^ α‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (r ^ (2 * α)) * C₀ := by
      calc ∫⁻ x in closedBall (0 : E) 1, ‖‖e x‖ ^ α‖ₑ ^ (2 : ℝ)
        _ = ∫⁻ x in closedBall (0 : E) 1, ENNReal.ofReal (r ^ (2 * α)) * ‖‖x‖ ^ α‖ₑ ^ (2 : ℝ) :=
            lintegral_congr fun x ↦ by
              simp only [e, MeasurableEquiv.coe_smul₀, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
                Real.mul_rpow hr.le (norm_nonneg x), eNorm_mul,
                ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
                Real.eNorm_of_nonneg (Real.rpow_nonneg hr.le _), ofReal_rpow_sq hr.le]
        _ = ENNReal.ofReal (r ^ (2 * α)) * C₀ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hleft] at hch
    calc ∫⁻ y in closedBall (0 : E) r, ‖‖y‖ ^ α‖ₑ ^ (2 : ℝ)
      _ = ENNReal.ofReal (r ^ n) * (ENNReal.ofReal (r ^ (-n)) *
            ∫⁻ y in closedBall (0 : E) r, ‖‖y‖ ^ α‖ₑ ^ (2 : ℝ)) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ n)), ofReal_rpow_neg_mul_rpow hr, one_mul]
      _ = ENNReal.ofReal (r ^ n) * (ENNReal.ofReal (r ^ (2 * α)) * C₀) := by rw [← hch]
      _ = ENNReal.ofReal (r ^ (n + 2 * α)) * C₀ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  refine ⟨(continuous_norm.aestronglyMeasurable.aemeasurable.pow_const α).aestronglyMeasurable, ?_⟩
  have hpow : eMorreySeminormPow (volume : Measure E) 2 (n + 2 * α) (fun x : E ↦ ‖x‖ ^ α) ≤
      max (ENNReal.ofReal ((3 : ℝ) ^ (n + 2 * α)) * C₀) (volume (closedBall (0 : E) 1)) := by
    refine eMorreySeminormPow_le_iff.mpr fun x₀ r hr ↦ ?_
    by_cases hx : ‖x₀‖ ≤ 2 * r
    · have hsub : closedBall x₀ r ⊆ closedBall (0 : E) (3 * r) := fun y hy ↦ by
        rw [mem_closedBall, dist_zero_right]
        have := norm_add_le (y - x₀) x₀; rw [sub_add_cancel] at this
        linarith [mem_closedBall.mp hy, dist_eq_norm y x₀]
      calc ENNReal.ofReal (r ^ (-(n + 2 * α))) * ∫⁻ y in closedBall x₀ r, ‖‖y‖ ^ α‖ₑ ^ (2 : ℝ)
        _ ≤ ENNReal.ofReal (r ^ (-(n + 2 * α))) *
              (ENNReal.ofReal ((3 * r) ^ (n + 2 * α)) * C₀) := by
            rw [← hzero_ball (by positivity)]; exact mul_le_mul_right (lintegral_mono_set hsub) _
        _ = ENNReal.ofReal ((3 : ℝ) ^ (n + 2 * α)) * C₀ := by
            rw [Real.mul_rpow (by norm_num) hr.le, ENNReal.ofReal_mul (by positivity),
              show ENNReal.ofReal (r ^ (-(n + 2 * α))) * (ENNReal.ofReal ((3 : ℝ) ^ (n + 2 * α)) *
                ENNReal.ofReal (r ^ (n + 2 * α)) * C₀) =
                (ENNReal.ofReal (r ^ (-(n + 2 * α))) * ENNReal.ofReal (r ^ (n + 2 * α))) *
                  (ENNReal.ofReal ((3 : ℝ) ^ (n + 2 * α)) * C₀) by ring,
              ofReal_rpow_neg_mul_rpow hr, one_mul]
        _ ≤ _ := le_max_left _ _
    · have hx' : 2 * r < ‖x₀‖ := lt_of_not_ge hx
      have hbound : ∀ y ∈ closedBall x₀ r, ‖‖y‖ ^ α‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (r ^ (2 * α)) :=
        fun y hy ↦ by
          have hry : r ≤ ‖y‖ := by
            have hdist : ‖x₀ - y‖ ≤ r := by
              rw [norm_sub_rev, ← dist_eq_norm]; exact mem_closedBall.mp hy
            linarith [norm_le_norm_sub_add x₀ y]
          rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
            ofReal_rpow_sq (norm_nonneg y)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr hry (by linarith))
      calc ENNReal.ofReal (r ^ (-(n + 2 * α))) * ∫⁻ y in closedBall x₀ r, ‖‖y‖ ^ α‖ₑ ^ (2 : ℝ)
        _ ≤ ENNReal.ofReal (r ^ (-(n + 2 * α))) *
              ∫⁻ _ in closedBall x₀ r, ENNReal.ofReal (r ^ (2 * α)) :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_closedBall hbound) _
        _ = volume (closedBall (0 : E) 1) := by
            rw [setLIntegral_const, Measure.addHaar_closedBall' volume x₀ hr.le,
              ← Real.rpow_natCast r]
            have h1 : ENNReal.ofReal (r ^ (-(n + 2 * α))) *
                (ENNReal.ofReal (r ^ (2 * α)) * ENNReal.ofReal (r ^ n)) = 1 := by
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
                ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
                show -(n + 2 * α) + (2 * α + n) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
            rw [show ENNReal.ofReal (r ^ (-(n + 2 * α))) * (ENNReal.ofReal (r ^ (2 * α)) *
                (ENNReal.ofReal (r ^ n) * volume (closedBall (0 : E) 1))) =
                (ENNReal.ofReal (r ^ (-(n + 2 * α))) * (ENNReal.ofReal (r ^ (2 * α)) *
                  ENNReal.ofReal (r ^ n))) * volume (closedBall (0 : E) 1) by ring, h1, one_mul]
        _ ≤ _ := le_max_right _ _
  rw [eMorreySeminorm_def]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (hpow.trans_lt (max_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC1)
      measure_closedBall_lt_top)).ne

/-- Boundary non-inclusion case (`n + 2α = 0`, i.e., `n = 1, α = -1/2`, `β ≠ -1/2`). -/
private lemma exists_memSquareCampanato_not_memSquareCampanato_boundary [Nontrivial E] {α β : ℝ}
    (hα : α ∈ Ioo (-1 : ℝ) 1) (hαβ : α ≠ β) (hzero : (finrank ℝ E : ℝ) + 2 * α = 0) :
    ∃ f : E → ℝ, MemSquareCampanato α f ∧ ¬ MemSquareCampanato β f := by
  have hn_pos : 0 < finrank ℝ E := finrank_pos (R := ℝ) (M := E)
  have hn_lt2 : finrank ℝ E < 2 := by exact_mod_cast (show (finrank ℝ E : ℝ) < 2 by linarith [hα.1])
  have hn1 : (finrank ℝ E : ℝ) = 1 := by exact_mod_cast (show finrank ℝ E = 1 by omega)
  have hα_eq : α = -(1 / 2 : ℝ) := by linarith
  rcases lt_or_gt_of_ne (show β ≠ -(1 / 2 : ℝ) from hα_eq ▸ hαβ.symm) with hβ_lt | hβ_gt
  · let f : E → ℝ := (ball (0 : E) 1).indicator fun _ ↦ (1 : ℝ)
    have hfMorrey : MemMorrey (volume : Measure E) 2 ((finrank ℝ E : ℝ) + 2 * α) f := by
      refine ⟨aestronglyMeasurable_const.indicator measurableSet_ball, ?_⟩
      rw [hzero, eMorreySeminorm_def]
      have hpow : eMorreySeminormPow (volume : Measure E) 2 0 f ≤ volume (ball (0 : E) 1) :=
        eMorreySeminormPow_le_iff.mpr fun x₀ r _ ↦ by
          rw [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          refine (lintegral_mono_set (subset_univ _)).trans_eq ?_
          have hcongr : (fun y ↦ ‖f y‖ₑ ^ (2 : ℝ)) = (ball (0 : E) 1).indicator (fun _ ↦ 1) := by
            ext y; by_cases hy : y ∈ ball (0 : E) 1 <;> simp [f, hy]
          rw [Measure.restrict_univ, hcongr, lintegral_indicator measurableSet_ball,
            setLIntegral_const, one_mul]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hpow.trans_lt measure_ball_lt_top).ne
    refine ⟨f, hfMorrey.memSquareCampanato, fun hmem ↦ ?_⟩
    obtain ⟨c, hc⟩ := ae_eq_const_of_memSquareCampanato_of_add_two_mul_lt_zero (by linarith) hmem
    obtain ⟨v, hv⟩ := exists_norm_eq (E := E) one_pos.le
    obtain ⟨x₁, hx₁, hc1⟩ :=
      exists_mem_and_eq_of_ae (measure_ball_pos volume (0 : E) one_pos).ne' hc
    obtain ⟨x₂, hx₂, hc2⟩ := exists_mem_and_eq_of_ae
      (measure_ball_pos volume ((2 : ℝ) • v) (by norm_num : (0 : ℝ) < 1 / 2)).ne' hc
    have hnot : x₂ ∉ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, not_lt]
      have htri : ‖(2 : ℝ) • v‖ ≤ ‖(2 : ℝ) • v - x₂‖ + ‖x₂‖ := norm_le_norm_sub_add _ _
      have hdist : ‖(2 : ℝ) • v - x₂‖ < 1 / 2 := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact mem_ball.mp hx₂
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, hv, mul_one] at htri; linarith
    have hf1 : f x₁ = 1 := indicator_of_mem hx₁ _
    have hf2 : f x₂ = 0 := indicator_of_notMem hnot _
    linarith
  · set γ : ℝ := (max 0 (-β) + 1 / 2) / 2 with hγ_def
    have hγ_pos : 0 < γ := by linarith [le_max_left (0 : ℝ) (-β), hγ_def]
    have hγ_lt : γ < 1 / 2 := by
      linarith [max_lt (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : -β < 1 / 2), hγ_def]
    have hβγ_pos : 0 < β + γ := by
      linarith [le_max_right (0 : ℝ) (-β),
        max_lt (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : -β < 1 / 2), hγ_def]
    let f : E → ℝ := (ball (0 : E) 1).indicator fun x ↦ ‖x‖ ^ (-γ)
    have hlint_f2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) < ⊤ := by
      have hcongr : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) =
          ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (‖x‖ ^ (-2 * γ)) := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ ball (0 : E) 1
        · dsimp only [f]
          rw [indicator_of_mem hx, indicator_of_mem hx,
            Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
            ofReal_rpow_sq (norm_nonneg x)]
          congr 2; ring
        · simp [f, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos two_pos]
      rw [hcongr]
      have hint := TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume) (R := 1)
        (s := -2 * γ) (by linarith)
      exact (hasFiniteIntegral_iff_ofReal
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hint.hasFiniteIntegral
    have hfMorrey : MemMorrey (volume : Measure E) 2 ((finrank ℝ E : ℝ) + 2 * α) f := by
      refine ⟨(continuous_norm.aestronglyMeasurable.aemeasurable.pow_const
        (-γ)).aestronglyMeasurable.indicator measurableSet_ball, ?_⟩
      rw [hzero, eMorreySeminorm_def]
      have hpow : eMorreySeminormPow (volume : Measure E) 2 0 f ≤ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) :=
        eMorreySeminormPow_le_iff.mpr fun x₀ r _ ↦ by
          rw [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          simpa using lintegral_mono_set (subset_univ (closedBall x₀ r))
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hpow.trans_lt hlint_f2).ne
    refine ⟨f, hfMorrey.memSquareCampanato, fun hmem ↦ ?_⟩
    set M : ℝ≥0∞ := squareCampanatoSeminorm β f ^ 2
    set c₀ : ℝ := (1 / 2 : ℝ) ^ (-γ) - (3 / 4 : ℝ) ^ (-γ)
    have hc0 : 0 < c₀ := sub_pos.mpr
      (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_lt_zero.mpr hγ_pos))
    have hdouble_lb {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
        ENNReal.ofReal (c₀ ^ 2 * r ^ (-2 * γ)) * (volume (ball (0 : E) (r / 2)) *
          volume (ball (0 : E) r \ closedBall (0 : E) (3 * r / 4))) ≤
            ∫⁻ y in ball (0 : E) r, ∫⁻ z in ball (0 : E) r, ‖f y - f z‖ₑ ^ (2 : ℝ) := by
      calc ENNReal.ofReal (c₀ ^ 2 * r ^ (-2 * γ)) * (volume (ball (0 : E) (r / 2)) *
            volume (ball (0 : E) r \ closedBall (0 : E) (3 * r / 4)))
        _ = ∫⁻ _ in ball (0 : E) (r / 2), ∫⁻ _ in ball (0 : E) r \ closedBall (0 : E) (3 * r / 4),
              ENNReal.ofReal (c₀ ^ 2 * r ^ (-2 * γ)) := by simp only [setLIntegral_const]; ring
        _ ≤ ∫⁻ y in ball (0 : E) (r / 2), ∫⁻ z in ball (0 : E) r \ closedBall (0 : E) (3 * r / 4),
              ‖f y - f z‖ₑ ^ (2 : ℝ) := by
            refine setLIntegral_mono_ae' measurableSet_ball ?_
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy0 hyA
            refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_closedBall)
              fun z hzB ↦ ?_
            have hfy : (r / 2) ^ (-γ) ≤ f y := by
              have hy1 : y ∈ ball (0 : E) 1 := ball_subset_ball (by linarith : r / 2 ≤ 1) hyA
              simp only [f, indicator_of_mem hy1]
              exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy0)
                (mem_ball_zero_iff.mp hyA).le (neg_nonpos.mpr hγ_pos.le)
            have hfz : f z ≤ (3 * r / 4) ^ (-γ) := by
              simp only [f, indicator_of_mem (ball_subset_ball hr1.le hzB.1)]
              have hz_ge : 3 * r / 4 < ‖z‖ := by
                rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hzB; exact hzB.2
              exact Real.rpow_le_rpow_of_nonpos (by positivity) hz_ge.le (neg_nonpos.mpr hγ_pos.le)
            have hdiff : c₀ * r ^ (-γ) ≤ f y - f z := by
              have h1 : (r / 2) ^ (-γ) = (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ) := by
                rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
              have h2 : (3 * r / 4) ^ (-γ) = (3 / 4 : ℝ) ^ (-γ) * r ^ (-γ) := by
                rw [show 3 * r / 4 = (3 / 4 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
              linarith [show c₀ * r ^ (-γ) = (r / 2) ^ (-γ) - (3 * r / 4) ^ (-γ) by
                rw [h1, h2]; ring]
            have hsq : c₀ ^ 2 * r ^ (-2 * γ) ≤ |f y - f z| ^ 2 := by
              have := pow_le_pow_left₀ (by positivity : 0 ≤ c₀ * r ^ (-γ))
                (hdiff.trans (le_abs_self _)) 2
              rw [mul_pow, ← Real.rpow_natCast (r ^ (-γ)) 2, ← Real.rpow_mul hr.le,
                show -γ * (2 : ℕ) = -2 * γ by push_cast; ring] at this
              exact this
            rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal hsq
        _ ≤ ∫⁻ y in ball (0 : E) r, ∫⁻ z in ball (0 : E) r, ‖f y - f z‖ₑ ^ (2 : ℝ) :=
            (lintegral_mono_set (ball_subset_ball (by linarith))).trans
              (lintegral_mono fun _ ↦ lintegral_mono_set sdiff_subset)
    have hωpos : 0 < volume (ball (0 : E) 1) := measure_ball_pos volume 0 one_pos
    have hωtop : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hvol_r {s : ℝ} (hs : 0 < s) :
        volume (ball (0 : E) s) = ENNReal.ofReal s * volume (ball (0 : E) 1) := by
      rw [Measure.addHaar_ball_of_pos volume 0 hs, ← Real.rpow_natCast s, hn1, Real.rpow_one]
    have hvol_diff {r : ℝ} (hr : 0 < r) :
        volume (ball (0 : E) r \ closedBall (0 : E) (3 * r / 4)) =
          ENNReal.ofReal ((1 / 4 : ℝ) * r) * volume (ball (0 : E) 1) := by
      rw [measure_sdiff (closedBall_subset_ball (by linarith))
          measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
        ← measure_congr (ball_ae_eq_closedBall (0 : E) (3 * r / 4)),
        hvol_r hr, hvol_r (by positivity : 0 < 3 * r / 4),
        ← ENNReal.sub_mul (fun _ _ ↦ hωtop), ← ENNReal.ofReal_sub _ (by positivity)]
      congr 2; ring
    have hbound_r {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
        ENNReal.ofReal (c₀ ^ 2 * (1 / 8) * r ^ (-2 * (β + γ))) * volume (ball (0 : E) 1) ^ 2 ≤
          2 * volume (ball (0 : E) 1) * M := by
      have hle1 : ENNReal.ofReal (r ^ (-2 * (1 + β))) *
            ∫⁻ y in ball (0 : E) r, ∫⁻ z in ball (0 : E) r, ‖f y - f z‖ₑ ^ (2 : ℝ) ≤
          2 * volume (ball (0 : E) 1) * M := by
        rw [two_mul_measure_ball_mul_squareCampanatoSeminorm_sq_eq_doubleIntegral β hmem.1, ← hn1]
        exact le_iSup₂_of_le (0 : E) r (le_iSup_of_le hr le_rfl)
      refine le_trans ?_ ((mul_le_mul_right (hdouble_lb hr hr1) _).trans hle1)
      rw [hvol_r (by positivity : 0 < r / 2), hvol_diff hr]
      have hcoeff : ENNReal.ofReal (c₀ ^ 2 * (1 / 8) * r ^ (-2 * (β + γ))) =
          ENNReal.ofReal (r ^ (-2 * (1 + β))) * ENNReal.ofReal (c₀ ^ 2 * r ^ (-2 * γ)) *
            ENNReal.ofReal (r / 2) * ENNReal.ofReal ((1 / 4 : ℝ) * r) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hr2 : r ^ (-2 * (1 + β)) * r ^ (-2 * γ) * r * r = r ^ (-2 * (β + γ)) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add_one hr.ne', ← Real.rpow_add_one hr.ne']
          congr 1; ring
        rw [← hr2]; ring
      rw [hcoeff, sq]; ring_nf; exact le_rfl
    have htop_lim : Tendsto (fun r : ℝ ↦
        ENNReal.ofReal (c₀ ^ 2 * (1 / 8) * r ^ (-2 * (β + γ))) * volume (ball (0 : E) 1) ^ 2)
        (𝓝[>] 0) (𝓝 ⊤) := by
      have hr_top : Tendsto (fun r : ℝ ↦ r ^ (-2 * (β + γ))) (𝓝[>] 0) atTop :=
        ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 * (β + γ))).comp
          tendsto_inv_nhdsGT_zero).congr' (eventually_nhdsWithin_of_forall fun r hr ↦ by
            dsimp only [Function.comp_def]
            rw [Real.inv_rpow (le_of_lt hr), ← Real.rpow_neg (le_of_lt hr)]; congr 1; ring)
      have hlim := ENNReal.Tendsto.mul_const (b := volume (ball (0 : E) 1) ^ 2)
        (ENNReal.tendsto_ofReal_atTop.comp
          (hr_top.const_mul_atTop (by positivity : (0 : ℝ) < c₀ ^ 2 * (1 / 8))))
        (.inr (ENNReal.pow_ne_top hωtop))
      rwa [ENNReal.top_mul (pow_ne_zero 2 hωpos.ne')] at hlim
    exact not_lt_of_ge (le_of_tendsto htop_lim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos)
        fun _ hr ↦ hbound_r hr.1 hr.2))
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hωtop.lt_top)
        (ENNReal.pow_lt_top hmem.2))

/-- **Sharp pairwise non-inclusion among `ℒ_{2, n + 2α}`**: on any nontrivial finite-dimensional
inner product space `E`, for `α ∈ (-1, 1)` and any `β ≠ α` with `0 ≤ n + 2α`, there exists a
function in `ℒ_{2, n + 2α}(E)` that does not belong to `ℒ_{2, n + 2β}(E)`. -/
theorem exists_memSquareCampanato_not_memSquareCampanato [Nontrivial E] {α β : ℝ}
    (hα : α ∈ Ioo (-1 : ℝ) 1) (hαβ : α ≠ β) (hsharp : 0 ≤ (finrank ℝ E : ℝ) + 2 * α) :
    ∃ f : E → ℝ, MemSquareCampanato α f ∧ ¬ MemSquareCampanato β f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · rcases lt_or_eq_of_le hsharp with hpos | hzero
    · exact ⟨fun x : E ↦ ‖x‖ ^ α, (memMorrey_norm_rpow hα_neg hpos).memSquareCampanato,
        not_memSquareCampanato_of_homogeneous hαβ
          (fun {c} hc x ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc,
            Real.mul_rpow hc.le (norm_nonneg x)]) (norm_rpow_not_ae_const hα_neg.ne)⟩
    · exact exists_memSquareCampanato_not_memSquareCampanato_boundary hα hαβ hzero.symm
  · obtain ⟨v, hv⟩ := exists_norm_eq (E := E) one_pos.le
    let f : E → ℝ := fun x ↦ if 0 < ⟪x, v⟫ then 1 else 0
    have hf_meas : Measurable f := measurable_const.ite (measurableSet_lt measurable_const
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable) measurable_const
    have hf_bdd : ∀ x : E, ‖f x‖ ≤ 1 := fun x ↦ by dsimp only [f]; split_ifs <;> norm_num
    have hf_loc : LocallyIntegrable f volume :=
      (memLp_top_of_bound hf_meas.aestronglyMeasurable 1 (.of_forall hf_bdd)).locallyIntegrable
        le_top
    have hf_camp0 : MemSquareCampanato 0 f := by
      refine ⟨hf_loc, ?_⟩
      have hpow : squareCampanatoSeminorm 0 f ^ 2 ≤ 4 * volume (closedBall (0 : E) 1) :=
        squareCampanatoSeminorm_sq_le_iff.mpr fun x₀ r hr ↦ by
          have havg_le : ‖⨍ z in closedBall x₀ r, f z‖ ≤ 1 := by
            have hvol_pos : 0 < volume.real (closedBall x₀ r) := ENNReal.toReal_pos
              (measure_closedBall_pos volume x₀ hr).ne' measure_closedBall_lt_top.ne
            rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le),
              inv_mul_le_iff₀ hvol_pos, mul_one]
            calc ‖∫ z in closedBall x₀ r, f z‖
              _ ≤ ∫ z in closedBall x₀ r, ‖f z‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ _ in closedBall x₀ r, (1 : ℝ) := integral_mono
                  (hf_loc.integrableOn_isCompact (isCompact_closedBall x₀ r)).norm
                  (integrableOn_const measure_closedBall_lt_top.ne) hf_bdd
              _ = volume.real (closedBall x₀ r) := by simp
          have hpt (y : E) : ‖f y - ⨍ z in closedBall x₀ r, f z‖ₑ ^ (2 : ℝ) ≤ 4 := by
            have hsub : ‖f y - ⨍ z in closedBall x₀ r, f z‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by linarith [hf_bdd y, havg_le])
            have hesub : ‖f y - ⨍ z in closedBall x₀ r, f z‖ₑ ≤ 2 := by
              rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
              exact (ENNReal.ofReal_le_ofReal hsub).trans_eq (ENNReal.ofReal_ofNat 2)
            exact (ENNReal.rpow_le_rpow hesub zero_le_two).trans_eq (by norm_num)
          calc ENNReal.ofReal (r ^ (-(n + 2 * 0))) *
                ∫⁻ y in closedBall x₀ r, ‖f y - ⨍ z in closedBall x₀ r, f z‖ₑ ^ (2 : ℝ)
            _ ≤ ENNReal.ofReal (r ^ (-n)) * ∫⁻ _ in closedBall x₀ r, (4 : ℝ≥0∞) := by
                rw [mul_zero, add_zero]
                exact mul_le_mul_right
                  (setLIntegral_mono' measurableSet_closedBall fun y _ ↦ hpt y) _
            _ = 4 * volume (closedBall (0 : E) 1) := by
                rw [setLIntegral_const, Measure.addHaar_closedBall' volume x₀ hr.le,
                  ← Real.rpow_natCast r,
                  show ENNReal.ofReal (r ^ (-n)) * (4 * (ENNReal.ofReal (r ^ n) *
                    volume (closedBall (0 : E) 1))) = (ENNReal.ofReal (r ^ (-n)) *
                      ENNReal.ofReal (r ^ n)) * (4 * volume (closedBall (0 : E) 1)) by ring,
                  ofReal_rpow_neg_mul_rpow hr, one_mul]
      have hlt : squareCampanatoSeminorm 0 f ^ 2 < ⊤ :=
        hpow.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top measure_closedBall_lt_top)
      exact lt_top_iff_ne_top.mpr fun htop ↦ by simp [htop] at hlt
    have hf_nc : ¬ ∃ a : ℝ, f =ᵐ[volume] fun _ ↦ a := by
      rintro ⟨a, ha⟩
      have hopenP : IsOpen {x : E | 0 < ⟪x, v⟫} :=
        isOpen_lt continuous_const (continuous_inner.comp (continuous_id.prodMk continuous_const))
      have hopenN : IsOpen {x : E | ⟪x, v⟫ < 0} :=
        isOpen_lt (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
      obtain ⟨x₁, hx₁, h1⟩ := exists_mem_and_eq_of_ae (hopenP.measure_pos volume ⟨v, by
        rw [Set.mem_ofPred_eq, real_inner_self_eq_norm_sq, hv]; norm_num⟩).ne' ha
      obtain ⟨x₂, hx₂, h2⟩ := exists_mem_and_eq_of_ae (hopenN.measure_pos volume ⟨-v, by
        rw [Set.mem_ofPred_eq, inner_neg_left, real_inner_self_eq_norm_sq, hv]; norm_num⟩).ne' ha
      have hf1 : f x₁ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hx₁ h
      have hf2 : f x₂ = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx₂.le)
      linarith
    refine ⟨f, hf_camp0, not_memSquareCampanato_of_homogeneous hαβ (fun {c} hc x ↦ ?_) hf_nc⟩
    simp only [f, Real.rpow_zero, one_mul, inner_smul_left, RCLike.conj_to_real,
      mul_pos_iff_of_pos_left hc]
  · let αnn : ℝ≥0 := ⟨α, hα_pos.le⟩
    have hholder : HolderWith 1 αnn (fun x : E ↦ ‖x‖ ^ α) := fun x y ↦ by
      rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, Real.norm_eq_abs,
        dist_eq_norm, show (αnn : ℝ) = α from rfl,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub (u w : E) : ‖u‖ ^ α - ‖w‖ ^ α ≤ ‖u - w‖ ^ α := by
        have h1 := (Real.rpow_le_rpow (norm_nonneg _) (norm_le_norm_sub_add u w) hα_pos.le).trans
          (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hα_pos.le hα.2.le)
        linarith
      exact abs_sub_le_iff.mpr ⟨hsub x y, by simpa [norm_sub_rev] using hsub y x⟩
    have hloc : LocallyIntegrable (fun x : E ↦ ‖x‖ ^ α) volume :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hα_pos.le).locallyIntegrable
    exact ⟨fun x ↦ ‖x‖ ^ α,
      (memSquareCampanato_iff_exists_holderWith_ae_eq (α := αnn) hα_pos hloc).mpr
        ⟨1, fun x ↦ ‖x‖ ^ α, hholder, .rfl⟩,
      not_memSquareCampanato_of_homogeneous hαβ
        (fun {c} hc x ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc,
          Real.mul_rpow hc.le (norm_nonneg x)]) (norm_rpow_not_ae_const hα_pos.ne')⟩

end NonInclusion

end MeasureTheory
