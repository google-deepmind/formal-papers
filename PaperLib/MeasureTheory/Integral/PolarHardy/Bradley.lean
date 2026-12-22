module

public import PaperLib.MeasureTheory.Integral.PolarHardy.Basic

import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Radial Bradley Two-Weight Hardy Theorem (`1 < p ≤ q < ∞`)

Radial reduction of Bradley's / Ruzhansky–Verma two-weight `(L^p(v), L^q(u))` Hardy
characterization (`1 < p ≤ q < ∞`) on any measure space `(X, μ, ρ)` admitting a radial polar
decomposition `P : RadialPolarDecomposition μ ρ`:

- Pointwise-over-`{ρ > 0}` versus radius-supremum equivalence
  `MeasureTheory.iSup_radialHardyBradley_eq`.
- Forward sufficiency (`lintegral_radialHardyOp_rpow_mul_le_of_one_lt`), necessity from
  `ℝ≥0∞`, `ℂ`, and `ℝ` measurable bounds (`radialHardyBradleyConst_le_of_radialHardyOp_bound`,
  `radialHardyBradleyConst_le_of_complex_bound`, `radialHardyBradleyConst_le_of_real_bound`), and
  exact boundedness equivalences (`exists_radialHardyOp_bound_iff_of_one_lt`,
  `exists_complex_radialHardy_bound_iff_of_one_lt`).
- Conjugate sufficiency, necessity, and exact boundedness equivalences via the reciprocal radius
  involution `invRadius ρ` (`lintegral_radialConjHardyOp_rpow_mul_le_of_one_lt`,
  `radialConjHardyBradleyConst_le_of_radialConjHardyOp_bound`,
  `radialConjHardyBradleyConst_le_of_complex_bound_of_one_lt`,
  `exists_radialConjHardyOp_bound_iff_of_one_lt`,
  `exists_complex_radialConjHardy_bound_iff_of_one_lt`).

## Main declarations

- `MeasureTheory.iSup_radialHardyBradley_eq`
- `MeasureTheory.lintegral_radialHardyOp_rpow_mul_le_of_one_lt`
- `MeasureTheory.radialHardyBradleyConst_le_of_radialHardyOp_bound`
- `MeasureTheory.radialHardyBradleyConst_le_of_complex_bound`
- `MeasureTheory.radialHardyBradleyConst_le_of_real_bound`
- `MeasureTheory.exists_radialHardyOp_bound_iff_of_one_lt`
- `MeasureTheory.exists_complex_radialHardy_bound_iff_of_one_lt`
- `MeasureTheory.lintegral_radialConjHardyOp_rpow_mul_le_of_one_lt`
- `MeasureTheory.radialConjHardyBradleyConst_le_of_radialConjHardyOp_bound`
- `MeasureTheory.radialConjHardyBradleyConst_le_of_complex_bound_of_one_lt`
- `MeasureTheory.exists_radialConjHardyOp_bound_iff_of_one_lt`
- `MeasureTheory.exists_complex_radialConjHardy_bound_iff_of_one_lt`

## References

* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *Hardy inequalities on metric
  measure spaces, IV: The case $p=1$*, arXiv:2212.07236 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section
namespace MeasureTheory
open Filter Metric Set
open scoped ENNReal NNReal Topology

section RadialBradley
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}

/-- The supremum of `U(x)^{1/q} V(x)^{1/p'}` over `{x : X | 0 < ρ x}` equals
`radialHardyBradleyConst μ ρ p q u v`. -/
theorem iSup_radialHardyBradley_eq (P : RadialPolarDecomposition μ ρ) {p q : ℝ}
    (hp : 1 < p) (hq : 0 < q) {u : X → ℝ≥0∞} (hu : AEMeasurable u μ) (v : X → ℝ≥0∞) :
    (⨆ x : {x : X // 0 < ρ x},
      (∫⁻ y in {y : X | ρ x.val < ρ y}, u y ∂μ) ^ (1 / q) *
        (∫⁻ y in {y : X | ρ y ≤ ρ x.val}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p)) =
      radialHardyBradleyConst μ ρ p q u v := by
  have hp0 := zero_lt_one.trans hp
  have h1p0 : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  refine le_antisymm (iSup_le fun x ↦ mul_le_radialHardyBradleyConst μ ρ x.property) ?_
  rw [radialHardyBradleyConst_le_iff]; intro R hR
  by_cases hne : ({x : X | R < ρ x}).Nonempty
  · let S : Set ℝ := ρ '' {x : X | R < ρ x}; have hSne : S.Nonempty := hne.image ρ
    have hSbdd : BddBelow S := ⟨R, fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ hx.le⟩
    set r_star := sInf S; have hR_le : R ≤ r_star := le_csInf hSne fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ hx.le
    have hu_eq : ∫⁻ y in {y : X | R < ρ y}, u y ∂μ = ∫⁻ y in {y : X | r_star < ρ y}, u y ∂μ := by
      refine setLIntegral_congr ?_; rw [ae_eq_set]
      exact ⟨measure_mono_null (fun (y : X) (hy : ρ y > R ∧ ¬ (ρ y > r_star)) ↦
          le_antisymm (not_lt.mp hy.2) (csInf_le hSbdd ⟨y, hy.1, rfl⟩))
          (P.measure_radius_eq r_star),
        measure_mono_null (fun (y : X) (hy : ρ y > r_star ∧ ¬ (ρ y > R)) ↦
          False.elim (hy.2 (hR_le.trans_lt hy.1))) (by simp : μ ∅ = 0)⟩
    by_cases hmem : r_star ∈ S
    · obtain ⟨x₀, hx₀R, hx₀eq⟩ := hmem; rw [hu_eq, ← hx₀eq]
      refine le_trans ?_ (le_iSup (fun x : {x : X // 0 < ρ x} ↦
        (∫⁻ y in {y : X | ρ x.val < ρ y}, u y ∂μ) ^ (1 / q) *
          (∫⁻ y in {y : X | ρ y ≤ ρ x.val}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p))
        ⟨x₀, hR.trans hx₀R⟩)
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono_set
        (show {y : X | ρ y ≤ R} ⊆ {y : X | ρ y ≤ ρ x₀} from
          fun _ (hy : ρ _ ≤ R) ↦ show ρ _ ≤ ρ x₀ from le_trans hy hx₀R.le)) h1p0) _
    · have hlt_S : ∀ x : X, R < ρ x → r_star < ρ x := fun x hx ↦
        lt_of_le_of_ne (csInf_le hSbdd ⟨x, hx, rfl⟩) fun hEq ↦ hmem ⟨x, hx, hEq.symm⟩
      have hex0 : ∃ x : X, R < ρ x ∧ ρ x < r_star + 1 := by
        obtain ⟨_, ⟨x, hx, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hSne (lt_add_one r_star)
        exact ⟨x, hx, hr⟩
      have hstep (xp : X) (hxp : R < ρ xp) (n : ℕ) :
          ∃ x : X, R < ρ x ∧ ρ x < min (ρ xp) (r_star + (n + 1 + 1 : ℝ)⁻¹) := by
        obtain ⟨_, ⟨x, hx, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hSne
          (lt_min (hlt_S xp hxp) (lt_add_of_pos_right r_star
            (inv_pos.mpr (by positivity : (0 : ℝ) < (n + 1 + 1 : ℝ)))))
        exact ⟨x, hx, hr⟩
      choose x0 hx0 using hex0; choose xstep hxstep using hstep
      let xs : ℕ → X := Nat.rec x0 fun n xp ↦ if h : R < ρ xp then xstep xp h n else xp
      have hxs_R (n : ℕ) : R < ρ (xs n) := by
        induction n with
        | zero => exact hx0.1
        | succ n ih =>
          dsimp only [xs]; split_ifs with h
          · exact (hxstep _ ih n).1
          · exact absurd ih h
      have hxs_lt (n : ℕ) : ρ (xs n) < r_star + (n + 1 : ℝ)⁻¹ := by
        induction n with
        | zero => simpa [xs] using hx0.2
        | succ n _ =>
          have ih := hxs_R n; dsimp only [xs]; split_ifs with h
          · simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
              (hxstep _ ih n).2.trans_le (min_le_right _ _)
          · exact absurd ih h
      have hxs_anti : Antitone (fun n ↦ ρ (xs n)) := antitone_nat_of_succ_le fun n ↦ by
        have ih := hxs_R n; change ρ (xs (n + 1)) ≤ ρ (xs n); dsimp only [xs]; split_ifs with h
        · exact ((hxstep _ ih n).2.trans_le (min_le_left _ _)).le
        · exact absurd ih h
      rw [hu_eq, ← P.toPolarCore.iSup_setLIntegral_gt_rat_eq hu (fun n ↦ hlt_S _ (hxs_R n))
        hxs_anti hxs_lt, ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hq), ENNReal.iSup_mul]
      refine iSup_le fun n ↦ le_trans ?_ (le_iSup (fun x : {x : X // 0 < ρ x} ↦
        (∫⁻ y in {y : X | ρ x.val < ρ y}, u y ∂μ) ^ (1 / q) *
          (∫⁻ y in {y : X | ρ y ≤ ρ x.val}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p))
        ⟨xs n, hR.trans (hxs_R n)⟩)
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono_set
        (show {y : X | ρ y ≤ R} ⊆ {y : X | ρ y ≤ ρ (xs n)} from
          fun _ (hy : ρ _ ≤ R) ↦ show ρ _ ≤ ρ (xs n) from le_trans hy (hxs_R n).le)) h1p0) _
  · have hemp : {y : X | R < ρ y} = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [hemp, setLIntegral_empty, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), zero_mul]
    exact bot_le

private lemma bradley_suff (C : PolarCore μ ρ) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {u v f : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hf : AEMeasurable f μ)
    (hB : radialHardyBradleyConst μ ρ p q u v < ⊤) (hf_fin : ∫⁻ x, f x ^ p * v x ∂μ < ⊤) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        radialHardyBradleyConst μ ρ p q u v * (∫⁻ x, f x ^ p * v x ∂μ) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  have hc : p.HolderConjugate (p / (p - 1)) := .conjExponent hp
  have h1p' : 1 - 1 / p = 1 / (p / (p - 1)) := by field_simp [hp0.ne', hp1.ne']
  let u' := hu.mk u; let v' := hv.mk v; let f' := hf.mk f
  have hu'_m := hu.measurable_mk; have hv'_m := hv.measurable_mk; have hf'_m := hf.measurable_mk
  let h : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ x, u' x * C.jacobian r x ∂C.sphereMeasure r
  let σ : ℝ → ℝ≥0∞ := fun r ↦
    ∫⁻ x, v' x ^ (-(1 / (p - 1))) * C.jacobian r x ∂C.sphereMeasure r
  let ω : ℝ → ℝ≥0∞ := fun r ↦ σ r ^ (1 - p)
  let g : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ x, f' x * C.jacobian r x ∂C.sphereMeasure r
  have hh_m : AEMeasurable h (volume.restrict (Ioi 0)) := by
    simpa only [h, Pi.one_apply, one_mul] using C.aemeasurable_slice hu'_m
  have hσ_m : AEMeasurable σ (volume.restrict (Ioi 0)) := by
    simpa only [σ, Pi.one_apply, one_mul] using C.aemeasurable_slice (hv'_m.pow_const _)
  have hω_m : AEMeasurable ω (volume.restrict (Ioi 0)) := hσ_m.pow_const _
  have hg_m : AEMeasurable g (volume.restrict (Ioi 0)) := by
    simpa only [g, Pi.one_apply, one_mul] using C.aemeasurable_slice hf'_m
  have hdual (r : ℝ) : dualPowerWeightENNReal p ω r = σ r := by
    simp only [dualPowerWeightENNReal_def, ω]
    rcases eq_or_ne (σ r) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_neg (sub_neg.mpr hp),
        ENNReal.top_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp1))]
    · rcases eq_or_ne (σ r) ⊤ with htop | htop
      · rw [htop, ENNReal.top_rpow_of_neg (sub_neg.mpr hp),
          ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp1))]
      · rw [← ENNReal.rpow_mul]; convert ENNReal.rpow_one (σ r); field_simp [hp1.ne']; ring
  have hB_eq : hardyBradleyConst p q h ω = radialHardyBradleyConst μ ρ p q u v := by
    rw [hardyBradleyConst_def, radialHardyBradleyConst_def]
    refine iSup_congr fun ⟨R, hR⟩ ↦ ?_; congr 2
    · have hu_eq : ∫⁻ x in {x : X | R < ρ x}, u' x ∂μ = ∫⁻ x in {x : X | R < ρ x}, u x ∂μ :=
        lintegral_congr_ae (ae_restrict_of_ae hu.ae_eq_mk.symm)
      rw [← hu_eq]
      simpa only [h, Pi.one_apply, one_mul] using
        (C.setLIntegral_gt_mul_eq measurable_one hu'_m hR.le).symm
    · have hv_eq : ∫⁻ x in {x : X | ρ x < R}, v' x ^ (-(1 / (p - 1))) ∂μ =
          ∫⁻ x in {x : X | ρ x < R}, v x ^ (-(1 / (p - 1))) ∂μ :=
        lintegral_congr_ae ((ae_restrict_of_ae hv.ae_eq_mk.symm).mono fun _ hx ↦ by
          dsimp only [v']; rw [hx])
      have hdw : ∫⁻ s in Ioo 0 R, ω s ^ (-(1 / (p - 1))) = ∫⁻ s in Ioo 0 R, σ s :=
        setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          simpa only [dualPowerWeightENNReal_def] using hdual s
      rw [hdw, C.setLIntegral_radius_le_eq_lt, ← hv_eq]
      simpa only [σ, Pi.one_apply, one_mul] using
        (C.setLIntegral_lt_mul_eq measurable_one (hv'_m.pow_const _) R).symm
  have hslice_le : ∀ r ∈ Ioi (0 : ℝ),
      g r ^ p * ω r ≤ ∫⁻ x, (f' x ^ p * v' x) * C.jacobian r x ∂C.sphereMeasure r := by
    intro r hr; set ν := C.sphereMeasure r; let J := (C.aemeasurable_jacobian hr).mk (C.jacobian r)
    have hJm : Measurable J := (C.aemeasurable_jacobian hr).measurable_mk
    have hJae : C.jacobian r =ᵐ[ν] J := (C.aemeasurable_jacobian hr).ae_eq_mk
    let μr := ν.withDensity J
    have hInt (φ : X → ℝ≥0∞) (hφ : Measurable φ) :
        ∫⁻ x, φ x * C.jacobian r x ∂ν = ∫⁻ x, φ x ∂μr := by
      calc ∫⁻ x, φ x * C.jacobian r x ∂ν
          = ∫⁻ x, J x * φ x ∂ν :=
            lintegral_congr_ae (hJae.mono fun _ hx ↦ by dsimp only; rw [hx, mul_comm])
        _ = ∫⁻ x, φ x ∂μr :=
            (lintegral_withDensity_eq_lintegral_mul₀ hJm.aemeasurable hφ.aemeasurable).symm
    have hg_eq : g r = ∫⁻ x, f' x ∂μr := hInt f' hf'_m
    have hσ_eq : σ r = ∫⁻ x, v' x ^ (-(1 / (p - 1))) ∂μr := hInt _ (hv'_m.pow_const _)
    have hfv_eq : ∫⁻ x, (f' x ^ p * v' x) * C.jacobian r x ∂ν = ∫⁻ x, f' x ^ p * v' x ∂μr :=
      hInt _ ((hf'_m.pow_const p).mul hv'_m)
    rw [hg_eq, hfv_eq]; rcases eq_or_ne (σ r) ⊤ with htop | htop
    · simp [ω, htop, ENNReal.top_rpow_of_neg (sub_neg.mpr hp)]
    · rcases eq_or_ne (σ r) 0 with h0 | h0
      · have hσ0 : ∫⁻ x, v' x ^ (-(1 / (p - 1))) ∂μr = 0 := hσ_eq ▸ h0
        have hv_top : ∀ᵐ x ∂μr, v' x = ⊤ :=
          ((lintegral_eq_zero_iff' (hv'_m.pow_const _).aemeasurable).mp hσ0).mono fun x hx ↦ by
            by_contra hnt; change v' x ^ (-(1 / (p - 1))) = 0 at hx
            rcases eq_or_ne (v' x) 0 with h0' | h0'
            · rw [h0', ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp1))] at hx
              exact ENNReal.top_ne_zero hx
            · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0') hnt).ne' hx
        by_cases hfg0 : ∫⁻ x, f' x ∂μr = 0
        · simp [hfg0, ENNReal.zero_rpow_of_pos hp0]
        · have hpos : ¬ ∀ᵐ x ∂μr, f' x = 0 := fun hae ↦ hfg0 (lintegral_eq_zero_of_ae_eq_zero hae)
          have htop_r : ∫⁻ x, f' x ^ p * v' x ∂μr = ⊤ := by
            by_contra hnt; have hlt := ae_lt_top' ((hf'_m.pow_const p).mul hv'_m).aemeasurable hnt
            apply hpos; filter_upwards [hv_top, hlt] with x hvt hlt'; by_contra hf0
            have hp_pos : (f' x ^ p) ≠ 0 := by
              intro h0'; rcases eq_or_ne (f' x) ⊤ with hft | hft
              · rw [hft, ENNReal.top_rpow_of_pos hp0] at h0'; exact ENNReal.top_ne_zero h0'
              · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hf0) hft).ne' h0'
            change f' x ^ p * v' x < ⊤ at hlt'
            rw [hvt, ENNReal.mul_top hp_pos] at hlt'; exact hlt'.ne rfl
          rw [htop_r]; exact le_top
      · by_cases hnt : ∫⁻ x, f' x ^ p * v' x ∂μr = ⊤
        · rw [hnt]; exact le_top
        · have hv_top : ∀ᵐ x ∂μr, v' x = ⊤ → f' x = 0 := by
            filter_upwards [ae_lt_top' ((hf'_m.pow_const p).mul hv'_m).aemeasurable hnt]
              with x hx hvt
            by_contra hf0; have hp_pos : f' x ^ p ≠ 0 := by
              intro h0'; rcases eq_or_ne (f' x) ⊤ with hft | hft
              · rw [hft, ENNReal.top_rpow_of_pos hp0] at h0'; exact ENNReal.top_ne_zero h0'
              · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hf0) hft).ne' h0'
            change f' x ^ p * v' x < ⊤ at hx
            rw [hvt, ENNReal.mul_top hp_pos] at hx; exact hx.ne rfl
          have hv_pos : ∀ᵐ x ∂μr, 0 < v' x := by
            filter_upwards [ae_lt_top' (hv'_m.pow_const _).aemeasurable (hσ_eq ▸ htop)] with x hx
            by_contra h0'; have hv0 : v' x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0')
            change v' x ^ (-(1 / (p - 1))) < ⊤ at hx
            rw [hv0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp1))] at hx
            exact hx.ne rfl
          have hfeq : f' =ᵐ[μr] fun x ↦ (f' x * v' x ^ (1 / p)) * v' x ^ (-(1 / p)) := by
            filter_upwards [hv_top, hv_pos] with x hxtop hxpos
            rcases eq_or_ne (v' x) ⊤ with hvt | hvt
            · simp [hxtop hvt]
            · rw [mul_assoc, ← ENNReal.rpow_add _ _ hxpos.ne' hvt, add_neg_cancel,
                ENNReal.rpow_zero, mul_one]
          have hHold := (lintegral_congr_ae hfeq).trans_le <|
            ENNReal.lintegral_mul_le_Lp_mul_Lq μr hc (hf'_m.mul (hv'_m.pow_const _)).aemeasurable
              (hv'_m.pow_const _).aemeasurable
          have h2 : ∫⁻ x, (v' x ^ (-(1 / p))) ^ (p / (p - 1)) ∂μr = σ r := by
            rw [hσ_eq]; exact lintegral_congr fun x ↦ by
              simp only [← ENNReal.rpow_mul,
                show -(1 / p) * (p / (p - 1)) = -(1 / (p - 1)) by field_simp [hp0.ne', hp1.ne']]
          have h1 : ∫⁻ x, (f' x * v' x ^ (1 / p)) ^ p ∂μr = ∫⁻ x, f' x ^ p * v' x ∂μr :=
            lintegral_congr fun x ↦ by
              simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
          rw [h1, h2] at hHold
          have hpow := ENNReal.rpow_le_rpow hHold hp0.le
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
            show (1 / (p / (p - 1))) * p = p - 1 by field_simp [hp0.ne', hp1.ne']] at hpow
          calc (∫⁻ x, f' x ∂μr) ^ p * ω r
              ≤ ((∫⁻ x, f' x ^ p * v' x ∂μr) * σ r ^ (p - 1)) * σ r ^ (1 - p) := by gcongr
            _ = (∫⁻ x, f' x ^ p * v' x ∂μr) * (σ r ^ (p - 1) * σ r ^ (1 - p)) := by ring
            _ = ∫⁻ x, f' x ^ p * v' x ∂μr := by
                rw [← ENNReal.rpow_add _ _ h0 htop, show (p - 1) + (1 - p) = 0 by ring,
                  ENNReal.rpow_zero, mul_one]
  have hRHS_eq : ∫⁻ x, f x ^ p * v x ∂μ = ∫⁻ x, f' x ^ p * v' x ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf.ae_eq_mk, hv.ae_eq_mk] with x hfx hvx
    rw [hfx, hvx]
  have hg_fin : ∫⁻ r in Ioi (0 : ℝ), g r ^ p * ω r < ⊤ := by
    calc ∫⁻ r in Ioi (0 : ℝ), g r ^ p * ω r
        ≤ ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, (f' x ^ p * v' x) * C.jacobian r x ∂C.sphereMeasure r :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hslice_le)
      _ = ∫⁻ x, f' x ^ p * v' x ∂μ := (C.lintegral_eq_polar ((hf'_m.pow_const p).mul hv'_m)).symm
      _ = ∫⁻ x, f x ^ p * v x ∂μ := hRHS_eq.symm
      _ < ⊤ := hf_fin
  have hH_eq : ∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), (eHardyOp g r) ^ q * h r := by
    have hE_m : Measurable (eHardyOp g) := measurable_eHardyOp g
    have h1 : ∀ᵐ x ∂μ, radialHardyOp μ ρ f x ^ q * u x = (eHardyOp g (ρ x)) ^ q * u' x := by
      filter_upwards [C.ae_radius_pos, hu.ae_eq_mk] with x hx0 hux
      have hr : radialHardyOp μ ρ f x = eHardyOp g (ρ x) := by
        rw [radialHardyOp_def, C.setLIntegral_radius_le_eq_lt,
          lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)]
        simpa only [g, Pi.one_apply, one_mul, eHardyOp_def] using
          C.setLIntegral_lt_mul_eq measurable_one hf'_m (ρ x)
      rw [hr, hux]
    rw [lintegral_congr_ae h1]
    exact C.lintegral_radial_mul_eq (hE_m.pow_const q) hu'_m
  have hG_le : ∫⁻ r in Ioi (0 : ℝ), g r ^ p * ω r ≤ ∫⁻ x, f x ^ p * v x ∂μ := by
    calc ∫⁻ r in Ioi (0 : ℝ), g r ^ p * ω r
        ≤ ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, (f' x ^ p * v' x) * C.jacobian r x ∂C.sphereMeasure r :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hslice_le)
      _ = ∫⁻ x, f' x ^ p * v' x ∂μ := (C.lintegral_eq_polar ((hf'_m.pow_const p).mul hv'_m)).symm
      _ = ∫⁻ x, f x ^ p * v x ∂μ := hRHS_eq.symm
  rw [hH_eq, ← hB_eq]
  exact (lintegral_eHardyOp_rpow_mul_le hp hpq hh_m hω_m hg_m (hB_eq.symm ▸ hB) hg_fin).trans
    (by gcongr)

private lemma bradley_nec_bounded (C : PolarCore μ ρ) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {K : ℝ≥0∞}
    (hK : ∀ (f : X → ℝ≥0∞) (E : Set X), Measurable f → MeasurableSet E → μ E < ⊤ →
      (∃ M : ℝ≥0, ∀ x, f x ≤ M) → (∀ x, x ∉ E → f x = 0) →
      (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
        K * (∫⁻ x, f x ^ p * v x ∂μ) ^ (1 / p)) :
    radialHardyBradleyConst μ ρ p q u v ≤ K := by
  have : SigmaFinite μ := C.sigmaFinite
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  have h1p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  let v' := hv.mk v; have hv'_m := hv.measurable_mk
  let σ' : X → ℝ≥0∞ := fun x ↦ v' x ^ (-(1 / (p - 1)))
  have hσ'_m : Measurable σ' := hv'_m.pow_const _
  let A : ℕ → Set X := fun n ↦ ⋃ k ∈ Iic n, spanningSets μ k
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    MeasurableSet.biUnion (to_countable _) fun _ _ ↦ measurableSet_spanningSets μ _
  have hAlt (n : ℕ) : μ (A n) < ⊤ :=
    measure_biUnion_lt_top (finite_le_nat n) fun k _ ↦ measure_spanningSets_lt_top μ k
  have hAmono : Monotone A := fun _ _ hab ↦ biUnion_subset_biUnion_left (Iic_subset_Iic.mpr hab)
  have hAuniv : ⋃ n : ℕ, A n = univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨k, mem_biUnion (mem_Iic.mpr (le_refl k)) hk⟩
  rw [radialHardyBradleyConst_le_iff]; intro t ht
  have hlow (f : X → ℝ≥0∞) (hf_lt : ∫⁻ s in {s : X | ρ s < t}, f s ∂μ < ⊤) :
      (∫⁻ s in {s : X | ρ s < t}, f s ∂μ) * (∫⁻ r in {r : X | t < ρ r}, u r ∂μ) ^ (1 / q) ≤
        (∫⁻ r, radialHardyOp μ ρ f r ^ q * u r ∂μ) ^ (1 / q) := by
    rw [one_div, ENNReal.le_rpow_inv_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq.le hf_lt.ne).ne]
    refine le_trans ?_ (setLIntegral_le_lintegral {r : X | t < ρ r} _)
    refine setLIntegral_mono_ae' (C.measurableSet_radius_gt t) (ae_of_all _ fun r hr ↦ ?_)
    gcongr; rw [radialHardyOp_def, C.setLIntegral_radius_le_eq_lt]
    exact lintegral_mono_set (show {s : X | ρ s < t} ⊆ {s : X | ρ s < ρ r} from
      fun _ (hs : ρ _ < t) ↦ show ρ _ < ρ r from lt_trans hs hr)
  rw [C.setLIntegral_radius_le_eq_lt, show ∫⁻ y in {y : X | ρ y < t}, (v y) ^ (-(1 / (p - 1))) ∂μ =
      ∫⁻ y in {y : X | ρ y < t}, σ' y ∂μ from
    lintegral_congr_ae ((ae_restrict_of_ae hv.ae_eq_mk).mono fun _ hy ↦ by
      dsimp only [σ', v']; rw [hy])]
  set Z : Set X := {y : X | ρ y < t} ∩ {y : X | v' y = 0}
  have hZ_m : MeasurableSet Z :=
    (C.measurableSet_radius_lt t).inter (hv'_m (measurableSet_singleton 0))
  by_cases hZ0 : μ Z = 0
  · let E : ℕ → Set X := fun n ↦
      {y : X | ρ y < t} ∩ {y : X | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ v' y) ∧ v' y ≤ ((n + 1 : ℕ) : ℝ≥0∞)} ∩
        A n
    have hE_m (n : ℕ) : MeasurableSet (E n) := ((C.measurableSet_radius_lt t).inter
      ((measurableSet_le measurable_const hv'_m).inter
        (measurableSet_le hv'_m measurable_const))).inter (hAm n)
    have hE_lt (n : ℕ) : μ (E n) < ⊤ := (measure_mono inter_subset_right).trans_lt (hAlt n)
    have hE_mono : Monotone E := fun _ _ hab _ ⟨⟨h1, h2, h3⟩, h4⟩ ↦
      ⟨⟨h1, le_trans (by gcongr) h2, h3.trans (by gcongr)⟩, hAmono hab h4⟩
    have hsup : ⨆ n : ℕ, ∫⁻ s in E n, σ' s ∂μ = ∫⁻ s in {s : X | ρ s < t}, σ' s ∂μ := by
      calc ⨆ n : ℕ, ∫⁻ s in E n, σ' s ∂μ
          = ⨆ n : ℕ, ∫⁻ s in {s : X | ρ s < t}, (E n).indicator σ' s ∂μ := by
            congr 1; ext n; rw [lintegral_indicator (hE_m n), Measure.restrict_restrict (hE_m n),
              inter_eq_left.mpr (inter_subset_left.trans inter_subset_left)]
        _ = ∫⁻ s in {s : X | ρ s < t}, ⨆ n : ℕ, (E n).indicator σ' s ∂μ := (lintegral_iSup
              (fun n ↦ hσ'_m.indicator (hE_m n)) (fun _ _ h _ ↦
                indicator_le_indicator_of_subset (hE_mono h) (fun _ ↦ bot_le) _)).symm
        _ = ∫⁻ s in {s : X | ρ s < t}, σ' s ∂μ := lintegral_congr_ae <| by
            have hZae : ∀ᵐ s ∂μ.restrict {s : X | ρ s < t}, v' s ≠ 0 := by
              rw [ae_iff, Measure.restrict_apply' (C.measurableSet_radius_lt t)]
              simpa [inter_comm] using hZ0
            filter_upwards [hZae, ae_restrict_mem (C.measurableSet_radius_lt t)] with s hs0 hsLt
            rcases eq_or_ne (v' s) ⊤ with htop | htop
            · simp [show σ' s = 0 by
                simp only [σ', htop]
                rw [ENNReal.top_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp1))]]
            · obtain ⟨n₁, hn₁⟩ := ENNReal.exists_nat_gt htop
              obtain ⟨n₂, hn₂⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hs0)
              obtain ⟨n₃, hn₃⟩ := mem_iUnion.mp (hAuniv ▸ mem_univ s)
              refine le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ _)
                (le_iSup_of_le (max (max n₁ n₂) n₃) ?_)
              have h_lo : (((max (max n₁ n₂) n₃ + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ v' s :=
                ENNReal.inv_le_iff_inv_le.mpr (hn₂.le.trans (Nat.cast_le.mpr
                  ((le_max_right _ _ |>.trans (le_max_left _ _)).trans (Nat.le_succ _))))
              have h_hi : v' s ≤ ((max (max n₁ n₂) n₃ + 1 : ℕ) : ℝ≥0∞) :=
                hn₁.le.trans (Nat.cast_le.mpr
                  ((le_max_left _ _ |>.trans (le_max_left _ _)).trans (Nat.le_succ _)))
              have hmem : s ∈ E (max (max n₁ n₂) n₃) :=
                ⟨⟨hsLt, h_lo, h_hi⟩, hAmono (le_max_right _ _) hn₃⟩
              rw [indicator_of_mem hmem]
    rw [← hsup, ENNReal.iSup_rpow_of_pos h1p, ENNReal.mul_iSup]; refine iSup_le fun n ↦ ?_
    let f := (E n).indicator σ'; set I := ∫⁻ s in E n, σ' s ∂μ
    have hI_eq : ∫⁻ s in {s : X | ρ s < t}, f s ∂μ = I := by
      rw [lintegral_indicator (hE_m n), Measure.restrict_restrict (hE_m n),
        inter_eq_left.mpr (inter_subset_left.trans inter_subset_left)]
    have hM_bd : ∃ M : ℝ≥0, ∀ x, f x ≤ M := by
      let M : ℝ≥0 := ⟨(n + 1 : ℝ) ^ (1 / (p - 1)), Real.rpow_nonneg (by positivity) _⟩
      refine ⟨M, fun x ↦ ?_⟩
      by_cases hx : x ∈ E n
      · simp only [f, indicator_of_mem hx, σ', ENNReal.rpow_neg, ← ENNReal.inv_rpow]
        calc (v' x)⁻¹ ^ (1 / (p - 1)) ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / (p - 1)) :=
              ENNReal.rpow_le_rpow (by simpa using ENNReal.inv_le_inv.mpr hx.1.2.1)
                (one_div_pos.mpr hp1).le
          _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (1 / (p - 1))) := by
              rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity)]
          _ = M := by
              rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
      · simp [f, indicator_of_notMem hx]
    have hI_lt : I < ⊤ := by
      obtain ⟨M, hM⟩ := hM_bd
      calc I = ∫⁻ s in E n, f s ∂μ :=
            setLIntegral_congr_fun (hE_m n) fun _ hs ↦ (indicator_of_mem hs _).symm
        _ ≤ ∫⁻ _ in E n, M ∂μ := setLIntegral_mono_ae' (hE_m n) (ae_of_all _ fun x _ ↦ hM x)
        _ = M * μ (E n) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (hE_lt n)
    have hRHS_eq : ∫⁻ s, f s ^ p * v s ∂μ = I :=
      calc ∫⁻ s, f s ^ p * v s ∂μ = ∫⁻ s, f s ^ p * v' s ∂μ :=
            lintegral_congr_ae (hv.ae_eq_mk.mono fun _ hs ↦ by dsimp only; rw [hs])
        _ = ∫⁻ s, (E n).indicator σ' s ∂μ := lintegral_congr fun s ↦ by
            by_cases hs : s ∈ E n
            · have h0 :=
                (lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) hs.1.2.1).ne'
              have ht' := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hs.1.2.2
              simp only [f, indicator_of_mem hs, σ']
              rw [← ENNReal.rpow_mul]; nth_rw 2 [← ENNReal.rpow_one (v' s)]
              rw [← ENNReal.rpow_add _ _ h0 ht']; congr 1; field_simp [hp1.ne']; ring
            · simp [f, indicator_of_notMem hs, ENNReal.zero_rpow_of_pos hp0]
        _ = I := lintegral_indicator (hE_m n) σ'
    have hbd := (hI_eq ▸ hlow f (hI_eq ▸ hI_lt)).trans
      ((hK f (E n) (hσ'_m.indicator (hE_m n)) (hE_m n) (hE_lt n) hM_bd
        fun _ hx ↦ indicator_of_notMem hx _).trans_eq (by rw [hRHS_eq]))
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [hI0, ENNReal.zero_rpow_of_pos h1p, mul_zero]; exact bot_le
    · nth_rw 1 [show I = I ^ (1 - 1 / p) * I ^ (1 / p) by
        rw [← ENNReal.rpow_add _ _ hI0 hI_lt.ne, sub_add_cancel, ENNReal.rpow_one]] at hbd
      exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_lt.ne).ne'
        (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le hI_lt.ne).ne).mp
        (by rwa [mul_right_comm, mul_comm (I ^ (1 - 1 / p))] at hbd)
  · have hex : ∃ n : ℕ, 0 < μ (Z ∩ A n) := by
      by_contra hnone; push Not at hnone
      have hU : Z = ⋃ n : ℕ, Z ∩ A n := by rw [← inter_iUnion, hAuniv, inter_univ]
      exact hZ0 (hU ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hnone n))
    obtain ⟨n, hn_pos⟩ := hex; let En := Z ∩ A n
    have hEn_m : MeasurableSet En := hZ_m.inter (hAm n)
    have hEn_lt : μ En < ⊤ := (measure_mono inter_subset_right).trans_lt (hAlt n)
    let f : X → ℝ≥0∞ := En.indicator 1
    have hRHS0 : ∫⁻ s, f s ^ p * v s ∂μ = 0 := by
      have hz : ∀ᵐ s ∂μ, f s ^ p * v s = 0 := hv.ae_eq_mk.mono fun s hs ↦ by
        rw [show v s = v' s from hs]; by_cases hm : s ∈ En
        · rw [show v' s = 0 from hm.1.2, mul_zero]
        · simp [f, indicator_of_notMem hm, ENNReal.zero_rpow_of_pos hp0]
      rw [lintegral_congr_ae hz, lintegral_zero]
    have hvol_eq : ∫⁻ s in {s : X | ρ s < t}, f s ∂μ = μ En := by
      rw [lintegral_indicator hEn_m, Measure.restrict_restrict hEn_m,
        inter_eq_left.mpr (inter_subset_left.trans inter_subset_left),
        show (1 : X → ℝ≥0∞) = fun _ ↦ 1 from rfl, setLIntegral_const, one_mul]
    have hbd := (hvol_eq ▸ hlow f (hvol_eq ▸ hEn_lt)).trans
      (hK f En (measurable_one.indicator hEn_m) hEn_m hEn_lt ⟨1, fun x ↦ by
        by_cases hx : x ∈ En <;> simp [f, hx]⟩ fun _ hx ↦ indicator_of_notMem hx _)
    rw [hRHS0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0), mul_zero] at hbd
    rw [(mul_eq_zero.mp (le_antisymm hbd bot_le)).resolve_left hn_pos.ne', zero_mul]; exact bot_le

private lemma enorm_setIntegral_toReal_eq {𝕜 : Type*} [RCLike 𝕜] {f : X → ℝ≥0∞} {E s : Set X}
    (hf : Measurable f) (hEm : MeasurableSet E) (hElt : μ E < ⊤)
    (hM : ∃ M : ℝ≥0, ∀ x, f x ≤ M) (hsupp : ∀ x, x ∉ E → f x = 0) :
    ‖∫ z in s, (f z).toReal • (1 : 𝕜) ∂μ‖ₑ = ∫⁻ z in s, f z ∂μ := by
  obtain ⟨M, hM⟩ := hM
  have hint : Integrable (fun z ↦ (f z).toReal) (μ.restrict s) := by
    have hE_lt_s : (μ.restrict s) E < ⊤ := (Measure.restrict_le_self E).trans_lt hElt
    have h0 : IntegrableOn (fun z ↦ (f z).toReal) E (μ.restrict s) :=
      IntegrableOn.of_bound hE_lt_s hf.ennreal_toReal.aestronglyMeasurable M
        (by filter_upwards with x
            rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact (ENNReal.toReal_mono ENNReal.coe_ne_top (hM x)).trans_eq
              (ENNReal.coe_toReal (r := M)))
    rw [← integrable_indicator_iff hEm] at h0
    exact h0.congr (ae_of_all _ fun x ↦ by by_cases hx : x ∈ E <;> simp [hx, hsupp x])
  rw [integral_smul_const, eNorm_smul, eNorm_one, mul_one, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_congr fun z ↦ ENNReal.ofReal_toReal (lt_of_le_of_lt (hM z) ENNReal.coe_lt_top).ne

omit [MeasurableSpace X] in
private lemma enorm_toReal_smul_one {𝕜 : Type*} [RCLike 𝕜] {f : X → ℝ≥0∞}
    (hM : ∃ M : ℝ≥0, ∀ x, f x ≤ M) (z : X) :
    ‖(f z).toReal • (1 : 𝕜)‖ₑ = f z := by
  obtain ⟨M, hM'⟩ := hM
  rw [eNorm_smul, eNorm_one, mul_one, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (lt_of_le_of_lt (hM' z) ENNReal.coe_lt_top).ne]

private lemma bradley_nec_rclike {𝕜 : Type*} [RCLike 𝕜] (C : PolarCore μ ρ) {p q : ℝ}
    (hp : 1 < p) (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {K : ℝ≥0∞}
    (hK : ∀ f : X → 𝕜, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ z ≤ ρ x}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        K * (∫⁻ x, ‖f x‖ₑ ^ p * v x ∂μ) ^ (1 / p)) :
    radialHardyBradleyConst μ ρ p q u v ≤ K := by
  refine bradley_nec_bounded C hp hq hv fun f E hf hEm hElt hM hsupp ↦ ?_
  let g : X → 𝕜 := fun z ↦ (f z).toReal • (1 : 𝕜)
  have hg_m : Measurable g := hf.ennreal_toReal.smul measurable_const
  have hgn (z : X) : ‖g z‖ₑ = f z := enorm_toReal_smul_one hM z
  have he (x : X) : ‖∫ z in {z : X | ρ z ≤ ρ x}, g z ∂μ‖ₑ = radialHardyOp μ ρ f x := by
    rw [radialHardyOp_def]; exact enorm_setIntegral_toReal_eq hf hEm hElt hM hsupp
  simpa only [he, hgn] using hK g hg_m

/-- Forward Bradley (`1 < p ≤ q < ∞`) radial Hardy sufficiency for `radialHardyOp`. -/
theorem lintegral_radialHardyOp_rpow_mul_le_of_one_lt (P : RadialPolarDecomposition μ ρ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) {u v f : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hf : AEMeasurable f μ)
    (hB : radialHardyBradleyConst μ ρ p q u v < ⊤) (hf_fin : ∫⁻ x, f x ^ p * v x ∂μ < ⊤) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        radialHardyBradleyConst μ ρ p q u v * (∫⁻ x, f x ^ p * v x ∂μ) ^ (1 / p) :=
  bradley_suff P.toPolarCore hp hpq hu hv hf hB hf_fin

/-- Forward Bradley (`1 < p`, `0 < q`) necessity from `radialHardyOp` bounds on measurable
`f : X → ℝ≥0∞`. -/
theorem radialHardyBradleyConst_le_of_radialHardyOp_bound (P : RadialPolarDecomposition μ ρ)
    {p q : ℝ} (hp : 1 < p) (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, f x ^ p * v x ∂μ) ^ (1 / p)) :
    radialHardyBradleyConst μ ρ p q u v ≤ C :=
  bradley_nec_bounded P.toPolarCore hp hq hv fun f _ hf _ _ _ _ ↦ hC f hf

/-- Forward Bradley (`1 < p`, `0 < q`) necessity from complex measurable `f : X → ℂ`. -/
theorem radialHardyBradleyConst_le_of_complex_bound (P : RadialPolarDecomposition μ ρ)
    {p q : ℝ} (hp : 1 < p) (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ z ≤ ρ x}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, ‖f x‖ₑ ^ p * v x ∂μ) ^ (1 / p)) :
    radialHardyBradleyConst μ ρ p q u v ≤ C :=
  bradley_nec_rclike (𝕜 := ℂ) P.toPolarCore hp hq hv hC

/-- Forward Bradley (`1 < p`, `0 < q`) necessity from real measurable `f : X → ℝ` via
`radialBochnerHardyOp`. -/
theorem radialHardyBradleyConst_le_of_real_bound (P : RadialPolarDecomposition μ ρ)
    {p q : ℝ} (hp : 1 < p) (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℝ, Measurable f →
      (∫⁻ x, ‖radialBochnerHardyOp μ ρ f x‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, ‖f x‖ₑ ^ p * v x ∂μ) ^ (1 / p)) :
    radialHardyBradleyConst μ ρ p q u v ≤ C :=
  bradley_nec_rclike (𝕜 := ℝ) P.toPolarCore hp hq hv fun f hf ↦ by
    simpa only [radialBochnerHardyOp_def] using hC f hf

/-- Exact Bradley (`1 < p ≤ q < ∞`) characterization for `radialHardyOp`. -/
theorem exists_radialHardyOp_bound_iff_of_one_lt (P : RadialPolarDecomposition μ ρ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) {u v : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℝ≥0∞, AEMeasurable f μ →
      (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, f x ^ p * v x ∂μ) ^ (1 / p)) ↔
      radialHardyBradleyConst μ ρ p q u v < ⊤ := by
  have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦ (radialHardyBradleyConst_le_of_radialHardyOp_bound P hp hq0 hv
      fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop, fun hB ↦ ?_⟩
  refine ⟨max (ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
      radialHardyBradleyConst μ ρ p q u v) 1,
    max_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB) ENNReal.one_lt_top, fun f hf ↦ ?_⟩
  rcases eq_or_ne (∫⁻ x, f x ^ p * v x ∂μ) ⊤ with hf_top | hf_fin
  · rw [hf_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0),
      ENNReal.mul_top (pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))]
    exact le_top
  · exact (lintegral_radialHardyOp_rpow_mul_le_of_one_lt P hp hpq hu hv hf hB hf_fin.lt_top).trans
      (mul_le_mul_left (le_max_left _ _) _)

/-- Exact Bradley (`1 < p ≤ q < ∞`) characterization for complex measurable functions
`f : X → ℂ`. -/
theorem exists_complex_radialHardy_bound_iff_of_one_lt (P : RadialPolarDecomposition μ ρ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) {u v : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ z ≤ ρ x}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, ‖f x‖ₑ ^ p * v x ∂μ) ^ (1 / p)) ↔
      radialHardyBradleyConst μ ρ p q u v < ⊤ := by
  have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (radialHardyBradleyConst_le_of_complex_bound P hp hq0 hv hC).trans_lt hCtop, fun hB ↦ ?_⟩
  obtain ⟨C, hCtop, hC⟩ := (exists_radialHardyOp_bound_iff_of_one_lt P hp hpq hu hv).mpr hB
  refine ⟨C, hCtop, fun f hf ↦ le_trans ?_ (hC (fun x ↦ ‖f x‖ₑ) hf.eNorm.aemeasurable)⟩
  gcongr with x; rw [radialHardyOp_def]; exact eNorm_integral_le_lintegral_eNorm _

/-- Conjugate Bradley (`1 < p ≤ q < ∞`) radial Hardy sufficiency for `radialConjHardyOp`. -/
theorem lintegral_radialConjHardyOp_rpow_mul_le_of_one_lt (P : RadialPolarDecomposition μ ρ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) {u v f : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hf : AEMeasurable f μ)
    (hB : radialConjHardyBradleyConst μ ρ p q u v < ⊤) (hf_fin : ∫⁻ x, f x ^ p * v x ∂μ < ⊤) :
    (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        radialConjHardyBradleyConst μ ρ p q u v * (∫⁻ x, f x ^ p * v x ∂μ) ^ (1 / p) := by
  rw [lintegral_radialConjHardyOp_eq_inv P, radialConjHardyBradleyConst_eq_inv P]
  exact bradley_suff P.invPolarCore hp hpq hu hv hf
    (by rwa [← radialConjHardyBradleyConst_eq_inv P]) hf_fin

/-- Conjugate Bradley (`1 < p`, `0 < q`) necessity from `radialConjHardyOp` bounds on
measurable `f : X → ℝ≥0∞`. -/
theorem radialConjHardyBradleyConst_le_of_radialConjHardyOp_bound
    (P : RadialPolarDecomposition μ ρ) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, f x ^ p * v x ∂μ) ^ (1 / p)) :
    radialConjHardyBradleyConst μ ρ p q u v ≤ C := by
  rw [radialConjHardyBradleyConst_eq_inv P]
  refine bradley_nec_bounded P.invPolarCore hp hq hv fun f _ hf _ _ _ _ ↦ ?_
  rw [← lintegral_radialConjHardyOp_eq_inv P]; exact hC f hf

/-- Conjugate Bradley (`1 < p`, `0 < q`) necessity from complex measurable `f : X → ℂ`. -/
theorem radialConjHardyBradleyConst_le_of_complex_bound_of_one_lt
    (P : RadialPolarDecomposition μ ρ) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ x < ρ z}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, ‖f x‖ₑ ^ p * v x ∂μ) ^ (1 / p)) :
    radialConjHardyBradleyConst μ ρ p q u v ≤ C := by
  rw [radialConjHardyBradleyConst_eq_inv P]
  refine bradley_nec_bounded P.invPolarCore hp hq hv fun f E hf hEm hElt hM hsupp ↦ ?_
  let g : X → ℂ := fun z ↦ (f z).toReal • (1 : ℂ)
  have hg_m : Measurable g := hf.ennreal_toReal.smul measurable_const
  have hgn (z : X) : ‖g z‖ₑ = f z := enorm_toReal_smul_one hM z
  have he (x : X) : ‖∫ z in {z : X | ρ x < ρ z}, g z ∂μ‖ₑ = radialConjHardyOp μ ρ f x := by
    rw [radialConjHardyOp_def]; exact enorm_setIntegral_toReal_eq hf hEm hElt hM hsupp
  rw [← lintegral_radialConjHardyOp_eq_inv P]; simpa only [he, hgn] using hC g hg_m

/-- Exact conjugate Bradley (`1 < p ≤ q < ∞`) characterization for `radialConjHardyOp`. -/
theorem exists_radialConjHardyOp_bound_iff_of_one_lt (P : RadialPolarDecomposition μ ρ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) {u v : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℝ≥0∞, AEMeasurable f μ →
      (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, f x ^ p * v x ∂μ) ^ (1 / p)) ↔
      radialConjHardyBradleyConst μ ρ p q u v < ⊤ := by
  have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦ (radialConjHardyBradleyConst_le_of_radialConjHardyOp_bound P hp
      hq0 hv fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop, fun hB ↦ ?_⟩
  refine ⟨max (ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
      radialConjHardyBradleyConst μ ρ p q u v) 1,
    max_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB) ENNReal.one_lt_top, fun f hf ↦ ?_⟩
  rcases eq_or_ne (∫⁻ x, f x ^ p * v x ∂μ) ⊤ with hf_top | hf_fin
  · rw [hf_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0),
      ENNReal.mul_top (pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))]
    exact le_top
  · exact (lintegral_radialConjHardyOp_rpow_mul_le_of_one_lt P hp hpq hu hv hf hB
      hf_fin.lt_top).trans (mul_le_mul_left (le_max_left _ _) _)

/-- Exact conjugate Bradley (`1 < p ≤ q < ∞`) characterization for complex measurable functions
`f : X → ℂ`. -/
theorem exists_complex_radialConjHardy_bound_iff_of_one_lt (P : RadialPolarDecomposition μ ρ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) {u v : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ x < ρ z}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, ‖f x‖ₑ ^ p * v x ∂μ) ^ (1 / p)) ↔
      radialConjHardyBradleyConst μ ρ p q u v < ⊤ := by
  have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (radialConjHardyBradleyConst_le_of_complex_bound_of_one_lt P hp hq0 hv hC).trans_lt hCtop,
    fun hB ↦ ?_⟩
  obtain ⟨C, hCtop, hC⟩ := (exists_radialConjHardyOp_bound_iff_of_one_lt P hp hpq hu hv).mpr hB
  refine ⟨C, hCtop, fun f hf ↦ le_trans ?_ (hC (fun x ↦ ‖f x‖ₑ) hf.eNorm.aemeasurable)⟩
  gcongr with x; rw [radialConjHardyOp_def]; exact eNorm_integral_le_lintegral_eNorm _

end RadialBradley

end MeasureTheory
