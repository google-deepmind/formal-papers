module

public import PaperLib.MeasureTheory.Integral.PolarHardy.Basic

import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Radial Endpoint Two-Weight Hardy Theorem (`p = 1`, `1 ≤ q < ∞`)

Sharp forward and conjugate two-weight `(L^1(v), L^q(u))` Hardy characterizations on any measure
space `(X, μ, ρ)` admitting a radial polar decomposition `P : RadialPolarDecomposition μ ρ`:

- Sharp forward sufficiency (`lintegral_radialHardyOp_rpow_mul_le_of_pos_of_ne_top`,
  `lintegral_radialHardyOp_rpow_mul_le`, `lintegral_radialHardyOp_rpow_mul_le_of_ae_lt_top`,
  `lintegral_radialHardyOp_rpow_mul_le_of_eq_top_of_ae_pos`,
  `lintegral_radialHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top`).
- Counterexample `not_lintegral_radialHardyOp_rpow_mul_le_of_top_weight` showing that `A < ∞` and
  `v > 0` a.e. alone are insufficient when `v = ∞` on a set of positive measure.
- Necessity from integrable indicator functions, `ℝ≥0∞`, `ℂ`, and `ℝ` measurable bounds, plus
  exact boundedness characterizations and `IsLeast` best-constant theorems for both
  `radialHardyOp` and `radialConjHardyOp`.

## Main declarations

- Forward endpoint (`p = 1`): `MeasureTheory.lintegral_radialHardyOp_rpow_mul_le_of_pos_of_ne_top`,
  `MeasureTheory.lintegral_radialHardyOp_rpow_mul_le`,
  `MeasureTheory.lintegral_radialHardyOp_rpow_mul_le_of_ae_lt_top`,
  `MeasureTheory.lintegral_radialHardyOp_rpow_mul_le_of_eq_top_of_ae_pos`,
  `MeasureTheory.lintegral_radialHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top`,
  `MeasureTheory.not_lintegral_radialHardyOp_rpow_mul_le_of_top_weight`,
  `MeasureTheory.radialHardyEndpointConst_le_of_indicator_bound`,
  `MeasureTheory.radialHardyEndpointConst_le_of_radialHardyOp_bound`,
  `MeasureTheory.radialHardyEndpointConst_le_of_complex_bound`,
  `MeasureTheory.radialHardyEndpointConst_le_of_real_bound`,
  `MeasureTheory.exists_radialHardyOp_bound_iff`,
  `MeasureTheory.exists_complex_radialHardy_bound_iff`,
  `MeasureTheory.isLeast_radialHardyEndpointConst`,
  `MeasureTheory.isLeast_radialHardyEndpointConst_complex`,
  `MeasureTheory.isLeast_radialHardyEndpointConst_real`.
- Conjugate endpoint (`p = 1`):
  `MeasureTheory.lintegral_radialConjHardyOp_rpow_mul_le_of_pos_of_ne_top`,
  `MeasureTheory.lintegral_radialConjHardyOp_rpow_mul_le`,
  `MeasureTheory.lintegral_radialConjHardyOp_rpow_mul_le_of_ae_lt_top`,
  `MeasureTheory.lintegral_radialConjHardyOp_rpow_mul_le_of_eq_top_of_ae_pos`,
  `MeasureTheory.lintegral_radialConjHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top`,
  `MeasureTheory.radialConjHardyEndpointConst_le_of_indicator_bound`,
  `MeasureTheory.radialConjHardyEndpointConst_le_of_radialConjHardyOp_bound`,
  `MeasureTheory.radialConjHardyEndpointConst_le_of_complex_bound`,
  `MeasureTheory.exists_radialConjHardyOp_bound_iff`,
  `MeasureTheory.exists_complex_radialConjHardy_bound_iff`,
  `MeasureTheory.isLeast_radialConjHardyEndpointConst`,
  `MeasureTheory.isLeast_radialConjHardyEndpointConst_complex`.

## References

* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *Hardy inequalities on metric
  measure spaces, IV: The case $p=1$*, arXiv:2212.07236 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section
namespace MeasureTheory
open Filter Metric Set
open scoped ENNReal NNReal Topology

section RadialEndpoint
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}

private lemma exists_decreasing_rat_seq' (s : ℝ) :
    ∃ r : ℕ → ℚ, (∀ n, s < Rat.cast (r n)) ∧ Antitone r ∧
      ∀ n, Rat.cast (r n) < s + (n + 1 : ℝ)⁻¹ := by
  have hex0 : ∃ q : ℚ, s < (q : ℝ) ∧ (q : ℝ) < s + (0 + 1 : ℝ)⁻¹ :=
    exists_rat_btwn (lt_add_of_pos_right s (by positivity))
  have hstep (n : ℕ) (qp : ℚ) (hqp : s < (qp : ℝ)) :
      ∃ q : ℚ, q ≤ qp ∧ s < (q : ℝ) ∧ (q : ℝ) < s + (n + 1 + 1 : ℝ)⁻¹ := by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min hqp (lt_add_of_pos_right s (by positivity)) :
      s < min (qp : ℝ) (s + (n + 1 + 1 : ℝ)⁻¹))
    exact ⟨q, Rat.cast_le.mp (h2.le.trans (min_le_left _ _)), h1,
      h2.trans_le ((min_le_right _ _).trans_eq (by ring))⟩
  choose r0 hr0 using hex0; choose rstep hrstep using hstep
  let r : ℕ → ℚ := Nat.rec r0 fun n qp ↦ if h : s < (qp : ℝ) then rstep n qp h else qp
  have hr_gt (n : ℕ) : s < Rat.cast (r n) := by
    induction n with
    | zero => exact hr0.1
    | succ n ih =>
      dsimp only [r]; split_ifs with h
      · exact (hrstep n _ ih).2.1
      · exact absurd ih h
  have hr_lt (n : ℕ) : Rat.cast (r n) < s + (n + 1 : ℝ)⁻¹ := by
    induction n with
    | zero => simpa [r] using hr0.2
    | succ n _ =>
      have ih := hr_gt n; dsimp only [r]; split_ifs with h
      · simpa [Nat.cast_add, Nat.cast_one, add_assoc] using (hrstep n _ ih).2.2
      · exact absurd ih h
  exact ⟨r, hr_gt, antitone_nat_of_succ_le fun n ↦ by
    have ih := hr_gt n; change r (n + 1) ≤ r n; dsimp only [r]; split_ifs with h
    · exact (hrstep n _ ih).1
    · exact absurd ih h, hr_lt⟩

private lemma ae_lintegral_gt_le (C : PolarCore μ ρ) {q : ℝ} (hq : 0 < q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hA : radialHardyEndpointConst μ ρ q u v ≠ ⊤) :
    ∀ᵐ z ∂μ, v z < ⊤ →
      (∫⁻ y in {y : X | ρ z < ρ y}, u y ∂μ) ^ (1 / q) ≤
        radialHardyEndpointConst μ ρ q u v * v z := by
  have hrat : ∀ r : {r : ℚ // 0 < r}, ∀ᵐ z ∂μ, ρ z ≤ (r.val : ℝ) → v z < ⊤ →
      (∫⁻ y in {y : X | (r.val : ℝ) < ρ y}, u y ∂μ) ^ (1 / q) ≤
        radialHardyEndpointConst μ ρ q u v * v z := by
    intro ⟨r, hr⟩; set U := (∫⁻ y in {y : X | (r : ℝ) < ρ y}, u y ∂μ) ^ (1 / q)
    set S := essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | ρ y ≤ (r : ℝ)})
    have hUS : U * S ≤ radialHardyEndpointConst μ ρ q u v :=
      mul_le_radialHardyEndpointConst μ ρ (Rat.cast_pos.mpr hr)
    rcases eq_or_ne U 0 with hU0 | hU0
    · exact ae_of_all _ fun _ _ _ ↦ by simp [U, hU0]
    · have hStop : S < ⊤ := by
        by_contra hnot; rw [not_lt_top_iff] at hnot
        rw [hnot, ENNReal.mul_top hU0] at hUS; exact hA (top_unique hUS)
      have hae : ∀ᵐ z ∂μ.restrict {y : X | ρ y ≤ (r : ℝ)}, (v z)⁻¹ ≤ S := ENNReal.ae_le_essSup _
      rw [ae_restrict_iff' (C.measurableSet_radius_le _)] at hae
      filter_upwards [hae] with z hz hzr hvlt
      have hv0 : v z ≠ 0 := fun h0 ↦ hStop.not_ge (by simpa [h0] using hz hzr)
      calc U = (U * (v z)⁻¹) * v z := by rw [mul_assoc, ENNReal.inv_mul_cancel hv0 hvlt.ne, mul_one]
        _ ≤ (U * S) * v z := by gcongr; exact hz hzr
        _ ≤ radialHardyEndpointConst μ ρ q u v * v z := by gcongr
  rw [← ae_all_iff] at hrat
  filter_upwards [C.ae_radius_pos, hrat] with z hz0 hz_rat hvlt
  obtain ⟨r, hr_gt, hr_anti, hr_lt⟩ := exists_decreasing_rat_seq' (ρ z)
  rw [← C.iSup_setLIntegral_gt_rat_eq hu hr_gt (fun _ _ h ↦ Rat.cast_le.mpr (hr_anti h)) hr_lt,
    ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hq)]
  exact iSup_le fun n ↦ hz_rat ⟨r n, Rat.cast_pos.mp (hz0.trans (hr_gt n))⟩ (hr_gt n).le hvlt

private lemma minkowski_polar (C : PolarCore μ ρ) {q : ℝ} (hq : 1 ≤ q) {u f : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hf : AEMeasurable f μ) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      ∫⁻ z, f z * (∫⁻ x in {x : X | ρ z < ρ x}, u x ∂μ) ^ (1 / q) ∂μ := by
  have hq0 := zero_lt_one.trans_le hq; have : SigmaFinite μ := C.sigmaFinite
  have hRm : MeasurableSet {p : X × X | ρ p.2 < ρ p.1} :=
    measurableSet_lt (C.measurable_radius.comp measurable_snd)
      (C.measurable_radius.comp measurable_fst)
  have hMink := TauCeti.lintegral_mul_setLIntegral_rpow_le (ν := μ) (μ := μ)
    (R := fun x z ↦ ρ z < ρ x) (w := u) (g := f) hRm hu hf hq
  rw [one_div, ENNReal.rpow_inv_le_iff hq0, lintegral_congr (fun x ↦ by
    rw [mul_comm (radialHardyOp μ ρ f x ^ q), radialHardyOp_def, C.setLIntegral_radius_le_eq_lt])]
  refine hMink.trans_eq ?_
  congr 1
  exact lintegral_congr fun z ↦ by rw [lintegral_indicator (C.measurableSet_radius_gt _)]

private lemma endpoint_core (C : PolarCore μ ρ) {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hf : AEMeasurable f μ)
    (hA : radialHardyEndpointConst μ ρ q u v ≠ ⊤)
    (hok : ∀ᵐ z ∂μ, v z < ⊤ ∨ 0 < radialHardyEndpointConst μ ρ q u v) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ := by
  have : SigmaFinite μ := C.sigmaFinite; refine (minkowski_polar C hq hu hf).trans ?_
  have hae := ae_lintegral_gt_le C (zero_lt_one.trans_le hq) hu hA
  calc ∫⁻ z, f z * (∫⁻ x in {x : X | ρ z < ρ x}, u x ∂μ) ^ (1 / q) ∂μ
      ≤ ∫⁻ z, radialHardyEndpointConst μ ρ q u v * (f z * v z) ∂μ := by
        refine lintegral_mono_ae ?_; filter_upwards [hae, hok] with z hz hzok
        rcases eq_or_ne (f z) 0 with hf0 | hf0; · simp [hf0]
        rcases eq_or_ne (v z) ⊤ with hvt | hvt
        · rw [hvt, ENNReal.mul_top hf0,
            ENNReal.mul_top (hzok.resolve_left (by simp [hvt])).ne']
          exact le_top
        · calc f z * (∫⁻ x in {x : X | ρ z < ρ x}, u x ∂μ) ^ (1 / q)
              ≤ f z * (radialHardyEndpointConst μ ρ q u v * v z) := by
                gcongr; exact hz hvt.lt_top
            _ = radialHardyEndpointConst μ ρ q u v * (f z * v z) := by ring
    _ = radialHardyEndpointConst μ ρ q u v * ∫⁻ z, f z * v z ∂μ := lintegral_const_mul' _ _ hA

private lemma endpoint_fin (C : PolarCore μ ρ) {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hf : AEMeasurable f μ)
    (hA : radialHardyEndpointConst μ ρ q u v ≠ ⊤) (hf_fin : ∫⁻ x, f x * v x ∂μ < ⊤) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ := by
  rcases eq_or_ne (radialHardyEndpointConst μ ρ q u v) 0 with hA0 | hA0
  · refine (minkowski_polar C hq hu hf).trans ?_
    have hrat : ∀ r : {r : ℚ // 0 < r}, ∀ᵐ z ∂μ, ρ z ≤ (r.val : ℝ) →
        f z * (∫⁻ y in {y : X | (r.val : ℝ) < ρ y}, u y ∂μ) ^ (1 / q) = 0 := by
      intro ⟨r, hr⟩; set U := (∫⁻ y in {y : X | (r : ℝ) < ρ y}, u y ∂μ) ^ (1 / q)
      rcases eq_or_ne U 0 with hU0 | hU0
      · exact ae_of_all _ fun _ _ ↦ by simp [U, hU0]
      · have hS0 : essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | ρ y ≤ (r : ℝ)}) = 0 :=
          (mul_eq_zero.mp (le_antisymm ((mul_le_radialHardyEndpointConst μ ρ
            (Rat.cast_pos.mpr hr)).trans_eq hA0) bot_le)).resolve_left hU0
        have hv_top : ∀ᵐ z ∂μ.restrict {y : X | ρ y ≤ (r : ℝ)}, v z = ⊤ :=
          (ENNReal.essSup_eq_zero_iff.mp hS0).mono fun _ hz ↦ ENNReal.inv_eq_zero.mp hz
        have hv_eq : ∫⁻ z in {y : X | ρ y ≤ (r : ℝ)}, f z * v z ∂μ =
            ∫⁻ z in {y : X | ρ y ≤ (r : ℝ)}, f z * ⊤ ∂μ :=
          lintegral_congr_ae (hv_top.mono fun _ hz ↦ by dsimp only; rw [hz])
        have hfin_r : ∫⁻ z in {y : X | ρ y ≤ (r : ℝ)}, f z * ⊤ ∂μ < ⊤ :=
          hv_eq ▸ (setLIntegral_le_lintegral _ _).trans_lt hf_fin
        have hf_ae0 : ∀ᵐ x ∂μ.restrict {y : X | ρ y ≤ (r : ℝ)}, f x = 0 :=
          (ae_lt_top' ((hf.mono_measure Measure.restrict_le_self).mul_const ⊤)
            hfin_r.ne).mono fun _ hz ↦ by by_contra hfne; exact hz.ne (ENNReal.mul_top hfne)
        rw [ae_restrict_iff' (C.measurableSet_radius_le _)] at hf_ae0
        exact hf_ae0.mono fun _ hz hzr ↦ by rw [hz hzr, zero_mul]
    rw [← ae_all_iff] at hrat
    have hae0 : ∀ᵐ z ∂μ, f z * (∫⁻ y in {y : X | ρ z < ρ y}, u y ∂μ) ^ (1 / q) = 0 := by
      filter_upwards [C.ae_radius_pos, hrat] with z hz0 hz_rat
      obtain ⟨r, hr_gt, hr_anti, hr_lt⟩ := exists_decreasing_rat_seq' (ρ z)
      rw [← C.iSup_setLIntegral_gt_rat_eq hu hr_gt (fun _ _ h ↦ Rat.cast_le.mpr (hr_anti h)) hr_lt,
        ENNReal.iSup_rpow_of_pos (one_div_pos.mpr (zero_lt_one.trans_le hq)), ENNReal.mul_iSup]
      exact le_antisymm (iSup_le fun n ↦
        (hz_rat ⟨r n, Rat.cast_pos.mp (hz0.trans (hr_gt n))⟩ (hr_gt n).le).le) bot_le
    rw [lintegral_eq_zero_of_ae_eq_zero hae0]; exact bot_le
  · exact endpoint_core C hq hu hf hA (ae_of_all _ fun _ ↦ Or.inr (pos_iff_ne_zero.mpr hA0))

/-- Sharp forward radial endpoint (`p = 1`, `1 ≤ q < ∞`) Hardy sufficiency when `0 < A < ∞`,
without a.e. finiteness hypotheses on `v` or `∫ f * v`. -/
theorem lintegral_radialHardyOp_rpow_mul_le_of_pos_of_ne_top (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hf : AEMeasurable f μ)
    (hA0 : 0 < radialHardyEndpointConst μ ρ q u v) (hA : radialHardyEndpointConst μ ρ q u v ≠ ⊤) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ :=
  endpoint_core P.toPolarCore hq hu hf hA (ae_of_all _ fun _ ↦ Or.inr hA0)

/-- Sharp forward radial endpoint (`p = 1`, `1 ≤ q < ∞`) Hardy sufficiency under `A ≠ ⊤` and
`∫ f * v < ∞`. -/
theorem lintegral_radialHardyOp_rpow_mul_le (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hf : AEMeasurable f μ)
    (hA : radialHardyEndpointConst μ ρ q u v ≠ ⊤) (hf_fin : ∫⁻ x, f x * v x ∂μ < ⊤) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ :=
  endpoint_fin P.toPolarCore hq hu hf hA hf_fin

/-- Sharp forward radial endpoint (`p = 1`, `1 ≤ q < ∞`) Hardy sufficiency when `v < ⊤` a.e. and
`A ≠ ⊤`. -/
theorem lintegral_radialHardyOp_rpow_mul_le_of_ae_lt_top (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hf : AEMeasurable f μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) (hA : radialHardyEndpointConst μ ρ q u v ≠ ⊤) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ :=
  endpoint_core P.toPolarCore hq hu hf hA (hv_lt.mono fun _ ↦ Or.inl)

/-- Forward radial endpoint (`p = 1`) Hardy sufficiency when `A = ⊤` and `0 < v` a.e. -/
theorem lintegral_radialHardyOp_rpow_mul_le_of_eq_top_of_ae_pos
    {q : ℝ} (hq : 0 < q) {u v f : X → ℝ≥0∞} (hv : AEMeasurable v μ) (hf : AEMeasurable f μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hA : radialHardyEndpointConst μ ρ q u v = ⊤) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ := by
  rcases eq_or_ne (∫⁻ x, f x * v x ∂μ) 0 with h0 | hne0
  · have hf0 : ∀ᵐ x ∂μ, f x = 0 := by
      filter_upwards [(lintegral_eq_zero_iff' (hf.mul hv)).mp h0, hv_pos] with _ hx hpos
      exact (mul_eq_zero.mp hx).resolve_right hpos.ne'
    have hH0 (x : X) : radialHardyOp μ ρ f x = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae hf0)
    simp_rw [hH0, ENNReal.zero_rpow_of_pos hq, zero_mul, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)]
    exact bot_le
  · rw [hA, ENNReal.top_mul hne0]; exact le_top

/-- Sharp forward radial endpoint (`p = 1`, `1 ≤ q < ∞`) Hardy sufficiency when `0 < v < ⊤` a.e. -/
theorem lintegral_radialHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top
    (P : RadialPolarDecomposition μ ρ) {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hf : AEMeasurable f μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ := by
  rcases eq_or_ne (radialHardyEndpointConst μ ρ q u v) ⊤ with htop | hne
  · exact lintegral_radialHardyOp_rpow_mul_le_of_eq_top_of_ae_pos
      (zero_lt_one.trans_le hq) hv hf hv_pos htop
  · exact lintegral_radialHardyOp_rpow_mul_le_of_ae_lt_top P hq hu hf hv_lt hne

/-- Counterexample showing that `A ≠ ⊤` and `0 < v` a.e. alone are not sufficient when `v = ⊤`
on a set of positive measure (so `0 * ⊤ = 0` fails the bound). -/
theorem not_lintegral_radialHardyOp_rpow_mul_le_of_top_weight :
    ¬ (∀ (q : ℝ) (u v f : ℝ → ℝ≥0∞), 1 ≤ q →
      AEMeasurable u (volume.restrict (Ioi 0)) → AEMeasurable v (volume.restrict (Ioi 0)) →
      AEMeasurable f (volume.restrict (Ioi 0)) →
      (radialHardyEndpointConst (volume.restrict (Ioi 0)) id q u v ≠ ⊤ ∧
        ∀ᵐ x ∂volume.restrict (Ioi 0), 0 < v x) →
      (∫⁻ x in Ioi (0 : ℝ), radialHardyOp (volume.restrict (Ioi 0)) id f x ^ q * u x) ^ (1 / q) ≤
        radialHardyEndpointConst (volume.restrict (Ioi 0)) id q u v *
          ∫⁻ x in Ioi (0 : ℝ), f x * v x) := by
  intro hfalse; let μ := volume.restrict (Ioi (0 : ℝ))
  let u : ℝ → ℝ≥0∞ := (Ioo 1 2).indicator 1; let v : ℝ → ℝ≥0∞ := fun _ ↦ ⊤
  let f : ℝ → ℝ≥0∞ := (Ioo 0 1).indicator 1
  have hle := hfalse 1 u v f le_rfl (measurable_one.indicator measurableSet_Ioo).aemeasurable
    measurable_const.aemeasurable (measurable_one.indicator measurableSet_Ioo).aemeasurable
    ⟨by simp [v], ae_of_all _ fun _ ↦ ENNReal.zero_lt_top⟩
  have hLHS :
      1 ≤ (∫⁻ x in Ioi (0 : ℝ), radialHardyOp μ id f x ^ (1 : ℝ) * u x) ^ (1 / (1 : ℝ)) := by
    rw [div_one, ENNReal.rpow_one]
    refine le_trans ?_ (lintegral_mono_set (fun _ (hx : _ ∈ Ioo 1 2) ↦ zero_lt_one.trans hx.1))
    have h1 : ∀ t ∈ Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) ≤ radialHardyOp μ id f t ^ (1 : ℝ) * u t := by
      intro t ht
      have he : radialHardyOp μ id f t = 1 := by
        rw [radialHardyOp_def, show {z : ℝ | id z ≤ id t} = Iic t from rfl,
          Measure.restrict_restrict measurableSet_Iic, lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (show Ioo 0 1 ⊆ Iic t ∩ Ioi (0 : ℝ) from
            fun x hx ↦ ⟨hx.2.le.trans ht.1.le, hx.1⟩)]
        simp [Real.volume_Ioo]
      simp [he, u, indicator_of_mem ht]
    calc (1 : ℝ≥0∞) = ∫⁻ _ in Ioo (1 : ℝ) 2, 1 := by norm_num [Real.volume_Ioo]
      _ ≤ ∫⁻ t in Ioo (1 : ℝ) 2, radialHardyOp μ id f t ^ (1 : ℝ) * u t :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ h1)
  rw [radialHardyEndpointConst_top_right, zero_mul] at hle
  exact one_ne_zero (le_antisymm (hLHS.trans hle) bot_le)

private lemma mul_essSup_measure_le_of_subset_bound {S : Set X} {v : X → ℝ≥0∞} {I C : ℝ≥0∞}
    (hI_top_lt : ∀ τ : ℝ≥0∞,
      0 < τ → τ < essSup (fun y ↦ (v y)⁻¹) (μ.restrict S) → τ ≠ ⊤ → I * τ ≤ C) :
    I * essSup (fun y ↦ (v y)⁻¹) (μ.restrict S) ≤ C := by
  set E := essSup (fun y ↦ (v y)⁻¹) (μ.restrict S)
  rcases eq_or_ne I 0 with rfl | hI0; · simp
  rcases eq_or_ne E 0 with hE0 | hE0; · simp [E, hE0]
  by_contra hlt; rw [not_le] at hlt
  rcases eq_or_ne I ⊤ with rfl | hItop
  · let τ := min (E / 2) 1
    have hτ0 : 0 < τ := lt_min (ENNReal.div_pos hE0 (by norm_num)) one_pos
    have hτlt : τ < E := by
      rcases eq_or_ne E ⊤ with hEtop | hEtop
      · simp [τ, hEtop]
      · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hE0 hEtop)
    have hbad := hI_top_lt τ hτ0 hτlt (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    rw [ENNReal.top_mul hτ0.ne'] at hbad
    exact hlt.not_ge ((top_unique hbad).symm ▸ le_top)
  · obtain ⟨τ, hCτ, hτE⟩ := exists_between (ENNReal.div_lt_of_lt_mul' hlt)
    have hle := hI_top_lt τ (lt_of_le_of_lt bot_le hCτ) hτE hτE.ne_top
    have hgt : C < I * τ := by rw [mul_comm]; rwa [← ENNReal.div_lt_iff (Or.inl hI0) (Or.inl hItop)]
    exact hgt.not_ge hle

private lemma measure_necessity_core [SigmaFinite μ] {B : Set X} (hBm : MeasurableSet B)
    {v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {I C : ℝ≥0∞}
    (hbound : ∀ E : Set X, MeasurableSet E → E ⊆ B → 0 < μ E → μ E < ⊤ →
      ∫⁻ y in E, v y ∂μ < ⊤ → μ E * I ≤ C * ∫⁻ y in E, v y ∂μ) :
    I * essSup (fun y ↦ (v y)⁻¹) (μ.restrict B) ≤ C := by
  refine mul_essSup_measure_le_of_subset_bound fun τ hτ0 hτE hτtop ↦ ?_
  let v' := hv.mk v; have hv'_m := hv.measurable_mk
  rw [essSup_congr_ae ((ae_restrict_of_ae hv.ae_eq_mk).mono fun _ (hy : v _ = v' _) ↦
      congrArg Inv.inv hy), essSup_eq_sInf] at hτE
  have hSm : MeasurableSet {y | τ < (v' y)⁻¹} := measurableSet_lt measurable_const hv'_m.inv
  have hvol_pos : 0 < μ (B ∩ {y | τ < (v' y)⁻¹}) := by
    rw [pos_iff_ne_zero]; intro h0; apply hτE.not_ge (sInf_le ?_)
    rw [Set.mem_ofPred_eq, Measure.restrict_apply hSm, inter_comm]
    exact h0
  have hex : ∃ k : ℕ, 0 < μ (B ∩ {y | τ < (v' y)⁻¹} ∩ spanningSets μ k) := by
    by_contra hnone; push Not at hnone
    have hU : B ∩ {y | τ < (v' y)⁻¹} = ⋃ k : ℕ, (B ∩ {y | τ < (v' y)⁻¹} ∩ spanningSets μ k) := by
      rw [← inter_iUnion, iUnion_spanningSets μ, inter_univ]
    exact hvol_pos.ne' (hU ▸ measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hnone k))
  obtain ⟨k, hk_pos⟩ := hex; let E := B ∩ {y | τ < (v' y)⁻¹} ∩ spanningSets μ k
  have hEm : MeasurableSet E := (hBm.inter hSm).inter (measurableSet_spanningSets μ k)
  have hE_lt : μ E < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ k)
  have hint : ∫⁻ y in E, v y ∂μ ≤ τ⁻¹ * μ E := by
    rw [lintegral_congr_ae (ae_restrict_of_ae hv.ae_eq_mk)]
    calc ∫⁻ y in E, v' y ∂μ ≤ ∫⁻ _ in E, τ⁻¹ ∂μ := setLIntegral_mono_ae' hEm
          (ae_of_all _ fun _ hy ↦ (ENNReal.lt_inv_iff_lt_inv.mp hy.1.2).le)
      _ = τ⁻¹ * μ E := setLIntegral_const _ _
  have hle : I * μ E ≤ (τ⁻¹ * C) * μ E :=
    calc I * μ E = μ E * I := mul_comm _ _
      _ ≤ C * ∫⁻ y in E, v y ∂μ := hbound E hEm (fun _ hx ↦ hx.1.1) hk_pos hE_lt
            (hint.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hτ0) hE_lt))
      _ ≤ C * (τ⁻¹ * μ E) := mul_le_mul_right hint C
      _ = (τ⁻¹ * C) * μ E := by ring
  have hI_le : I ≤ τ⁻¹ * C := (ENNReal.mul_le_mul_iff_left hk_pos.ne' hE_lt.ne).mp hle
  calc I * τ ≤ (τ⁻¹ * C) * τ := by gcongr
    _ = C * (τ⁻¹ * τ) := by ring
    _ = C := by rw [ENNReal.inv_mul_cancel hτ0.ne' hτtop, mul_one]

private lemma endpoint_le_of_indicator_bound (C : PolarCore μ ρ)
    {q : ℝ} (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {K : ℝ≥0∞}
    (hK : ∀ E : Set X, MeasurableSet E → μ E < ⊤ → ∫⁻ x in E, v x ∂μ < ⊤ →
      (∫⁻ x, radialHardyOp μ ρ (E.indicator 1) x ^ q * u x ∂μ) ^ (1 / q) ≤
        K * ∫⁻ x, E.indicator 1 x * v x ∂μ) :
    radialHardyEndpointConst μ ρ q u v ≤ K := by
  have : SigmaFinite μ := C.sigmaFinite; rw [radialHardyEndpointConst_le_iff]; intro R _
  refine measure_necessity_core (C.measurableSet_radius_le R) hv
    fun E hEm hE_sub _ hvol_lt hint_lt ↦ ?_
  have htest := hK E hEm hvol_lt hint_lt
  have h1 (x : X) : E.indicator (1 : X → ℝ≥0∞) x * v x = E.indicator v x := by
    by_cases hx : x ∈ E <;> simp [hx]
  simp_rw [h1, lintegral_indicator hEm] at htest; refine le_trans ?_ htest
  rw [one_div, ENNReal.le_rpow_inv_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq.le hvol_lt.ne).ne]
  refine le_trans ?_ (setLIntegral_le_lintegral {x : X | R < ρ x} _)
  refine setLIntegral_mono_ae' (C.measurableSet_radius_gt R) (ae_of_all _ fun x hx ↦ ?_)
  have he : radialHardyOp μ ρ (E.indicator 1) x = μ E := by
    rw [radialHardyOp_def, lintegral_indicator hEm, Measure.restrict_restrict hEm,
      inter_eq_left.mpr (hE_sub.trans fun (y : X) (hy : ρ y ≤ R) ↦ le_trans hy hx.le),
      show (1 : X → ℝ≥0∞) = fun _ ↦ 1 from rfl, setLIntegral_const, one_mul]
  rw [he]

private lemma enorm_setIntegral_indicator_one_measure {𝕜 : Type*} [RCLike 𝕜] {E s : Set X}
    (hEm : MeasurableSet E) (hvol_lt : μ E < ⊤) :
    ‖∫ x in s, E.indicator (fun _ ↦ (1 : 𝕜)) x ∂μ‖ₑ =
      ∫⁻ x in s, E.indicator (1 : X → ℝ≥0∞) x ∂μ := by
  rw [setIntegral_indicator hEm, integral_const, eNorm_smul, Real.eNorm_eq_ofReal_abs,
    Measure.real_def, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_one, mul_one,
    Measure.restrict_apply_univ,
    ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono inter_subset_right) hvol_lt).ne,
    lintegral_indicator hEm, Measure.restrict_restrict hEm,
    show (1 : X → ℝ≥0∞) = fun _ ↦ 1 from rfl, setLIntegral_const, one_mul, inter_comm]

private lemma indicator_bound_of_rclike_bound {𝕜 : Type*} [RCLike 𝕜]
    {q : ℝ} {u v : X → ℝ≥0∞} {C : ℝ≥0∞}
    (reg : X → Set X) (op : (X → ℝ≥0∞) → X → ℝ≥0∞)
    (hop : ∀ f x, op f x = ∫⁻ z in reg x, f z ∂μ)
    (hC : ∀ f : X → 𝕜, Measurable f →
      (∫⁻ x, ‖∫ z in reg x, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤ C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ)
    {E : Set X} (hEm : MeasurableSet E) (hvol_lt : μ E < ⊤) :
    (∫⁻ x, op (E.indicator 1) x ^ q * u x ∂μ) ^ (1 / q) ≤
      C * ∫⁻ x, E.indicator 1 x * v x ∂μ := by
  let f : X → 𝕜 := E.indicator (fun _ ↦ (1 : 𝕜))
  have hnorm (x : X) : ‖f x‖ₑ = E.indicator (1 : X → ℝ≥0∞) x := by
    by_cases hx : x ∈ E <;> simp [f, hx]
  have he (x : X) : ‖∫ z in reg x, f z ∂μ‖ₑ = op (E.indicator 1) x := by
    simpa [f, hop] using enorm_setIntegral_indicator_one_measure (𝕜 := 𝕜) (s := reg x) hEm hvol_lt
  simpa only [he, hnorm] using hC f (measurable_const.indicator hEm)

/-- Forward radial endpoint (`p = 1`) necessity from integrable measurable indicators. -/
theorem radialHardyEndpointConst_le_of_indicator_bound (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ E : Set X, MeasurableSet E → μ E < ⊤ → ∫⁻ x in E, v x ∂μ < ⊤ →
      (∫⁻ x, radialHardyOp μ ρ (E.indicator 1) x ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, E.indicator 1 x * v x ∂μ) :
    radialHardyEndpointConst μ ρ q u v ≤ C :=
  endpoint_le_of_indicator_bound P.toPolarCore hq hv hC

/-- Forward radial endpoint (`p = 1`) necessity from `radialHardyOp` bounds on measurable
`f : X → ℝ≥0∞`. -/
theorem radialHardyEndpointConst_le_of_radialHardyOp_bound (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤ C * ∫⁻ x, f x * v x ∂μ) :
    radialHardyEndpointConst μ ρ q u v ≤ C :=
  radialHardyEndpointConst_le_of_indicator_bound P hq hv fun E hEm _ _ ↦
    hC (E.indicator 1) (measurable_one.indicator hEm)

/-- Forward radial endpoint (`p = 1`) necessity from complex measurable `f : X → ℂ`. -/
theorem radialHardyEndpointConst_le_of_complex_bound (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ z ≤ ρ x}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ) :
    radialHardyEndpointConst μ ρ q u v ≤ C :=
  radialHardyEndpointConst_le_of_indicator_bound P hq hv fun _ hEm hvol_lt _ ↦
    indicator_bound_of_rclike_bound (fun x ↦ {z : X | ρ z ≤ ρ x}) (radialHardyOp μ ρ)
      (radialHardyOp_def μ ρ) hC hEm hvol_lt

/-- Forward radial endpoint (`p = 1`) necessity from real measurable `f : X → ℝ` via
`radialBochnerHardyOp`. -/
theorem radialHardyEndpointConst_le_of_real_bound (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℝ, Measurable f →
      (∫⁻ x, ‖radialBochnerHardyOp μ ρ f x‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ) :
    radialHardyEndpointConst μ ρ q u v ≤ C :=
  radialHardyEndpointConst_le_of_indicator_bound P hq hv fun _ hEm hvol_lt _ ↦
    indicator_bound_of_rclike_bound (fun x ↦ {z : X | ρ z ≤ ρ x}) (radialHardyOp μ ρ)
      (radialHardyOp_def μ ρ) (fun f hf ↦ by
        simpa only [radialBochnerHardyOp_def] using hC f hf) hEm hvol_lt

/-- Exact boundedness characterization (`radialHardyOp`, `p = 1`, `1 ≤ q < ∞`) when `v < ⊤` a.e. -/
theorem exists_radialHardyOp_bound_iff (P : RadialPolarDecomposition μ ρ) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℝ≥0∞, AEMeasurable f μ →
      (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤ C * ∫⁻ x, f x * v x ∂μ) ↔
      radialHardyEndpointConst μ ρ q u v < ⊤ :=
  ⟨fun ⟨_, hCtop, hC⟩ ↦ (radialHardyEndpointConst_le_of_radialHardyOp_bound P
      (zero_lt_one.trans_le hq) hv fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop,
    fun hA ↦ ⟨radialHardyEndpointConst μ ρ q u v, hA, fun _ hf ↦
      lintegral_radialHardyOp_rpow_mul_le_of_ae_lt_top P hq hu hf hv_lt hA.ne⟩⟩

/-- Exact boundedness characterization (`f : X → ℂ`, `p = 1`, `1 ≤ q < ∞`) when `v < ⊤` a.e. -/
theorem exists_complex_radialHardy_bound_iff (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ z ≤ ρ x}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ) ↔
      radialHardyEndpointConst μ ρ q u v < ⊤ := by
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (radialHardyEndpointConst_le_of_complex_bound P (zero_lt_one.trans_le hq) hv hC).trans_lt
        hCtop,
    fun hA ↦ ⟨radialHardyEndpointConst μ ρ q u v, hA, fun f hf ↦ ?_⟩⟩
  refine le_trans ?_ (lintegral_radialHardyOp_rpow_mul_le_of_ae_lt_top P hq hu
    hf.eNorm.aemeasurable hv_lt hA.ne)
  have hq0 := zero_lt_one.trans_le hq
  gcongr with x; rw [radialHardyOp_def]; exact eNorm_integral_le_lintegral_eNorm _

/-- Best constant (`radialHardyOp`, `p = 1`, `1 ≤ q < ∞`): when `0 < v < ⊤` a.e.,
`radialHardyEndpointConst μ ρ q u v` is the least admissible constant. -/
theorem isLeast_radialHardyEndpointConst (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, radialHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤ C * ∫⁻ x, f x * v x ∂μ}
      (radialHardyEndpointConst μ ρ q u v) :=
  ⟨fun _ hf ↦ lintegral_radialHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top P hq hu hv
      hf.aemeasurable hv_pos hv_lt,
    fun _ hC ↦ radialHardyEndpointConst_le_of_radialHardyOp_bound P
      (zero_lt_one.trans_le hq) hv hC⟩

/-- Best constant (complex `f : X → ℂ`, `p = 1`, `1 ≤ q < ∞`): when `0 < v < ⊤` a.e.,
`radialHardyEndpointConst μ ρ q u v` is the least admissible constant. -/
theorem isLeast_radialHardyEndpointConst_complex (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ z ≤ ρ x}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ}
      (radialHardyEndpointConst μ ρ q u v) :=
  ⟨fun f hf ↦ by
    refine le_trans ?_ (lintegral_radialHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top P hq hu hv
      hf.eNorm.aemeasurable hv_pos hv_lt)
    have hq0 := zero_lt_one.trans_le hq
    gcongr with x; rw [radialHardyOp_def]; exact eNorm_integral_le_lintegral_eNorm _,
    fun _ hC ↦ radialHardyEndpointConst_le_of_complex_bound P (zero_lt_one.trans_le hq) hv hC⟩

/-- Best constant (real `f : X → ℝ`, `p = 1`, `1 ≤ q < ∞`): when `0 < v < ⊤` a.e.,
`radialHardyEndpointConst μ ρ q u v` is the least admissible constant for `radialBochnerHardyOp`. -/
theorem isLeast_radialHardyEndpointConst_real (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℝ, Measurable f →
      (∫⁻ x, ‖radialBochnerHardyOp μ ρ f x‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ}
      (radialHardyEndpointConst μ ρ q u v) :=
  ⟨fun f hf ↦ by
    refine le_trans ?_ (lintegral_radialHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top P hq hu hv
      hf.eNorm.aemeasurable hv_pos hv_lt)
    have hq0 := zero_lt_one.trans_le hq
    gcongr with x; exact enorm_radialBochnerHardyOp_le μ ρ,
    fun _ hC ↦ radialHardyEndpointConst_le_of_real_bound P (zero_lt_one.trans_le hq) hv hC⟩

/-- Sharp conjugate radial endpoint (`p = 1`, `1 ≤ q < ∞`) Hardy sufficiency when `0 < A^* < ∞`. -/
theorem lintegral_radialConjHardyOp_rpow_mul_le_of_pos_of_ne_top (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hf : AEMeasurable f μ)
    (hA0 : 0 < radialConjHardyEndpointConst μ ρ q u v)
    (hA : radialConjHardyEndpointConst μ ρ q u v ≠ ⊤) :
    (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialConjHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ := by
  rw [lintegral_radialConjHardyOp_eq_inv P, radialConjHardyEndpointConst_eq_inv P]
  exact endpoint_core P.invPolarCore hq hu hf (by rwa [← radialConjHardyEndpointConst_eq_inv P])
    (ae_of_all _ fun _ ↦ Or.inr (by rwa [← radialConjHardyEndpointConst_eq_inv P]))

/-- Sharp conjugate radial endpoint (`p = 1`, `1 ≤ q < ∞`) Hardy sufficiency under `A^* ≠ ⊤`
and `∫ f * v < ⊤`. -/
theorem lintegral_radialConjHardyOp_rpow_mul_le (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hf : AEMeasurable f μ)
    (hA : radialConjHardyEndpointConst μ ρ q u v ≠ ⊤) (hf_fin : ∫⁻ x, f x * v x ∂μ < ⊤) :
    (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialConjHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ := by
  rw [lintegral_radialConjHardyOp_eq_inv P, radialConjHardyEndpointConst_eq_inv P]
  exact endpoint_fin P.invPolarCore hq hu hf (by rwa [← radialConjHardyEndpointConst_eq_inv P])
    hf_fin

/-- Sharp conjugate radial endpoint (`p = 1`, `1 ≤ q < ∞`) Hardy sufficiency when `v < ⊤` a.e.
and `A^* ≠ ⊤`. -/
theorem lintegral_radialConjHardyOp_rpow_mul_le_of_ae_lt_top (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hf : AEMeasurable f μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) (hA : radialConjHardyEndpointConst μ ρ q u v ≠ ⊤) :
    (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialConjHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ := by
  rw [lintegral_radialConjHardyOp_eq_inv P, radialConjHardyEndpointConst_eq_inv P]
  exact endpoint_core P.invPolarCore hq hu hf (by rwa [← radialConjHardyEndpointConst_eq_inv P])
    (hv_lt.mono fun _ ↦ Or.inl)

/-- Conjugate radial endpoint (`p = 1`) Hardy sufficiency when `A^* = ⊤` and `0 < v` a.e. -/
theorem lintegral_radialConjHardyOp_rpow_mul_le_of_eq_top_of_ae_pos
    {q : ℝ} (hq : 0 < q) {u v f : X → ℝ≥0∞} (hv : AEMeasurable v μ) (hf : AEMeasurable f μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hA : radialConjHardyEndpointConst μ ρ q u v = ⊤) :
    (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialConjHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ := by
  rcases eq_or_ne (∫⁻ x, f x * v x ∂μ) 0 with h0 | hne0
  · have hf0 : ∀ᵐ x ∂μ, f x = 0 := by
      filter_upwards [(lintegral_eq_zero_iff' (hf.mul hv)).mp h0, hv_pos] with _ hx hpos
      exact (mul_eq_zero.mp hx).resolve_right hpos.ne'
    have hH0 (x : X) : radialConjHardyOp μ ρ f x = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae hf0)
    simp_rw [hH0, ENNReal.zero_rpow_of_pos hq, zero_mul, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)]
    exact bot_le
  · rw [hA, ENNReal.top_mul hne0]; exact le_top

/-- Sharp conjugate radial endpoint (`p = 1`, `1 ≤ q < ∞`) Hardy sufficiency when
`0 < v < ⊤` a.e. -/
theorem lintegral_radialConjHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top
    (P : RadialPolarDecomposition μ ρ) {q : ℝ} (hq : 1 ≤ q) {u v f : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hf : AEMeasurable f μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤
      radialConjHardyEndpointConst μ ρ q u v * ∫⁻ x, f x * v x ∂μ := by
  rcases eq_or_ne (radialConjHardyEndpointConst μ ρ q u v) ⊤ with htop | hne
  · exact lintegral_radialConjHardyOp_rpow_mul_le_of_eq_top_of_ae_pos
      (zero_lt_one.trans_le hq) hv hf hv_pos htop
  · exact lintegral_radialConjHardyOp_rpow_mul_le_of_ae_lt_top P hq hu hf hv_lt hne

/-- Conjugate radial endpoint (`p = 1`) necessity from integrable measurable indicators. -/
theorem radialConjHardyEndpointConst_le_of_indicator_bound (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ E : Set X, MeasurableSet E → μ E < ⊤ → ∫⁻ x in E, v x ∂μ < ⊤ →
      (∫⁻ x, radialConjHardyOp μ ρ (E.indicator 1) x ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, E.indicator 1 x * v x ∂μ) :
    radialConjHardyEndpointConst μ ρ q u v ≤ C := by
  rw [radialConjHardyEndpointConst_eq_inv P]
  refine endpoint_le_of_indicator_bound P.invPolarCore hq hv fun E hEm hvol hint ↦ ?_
  rw [← lintegral_radialConjHardyOp_eq_inv P]; exact hC E hEm hvol hint

/-- Conjugate radial endpoint (`p = 1`) necessity from `radialConjHardyOp` bounds on measurable
`f : X → ℝ≥0∞`. -/
theorem radialConjHardyEndpointConst_le_of_radialConjHardyOp_bound
    (P : RadialPolarDecomposition μ ρ) {q : ℝ} (hq : 0 < q) {u v : X → ℝ≥0∞}
    (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤ C * ∫⁻ x, f x * v x ∂μ) :
    radialConjHardyEndpointConst μ ρ q u v ≤ C :=
  radialConjHardyEndpointConst_le_of_indicator_bound P hq hv fun E hEm _ _ ↦
    hC (E.indicator 1) (measurable_one.indicator hEm)

/-- Conjugate radial endpoint (`p = 1`) necessity from complex measurable `f : X → ℂ`. -/
theorem radialConjHardyEndpointConst_le_of_complex_bound (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 0 < q) {u v : X → ℝ≥0∞} (hv : AEMeasurable v μ) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ x < ρ z}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ) :
    radialConjHardyEndpointConst μ ρ q u v ≤ C :=
  radialConjHardyEndpointConst_le_of_indicator_bound P hq hv fun _ hEm hvol_lt _ ↦
    indicator_bound_of_rclike_bound (fun x ↦ {z : X | ρ x < ρ z}) (radialConjHardyOp μ ρ)
      (radialConjHardyOp_def μ ρ) hC hEm hvol_lt

/-- Exact boundedness characterization (`radialConjHardyOp`, `p = 1`, `1 ≤ q < ∞`) when
`v < ⊤` a.e. -/
theorem exists_radialConjHardyOp_bound_iff (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℝ≥0∞, AEMeasurable f μ →
      (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤ C * ∫⁻ x, f x * v x ∂μ) ↔
      radialConjHardyEndpointConst μ ρ q u v < ⊤ :=
  ⟨fun ⟨_, hCtop, hC⟩ ↦ (radialConjHardyEndpointConst_le_of_radialConjHardyOp_bound P
      (zero_lt_one.trans_le hq) hv fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop,
    fun hA ↦ ⟨radialConjHardyEndpointConst μ ρ q u v, hA, fun _ hf ↦
      lintegral_radialConjHardyOp_rpow_mul_le_of_ae_lt_top P hq hu hf hv_lt hA.ne⟩⟩

/-- Exact conjugate boundedness characterization (`f : X → ℂ`, `p = 1`, `1 ≤ q < ∞`) when
`v < ⊤` a.e. -/
theorem exists_complex_radialConjHardy_bound_iff (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ x < ρ z}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ) ↔
      radialConjHardyEndpointConst μ ρ q u v < ⊤ := by
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (radialConjHardyEndpointConst_le_of_complex_bound P (zero_lt_one.trans_le hq) hv hC).trans_lt
        hCtop,
    fun hA ↦ ⟨radialConjHardyEndpointConst μ ρ q u v, hA, fun f hf ↦ ?_⟩⟩
  refine le_trans ?_ (lintegral_radialConjHardyOp_rpow_mul_le_of_ae_lt_top P hq hu
    hf.eNorm.aemeasurable hv_lt hA.ne)
  have hq0 := zero_lt_one.trans_le hq
  gcongr with x; rw [radialConjHardyOp_def]; exact eNorm_integral_le_lintegral_eNorm _

/-- Best constant (`radialConjHardyOp`, `p = 1`, `1 ≤ q < ∞`): when `0 < v < ⊤` a.e.,
`radialConjHardyEndpointConst μ ρ q u v` is the least admissible constant. -/
theorem isLeast_radialConjHardyEndpointConst (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ) ^ (1 / q) ≤ C * ∫⁻ x, f x * v x ∂μ}
      (radialConjHardyEndpointConst μ ρ q u v) :=
  ⟨fun _ hf ↦ lintegral_radialConjHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top P hq hu hv
      hf.aemeasurable hv_pos hv_lt,
    fun _ hC ↦ radialConjHardyEndpointConst_le_of_radialConjHardyOp_bound P
      (zero_lt_one.trans_le hq) hv hC⟩

/-- Best conjugate constant (complex `f : X → ℂ`, `p = 1`, `1 ≤ q < ∞`): when `0 < v < ⊤` a.e.,
`radialConjHardyEndpointConst μ ρ q u v` is the least admissible constant. -/
theorem isLeast_radialConjHardyEndpointConst_complex (P : RadialPolarDecomposition μ ρ)
    {q : ℝ} (hq : 1 ≤ q) {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in {z : X | ρ x < ρ z}, f z ∂μ‖ₑ ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ}
      (radialConjHardyEndpointConst μ ρ q u v) :=
  ⟨fun f hf ↦ by
    refine le_trans ?_ (lintegral_radialConjHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top P hq hu hv
      hf.eNorm.aemeasurable hv_pos hv_lt)
    have hq0 := zero_lt_one.trans_le hq
    gcongr with x; rw [radialConjHardyOp_def]; exact eNorm_integral_le_lintegral_eNorm _,
    fun _ hC ↦ radialConjHardyEndpointConst_le_of_complex_bound P (zero_lt_one.trans_le hq) hv hC⟩

end RadialEndpoint

end MeasureTheory
