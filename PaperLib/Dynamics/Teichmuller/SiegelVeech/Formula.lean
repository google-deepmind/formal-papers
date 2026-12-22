module

public import PaperLib.Dynamics.Teichmuller.SiegelVeech.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Dynamics.Teichmuller.SiegelVeech.RadonUniqueness
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Siegel–Veech Integration Formula, Ball-Count Averages, and Cusp Bounds

We prove the Siegel–Veech integration formula and thin-part cusp estimates for
$\mathrm{SL}_2(\mathbb{R})$-equivariant holonomy configurations:
1. Measurability of the extended Siegel–Veech transform (`Dynamics.measurable_siegelVeechENNReal`).
2. Existence and uniqueness of the Siegel–Veech constant (`Dynamics.existsUnique_siegelVeechConst`,
   `Dynamics.siegelVeechConst`), the nonnegative Borel formula
   (`Dynamics.lintegral_siegelVeechENNReal`), and the $L^1(\mathbb{R}^2)$ Bochner formula
   (`Dynamics.ae_summable_norm_of_integrable`, `Dynamics.integrable_siegelVeechTransform`,
   `Dynamics.integral_siegelVeechTransform`).
3. Quadratic mean ball count (`Dynamics.integral_holonomyBallCount`) and antipodal thin-part
   cusp bounds (`Dynamics.measure_exists_norm_le_of_antipodal`,
   `Dynamics.measure_holonomySystole_le_of_antipodal`).
4. Positive and negative `[Nontrivial]` witnesses for `Dynamics.IsEquivariantHolonomyConfig`
   (`Dynamics.exists_isEquivariantHolonomyConfig`,
   `Dynamics.exists_not_isEquivariantHolonomyConfig`).

## Main declarations

- `Dynamics.measurable_siegelVeechENNReal`, `Dynamics.existsUnique_siegelVeechConst`,
  `Dynamics.siegelVeechConst`, `Dynamics.siegelVeechConst_def`,
  `Dynamics.siegelVeechConst_nonneg`, `Dynamics.siegelVeechConst_unique`.
- `Dynamics.lintegral_siegelVeechENNReal`, `Dynamics.ae_summable_norm_of_integrable`,
  `Dynamics.integrable_siegelVeechTransform`, `Dynamics.integral_siegelVeechTransform`.
- `Dynamics.integral_holonomyBallCount`, `Dynamics.measure_exists_norm_le_of_antipodal`,
  `Dynamics.measure_holonomySystole_le_of_antipodal`.
- `Dynamics.exists_isEquivariantHolonomyConfig`,
  `Dynamics.exists_not_isEquivariantHolonomyConfig`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Dynamics

section SiegelVeechFormula

private lemma ne_neg_self_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : v ≠ -v :=
  fun h ↦ hv <| by
    ext i; have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp i) h
    change v.ofLp i = -v.ofLp i at hi; exact show v.ofLp i = 0 by linarith

private lemma tsum_iSup_monotone {α : Type*} [Countable α] {f : ℕ → α → ℝ≥0∞} (hf : Monotone f) :
    (∑' x, ⨆ n, f n x) = ⨆ n, ∑' x, f n x := by
  let _ : MeasurableSpace α := ⊤
  simp_rw [← lintegral_count]; exact lintegral_iSup (fun _ _ _ ↦ trivial) hf

private lemma siegelVeechENNReal_piecewise {Y : Type*} (S : Y → Set (EuclideanSpace ℝ (Fin 2)))
    (a : ℝ≥0∞) {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    siegelVeechENNReal S (SimpleFunc.piecewise B hB (SimpleFunc.const _ a) (SimpleFunc.const _ 0)) =
      fun y ↦ a * siegelVeechENNReal S (B.indicator 1) y := by
  funext y; rw [siegelVeechENNReal_def, siegelVeechENNReal_def, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun v ↦ by by_cases hv : v.val ∈ B <;> simp [hv]

private lemma siegelVeechENNReal_eq_iSup_eapprox {Y : Type*}
    {S : Y → Set (EuclideanSpace ℝ (Fin 2))} (hcount : ∀ y, (S y).Countable)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    siegelVeechENNReal S f = fun y ↦ ⨆ n, siegelVeechENNReal S (SimpleFunc.eapprox f n) y := by
  funext y; have : Countable (S y) := (hcount y).to_subtype
  simp_rw [siegelVeechENNReal_def]
  conv_lhs => arg 1; ext v; rw [← SimpleFunc.iSup_eapprox_apply hf v.val]
  exact tsum_iSup_monotone (fun _ _ hmn v ↦ SimpleFunc.monotone_eapprox f hmn v.val)

/-- Measurability of `Dynamics.siegelVeechENNReal` for Borel $f : \mathbb{R}^2 \to [0, \infty]$. -/
theorem measurable_siegelVeechENNReal {Y : Type*} [MeasurableSpace Y]
    [SMul (Matrix.SpecialLinearGroup (Fin 2) ℝ) Y] {S : Y → Set (EuclideanSpace ℝ (Fin 2))}
    {ν : Measure Y} (hS : IsEquivariantHolonomyConfig S ν) {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (siegelVeechENNReal S f) := by
  have hsf : ∀ φ : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ≥0∞,
      Measurable (siegelVeechENNReal S φ) := fun φ ↦ by
    induction φ using SimpleFunc.induction with
    | @const a B hB =>
      rw [siegelVeechENNReal_piecewise S a hB]; exact (hS.measurable_indicator hB).const_mul a
    | @add φ₁ φ₂ _ h₁ h₂ =>
      rw [show siegelVeechENNReal S (φ₁ + φ₂ : SimpleFunc _ _) =
        fun y ↦ siegelVeechENNReal S φ₁ y + siegelVeechENNReal S φ₂ y from
        funext (siegelVeechENNReal_add S φ₁ φ₂)]; exact h₁.add h₂
  rw [siegelVeechENNReal_eq_iSup_eapprox hS.countable hf]
  exact Measurable.iSup fun n ↦ hsf (SimpleFunc.eapprox f n)

private lemma siegelVeech_from_indicator {Y : Type*} [MeasurableSpace Y]
    [SMul (Matrix.SpecialLinearGroup (Fin 2) ℝ) Y] {S : Y → Set (EuclideanSpace ℝ (Fin 2))}
    {ν : Measure Y} (hS : IsEquivariantHolonomyConfig S ν) {c : ℝ} (hc : 0 ≤ c)
    (h_ind : ∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
      ∫⁻ y, siegelVeechENNReal S (B.indicator 1) y ∂ν = ENNReal.ofReal c * volume B) :
    (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable f →
      ∫⁻ y, siegelVeechENNReal S f y ∂ν = ENNReal.ofReal c * ∫⁻ v, f v ∂volume) ∧
    (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable f volume →
      (∀ᵐ y ∂ν, Summable (fun v : S y ↦ ‖f v.val‖)) ∧ Integrable (siegelVeechTransform S f) ν ∧
      ∫ y, siegelVeechTransform S f y ∂ν = c * ∫ v, f v ∂volume) := by
  have hsf : ∀ φ : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ≥0∞,
      ∫⁻ y, siegelVeechENNReal S φ y ∂ν = ENNReal.ofReal c * ∫⁻ v, φ v ∂volume := fun φ ↦ by
    induction φ using SimpleFunc.induction with
    | @const a B hB =>
      have hpw : ⇑(SimpleFunc.piecewise B hB (SimpleFunc.const _ a) (SimpleFunc.const _ 0)) =
          B.indicator (fun _ ↦ a) := by ext v; by_cases hv : v ∈ B <;> simp [hv]
      rw [siegelVeechENNReal_piecewise S a hB, lintegral_const_mul a (hS.measurable_indicator hB),
        h_ind B hB, hpw, lintegral_indicator hB, setLIntegral_const]; ring
    | @add φ₁ φ₂ _ h₁ h₂ =>
      have hcoe : (fun v ↦ (φ₁ + φ₂ : SimpleFunc _ _) v) = ⇑φ₁ + ⇑φ₂ := rfl
      rw [show siegelVeechENNReal S (φ₁ + φ₂ : SimpleFunc _ _) =
        fun y ↦ siegelVeechENNReal S φ₁ y + siegelVeechENNReal S φ₂ y from
        funext (siegelVeechENNReal_add S φ₁ φ₂),
        lintegral_add_left (measurable_siegelVeechENNReal hS φ₁.measurable), h₁, h₂, hcoe,
        Pi.add_def, lintegral_add_left φ₁.measurable, mul_add]
  have h_enn : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable f →
      ∫⁻ y, siegelVeechENNReal S f y ∂ν = ENNReal.ofReal c * ∫⁻ v, f v ∂volume := fun f hf ↦ by
    rw [siegelVeechENNReal_eq_iSup_eapprox hS.countable hf, lintegral_iSup
      (fun n ↦ measurable_siegelVeechENNReal hS (SimpleFunc.eapprox f n).measurable)
      (fun _ _ hmn _ ↦ by
        simp_rw [siegelVeechENNReal_def]
        exact tsum_le_tsum (fun v ↦ SimpleFunc.monotone_eapprox f hmn v.val))]
    simp_rw [hsf, ← ENNReal.mul_iSup]; congr 1
    rw [← lintegral_iSup (fun n ↦ (SimpleFunc.eapprox f n).measurable)
      (SimpleFunc.monotone_eapprox f)]
    exact lintegral_congr fun v ↦ SimpleFunc.iSup_eapprox_apply hf v
  refine ⟨h_enn, fun f hf ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := hf.1.mk f
  have hg_meas : Measurable g := hf.1.measurable_mk; have hfg_ae : f =ᵐ[volume] g := hf.1.ae_eq_mk
  let N : Set (EuclideanSpace ℝ (Fin 2)) := toMeasurable volume {v | f v ≠ g v}
  have hN_sv : ∫⁻ y, siegelVeechENNReal S (N.indicator 1) y ∂ν = 0 := by
    rw [h_ind N (measurableSet_toMeasurable _ _), measure_toMeasurable, ae_iff.mp hfg_ae, mul_zero]
  have hae_noN : ∀ᵐ y ∂ν, ∀ v : S y, f v.val = g v.val := by
    filter_upwards [(lintegral_eq_zero_iff (hS.measurable_indicator
      (measurableSet_toMeasurable _ _))).mp hN_sv] with y hy v
    rw [siegelVeechENNReal_def] at hy
    by_contra hne; exact zero_lt_one.not_ge (((indicator_of_mem (subset_toMeasurable volume
      {w | f w ≠ g w} hne) (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)).symm.trans_le
      (le_tsum (fun w : S y ↦ N.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) w.val) v)).trans_eq
      hy)
  have hg_int : Integrable g volume := hf.congr hfg_ae
  have hgnorm_meas : Measurable (fun v ↦ (‖g v‖₊ : ℝ≥0∞)) := hg_meas.nnNorm.coe_nnreal_ennreal
  have hae_sum_g : ∀ᵐ y ∂ν, Summable (fun v : S y ↦ ‖g v.val‖) := by
    filter_upwards [ae_lt_top (measurable_siegelVeechENNReal hS hgnorm_meas)
      (by rw [h_enn _ hgnorm_meas]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_int.2).ne)]
      with y hy
    rw [siegelVeechENNReal_def] at hy
    simpa [coe_nnNorm] using NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hy.ne)
  have hae_sum_f : ∀ᵐ y ∂ν, Summable (fun v : S y ↦ ‖f v.val‖) := by
    filter_upwards [hae_sum_g, hae_noN] with y hsum heq; exact hsum.congr fun v ↦ by rw [heq v]
  let gpos := fun v ↦ max (g v) 0; let gneg := fun v ↦ max (-g v) 0
  have h_part : ∀ (h : EuclideanSpace ℝ (Fin 2) → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
      Integrable h volume → Integrable (siegelVeechTransform S h) ν ∧
      ∫ y, siegelVeechTransform S h y ∂ν = c * ∫ v, h v ∂volume := fun h hh_meas hh_nn hh_int ↦ by
    let he : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (h v)
    have hhe_meas : Measurable he := ENNReal.measurable_ofReal.comp hh_meas
    have hy_lt : ∫⁻ y, siegelVeechENNReal S he y ∂ν < ⊤ := by
      rw [h_enn he hhe_meas]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((lintegral_mono fun v ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hh_nn v)]).trans_lt
          hh_int.2)
    have hae_he_lt := ae_lt_top (measurable_siegelVeechENNReal hS hhe_meas) hy_lt.ne
    have hae_toReal : (fun y ↦ (siegelVeechENNReal S he y).toReal) =ᵐ[ν]
        siegelVeechTransform S h := by
      filter_upwards [hae_he_lt] with y hy
      let hn : S y → ℝ≥0 := fun v ↦ ⟨h v.val, hh_nn v.val⟩
      have h_eq : (fun v : S y ↦ he v.val) = fun v ↦ (hn v : ℝ≥0∞) :=
        funext fun v ↦ ENNReal.ofReal_eq_coe_nnreal (hh_nn v.val)
      rw [siegelVeechENNReal_def, h_eq] at hy ⊢
      rw [← ENNReal.coe_tsum (ENNReal.tsum_coe_ne_top_iff_summable.mp hy.ne), ENNReal.coe_toReal,
        siegelVeechTransform_def]; exact NNReal.coe_tsum
    refine ⟨(integrable_toReal_of_lintegral_ne_top
      (measurable_siegelVeechENNReal hS hhe_meas).aemeasurable hy_lt.ne).congr hae_toReal, ?_⟩
    rw [← integral_congr_ae hae_toReal,
      integral_toReal (measurable_siegelVeechENNReal hS hhe_meas).aemeasurable hae_he_lt,
      h_enn he hhe_meas, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh_nn) hh_int.1]
  obtain ⟨hint_pos, hval_pos⟩ := h_part gpos (hg_meas.max measurable_const)
    (fun _ ↦ le_max_right _ _) hg_int.pos_part
  obtain ⟨hint_neg, hval_neg⟩ := h_part gneg (hg_meas.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hg_int.neg_part
  have hae_decomp : (fun y ↦ siegelVeechTransform S gpos y - siegelVeechTransform S gneg y) =ᵐ[ν]
      siegelVeechTransform S f := by
    filter_upwards [hae_sum_g, hae_noN] with y hsum heq
    have hsp := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)) hsum
    have hsn := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)) hsum
    rw [siegelVeechTransform_def, siegelVeechTransform_def, siegelVeechTransform_def,
      ← hsp.tsum_sub hsn]
    exact tsum_congr fun v ↦ by rw [heq v]; exact max_zero_sub_max_neg_zero_eq_self (g v.val)
  have hfg_decomp : (fun v ↦ gpos v - gneg v) =ᵐ[volume] f := by
    filter_upwards [hfg_ae] with v hv; rw [hv]; exact max_zero_sub_max_neg_zero_eq_self (g v)
  refine ⟨hae_sum_f, (hint_pos.sub hint_neg).congr hae_decomp, ?_⟩
  rw [← integral_congr_ae hae_decomp, integral_sub hint_pos hint_neg, hval_pos, hval_neg,
    ← mul_sub, ← integral_sub hg_int.pos_part hg_int.neg_part, integral_congr_ae hfg_decomp]

private noncomputable def holonomyIntensityMeasure {Y : Type*} [MeasurableSpace Y]
    [SMul (Matrix.SpecialLinearGroup (Fin 2) ℝ) Y] {S : Y → Set (EuclideanSpace ℝ (Fin 2))}
    {ν : Measure Y} (hS : IsEquivariantHolonomyConfig S ν) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.ofMeasurable (fun B _ ↦ ∫⁻ y, siegelVeechENNReal S (B.indicator 1) y ∂ν)
    (by simp [siegelVeechENNReal_def]) fun f hf hdisj ↦ by
      have hfun : ∀ y, siegelVeechENNReal S ((⋃ n, f n).indicator 1) y =
          ∑' n, siegelVeechENNReal S ((f n).indicator 1) y := fun y ↦ by
        simp_rw [siegelVeechENNReal_def]; rw [← tsum_comm]; congr 1 with v
        by_cases hv : ∃ n, v.val ∈ f n
        · rcases hv with ⟨n₀, hn₀⟩
          rw [indicator_of_mem (mem_iUnion.mpr ⟨n₀, hn₀⟩), tsum_eq_single n₀]
          · simp [hn₀]
          · intro n hne; simp [Set.disjoint_left.mp (hdisj hne.symm) hn₀]
        · push Not at hv; have hnot : v.val ∉ ⋃ n, f n := by simpa using hv
          simp [hnot, hv]
      simp_rw [hfun]; exact lintegral_tsum fun n ↦ (hS.measurable_indicator (hf n)).aemeasurable

private lemma holonomyIntensityMeasure_apply {Y : Type*} [MeasurableSpace Y]
    [SMul (Matrix.SpecialLinearGroup (Fin 2) ℝ) Y] {S : Y → Set (EuclideanSpace ℝ (Fin 2))}
    {ν : Measure Y} (hS : IsEquivariantHolonomyConfig S ν) {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : MeasurableSet B) :
    holonomyIntensityMeasure hS B = ∫⁻ y, siegelVeechENNReal S (B.indicator 1) y ∂ν :=
  Measure.ofMeasurable_apply B hB

variable {Y : Type*} [MeasurableSpace Y] [MulAction (Matrix.SpecialLinearGroup (Fin 2) ℝ) Y]
  {S : Y → Set (EuclideanSpace ℝ (Fin 2))} {ν : Measure Y}

/-- **Existence and uniqueness of the Siegel–Veech constant**: for every $\mathrm{SL}_2(\mathbb{R})$
measure-preserving action on $(Y, \nu)$ and every equivariant holonomy configuration $\mathcal{S}$,
there exists a unique $c \ge 0$ such that $\int_Y \widehat{f}_{\mathcal{S}}\,d\nu =
c \int_{\mathbb{R}^2} f\,d\lambda_{\mathbb{R}^2}$ for all Borel
$f : \mathbb{R}^2 \to [0, \infty]$. -/
theorem existsUnique_siegelVeechConst (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν) :
    ∃! c : ℝ, 0 ≤ c ∧ ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable f →
      ∫⁻ y, siegelVeechENNReal S f y ∂ν = ENNReal.ofReal c * ∫⁻ v, f v ∂volume := by
  let σ := holonomyIntensityMeasure hS
  have hσ0 : σ {0} = 0 := by
    rw [holonomyIntensityMeasure_apply hS (measurableSet_singleton 0),
      siegelVeechENNReal_indicator_diff_zero hS.zero_notMem]
    simp [siegelVeechENNReal_def]
  have hσ_radon : ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
      K ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ → IsCompact K → σ K < ⊤ := fun K _ hK ↦ by
    rw [holonomyIntensityMeasure_apply hS hK.isClosed.measurableSet]
    obtain ⟨R, hK_sub⟩ := hK.isBounded.subset_closedBall 0
    have hsub := hK_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ by
        simp_rw [siegelVeechENNReal_def]
        exact tsum_le_tsum fun v ↦
          indicator_le_indicator_of_subset hsub (fun _ ↦ by positivity) v.val)
      (hS.lintegral_closedBall_lt_top (lt_of_lt_of_le zero_lt_one (le_max_right R 1)))
  have hσ_inv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (E : Set (EuclideanSpace ℝ (Fin 2))),
      MeasurableSet E → (0 : EuclideanSpace ℝ (Fin 2)) ∉ E → σ (sl2PlanarAct g '' E) = σ E := by
    intro g E hE _; dsimp only [σ]
    have himg := measurableSet_image_sl2PlanarAct g hE
    rw [holonomyIntensityMeasure_apply hS himg, holonomyIntensityMeasure_apply hS hE,
      ← (hν_inv g).lintegral_comp (hS.measurable_indicator himg)]
    refine lintegral_congr fun y ↦ ?_
    let e : S y ≃ S (g • y) :=
      ⟨fun v ↦ ⟨sl2PlanarAct g v.val, by rw [hS.equivariant]; exact ⟨v.val, v.property, rfl⟩⟩,
       fun w ↦ ⟨sl2PlanarAct g⁻¹ w.val, by
         rcases (show w.val ∈ sl2PlanarAct g '' S y by rw [← hS.equivariant]; exact w.property) with
           ⟨u, hu, hwu⟩; rw [← hwu]; simpa using hu⟩,
       fun v ↦ Subtype.ext (sl2PlanarAct_inv_apply g v.val),
       fun w ↦ Subtype.ext (sl2PlanarAct_apply_inv g w.val)⟩
    change siegelVeechENNReal S ((sl2PlanarAct g '' E).indicator 1) (g • y) =
      siegelVeechENNReal S (E.indicator 1) y
    rw [siegelVeechENNReal_def, siegelVeechENNReal_def, ← Equiv.tsum_eq e]
    exact tsum_congr fun v ↦ by
      have hmem := (sl2PlanarAct_injective g).mem_set_image (s := E) (a := v.val)
      by_cases hv : v.val ∈ E <;> simp [e, hv, hmem]
  obtain ⟨c, ⟨hc_nn, hc_eq⟩, hc_uniq⟩ :=
    existsUnique_sl2Invariant_radon_ambient σ hσ0 hσ_radon hσ_inv
  refine ⟨c, ⟨hc_nn, (siegelVeech_from_indicator hS hc_nn fun B hB ↦ by
      simpa only [σ, holonomyIntensityMeasure_apply hS hB, smul_apply, smul_eq_mul] using
        congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m B) hc_eq).1⟩,
    fun c' ⟨hc'_nn, hc'_int⟩ ↦ hc_uniq c' ⟨hc'_nn, ?_⟩⟩
  ext B hB
  rw [holonomyIntensityMeasure_apply hS hB, smul_apply, smul_eq_mul,
    hc'_int (B.indicator 1) ((measurable_const (a := (1 : ℝ≥0∞))).indicator hB),
    lintegral_indicator hB]; simp

/-- The **Siegel–Veech constant** $c_{\mathcal{S}}(\nu) \ge 0$ of an equivariant holonomy
configuration $\mathcal{S}$ on $(Y, \nu)$ (defaulting to $0$ outside equivariant invariant
configurations). -/
noncomputable def siegelVeechConst (S : Y → Set (EuclideanSpace ℝ (Fin 2))) (ν : Measure Y) :
    ℝ := by
  classical
  exact if h : IsEquivariantHolonomyConfig S ν ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν
    then Classical.choose (existsUnique_siegelVeechConst h.1 h.2) else 0

private lemma siegelVeechConst_of_not
    (h : ¬ (IsEquivariantHolonomyConfig S ν ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)) :
    siegelVeechConst S ν = 0 := by classical exact dite_eq_right_of_eq_false (eq_false h)

/-- Definitional unfolding of `Dynamics.siegelVeechConst` for an equivariant invariant
configuration. -/
theorem siegelVeechConst_def (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν) :
    siegelVeechConst S ν = Classical.choose (existsUnique_siegelVeechConst hS hν_inv) := by
  classical exact dite_eq_left_of_eq_true (eq_true ⟨hS, hν_inv⟩)

/-- Nonnegativity of `Dynamics.siegelVeechConst`. -/
theorem siegelVeechConst_nonneg (S : Y → Set (EuclideanSpace ℝ (Fin 2))) (ν : Measure Y) :
    0 ≤ siegelVeechConst S ν := by
  by_cases h : IsEquivariantHolonomyConfig S ν ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν
  · rw [siegelVeechConst_def h.1 h.2]
    exact (Classical.choose_spec (existsUnique_siegelVeechConst h.1 h.2)).1.1
  · rw [siegelVeechConst_of_not h]

/-- **Nonnegative Borel Siegel–Veech integration formula**: $\int_Y \widehat{f}_{\mathcal{S}}\,d\nu
= c_{\mathcal{S}}(\nu) \int_{\mathbb{R}^2} f\,d\lambda_{\mathbb{R}^2}$. -/
theorem lintegral_siegelVeechENNReal (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, siegelVeechENNReal S f y ∂ν =
      ENNReal.ofReal (siegelVeechConst S ν) * ∫⁻ v, f v ∂volume := by
  rw [siegelVeechConst_def hS hν_inv]
  exact (Classical.choose_spec (existsUnique_siegelVeechConst hS hν_inv)).1.2 f hf

/-- Uniqueness characterization of `Dynamics.siegelVeechConst`. -/
theorem siegelVeechConst_unique (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)
    {c : ℝ} (hc : 0 ≤ c) (hint : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable f →
      ∫⁻ y, siegelVeechENNReal S f y ∂ν = ENNReal.ofReal c * ∫⁻ v, f v ∂volume) :
    c = siegelVeechConst S ν := by
  rw [siegelVeechConst_def hS hν_inv]
  exact (Classical.choose_spec (existsUnique_siegelVeechConst hS hν_inv)).2 c ⟨hc, hint⟩

/-- The empty holonomy configuration has Siegel–Veech constant `0`. -/
@[simp, grind =]
theorem siegelVeechConst_empty (ν : Measure Y) :
    siegelVeechConst (fun _ : Y ↦ (∅ : Set (EuclideanSpace ℝ (Fin 2)))) ν = 0 := by
  by_cases hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν
  · exact (siegelVeechConst_unique (isEquivariantHolonomyConfig_empty ν) hν_inv le_rfl
      fun _ _ ↦ by simp).symm
  · exact siegelVeechConst_of_not fun h ↦ hν_inv h.2

private lemma siegelVeech_l1_bundle (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f volume) :
    (∀ᵐ y ∂ν, Summable (fun v : S y ↦ ‖f v.val‖)) ∧ Integrable (siegelVeechTransform S f) ν ∧
      ∫ y, siegelVeechTransform S f y ∂ν = siegelVeechConst S ν * ∫ v, f v ∂volume :=
  (siegelVeech_from_indicator hS (siegelVeechConst_nonneg S ν) fun B hB ↦ by
    rw [lintegral_siegelVeechENNReal hS hν_inv (f := B.indicator 1)
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hB), lintegral_indicator hB]; simp).2 f hf

/-- Almost-everywhere absolute summability of the Siegel–Veech series for
$f \in L^1(\mathbb{R}^2)$. -/
theorem ae_summable_norm_of_integrable (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f volume) :
    ∀ᵐ y ∂ν, Summable (fun v : S y ↦ ‖f v.val‖) := (siegelVeech_l1_bundle hS hν_inv hf).1

/-- Integrability in $L^1(\nu)$ of `Dynamics.siegelVeechTransform` for $f \in L^1(\mathbb{R}^2)$. -/
theorem integrable_siegelVeechTransform (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f volume) :
    Integrable (siegelVeechTransform S f) ν := (siegelVeech_l1_bundle hS hν_inv hf).2.1

/-- **$L^1$ Siegel–Veech integration formula**: for every $f \in L^1(\mathbb{R}^2)$,
$\int_Y \widehat{f}_{\mathcal{S}}\,d\nu =
c_{\mathcal{S}}(\nu) \int_{\mathbb{R}^2} f\,d\lambda_{\mathbb{R}^2}$. -/
theorem integral_siegelVeechTransform (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f volume) :
    ∫ y, siegelVeechTransform S f y ∂ν = siegelVeechConst S ν * ∫ v, f v ∂volume :=
  (siegelVeech_l1_bundle hS hν_inv hf).2.2

/-- **Quadratic mean ball count**: $\int_Y N_{\mathcal{S}}(y, R)\,d\nu(y) =
\pi c_{\mathcal{S}}(\nu) R^2$ for every $R > 0$. -/
theorem integral_holonomyBallCount (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)
    {R : ℝ} (hR : 0 < R) :
    ∫ y, (holonomyBallCount S y R : ℝ) ∂ν = Real.pi * siegelVeechConst S ν * R ^ 2 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R
  have hvol_ball : volume B = ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, sq, ← ENNReal.ofReal_mul hR.le,
      ← ENNReal.ofReal_mul (mul_nonneg hR.le hR.le)]; ring_nf
  have hlint := lintegral_siegelVeechENNReal hS hν_inv (f := B.indicator 1)
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator measurableSet_closedBall)
  rw [lintegral_indicator measurableSet_closedBall,
    show (∫⁻ x in B, (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x) = volume B by simp, hvol_ball,
    ← ENNReal.ofReal_mul (siegelVeechConst_nonneg S ν),
    lintegral_congr_ae (hS.ae_siegelVeechENNReal_closedBall hR),
    ← ofReal_integral_eq_lintegral_ofReal (hS.integrable_holonomyBallCount hR)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)] at hlint
  linarith [(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (mul_nonneg (siegelVeechConst_nonneg S ν) (by positivity))).mp hlint]

/-- **Antipodal thin-part cusp bound**: if $v \in \mathcal{S}(y) \implies -v \in \mathcal{S}(y)$,
then $\nu(\{y \in Y \mid \exists v \in \mathcal{S}(y),\; \|v\|_2 \le \varepsilon\}) \le
\frac{\pi}{2}\,c_{\mathcal{S}}(\nu)\,\varepsilon^2$ for every $\varepsilon > 0$. -/
theorem measure_exists_norm_le_of_antipodal (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)
    (h_anti : ∀ y, ∀ v ∈ S y, -v ∈ S y) {ε : ℝ} (hε : 0 < ε) :
    ν {y | ∃ v ∈ S y, ‖v‖ ≤ ε} ≤ ENNReal.ofReal (Real.pi / 2 * siegelVeechConst S ν * ε ^ 2) := by
  let E : Set Y := {y | ∃ v ∈ S y, ‖v‖ ≤ ε}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 ε
  have hE_eq : E = {y | siegelVeechENNReal S (B.indicator 1) y ≠ 0} := by
    ext y; simp only [E, siegelVeechENNReal_def, mem_ofPred_eq, ne_eq, tsum_eq_zero_iff,
      not_forall, Subtype.exists]
    exact ⟨fun ⟨v, hvS, hvn⟩ ↦ ⟨v, hvS, by
        rw [indicator_of_mem (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hvn)]
        exact one_ne_zero⟩,
      fun ⟨v, hvS, hvne⟩ ↦ ⟨v, hvS, by
        by_contra hnot; exact hvne (indicator_of_notMem
          (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hnot) _)⟩⟩
  have hE_meas : MeasurableSet E := hE_eq ▸
    (hS.measurable_indicator measurableSet_closedBall) (measurableSet_singleton 0).compl
  have hae_two : ∀ᵐ y ∂ν,
      E.indicator (fun _ ↦ (2 : ℝ≥0∞)) y ≤ ENNReal.ofReal (holonomyBallCount S y ε : ℝ) := by
    filter_upwards [hS.ae_finite_closedBall hε] with y hy
    by_cases hyE : y ∈ E; swap; · simp [indicator_of_notMem hyE]
    rw [indicator_of_mem hyE]; rcases hyE with ⟨v, hvS, hv_norm⟩
    have hpair : ({v, -v} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S y ∩ B := fun w hw ↦
      (mem_insert_iff.mp hw).elim
        (fun h ↦ h ▸ ⟨hvS, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hv_norm⟩)
        (fun h ↦ mem_singleton_iff.mp h ▸
          ⟨h_anti y v hvS, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hv_norm⟩)
    have h2 : (2 : ℝ) ≤ (holonomyBallCount S y ε : ℝ) := by
      rw [holonomyBallCount_def]
      exact_mod_cast (ncard_pair (ne_neg_self_of_ne_zero
        fun h ↦ hS.zero_notMem y (h ▸ hvS))).symm.le.trans (ncard_le_ncard hpair hy)
    exact (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num).trans_le (ENNReal.ofReal_le_ofReal h2)
  refine (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp ?_
  rw [← setLIntegral_const E 2, ← lintegral_indicator hE_meas,
    show (2 : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 2 * siegelVeechConst S ν * ε ^ 2) =
      ENNReal.ofReal (Real.pi * siegelVeechConst S ν * ε ^ 2) by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      congr 1; ring,
    ← integral_holonomyBallCount hS hν_inv hε,
    ofReal_integral_eq_lintegral_ofReal (hS.integrable_holonomyBallCount hε)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  exact lintegral_mono_ae hae_two

/-- **Antipodal holonomy systole bound**: if $\mathcal{S}(y)$ is $\nu$-a.e. nonempty and antipodal,
then $\nu(\{y \in Y \mid \ell_{\min}(y) \le \varepsilon\}) \le
\frac{\pi}{2}\,c_{\mathcal{S}}(\nu)\,\varepsilon^2$ for every $\varepsilon > 0$. -/
theorem measure_holonomySystole_le_of_antipodal (hS : IsEquivariantHolonomyConfig S ν)
    (hν_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν)
    (h_anti : ∀ y, ∀ v ∈ S y, -v ∈ S y) (h_ne : ∀ᵐ y ∂ν, (S y).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ν {y | holonomySystole S y ≤ ε} ≤
      ENNReal.ofReal (Real.pi / 2 * siegelVeechConst S ν * ε ^ 2) := by
  let c := siegelVeechConst S ν; have hc : 0 ≤ c := siegelVeechConst_nonneg S ν
  let δ : ℕ → ℝ := fun n ↦ ε + ((n : ℝ) + 1)⁻¹
  have hae_sub : ({y : Y | holonomySystole S y ≤ ε} : Set Y) ≤ᵐ[ν]
      ⋂ n : ℕ, {y : Y | ∃ v ∈ S y, ‖v‖ ≤ δ n} := by
    filter_upwards [h_ne] with y hy hsys; refine mem_iInter.mpr fun n ↦ ?_
    change holonomySystole S y ≤ ε at hsys
    rw [holonomySystole_def] at hsys
    obtain ⟨_, ⟨v, hvS, rfl⟩, hvn⟩ := exists_lt_of_csInf_lt (hy.image _)
      (hsys.trans_lt (lt_add_of_pos_right ε (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity)))
    exact ⟨v, hvS, hvn.le⟩
  have hle_n : ∀ n : ℕ,
      ν {y | holonomySystole S y ≤ ε} ≤ ENNReal.ofReal (Real.pi / 2 * c * (δ n) ^ 2) := fun n ↦
    (measure_mono_ae hae_sub).trans ((measure_mono (iInter_subset _ n)).trans
      (measure_exists_norm_le_of_antipodal hS hν_inv h_anti (by dsimp [δ]; positivity)))
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  by_cases hc0 : c = 0; · exact (hle_n 0).trans (by simp [hc0])
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hK_pos : 0 < Real.pi / 2 * c * (2 * ε + 1) := by positivity
  let ηR : ℝ := (η : ℝ); have hηR_pos : 0 < ηR := by exact_mod_cast hη
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / 2 * c * (2 * ε + 1) / ηR)
  have hinv_le : ((N : ℝ) + 1)⁻¹ ≤ ηR / (Real.pi / 2 * c * (2 * ε + 1)) := by
    rw [inv_le_comm₀ (by positivity) (div_pos hηR_pos hK_pos), inv_div]; linarith
  have h1 : ((N : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hmul := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ by positivity)
  have hprod := (mul_le_mul_of_nonneg_left hinv_le hK_pos.le).trans_eq
    (mul_div_cancel₀ ηR hK_pos.ne')
  have hle_R : Real.pi / 2 * c * (δ N) ^ 2 ≤ Real.pi / 2 * c * ε ^ 2 + ηR := by
    dsimp [δ]; nlinarith [Real.pi_pos]
  exact (hle_n N).trans <| (ENNReal.ofReal_le_ofReal hle_R).trans_eq
    (by rw [ENNReal.ofReal_add (by positivity) hηR_pos.le]; simp [c, ηR])

end SiegelVeechFormula

section Witnesses

private lemma measurePreserving_sl2_dirac0 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    MeasurePreserving (g • ·) (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) (Measure.dirac 0) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ g • x) := by
    simpa only [sl2Planar_smul_def] using measurable_sl2PlanarAct g
  exact ⟨hm, by rw [Measure.map_dirac' hm, sl2Planar_smul_def, sl2PlanarAct_zero]⟩

/-- Positive `[Nontrivial]` witness: on $Y = \mathbb{R}^2$ with $\nu = \delta_0$, there exists a
nonempty antipodal $\mathrm{SL}_2(\mathbb{R})$-equivariant holonomy configuration. -/
theorem exists_isEquivariantHolonomyConfig :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (S : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure ν ∧
      (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν) ∧
      (∃ y, (S y).Nonempty) ∧ (∀ y, ∀ v ∈ S y, -v ∈ S y) ∧ IsEquivariantHolonomyConfig S ν := by
  classical
  let S : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun y ↦ if y = 0 then ∅ else {y, -y}
  refine ⟨Measure.dirac 0, S, Measure.dirac.isProbabilityMeasure, measurePreserving_sl2_dirac0,
    ⟨WithLp.toLp 2 ![1, 0], ?_⟩, ?_, ?_⟩
  · simp [S, show WithLp.toLp 2 ![(1 : ℝ), 0] ≠ 0 from fun h ↦
      by simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h]
  · intro y v hv; by_cases hy : y = 0; · simp [S, hy] at hv
    rcases (by simpa [S, hy] using hv : v = y ∨ v = -y) with rfl | rfl <;> simp [S, hy]
  · rw [isEquivariantHolonomyConfig_iff]
    refine ⟨fun y ↦ by by_cases hy : y = 0 <;> simp [S, hy, eq_comm],
      fun y ↦ by by_cases hy : y = 0 <;> simp [S, hy],
      fun g y ↦ by by_cases hy : y = 0 <;> simp [S, hy, sl2Planar_smul_def], fun B hB _ ↦ ?_,
      fun _ _ ↦ Eventually.of_forall fun y ↦ by by_cases hy : y = 0 <;>
        simp [S, hy, ((finite_singleton (-y)).insert y).subset inter_subset_left],
      fun _ _ ↦ integrable_dirac (by simp [S])⟩
    have hfun : (fun y ↦ ∑' v : S y, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val) =
        (B \ {0}).indicator 1 + ((- ·) ⁻¹' (B \ {0})).indicator 1 := funext fun y ↦ by
      rw [← siegelVeechENNReal_def, siegelVeechENNReal_indicator_one]
      by_cases hy : y = 0; · simp [S, hy]
      by_cases hyB : y ∈ B <;> by_cases hnyB : -y ∈ B <;>
        simp [S, hy, hyB, hnyB, insert_inter_of_mem, insert_inter_of_notMem,
          singleton_inter_of_notMem, encard_pair (ne_neg_self_of_ne_zero hy)]; norm_num
    have hm := hB.diff (measurableSet_singleton 0)
    rw [hfun]; exact ((measurable_const (a := (1 : ℝ≥0∞))).indicator hm).add
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (measurable_neg hm))

/-- Negative `[Nontrivial]` witness: on $Y = \mathbb{R}^2$ with $\nu = \delta_0$, the singleton-zero
map $y \mapsto \{0\}$ is not an equivariant holonomy configuration. -/
theorem exists_not_isEquivariantHolonomyConfig :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (S : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure ν ∧
      (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, MeasurePreserving (g • ·) ν ν) ∧
      ¬ IsEquivariantHolonomyConfig S ν :=
  ⟨Measure.dirac 0, fun _ ↦ {0}, Measure.dirac.isProbabilityMeasure, measurePreserving_sl2_dirac0,
    fun hS ↦ hS.zero_notMem 0 (mem_singleton 0)⟩

end Witnesses

end Dynamics
