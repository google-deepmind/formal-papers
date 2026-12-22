module

public import PaperLib.Probability.BrownianMotion.MovingBoundary.Uniqueness
public import PaperLib.Probability.FunctionalLimit.Donsker

import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge

/-!
# Moving-Wedge First-Passage Flux Hitting Density and Wiener-Space Witnesses

This module establishes the moving-wedge first-passage flux hitting density on `(0, T]` for
classical solutions of the moving-boundary heat problem identified with
`ProbabilityTheory.movingBoundaryKilledDensity`, together with domain-authentic Wiener-space
witnesses on `stdWienerInfinitePi` with `gluedWienerProcess`:

1. **Moving-wedge first-passage flux hitting density**:
   shifting `v(y, τ) := u τ (F τ + y)` onto fixed horizontal strips `[-R, -ε] × [t₁, t₂]`,
   applying the lower-limit moving-boundary Leibniz rule, cancelling the boundary-velocity drift
   against the spatial derivative of `u`, and exhausting `ε ↓ 0` and `a → -∞` proves:
   * `probReal_movingBoundaryPassageTime_Ico_eq_integral_flux`:
     `(movingBoundaryPassageLaw x₀ F W P).real (Set.Ico t₁ t₂) =
       ∫ τ in t₁..t₂, -(1 / 2) * ux τ (F τ)`,
   * `movingBoundaryPassageLaw_restrict_eq_withDensity`:
     `(movingBoundaryPassageLaw x₀ F W P).restrict (Set.Ioc 0 T)` has Lebesgue density
     `-(1 / 2) * ux τ (F τ)`,
   * `probReal_movingBoundaryPassageTime_le_eq_integral_flux`:
     `P.real {τ_F ≤ t} = ∫ τ in Set.Ioc 0 t, -(1 / 2) * ux τ (F τ)` for all `t ∈ Ioc 0 T`.
2. **Domain-authentic Wiener-space witnesses**:
   * `exists_gluedWiener_movingBoundary_killedDensity_witness`: realizes the Bachelier reflection
     kernel `brownianHeatKernel t x - brownianHeatKernel t (2 - x)` and the exact Lévy hitting
     density `τ⁻¹ * brownianHeatKernel τ 1` on `stdWienerInfinitePi` with `gluedWienerProcess`.
   * `exists_gluedWiener_movingBoundary_nonuniqueness_without_boundary`: exhibits sharpness of
     the Dirichlet condition `u t (F t) = 0` via the free heat kernel `brownianHeatKernel`.

## Main declarations

* `ProbabilityTheory.probReal_movingBoundaryPassageTime_Ico_eq_integral_flux`,
  `ProbabilityTheory.movingBoundaryPassageLaw_restrict_eq_withDensity`,
  `ProbabilityTheory.probReal_movingBoundaryPassageTime_le_eq_integral_flux`.
* `ProbabilityTheory.exists_gluedWiener_movingBoundary_killedDensity_witness`,
  `ProbabilityTheory.exists_gluedWiener_movingBoundary_nonuniqueness_without_boundary`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Moving-Wedge First-Passage Flux Hitting Density -/

section MovingWedgeFlux

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma probReal_movingBoundaryPassageTime_eq_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | movingBoundaryPassageTime x₀ F W ω = (t : WithTop ℝ≥0)} = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsub : {ω | movingBoundaryPassageTime x₀ F W ω = (t : WithTop ℝ≥0)} ⊆
      {ω | x₀ + W t ω = F (t : ℝ)} := by
    intro ω hω
    have hfin : movingBoundaryPassageTime x₀ F W ω < ⊤ := hω ▸ WithTop.coe_lt_top t
    have hspec := (movingBoundaryPassageTime_spec_of_lt_top (hcont ω) hF (h0 ω) hx₀.le hfin).1
    have huntop : (movingBoundaryPassageTime x₀ F W ω).untopD 0 = t := by rw [hω]; rfl
    rwa [huntop] at hspec
  have hlaw : HasLaw (fun ω ↦ x₀ + W t ω) (gaussianReal x₀ t) P := by
    simpa [add_comm] using gaussianReal_add_const (hW.hasLaw_eval t) x₀
  have h_zero : P {ω | x₀ + W t ω = F (t : ℝ)} = 0 := by
    change P ((fun ω ↦ x₀ + W t ω) ⁻¹' {F (t : ℝ)}) = 0
    rw [← Measure.map_apply (((hW.adapted t).mono (ℱ.le t) le_rfl).const_add x₀)
      (measurableSet_singleton _), hlaw.map_eq, gaussianReal_of_var_ne_zero x₀ ht.ne']
    exact withDensity_absolutelyContinuous volume _ volume_singleton
  exact le_antisymm ((measureReal_mono hsub).trans_eq (by simp [Measure.real_def, h_zero]))
    measureReal_nonneg

private lemma movingBoundaryPassageLaw_singleton_eq_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {b : ℝ} (hb : 0 < b) :
    movingBoundaryPassageLaw x₀ F W P {b} = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let bnn : ℝ≥0 := ⟨b, hb.le⟩
  have hbnn : 0 < bnn := NNReal.coe_pos.mp hb
  have hP0 := probReal_movingBoundaryPassageTime_eq_zero hW hcont h0 hF hx₀ hbnn
  have hP0' : P {ω | movingBoundaryPassageTime x₀ F W ω = (bnn : WithTop ℝ≥0)} = 0 := by
    have hne : P {ω | movingBoundaryPassageTime x₀ F W ω = (bnn : WithTop ℝ≥0)} ≠ ⊤ :=
      measure_ne_top P _
    rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left hne] at hP0
  have hset : {ω | movingBoundaryPassageTime x₀ F W ω < ⊤ ∧
      (((movingBoundaryPassageTime x₀ F W ω).untopD 0 : ℝ≥0) : ℝ) ∈ ({b} : Set ℝ)} =
      {ω | movingBoundaryPassageTime x₀ F W ω = (bnn : WithTop ℝ≥0)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hfin, hu⟩
      cases hval : movingBoundaryPassageTime x₀ F W ω with
      | top => exact False.elim ((hval ▸ hfin).false)
      | coe u =>
        rw [hval, WithTop.untopD_coe] at hu
        exact congrArg (fun x : ℝ≥0 ↦ (x : WithTop ℝ≥0)) (NNReal.coe_injective hu)
    · intro heq
      rw [heq]; refine ⟨WithTop.coe_lt_top bnn, ?_⟩; rw [WithTop.untopD_coe]; rfl
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  rw [movingBoundaryPassageLaw_apply hW_meas hcont hF (measurableSet_singleton b), hset, hP0']

private lemma integral_flux_Icc_of_movingBoundary_heat
    {F F' : ℝ → ℝ} (hF : Continuous F) {T t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (ht₂T : t₂ < T) (hF_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt F (F' t) t)
    (hF'_cont : ContinuousOn F' (Set.Ioo (0 : ℝ) T)) {u ux ut : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hux_cont : ContinuousOn (Function.uncurry ux)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hut_cont : ContinuousOn (Function.uncurry ut)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hu_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t,
      DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hu_dt : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hu_dx : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun y ↦ u t y) (ux t x) x)
    (hu_dxx : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun y ↦ ux t y) (2 * ut t x) x)
    (hu_right : ∀ t ∈ Set.Ioc (0 : ℝ) T, u t (F t) = 0)
    {a : ℝ} (ha : ∀ τ ∈ Set.Icc t₁ t₂, a ≤ F τ - 1) :
    ∫ τ in t₁..t₂, (-(1 / 2 : ℝ) * ux τ (F τ)) =
      (∫ x in a..(F t₁), u t₁ x) - (∫ x in a..(F t₂), u t₂ x) -
        (1 / 2 : ℝ) * ∫ τ in t₁..t₂, ux τ a := by
  obtain ⟨τ_max, _, hτ_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht₁₂.le) hF.continuousOn
  let M_F : ℝ := F τ_max
  let A : ℝ := a - M_F - 1
  have hIcc_sub : Set.Icc t₁ t₂ ⊆ Set.Ioo (0 : ℝ) T :=
    fun τ hτ ↦ ⟨ht₁.trans_le hτ.1, hτ.2.trans_lt ht₂T⟩
  have h_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
      (∫ x in a..(F t₂ - ε), u t₂ x) - (∫ x in a..(F t₁ - ε), u t₁ x) =
        ∫ τ in t₁..t₂, ((1 / 2 : ℝ) * ux τ (F τ - ε) + F' τ * u τ (F τ - ε) -
          (1 / 2 : ℝ) * ux τ a) := by
    intro ε hε
    let K : Set (ℝ × ℝ) := Set.Icc A (-ε) ×ˢ Set.Icc t₁ t₂
    let v : ℝ → ℝ → ℝ := fun y τ ↦ u τ (F τ + y)
    let vt : ℝ → ℝ → ℝ := fun y τ ↦ ut τ (F τ + y) + F' τ * ux τ (F τ + y)
    have hmap : ∀ p ∈ K, (p.2, F p.2 + p.1) ∈
        {q : ℝ × ℝ | q.1 ∈ Set.Ioc (0 : ℝ) T ∧ q.2 ≤ F q.1} := by
      rintro ⟨y, τ⟩ ⟨hy, hτ⟩
      exact ⟨⟨(hIcc_sub hτ).1, (hIcc_sub hτ).2.le⟩, by linarith [hy.2, hε.1]⟩
    have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, F p.2 + p.1)) K :=
      (continuous_snd.prodMk ((hF.comp continuous_snd).add continuous_fst)).continuousOn
    have hv_cont : ContinuousOn (Function.uncurry v) K := hu_cont.comp hΦ_cont hmap
    have hux_v_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.2 (F p.2 + p.1)) K :=
      hux_cont.comp hΦ_cont hmap
    have hut_v_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.2 (F p.2 + p.1)) K :=
      hut_cont.comp hΦ_cont hmap
    have hF'_K : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.2) K :=
      hF'_cont.comp continuousOn_snd fun _ hp ↦ hIcc_sub hp.2
    have hvt_cont : ContinuousOn (Function.uncurry vt) K :=
      hut_v_cont.add (hF'_K.mul hux_v_cont)
    have h_deriv : ∀ y ∈ Set.Icc A (-ε), ∀ τ ∈ Set.Icc t₁ t₂,
        HasDerivWithinAt (fun θ ↦ v y θ) (vt y τ) (Set.Icc t₁ t₂) τ := by
      intro y hy τ hτ
      have hτ_oo : τ ∈ Set.Ioo (0 : ℝ) T := hIcc_sub hτ
      have hy_lt : F τ + y < F τ := by linarith [hy.2, hε.1]
      have hu_fd := (hu_diff τ hτ_oo (F τ + y) hy_lt).hasFDerivAt
      have h_t1 : HasDerivAt (fun θ : ℝ ↦ (θ, F τ + y)) (1, 0) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (F τ + y))
      have ht_eq : fderiv ℝ (Function.uncurry u) (τ, F τ + y) (1, 0) = ut τ (F τ + y) :=
        (hu_fd.comp_hasDerivAt τ h_t1).unique (hu_dt τ hτ_oo (F τ + y) hy_lt)
      have h_x1 : HasDerivAt (fun z : ℝ ↦ (τ, z)) (0, 1) (F τ + y) :=
        (hasDerivAt_const (F τ + y) τ).prodMk (hasDerivAt_id (F τ + y))
      have hx_eq : fderiv ℝ (Function.uncurry u) (τ, F τ + y) (0, 1) = ux τ (F τ + y) :=
        (hu_fd.comp_hasDerivAt (F τ + y) h_x1).unique (hu_dx τ hτ_oo (F τ + y) hy_lt)
      have hγ : HasDerivAt (fun θ ↦ (θ, F θ + y)) (1, F' τ) τ :=
        (hasDerivAt_id τ).prodMk ((hF_diff τ hτ_oo).add_const y)
      have hcomp := (hu_fd.comp_hasDerivAt τ hγ).congr_deriv (by
        have hlin : ((1 : ℝ), F' τ) = ((1 : ℝ), (0 : ℝ)) + F' τ • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hlin, map_add, map_smul, smul_eq_mul, ht_eq, hx_eq])
      exact hcomp.hasDerivWithinAt
    let r : ℝ → ℝ := fun τ ↦ a - F τ
    have hr_mem : ∀ τ ∈ Set.Icc t₁ t₂, r τ ∈ Set.Icc A (-ε) := fun τ hτ ↦
      ⟨by have hle : F τ ≤ F τ_max := hτ_max hτ; dsimp [r, A, M_F]; linarith,
       by have := ha τ hτ; dsimp [r]; linarith [hε.2]⟩
    have hr_deriv : ∀ τ ∈ Set.Icc t₁ t₂,
        HasDerivWithinAt r (-F' τ) (Set.Icc t₁ t₂) τ := fun τ hτ ↦
      ((hF_diff τ (hIcc_sub hτ)).hasDerivWithinAt.const_sub a).congr_deriv (by ring)
    have hb_mem : -ε ∈ Set.Icc A (-ε) := ⟨by
      have := hr_mem t₁ ⟨le_rfl, ht₁₂.le⟩; linarith [this.1, this.2], le_rfl⟩
    let G : ℝ → ℝ := fun τ ↦ ∫ y in (r τ)..(-ε), v y τ
    have hG_deriv : ∀ τ ∈ Set.Icc t₁ t₂,
        HasDerivWithinAt G
          ((1 / 2 : ℝ) * ux τ (F τ - ε) + F' τ * u τ (F τ - ε) - (1 / 2 : ℝ) * ux τ a)
          (Set.Icc t₁ t₂) τ := by
      intro τ hτ
      have hleib := intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn
        hv_cont hvt_cont h_deriv hb_mem hτ (eventually_mem_nhdsWithin.mono fun _ hθ ↦ hr_mem _ hθ)
        (hr_deriv τ hτ)
      have h_anti : ∀ y ∈ Set.uIcc (r τ) (-ε),
          HasDerivAt (fun z ↦ (1 / 2 : ℝ) * ux τ (F τ + z) + F' τ * u τ (F τ + z))
            (vt y τ) y := by
        intro y hy
        have hy_le : y ≤ -ε := by
          rw [Set.uIcc_of_le (hr_mem τ hτ).2] at hy; exact hy.2
        have hy_lt : F τ + y < F τ := by linarith [hε.1]
        have hd1 := (hu_dxx τ (hIcc_sub hτ) (F τ + y) hy_lt).comp y
          ((hasDerivAt_id y).const_add (F τ))
        have hd2 := (hu_dx τ (hIcc_sub hτ) (F τ + y) hy_lt).comp y
          ((hasDerivAt_id y).const_add (F τ))
        refine ((hd1.const_mul (1 / 2 : ℝ)).add (hd2.const_mul (F' τ))).congr_deriv ?_
        dsimp only [vt]; ring
      have hint_vt : IntervalIntegrable (fun y ↦ vt y τ) volume (r τ) (-ε) :=
        intervalIntegral.intervalIntegrable_slice_left hvt_cont (hr_mem τ hτ) hb_mem hτ
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_anti hint_vt
      refine hleib.congr_deriv ?_
      rw [hftc]
      dsimp only [v, r]
      rw [show F τ + -ε = F τ - ε by ring, show F τ + (a - F τ) = a by ring]
      ring
    have hrhs_cont : ContinuousOn
        (fun τ ↦ (1 / 2 : ℝ) * ux τ (F τ - ε) + F' τ * u τ (F τ - ε) - (1 / 2 : ℝ) * ux τ a)
        (Set.Icc t₁ t₂) := by
      have hτ_sub : ∀ τ ∈ Set.Icc t₁ t₂, (τ, F τ - ε) ∈
          {q : ℝ × ℝ | q.1 ∈ Set.Ioc (0 : ℝ) T ∧ q.2 ≤ F q.1} := fun τ hτ ↦
        ⟨⟨(hIcc_sub hτ).1, (hIcc_sub hτ).2.le⟩, by linarith [hε.1]⟩
      have ha_sub : ∀ τ ∈ Set.Icc t₁ t₂, (τ, a) ∈
          {q : ℝ × ℝ | q.1 ∈ Set.Ioc (0 : ℝ) T ∧ q.2 ≤ F q.1} := fun τ hτ ↦
        ⟨⟨(hIcc_sub hτ).1, (hIcc_sub hτ).2.le⟩, by linarith [ha τ hτ]⟩
      have hc_ux := hux_cont.comp (continuousOn_id.prodMk (hF.continuousOn.sub continuousOn_const))
        hτ_sub
      have hc_u := hu_cont.comp (continuousOn_id.prodMk (hF.continuousOn.sub continuousOn_const))
        hτ_sub
      have hc_a := hux_cont.comp (continuousOn_id.prodMk continuousOn_const) ha_sub
      exact ((continuousOn_const.mul hc_ux).add ((hF'_cont.mono hIcc_sub).mul hc_u)).sub
        (continuousOn_const.mul hc_a)
    have hftc_G := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂.le
      (fun τ hτ ↦ (hG_deriv τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hG_deriv τ (Set.Ioo_subset_Icc_self hτ)).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2))
      (Set.uIcc_of_le ht₁₂.le ▸ hrhs_cont).intervalIntegrable
    have hG_eq : ∀ τ, G τ = ∫ x in a..(F τ - ε), u τ x := fun τ ↦ by
      dsimp only [G, v, r]
      have hcov := intervalIntegral.integral_comp_add_right (fun x ↦ u τ x) (F τ)
        (a := a - F τ) (b := -ε)
      simp only [sub_add_cancel] at hcov
      rw [show (∫ y in (a - F τ)..(-ε), u τ (F τ + y)) =
          ∫ y in (a - F τ)..(-ε), u τ (y + F τ) from by simp_rw [add_comm (F τ)], hcov,
        show -ε + F τ = F τ - ε by ring]
    rw [hG_eq t₂, hG_eq t₁] at hftc_G
    exact hftc_G.symm
  let S_dom : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc t₁ t₂ ∧ p.2 ∈ Set.Icc a (F p.1)}
  have hS_comp : IsCompact S_dom := by
    have hsub : S_dom ⊆ Set.Icc t₁ t₂ ×ˢ Set.Icc a M_F := fun p hp ↦
      ⟨hp.1, ⟨hp.2.1, hp.2.2.trans (hτ_max hp.1)⟩⟩
    have hclosed : IsClosed S_dom :=
      (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (hF.comp continuous_fst)))
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hS_sub : S_dom ⊆ {q : ℝ × ℝ | q.1 ∈ Set.Ioc (0 : ℝ) T ∧ q.2 ≤ F q.1} := fun p hp ↦
    ⟨⟨(hIcc_sub hp.1).1, (hIcc_sub hp.1).2.le⟩, hp.2.2⟩
  have hp0_mem : (t₁, a) ∈ S_dom :=
    ⟨⟨le_rfl, ht₁₂.le⟩, ⟨le_rfl, by linarith [ha t₁ ⟨le_rfl, ht₁₂.le⟩]⟩⟩
  obtain ⟨p_u, _, hp_u⟩ := hS_comp.exists_isMaxOn ⟨(t₁, a), hp0_mem⟩
    (continuous_norm.comp_continuousOn (hu_cont.mono hS_sub))
  obtain ⟨p_ux, _, hp_ux⟩ := hS_comp.exists_isMaxOn ⟨(t₁, a), hp0_mem⟩
    (continuous_norm.comp_continuousOn (hux_cont.mono hS_sub))
  obtain ⟨τ_F', _, hτ_F'⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht₁₂.le)
    (continuous_norm.comp_continuousOn (hF'_cont.mono hIcc_sub))
  let B_u : ℝ := |u p_u.1 p_u.2|
  let B_ux : ℝ := |ux p_ux.1 p_ux.2|
  let B_F' : ℝ := |F' τ_F'|
  let εn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hεn_mem : ∀ n : ℕ, εn n ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) := fun n ↦
    ⟨by positivity, by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hεn_tend : Tendsto εn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_lim_slice : ∀ i ∈ Set.Icc t₁ t₂,
      Tendsto (fun n : ℕ ↦ ∫ x in a..(F i - εn n), u i x) atTop (𝓝 (∫ x in a..(F i), u i x)) := by
    intro i hi
    have hi_Ioc : i ∈ Set.Ioc (0 : ℝ) T := ⟨(hIcc_sub hi).1, (hIcc_sub hi).2.le⟩
    have hc_u : ContinuousOn (u i) (Set.Icc a (F i)) :=
      hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hi_Ioc, hx.2⟩
    have h_diff_bound : ∀ n : ℕ,
        ‖(∫ x in a..(F i - εn n), u i x) - (∫ x in a..(F i), u i x)‖ ≤ B_u * εn n := by
      intro n
      have h_sub_eq : (∫ x in a..(F i - εn n), u i x) - (∫ x in a..(F i), u i x) =
          -(∫ x in (F i - εn n)..(F i), u i x) := by
        have h1 : IntervalIntegrable (u i) volume a (F i - εn n) :=
          (hc_u.mono (Set.uIcc_subset_Icc ⟨le_rfl, by linarith [ha i hi]⟩
            ⟨by linarith [ha i hi, (hεn_mem n).2], by linarith [(hεn_mem n).1]⟩)).intervalIntegrable
        have h2 : IntervalIntegrable (u i) volume (F i - εn n) (F i) :=
          (hc_u.mono (Set.uIcc_subset_Icc
            ⟨by linarith [ha i hi, (hεn_mem n).2], by linarith [(hεn_mem n).1]⟩
            ⟨by linarith [ha i hi], le_rfl⟩)).intervalIntegrable
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      rw [h_sub_eq, norm_neg]
      have hpt : ∀ x ∈ Set.uIoc (F i - εn n) (F i), ‖u i x‖ ≤ B_u := fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith [(hεn_mem n).1])] at hx
        exact isMaxOn_iff.mp hp_u (i, x) ⟨hi, ⟨by linarith [ha i hi, (hεn_mem n).2, hx.1], hx.2⟩⟩
      simpa [Real.norm_eq_abs, abs_of_pos (hεn_mem n).1] using
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) h_diff_bound ?_
    simpa using tendsto_const_nhds.mul hεn_tend
  let C_rhs : ℝ := (1 / 2 : ℝ) * B_ux + B_F' * B_u + (1 / 2 : ℝ) * B_ux
  have h_lim_rhs : Tendsto (fun n : ℕ ↦ ∫ τ in t₁..t₂,
        ((1 / 2 : ℝ) * ux τ (F τ - εn n) + F' τ * u τ (F τ - εn n) - (1 / 2 : ℝ) * ux τ a))
      atTop (𝓝 (∫ τ in t₁..t₂, ((1 / 2 : ℝ) * ux τ (F τ) - (1 / 2 : ℝ) * ux τ a))) := by
    have h_meas_seq : ∀ n : ℕ, AEStronglyMeasurable (fun τ ↦
        (1 / 2 : ℝ) * ux τ (F τ - εn n) + F' τ * u τ (F τ - εn n) - (1 / 2 : ℝ) * ux τ a)
        (volume.restrict (Set.Ioc t₁ t₂)) := fun n ↦ by
      have hτ_sub : ∀ τ ∈ Set.Icc t₁ t₂, (τ, F τ - εn n) ∈ S_dom := fun τ hτ ↦
        ⟨hτ, ⟨by linarith [ha τ hτ, (hεn_mem n).2], by linarith [(hεn_mem n).1]⟩⟩
      have ha_sub : ∀ τ ∈ Set.Icc t₁ t₂, (τ, a) ∈ S_dom := fun τ hτ ↦
        ⟨hτ, ⟨le_rfl, by linarith [ha τ hτ]⟩⟩
      have hc1 := (hux_cont.mono hS_sub).comp
        (continuousOn_id.prodMk (hF.continuousOn.sub continuousOn_const)) hτ_sub
      have hc2 := (hu_cont.mono hS_sub).comp
        (continuousOn_id.prodMk (hF.continuousOn.sub continuousOn_const)) hτ_sub
      have hc3 := (hux_cont.mono hS_sub).comp (continuousOn_id.prodMk continuousOn_const) ha_sub
      exact ((((continuousOn_const.mul hc1).add
        ((hF'_cont.mono hIcc_sub).mul hc2)).sub (continuousOn_const.mul hc3)).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_bd_seq : ∀ n : ℕ, ∀ᵐ τ ∂(volume.restrict (Set.Ioc t₁ t₂)),
        ‖(1 / 2 : ℝ) * ux τ (F τ - εn n) + F' τ * u τ (F τ - εn n) - (1 / 2 : ℝ) * ux τ a‖ ≤
          C_rhs := fun n ↦ by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_
      have hτ_cc : τ ∈ Set.Icc t₁ t₂ := Set.Ioc_subset_Icc_self hτ
      have h1 : |ux τ (F τ - εn n)| ≤ B_ux :=
        isMaxOn_iff.mp hp_ux (τ, F τ - εn n)
          ⟨hτ_cc, ⟨by linarith [ha τ hτ_cc, (hεn_mem n).2], by linarith [(hεn_mem n).1]⟩⟩
      have h2 : |u τ (F τ - εn n)| ≤ B_u :=
        isMaxOn_iff.mp hp_u (τ, F τ - εn n)
          ⟨hτ_cc, ⟨by linarith [ha τ hτ_cc, (hεn_mem n).2], by linarith [(hεn_mem n).1]⟩⟩
      have h3 : |F' τ| ≤ B_F' := isMaxOn_iff.mp hτ_F' τ hτ_cc
      have h4 : |ux τ a| ≤ B_ux :=
        isMaxOn_iff.mp hp_ux (τ, a) ⟨hτ_cc, ⟨le_rfl, by linarith [ha τ hτ_cc]⟩⟩
      rw [Real.norm_eq_abs]
      calc |(1 / 2 : ℝ) * ux τ (F τ - εn n) + F' τ * u τ (F τ - εn n) - (1 / 2 : ℝ) * ux τ a|
          ≤ |(1 / 2 : ℝ) * ux τ (F τ - εn n)| + |F' τ * u τ (F τ - εn n)| +
              |(1 / 2 : ℝ) * ux τ a| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = (1 / 2 : ℝ) * |ux τ (F τ - εn n)| + |F' τ| * |u τ (F τ - εn n)| +
              (1 / 2 : ℝ) * |ux τ a| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ C_rhs := by
            dsimp [C_rhs]
            have hmul : |F' τ| * |u τ (F τ - εn n)| ≤ B_F' * B_u :=
              mul_le_mul h3 h2 (abs_nonneg _) (abs_nonneg _)
            linarith
    have h_ae_lim : ∀ᵐ τ ∂(volume.restrict (Set.Ioc t₁ t₂)), Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) * ux τ (F τ - εn n) + F' τ * u τ (F τ - εn n) - (1 / 2 : ℝ) * ux τ a)
        atTop (𝓝 ((1 / 2 : ℝ) * ux τ (F τ) - (1 / 2 : ℝ) * ux τ a)) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_
      have hτ_cc : τ ∈ Set.Icc t₁ t₂ := Set.Ioc_subset_Icc_self hτ
      have htend_p : Tendsto (fun n : ℕ ↦ (τ, F τ - εn n)) atTop (𝓝[S_dom] (τ, F τ)) := by
        have h_prod : Tendsto (fun n : ℕ ↦ (τ, F τ - εn n)) atTop (𝓝 (τ, F τ)) := by
          rw [nhds_prod_eq]
          exact (tendsto_const_nhds (x := τ)).prodMk
            (by simpa using (tendsto_const_nhds (x := F τ)).sub hεn_tend)
        rw [tendsto_nhdsWithin_iff]
        exact ⟨h_prod, Eventually.of_forall fun n ↦
          ⟨hτ_cc, ⟨by linarith [ha τ hτ_cc, (hεn_mem n).2], by linarith [(hεn_mem n).1]⟩⟩⟩
      have h_ux_lim := ((hux_cont.mono hS_sub) (τ, F τ)
        ⟨hτ_cc, ⟨by linarith [ha τ hτ_cc], le_rfl⟩⟩).tendsto.comp htend_p
      have h_u_lim := ((hu_cont.mono hS_sub) (τ, F τ)
        ⟨hτ_cc, ⟨by linarith [ha τ hτ_cc], le_rfl⟩⟩).tendsto.comp htend_p
      rw [Function.uncurry_apply_pair, hu_right τ ⟨(hIcc_sub hτ_cc).1, (hIcc_sub hτ_cc).2.le⟩]
        at h_u_lim
      have hlim := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h_ux_lim).add
        ((tendsto_const_nhds (x := F' τ)).mul h_u_lim)).sub
          (tendsto_const_nhds (x := (1 / 2 : ℝ) * ux τ a))
      simpa only [Function.comp_apply, Function.uncurry_apply_pair, mul_zero, add_zero] using hlim
    simp_rw [intervalIntegral.integral_of_le ht₁₂.le]
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C_rhs)
      h_meas_seq (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_bd_seq h_ae_lim
  have h_eq_lim : (∫ x in a..(F t₂), u t₂ x) - (∫ x in a..(F t₁), u t₁ x) =
      ∫ τ in t₁..t₂, ((1 / 2 : ℝ) * ux τ (F τ) - (1 / 2 : ℝ) * ux τ a) :=
    tendsto_nhds_unique
      ((h_lim_slice t₂ ⟨ht₁₂.le, le_rfl⟩).sub (h_lim_slice t₁ ⟨le_rfl, ht₁₂.le⟩))
      (h_lim_rhs.congr fun n ↦ (h_eps (εn n) (hεn_mem n)).symm)
  have hc_F : ContinuousOn (fun τ ↦ (1 / 2 : ℝ) * ux τ (F τ)) (Set.Icc t₁ t₂) :=
    continuousOn_const.mul (hux_cont.comp (continuousOn_id.prodMk hF.continuousOn) fun τ hτ ↦
      ⟨⟨(hIcc_sub hτ).1, (hIcc_sub hτ).2.le⟩, le_rfl⟩)
  have hc_a : ContinuousOn (fun τ ↦ (1 / 2 : ℝ) * ux τ a) (Set.Icc t₁ t₂) :=
    continuousOn_const.mul
      (hux_cont.comp (by fun_prop : Continuous (fun τ : ℝ ↦ (τ, a))).continuousOn
        fun τ hτ ↦ ⟨⟨(hIcc_sub hτ).1, (hIcc_sub hτ).2.le⟩, by linarith [ha τ hτ]⟩)
  have hsub_int : ∫ τ in t₁..t₂, ((1 / 2 : ℝ) * ux τ (F τ) - (1 / 2 : ℝ) * ux τ a) =
      (∫ τ in t₁..t₂, (1 / 2 : ℝ) * ux τ (F τ)) - ∫ τ in t₁..t₂, (1 / 2 : ℝ) * ux τ a :=
    intervalIntegral.integral_sub
      (hc_F.intervalIntegrable_of_Icc ht₁₂.le) (hc_a.intervalIntegrable_of_Icc ht₁₂.le)
  have hcm2 : (∫ τ in t₁..t₂, (1 / 2 : ℝ) * ux τ a) =
      (1 / 2 : ℝ) * ∫ τ in t₁..t₂, ux τ a :=
    intervalIntegral.integral_const_mul _ _
  have hneg_eq : ∫ τ in t₁..t₂, (-(1 / 2 : ℝ) * ux τ (F τ)) =
      -(∫ τ in t₁..t₂, (1 / 2 : ℝ) * ux τ (F τ)) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hneg_eq]
  have h1 : ((∫ x in a..F t₂, u t₂ x) - ∫ x in a..F t₁, u t₁ x) =
      (∫ τ in t₁..t₂, (1 / 2 : ℝ) * ux τ (F τ)) - (∫ τ in t₁..t₂, (1 / 2 : ℝ) * ux τ a) :=
    h_eq_lim.trans hsub_int
  linarith [h1, hcm2]

/-- **Moving-wedge first-passage flux on intervals `Ico t₁ t₂`**: under the moving-boundary heat
equation and far-field flux decay, the finite-part hitting measure of `Ico t₁ t₂`
(`0 < t₁ ≤ t₂ ≤ T`) equals the boundary-flux integral `∫ τ in t₁..t₂, -(1 / 2) * ux τ (F τ)`. -/
theorem probReal_movingBoundaryPassageTime_Ico_eq_integral_flux
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F F' : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {T : ℝ} (hT : 0 < T) (hF_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt F (F' t) t)
    (hF'_cont : ContinuousOn F' (Set.Ioo (0 : ℝ) T)) {u ux ut : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hux_cont : ContinuousOn (Function.uncurry ux)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hut_cont : ContinuousOn (Function.uncurry ut)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hu_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t,
      DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hu_dt : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hu_dx : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun y ↦ u t y) (ux t x) x)
    (hu_dxx : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun y ↦ ux t y) (2 * ut t x) x)
    (hu_right : ∀ t ∈ Set.Ioc (0 : ℝ) T, u t (F t) = 0)
    (hu_eq : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x < F t, u t x = movingBoundaryKilledDensity x₀ F W P t x)
    (hflux_far : ∀ s₁ s₂, 0 < s₁ → s₁ ≤ s₂ → s₂ < T →
      Tendsto (fun a ↦ ∫ τ in s₁..s₂, ux τ a) atBot (𝓝 0))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    (movingBoundaryPassageLaw x₀ F W P).real (Set.Ico t₁ t₂) =
      ∫ τ in t₁..t₂, (-(1 / 2 : ℝ) * ux τ (F τ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ := movingBoundaryPassageLaw x₀ F W P
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hτ_meas : Measurable (movingBoundaryPassageTime x₀ F W) :=
    measurable_movingBoundaryPassageTime hW_meas hcont hF
  have h_strict_lt : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ < T →
      σ.real (Set.Ico s₁ s₂) = ∫ τ in s₁..s₂, (-(1 / 2 : ℝ) * ux τ (F τ)) := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂T
    obtain ⟨τ_min, _, hτ_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs₁₂.le) hF.continuousOn
    let a : ℕ → ℝ := fun n ↦ F τ_min - 2 - (n : ℝ)
    have ha_le : ∀ n : ℕ, ∀ τ ∈ Set.Icc s₁ s₂, a n ≤ F τ - 1 := fun n τ hτ ↦ by
      have hmin : F τ_min ≤ F τ := hτ_min hτ
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [a]; linarith
    have ha_atBot : Tendsto a atTop atBot := by
      rw [tendsto_atTop_atBot]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (F τ_min - 2 - b)
      exact ⟨N, fun n hn ↦ by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        dsimp [a]; linarith⟩
    have h_surv : ∀ snn : ℝ≥0, (snn : ℝ) ∈ Set.Icc s₁ s₂ →
        Tendsto (fun n : ℕ ↦ ∫ x in (a n)..(F (snn : ℝ)), u (snn : ℝ) x) atTop
          (𝓝 (P.real {ω | (snn : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω})) := by
      intro snn hs
      let s : ℝ := snn
      have hs_pos : 0 < s := hs₁.trans_le hs.1
      have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs_pos, (hs.2.trans_lt hs₂T).le⟩
      have hsnn : 0 < snn := (NNReal.coe_pos (r := snn)).mp hs_pos
      let p : ℝ → ℝ := movingBoundaryKilledDensity x₀ F W P s
      have hp_int : Integrable p :=
        (integrable_movingBoundaryKilledDensity hW (x₀ := x₀) hF hsnn).1
      have hsurv := probReal_movingBoundary_survive hW hcont h0 hF hx₀ hsnn
      have hint_eq : ∀ n : ℕ, (∫ x in (a n)..(F s), u s x) =
          ∫ x : ℝ, (Set.Ioc (a n) (F s)).indicator p x := by
        intro n
        rw [intervalIntegral.integral_of_le (by linarith [ha_le n s hs]),
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        have hne : ∀ᵐ x : ℝ ∂volume, x ≠ F s :=
          ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, volume_singleton])
        filter_upwards [hne] with x hx_ne
        by_cases hx : x ∈ Set.Ioc (a n) (F s)
        · have hx_lt : x < F s := lt_of_le_of_ne hx.2 hx_ne
          simp only [Set.indicator_of_mem hx, hu_eq s hs_Ioc x hx_lt, p]
        · simp only [Set.indicator_of_notMem hx]
      have h_ind_lim : Tendsto
          (fun n : ℕ ↦ ∫ x : ℝ, (Set.Ioc (a n) (F s)).indicator p x) atTop
          (𝓝 (∫ x in Set.Iio (F s), p x)) := by
        rw [← integral_indicator measurableSet_Iio]
        refine tendsto_integral_of_dominated_convergence (fun x ↦ |p x|)
          (fun n ↦ hp_int.aestronglyMeasurable.indicator measurableSet_Ioc) hp_int.abs
          (fun n ↦ Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ Set.Ioc (a n) (F s)
            · simp [hx]
            · simp [hx]) ?_
        have hne : ∀ᵐ x : ℝ ∂volume, x ≠ F s :=
          ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, volume_singleton])
        filter_upwards [hne] with x hx_ne
        by_cases hx : x < F s
        · rw [Set.indicator_of_mem hx]
          have hev : ∀ᶠ n in atTop, x ∈ Set.Ioc (a n) (F s) := by
            filter_upwards [ha_atBot.eventually (eventually_lt_atBot x)] with n hn
            exact ⟨hn, hx.le⟩
          exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn p).symm)
        · rw [Set.indicator_of_notMem hx]
          exact tendsto_const_nhds.congr fun n ↦
            (Set.indicator_of_notMem (fun hm : x ∈ Set.Ioc (a n) (F s) ↦
              hx (lt_of_le_of_ne hm.2 hx_ne)) p).symm
      rw [hsurv]
      exact h_ind_lim.congr fun n ↦ (hint_eq n).symm
    let snn₁ : ℝ≥0 := ⟨s₁, hs₁.le⟩
    let snn₂ : ℝ≥0 := ⟨s₂, (hs₁.trans hs₁₂).le⟩
    have h_lim_far : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ∫ τ in s₁..s₂, ux τ (a n)) atTop
        (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((hflux_far s₁ s₂ hs₁ hs₁₂.le hs₂T).comp ha_atBot)
    have h_lim_rhs : Tendsto (fun n : ℕ ↦
        (∫ x in (a n)..(F s₁), u s₁ x) - (∫ x in (a n)..(F s₂), u s₂ x) -
          (1 / 2 : ℝ) * ∫ τ in s₁..s₂, ux τ (a n)) atTop
        (𝓝 (P.real {ω | (snn₁ : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω} -
          P.real {ω | (snn₂ : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω})) := by
      have h1 : Tendsto (fun n : ℕ ↦ ∫ x in (a n)..(F s₁), u s₁ x) atTop
          (𝓝 (P.real {ω | (snn₁ : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω})) :=
        h_surv snn₁ ⟨le_rfl, hs₁₂.le⟩
      have h2 : Tendsto (fun n : ℕ ↦ ∫ x in (a n)..(F s₂), u s₂ x) atTop
          (𝓝 (P.real {ω | (snn₂ : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω})) :=
        h_surv snn₂ ⟨hs₁₂.le, le_rfl⟩
      simpa only [sub_zero] using (h1.sub h2).sub h_lim_far
    have h_const_seq : ∀ n : ℕ,
        ∫ τ in s₁..s₂, (-(1 / 2 : ℝ) * ux τ (F τ)) =
          (∫ x in (a n)..(F s₁), u s₁ x) - (∫ x in (a n)..(F s₂), u s₂ x) -
            (1 / 2 : ℝ) * ∫ τ in s₁..s₂, ux τ (a n) := fun n ↦
      integral_flux_Icc_of_movingBoundary_heat hF hs₁ hs₁₂ hs₂T hF_diff hF'_cont hu_cont hux_cont
        hut_cont hu_diff hu_dt hu_dx hu_dxx hu_right (ha_le n)
    have h_flux_diff : ∫ τ in s₁..s₂, (-(1 / 2 : ℝ) * ux τ (F τ)) =
        P.real {ω | (snn₁ : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω} -
          P.real {ω | (snn₂ : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω} :=
      tendsto_nhds_unique
        (tendsto_const_nhds (x := ∫ τ in s₁..s₂, (-(1 / 2 : ℝ) * ux τ (F τ))))
        (h_lim_rhs.congr fun n ↦ (h_const_seq n).symm)
    let τ := movingBoundaryPassageTime x₀ F W
    let E : Set Ω := {ω | (snn₁ : WithTop ℝ≥0) ≤ τ ω ∧ τ ω < (snn₂ : WithTop ℝ≥0)}
    let E₁ : Set Ω := {ω | (snn₁ : WithTop ℝ≥0) ≤ τ ω}
    let E₂ : Set Ω := {ω | (snn₂ : WithTop ℝ≥0) ≤ τ ω}
    have hE_disj : Disjoint E E₂ := Set.disjoint_left.mpr fun ω hω hω₂ ↦ not_le.mpr hω.2 hω₂
    have hE_union : E₁ = E ∪ E₂ := by
      ext ω; simp only [E, E₁, E₂, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro h1
        rcases lt_or_ge (τ ω) (snn₂ : WithTop ℝ≥0) with hlt | hge
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr hge
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact (WithTop.coe_le_coe.mpr (show snn₁ ≤ snn₂ from hs₁₂.le)).trans h2
    have hE_meas : MeasurableSet E :=
      (measurableSet_le measurable_const hτ_meas).inter (measurableSet_lt hτ_meas measurable_const)
    have hE₂_meas : MeasurableSet E₂ := measurableSet_le measurable_const hτ_meas
    have hP_union : P.real E₁ = P.real E + P.real E₂ := by
      rw [hE_union, measureReal_union hE_disj hE₂_meas]
    have hE_law : E = {ω | τ ω < ⊤ ∧ (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∈ Set.Ico s₁ s₂} := by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        have hfin : τ ω < ⊤ := lt_trans h2 (WithTop.coe_lt_top snn₂)
        cases hval : τ ω with
        | top => exact False.elim ((hval ▸ hfin).false)
        | coe u =>
          rw [hval] at h1 h2
          simp only [WithTop.untopD_coe]
          exact ⟨WithTop.coe_lt_top u,
            NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp h1),
            NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp h2)⟩
      · rintro ⟨hfin, hu1, hu2⟩
        cases hval : τ ω with
        | top => exact False.elim ((hval ▸ hfin).false)
        | coe u =>
          rw [hval, WithTop.untopD_coe] at hu1 hu2
          exact ⟨WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp hu1),
            WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hu2)⟩
    have hσ_eq : σ.real (Set.Ico s₁ s₂) = P.real E := by
      dsimp only [σ]
      rw [Measure.real_def, movingBoundaryPassageLaw_apply hW_meas hcont hF measurableSet_Ico,
        ← hE_law, ← Measure.real_def]
    rw [hσ_eq]
    linarith [h_flux_diff, hP_union]
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁₂_lt
  · simp
  rcases lt_or_eq_of_le ht₂ with ht₂_lt | rfl
  · exact h_strict_lt t₁ t₂ ht₁ ht₁₂_lt ht₂_lt
  · let sn : ℕ → ℝ := fun n ↦ t₂ - (t₂ - t₁) / ((n : ℝ) + 2)
    have hsn_gt : ∀ n : ℕ, t₁ < sn n := fun n ↦ by
      have hdiv : (t₂ - t₁) / ((n : ℝ) + 2) < t₂ - t₁ := by
        refine div_lt_self (sub_pos.mpr ht₁₂_lt) ?_
        linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp [sn]; linarith
    have hsn_lt : ∀ n : ℕ, sn n < t₂ := fun n ↦ by
      have hdiv : 0 < (t₂ - t₁) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₁₂_lt) (by positivity)
      dsimp [sn]; linarith
    have hsn_mono : Monotone sn := fun m n hmn ↦ by
      dsimp [sn]
      have hle : (t₂ - t₁) / ((n : ℝ) + 2) ≤ (t₂ - t₁) / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr ht₁₂_lt.le) (by positivity)
          (by gcongr)
      linarith
    have hsn_tend : Tendsto sn atTop (𝓝 t₂) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (t₂ - t₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sn] using tendsto_const_nhds.sub hdiv
    have hiUnion : (⋃ n : ℕ, Set.Ico t₁ (sn n)) = Set.Ico t₁ t₂ := by
      ext τ; simp only [Set.mem_iUnion, Set.mem_Ico]
      constructor
      · rintro ⟨n, h1, h2⟩; exact ⟨h1, h2.trans (hsn_lt n)⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨N, hN⟩ := exists_nat_gt ((t₂ - t₁) / (t₂ - τ))
        refine ⟨N, h1, ?_⟩
        have hpos : 0 < t₂ - τ := sub_pos.mpr h2
        have hlt1 : (t₂ - t₁) / (t₂ - τ) < (N : ℝ) + 2 := by linarith
        have hlt2 : (t₂ - t₁) / ((N : ℝ) + 2) < t₂ - τ :=
          (div_lt_comm₀ hpos (by positivity)).mp hlt1
        dsimp [sn]; linarith
    have h_lhs_tend : Tendsto (fun n : ℕ ↦ σ.real (Set.Ico t₁ (sn n))) atTop
        (𝓝 (σ.real (Set.Ico t₁ t₂))) := by
      have hmono_set : Monotone (fun n : ℕ ↦ Set.Ico t₁ (sn n)) := fun m n hmn ↦
        Set.Ico_subset_Ico_right (hsn_mono hmn)
      have hmeas_tend := tendsto_measure_iUnion_atTop (μ := σ) hmono_set
      rw [hiUnion] at hmeas_tend
      exact (ENNReal.tendsto_toReal (measure_ne_top σ _)).comp hmeas_tend
    have hf_cont : ContinuousOn (fun τ ↦ -(1 / 2 : ℝ) * ux τ (F τ)) (Set.Icc t₁ t₂) :=
      continuousOn_const.mul (hux_cont.comp (continuousOn_id.prodMk hF.continuousOn) fun τ hτ ↦
        ⟨⟨ht₁.trans_le hτ.1, hτ.2⟩, le_rfl⟩)
    have hf_int : IntervalIntegrable (fun τ ↦ -(1 / 2 : ℝ) * ux τ (F τ)) volume t₁ t₂ :=
      (Set.uIcc_of_le ht₁₂_lt.le ▸ hf_cont).intervalIntegrable
    have h_prim : ContinuousOn (fun x ↦ ∫ τ in t₁..x, (-(1 / 2 : ℝ) * ux τ (F τ)))
        (Set.Icc t₁ t₂) :=
      Set.uIcc_of_le ht₁₂_lt.le ▸
        intervalIntegral.continuousOn_primitive_interval' hf_int Set.left_mem_uIcc
    have h_rhs_tend :
        Tendsto (fun n : ℕ ↦ ∫ τ in t₁..(sn n), (-(1 / 2 : ℝ) * ux τ (F τ))) atTop
          (𝓝 (∫ τ in t₁..t₂, (-(1 / 2 : ℝ) * ux τ (F τ)))) :=
      (h_prim t₂ ⟨ht₁₂_lt.le, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_tend
          (Eventually.of_forall fun n ↦ ⟨(hsn_gt n).le, (hsn_lt n).le⟩))
    exact tendsto_nhds_unique
      (h_lhs_tend.congr fun n ↦ h_strict_lt t₁ (sn n) ht₁ (hsn_gt n) (hsn_lt n)) h_rhs_tend

private lemma flux_nonneg_of_movingBoundary_heat
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {T : ℝ} (hT : 0 < T) {u ux : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hux_cont : ContinuousOn (Function.uncurry ux)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hu_dx : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun y ↦ u t y) (ux t x) x)
    (hu_right : ∀ t ∈ Set.Ioc (0 : ℝ) T, u t (F t) = 0)
    (hu_eq : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x < F t, u t x = movingBoundaryKilledDensity x₀ F W P t x) :
    ∀ τ ∈ Set.Ioc (0 : ℝ) T, 0 ≤ -(1 / 2 : ℝ) * ux τ (F τ) := by
  have hIoo : ∀ τ ∈ Set.Ioo (0 : ℝ) T, ux τ (F τ) ≤ 0 := by
    intro τ hτ
    have hτ_Ioc : τ ∈ Set.Ioc (0 : ℝ) T := ⟨hτ.1, hτ.2.le⟩
    let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
    have h_slope : ∀ n : ℕ, ∃ c ∈ Set.Ioo (F τ - δ n) (F τ), ux τ c ≤ 0 := by
      intro n
      have hle : F τ - δ n < F τ := by linarith [hδ_pos n]
      have hc : ContinuousOn (u τ) (Set.Icc (F τ - δ n) (F τ)) :=
        hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hτ_Ioc, hy.2⟩
      have hd : ∀ y ∈ Set.Ioo (F τ - δ n) (F τ), HasDerivAt (u τ) (ux τ y) y :=
        fun y hy ↦ hu_dx τ hτ y hy.2
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (u τ) (ux τ) hle hc hd
      refine ⟨c, hc_mem, ?_⟩
      have hu_nn : 0 ≤ u τ (F τ - δ n) := by
        rw [hu_eq τ hτ_Ioc (F τ - δ n) hle]
        let τnn : ℝ≥0 := ⟨τ, hτ.1.le⟩
        have hτnn : 0 < τnn := (NNReal.coe_pos (r := τnn)).mp hτ.1
        exact movingBoundaryKilledDensity_nonneg hW hcont h0 hF hx₀ hτnn (F τ - δ n)
      rw [hc_eq, hu_right τ hτ_Ioc, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu_nn) (sub_nonneg.mpr hle.le)
    choose c hc_mem hc_le using h_slope
    have hc_tend : Tendsto c atTop (𝓝 (F τ)) := by
      have hδ_tend : Tendsto δ atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hδ_tend)
        tendsto_const_nhds (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1}
    have hpt_tend : Tendsto (fun n : ℕ ↦ (τ, c n)) atTop (𝓝[S] (τ, F τ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_const_nhds (x := τ)).prodMk_nhds hc_tend)
        (Eventually.of_forall fun n ↦ ⟨hτ_Ioc, (hc_mem n).2.le⟩)
    have hux_tend : Tendsto (fun n : ℕ ↦ ux τ (c n)) atTop (𝓝 (ux τ (F τ))) :=
      (hux_cont (τ, F τ) ⟨hτ_Ioc, le_rfl⟩).tendsto.comp hpt_tend
    exact le_of_tendsto hux_tend (Eventually.of_forall hc_le)
  intro τ hτ
  rcases lt_or_eq_of_le hτ.2 with hlt | rfl
  · have h_le := hIoo τ ⟨hτ.1, hlt⟩
    linarith
  · let sn : ℕ → ℝ := fun n ↦ τ - τ / ((n : ℝ) + 2)
    have hsn_mem : ∀ n : ℕ, sn n ∈ Set.Ioo (0 : ℝ) τ := fun n ↦ by
      have h1 : τ / ((n : ℝ) + 2) < τ := div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h2 : 0 < τ / ((n : ℝ) + 2) := div_pos hT (by positivity)
      exact ⟨by dsimp [sn]; linarith, by dsimp [sn]; linarith⟩
    have hsn_tend : Tendsto sn atTop (𝓝 τ) := by
      have hdiv : Tendsto (fun n : ℕ ↦ τ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sn] using tendsto_const_nhds.sub hdiv
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) τ ∧ p.2 ≤ F p.1}
    have hpt_tend : Tendsto (fun n : ℕ ↦ (sn n, F (sn n))) atTop (𝓝[S] (τ, F τ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hsn_tend.prodMk_nhds (hF.continuousAt.tendsto.comp hsn_tend))
        (Eventually.of_forall fun n ↦ ⟨⟨(hsn_mem n).1, (hsn_mem n).2.le⟩, le_rfl⟩)
    have hux_tend : Tendsto (fun n : ℕ ↦ ux (sn n) (F (sn n))) atTop (𝓝 (ux τ (F τ))) :=
      (hux_cont (τ, F τ) ⟨⟨hT, le_rfl⟩, le_rfl⟩).tendsto.comp hpt_tend
    have hT_le : ux τ (F τ) ≤ 0 :=
      le_of_tendsto hux_tend (Eventually.of_forall fun n ↦ hIoo (sn n) (hsn_mem n))
    linarith

/-- **Lebesgue-density identification of the moving-boundary hitting law**: on `Ioc 0 T`, the
finite-part hitting measure `movingBoundaryPassageLaw x₀ F W P` has Lebesgue density
`-(1 / 2) * ux τ (F τ)`. -/
theorem movingBoundaryPassageLaw_restrict_eq_withDensity
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F F' : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {T : ℝ} (hT : 0 < T) (hF_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt F (F' t) t)
    (hF'_cont : ContinuousOn F' (Set.Ioo (0 : ℝ) T)) {u ux ut : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hux_cont : ContinuousOn (Function.uncurry ux)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hut_cont : ContinuousOn (Function.uncurry ut)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hu_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t,
      DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hu_dt : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hu_dx : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun y ↦ u t y) (ux t x) x)
    (hu_dxx : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun y ↦ ux t y) (2 * ut t x) x)
    (hu_right : ∀ t ∈ Set.Ioc (0 : ℝ) T, u t (F t) = 0)
    (hu_eq : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x < F t, u t x = movingBoundaryKilledDensity x₀ F W P t x)
    (hflux_far : ∀ s₁ s₂, 0 < s₁ → s₁ ≤ s₂ → s₂ < T →
      Tendsto (fun a ↦ ∫ τ in s₁..s₂, ux τ a) atBot (𝓝 0)) :
    (movingBoundaryPassageLaw x₀ F W P).restrict (Set.Ioc (0 : ℝ) T) =
      (volume.restrict (Set.Ioc (0 : ℝ) T)).withDensity
        (fun τ ↦ ENNReal.ofReal (-(1 / 2 : ℝ) * ux τ (F τ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ := movingBoundaryPassageLaw x₀ F W P
  let f : ℝ → ℝ := fun τ ↦ -(1 / 2 : ℝ) * ux τ (F τ)
  let μ₁ : Measure ℝ := σ.restrict (Set.Ioc (0 : ℝ) T)
  let μ₂ : Measure ℝ := (volume.restrict (Set.Ioc (0 : ℝ) T)).withDensity
    (fun τ ↦ ENNReal.ofReal (f τ))
  have hf_nn : ∀ τ ∈ Set.Ioc (0 : ℝ) T, 0 ≤ f τ :=
    flux_nonneg_of_movingBoundary_heat hW hcont h0 hF hx₀ hT hu_cont hux_cont hu_dx hu_right hu_eq
  have hf_cont : ContinuousOn f (Set.Ioc (0 : ℝ) T) :=
    continuousOn_const.mul (hux_cont.comp (continuousOn_id.prodMk hF.continuousOn) fun τ hτ ↦
      ⟨hτ, le_rfl⟩)
  have hσ_T : σ {T} = 0 := movingBoundaryPassageLaw_singleton_eq_zero hW hcont h0 hF hx₀ hT
  have hμ₁_T : μ₁ {T} = 0 := by
    dsimp only [μ₁]
    rw [Measure.restrict_apply (measurableSet_singleton T)]
    exact measure_mono_null Set.inter_subset_left hσ_T
  have hμ₂_T : μ₂ {T} = 0 := by
    have hvol : (volume.restrict (Set.Ioc (0 : ℝ) T)) {T} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton T)]
      exact measure_mono_null Set.inter_subset_left volume_singleton
    dsimp only [μ₂]
    rw [withDensity_apply _ (measurableSet_singleton T),
      Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure]
  have hμ₁_compl : μ₁ (Set.Ioc (0 : ℝ) T)ᶜ = 0 := by
    dsimp only [μ₁]
    rw [Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty]
  have hμ₂_compl : μ₂ (Set.Ioc (0 : ℝ) T)ᶜ = 0 := by
    have hvol : (volume.restrict (Set.Ioc (0 : ℝ) T)) (Set.Ioc (0 : ℝ) T)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty]
    dsimp only [μ₂]
    rw [withDensity_apply _ measurableSet_Ioc.compl,
      Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure]
  have h_Ico_sub : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ → s₂ ≤ T →
      μ₁ (Set.Ico s₁ s₂) = μ₂ (Set.Ico s₁ s₂) := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂
    have h_flux := probReal_movingBoundaryPassageTime_Ico_eq_integral_flux hW hcont h0 hF hx₀ hT
      hF_diff hF'_cont hu_cont hux_cont hut_cont hu_diff hu_dt hu_dx hu_dxx hu_right hu_eq
      hflux_far hs₁ hs₁₂ hs₂
    have hsub : Set.Ico s₁ s₂ ⊆ Set.Ioc (0 : ℝ) T := fun x hx ↦
      ⟨hs₁.trans_le hx.1, hx.2.le.trans hs₂⟩
    have h1 : μ₁ (Set.Ico s₁ s₂) = ENNReal.ofReal (σ.real (Set.Ico s₁ s₂)) := by
      dsimp only [μ₁]
      rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top σ _)]
    have h2 : μ₂ (Set.Ico s₁ s₂) = ENNReal.ofReal (∫ τ in s₁..s₂, f τ) := by
      dsimp only [μ₂]
      rw [withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
        Set.inter_eq_left.mpr hsub]
      have hc_cc : ContinuousOn f (Set.Icc s₁ s₂) := hf_cont.mono fun x hx ↦
        ⟨hs₁.trans_le hx.1, hx.2.trans hs₂⟩
      have hint_f : IntegrableOn f (Set.Ioc s₁ s₂) volume :=
        (hc_cc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hcongr : ∫⁻ x in Set.Ico s₁ s₂, ENNReal.ofReal (f x) =
          ∫⁻ x in Set.Ioc s₁ s₂, ENNReal.ofReal (f x) :=
        setLIntegral_congr Ico_ae_eq_Ioc
      have hint_eq : ENNReal.ofReal (∫ x in Set.Ioc s₁ s₂, f x) =
          ∫⁻ x in Set.Ioc s₁ s₂, ENNReal.ofReal (f x) :=
        ofReal_integral_eq_lintegral_ofReal hint_f
          ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
            hf_nn x ⟨hs₁.trans_le hx.1.le, hx.2.trans hs₂⟩)
      rw [intervalIntegral.integral_of_le hs₁₂, hcongr, ← hint_eq]
    rw [h1, h2, h_flux]
  have h_Ioo_zero : ∀ b : ℝ, 0 < b → b ≤ T → μ₁ (Set.Ioo 0 b) = μ₂ (Set.Ioo 0 b) := by
    intro b hb hbT
    let an : ℕ → ℝ := fun n ↦ b / ((n : ℝ) + 2)
    have han_pos : ∀ n : ℕ, 0 < an n := fun n ↦ div_pos hb (by positivity)
    have han_le : ∀ n : ℕ, an n ≤ b := fun n ↦
      div_le_self hb.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have han_anti : Antitone an := fun m n hmn ↦
      div_le_div_of_nonneg_left hb.le (by positivity) (by gcongr)
    have hiUnion : (⋃ n : ℕ, Set.Ico (an n) b) = Set.Ioo 0 b := by
      ext τ; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ioo]
      constructor
      · rintro ⟨n, h1, h2⟩; exact ⟨(han_pos n).trans_le h1, h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (b / τ)
        refine ⟨N, ?_, h2⟩
        have hlt : b / ((N : ℝ) + 2) < τ := (div_lt_comm₀ h1 (by positivity)).mp (by linarith)
        exact hlt.le
    have hmono : Monotone (fun n : ℕ ↦ Set.Ico (an n) b) := fun m n hmn ↦
      Set.Ico_subset_Ico_left (han_anti hmn)
    rw [← hiUnion, hmono.measure_iUnion, hmono.measure_iUnion]
    congr 1; ext n
    exact h_Ico_sub (an n) b (han_pos n) (han_le n) hbT
  have h_drop_T : ∀ (μ : Measure ℝ), μ {T} = 0 → ∀ (S₁ S₂ : Set ℝ),
      S₁ ⊆ S₂ → S₂ ⊆ S₁ ∪ {T} → μ S₁ = μ S₂ := fun μ hT0 S₁ S₂ h12 h21 ↦
    le_antisymm (measure_mono h12)
      ((measure_mono h21).trans (measure_union_le S₁ {T} |>.trans_eq (by rw [hT0, add_zero])))
  have h_inter_Ioc : ∀ (μ : Measure ℝ), μ (Set.Ioc (0 : ℝ) T)ᶜ = 0 → ∀ (S : Set ℝ),
      μ S = μ (S ∩ Set.Ioc (0 : ℝ) T) := fun μ hcomp S ↦ by
    have hadd := measure_inter_add_sdiff S (t := Set.Ioc (0 : ℝ) T) measurableSet_Ioc (μ := μ)
    have hdiff : μ (S \ Set.Ioc (0 : ℝ) T) = 0 :=
      measure_mono_null (fun x hx ↦ hx.2) hcomp
    rw [hdiff, add_zero] at hadd
    exact hadd.symm
  have h_univ : μ₁ Set.univ = μ₂ Set.univ := by
    rw [h_inter_Ioc μ₁ hμ₁_compl Set.univ, h_inter_Ioc μ₂ hμ₂_compl Set.univ,
      Set.univ_inter]
    rw [← h_drop_T μ₁ hμ₁_T (Set.Ioo 0 T) (Set.Ioc 0 T) Set.Ioo_subset_Ioc_self
        (fun x hx ↦ by
          rcases lt_or_eq_of_le hx.2 with hlt | rfl
          · exact Or.inl ⟨hx.1, hlt⟩
          · exact Or.inr rfl),
      ← h_drop_T μ₂ hμ₂_T (Set.Ioo 0 T) (Set.Ioc 0 T) Set.Ioo_subset_Ioc_self
        (fun x hx ↦ by
          rcases lt_or_eq_of_le hx.2 with hlt | rfl
          · exact Or.inl ⟨hx.1, hlt⟩
          · exact Or.inr rfl)]
    exact h_Ioo_zero T hT le_rfl
  refine Measure.ext_of_Ico_finite μ₁ μ₂ h_univ fun a b hab ↦ ?_
  rw [h_inter_Ioc μ₁ hμ₁_compl (Set.Ico a b), h_inter_Ioc μ₂ hμ₂_compl (Set.Ico a b)]
  rcases le_or_gt b 0 with hb0 | hb0
  · have hempty : Set.Ico a b ∩ Set.Ioc (0 : ℝ) T = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx ↦ by linarith [hx.1.2, hx.2.1]
    rw [hempty, measure_empty, measure_empty]
  · rcases le_or_gt T a with haT | haT
    · have hsub : Set.Ico a b ∩ Set.Ioc (0 : ℝ) T ⊆ {T} := fun x hx ↦
        le_antisymm hx.2.2 (haT.trans hx.1.1)
      rw [measure_mono_null hsub hμ₁_T, measure_mono_null hsub hμ₂_T]
    · rcases lt_or_ge 0 a with ha0 | ha0
      · let b' : ℝ := min b T
        have hb'_le : a ≤ b' := le_min hab.le haT.le
        have h1 : Set.Ico a b' ⊆ Set.Ico a b ∩ Set.Ioc (0 : ℝ) T := fun x hx ↦
          ⟨⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩,
           ⟨ha0.trans_le hx.1, hx.2.le.trans (min_le_right _ _)⟩⟩
        have h2 : Set.Ico a b ∩ Set.Ioc (0 : ℝ) T ⊆ Set.Ico a b' ∪ {T} := fun x hx ↦ by
          rcases lt_or_eq_of_le hx.2.2 with hxT | rfl
          · exact Or.inl ⟨hx.1.1, lt_min hx.1.2 hxT⟩
          · exact Or.inr rfl
        rw [← h_drop_T μ₁ hμ₁_T (Set.Ico a b') _ h1 h2,
          ← h_drop_T μ₂ hμ₂_T (Set.Ico a b') _ h1 h2]
        exact h_Ico_sub a b' ha0 hb'_le (min_le_right _ _)
      · let b' : ℝ := min b T
        have hb'_pos : 0 < b' := lt_min hb0 hT
        have h1 : Set.Ioo 0 b' ⊆ Set.Ico a b ∩ Set.Ioc (0 : ℝ) T := fun x hx ↦
          ⟨⟨ha0.trans hx.1.le, hx.2.trans_le (min_le_left _ _)⟩,
           ⟨hx.1, hx.2.le.trans (min_le_right _ _)⟩⟩
        have h2 : Set.Ico a b ∩ Set.Ioc (0 : ℝ) T ⊆ Set.Ioo 0 b' ∪ {T} := fun x hx ↦ by
          rcases lt_or_eq_of_le hx.2.2 with hxT | rfl
          · exact Or.inl ⟨hx.2.1, lt_min hx.1.2 hxT⟩
          · exact Or.inr rfl
        rw [← h_drop_T μ₁ hμ₁_T (Set.Ioo 0 b') _ h1 h2,
          ← h_drop_T μ₂ hμ₂_T (Set.Ioo 0 b') _ h1 h2]
        exact h_Ioo_zero b' hb'_pos (min_le_right _ _)

/-- **Cumulative hitting-time flux formula on `Ioc 0 T`**: for every `t ∈ Ioc 0 T`,
`P.real {τ_F ≤ t} = ∫ τ in Set.Ioc 0 t, -(1 / 2) * ux τ (F τ)`. -/
theorem probReal_movingBoundaryPassageTime_le_eq_integral_flux
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F F' : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {T : ℝ} (hT : 0 < T) (hF_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt F (F' t) t)
    (hF'_cont : ContinuousOn F' (Set.Ioo (0 : ℝ) T)) {u ux ut : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hux_cont : ContinuousOn (Function.uncurry ux)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hut_cont : ContinuousOn (Function.uncurry ut)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hu_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t,
      DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hu_dt : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hu_dx : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun y ↦ u t y) (ux t x) x)
    (hu_dxx : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, HasDerivAt (fun y ↦ ux t y) (2 * ut t x) x)
    (hu_right : ∀ t ∈ Set.Ioc (0 : ℝ) T, u t (F t) = 0)
    (hu_eq : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x < F t, u t x = movingBoundaryKilledDensity x₀ F W P t x)
    (hflux_far : ∀ s₁ s₂, 0 < s₁ → s₁ ≤ s₂ → s₂ < T →
      Tendsto (fun a ↦ ∫ τ in s₁..s₂, ux τ a) atBot (𝓝 0))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) :
    P.real {ω | movingBoundaryPassageTime x₀ F W ω ≤ (Real.toNNReal t : WithTop ℝ≥0)} =
      ∫ τ in Set.Ioc (0 : ℝ) t, (-(1 / 2 : ℝ) * ux τ (F τ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let tnn : ℝ≥0 := Real.toNNReal t
  have htnn_coe : (tnn : ℝ) = t := Real.coe_toNNReal t ht.1.le
  let τ := movingBoundaryPassageTime x₀ F W
  let σ := movingBoundaryPassageLaw x₀ F W P
  let f : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * ux s (F s)
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hset : {ω | τ ω ≤ (tnn : WithTop ℝ≥0)} =
      {ω | τ ω < ⊤ ∧ (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∈ Set.Ioc (0 : ℝ) t} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · intro hle
      have hfin : τ ω < ⊤ := lt_of_le_of_lt hle (WithTop.coe_lt_top tnn)
      have hpos : 0 < τ ω := movingBoundaryPassageTime_pos_of_lt (hcont ω) hF (h0 ω) hx₀
      cases hval : τ ω with
      | top => exact False.elim ((hval ▸ hfin).false)
      | coe u =>
        rw [hval] at hle hpos
        simp only [WithTop.untopD_coe]
        exact ⟨WithTop.coe_lt_top u,
          NNReal.coe_pos.mpr (WithTop.coe_lt_coe.mp hpos),
          htnn_coe ▸ NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hle)⟩
    · rintro ⟨hfin, _, hut⟩
      cases hval : τ ω with
      | top => exact False.elim ((hval ▸ hfin).false)
      | coe u =>
        rw [hval, WithTop.untopD_coe] at hut
        exact WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp (htnn_coe.symm ▸ hut))
  have hσ_eq : P.real {ω | τ ω ≤ (tnn : WithTop ℝ≥0)} = σ.real (Set.Ioc 0 t) := by
    dsimp only [σ]
    rw [Measure.real_def, Measure.real_def,
      movingBoundaryPassageLaw_apply hW_meas hcont hF measurableSet_Ioc, hset]
  have hwd := movingBoundaryPassageLaw_restrict_eq_withDensity hW hcont h0 hF hx₀ hT hF_diff
    hF'_cont hu_cont hux_cont hut_cont hu_diff hu_dt hu_dx hu_dxx hu_right hu_eq hflux_far
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc (0 : ℝ) T := Set.Ioc_subset_Ioc_right ht.2
  have hmeas_eq : σ (Set.Ioc (0 : ℝ) t) =
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (f s) := by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioc (0 : ℝ) t)) hwd
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
      withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub] at h1
    exact h1
  have hf_nn : ∀ s ∈ Set.Ioc (0 : ℝ) T, 0 ≤ f s :=
    flux_nonneg_of_movingBoundary_heat hW hcont h0 hF hx₀ hT hu_cont hux_cont hu_dx hu_right hu_eq
  have hf_cont : ContinuousOn f (Set.Ioc (0 : ℝ) T) :=
    continuousOn_const.mul (hux_cont.comp (continuousOn_id.prodMk hF.continuousOn) fun s hs ↦
      ⟨hs, le_rfl⟩)
  have hfm : AEMeasurable (fun s ↦ ENNReal.ofReal (f s)) (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    ((hf_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc).aemeasurable.ennreal_ofReal
  have hto := integral_toReal hfm (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
  have hcongr : ∫ s in Set.Ioc (0 : ℝ) t, (ENNReal.ofReal (f s)).toReal =
      ∫ s in Set.Ioc (0 : ℝ) t, f s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      ENNReal.toReal_ofReal (hf_nn s (hsub hs))
  rw [hσ_eq, Measure.real_def, hmeas_eq, ← hto, hcongr]

end MovingWedgeFlux

/-! ### 2. Domain-Authentic Wiener-Space Witnesses -/

section Witnesses

private lemma differentiableAt_brownianHeatKernel_pair {t x : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) (t, x) := by
  have h_op : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h_eq : (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) =ᶠ[𝓝 (t, x)]
      fun p ↦ (Real.sqrt (2 * Real.pi * p.1))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * p.1)) := by
    filter_upwards [h_op.mem_nhds ht] with p hp
    exact brownianHeatKernel_eq_of_pos hp p.2
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h_eq
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (Real.sqrt (2 * Real.pi * p.1))⁻¹) (t, x) := by
    refine DifferentiableAt.inv ?_
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht)).ne'
    exact (differentiableAt_const _ |>.mul differentiableAt_fst).sqrt
      (mul_pos (mul_pos two_pos Real.pi_pos) ht).ne'
  have h2_num : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -p.2 ^ 2) (t, x) :=
    (differentiableAt_snd.pow 2).neg
  have h2_den : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ 2 * p.1) (t, x) :=
    differentiableAt_fst.const_mul 2
  have h2_quot : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -p.2 ^ 2 / (2 * p.1)) (t, x) :=
    (h2_num.mul (h2_den.inv (mul_pos (two_pos : (0 : ℝ) < 2) ht).ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp only [Pi.mul_apply, Pi.inv_apply]; ring)
  have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.exp (-p.2 ^ 2 / (2 * p.1))) (t, x) :=
    Real.differentiableAt_exp.comp (t, x) h2_quot
  exact h1.mul h2

/-- **Domain-authentic killed-density & boundary-flux witness on Wiener space**: on
`stdWienerInfinitePi` with `gluedWienerProcess` and constant barrier `F ≡ 1` from `x₀ = 0`, the
Bachelier reflection kernel `G(t, x) - G(t, 2 - x)` coincides with
`movingBoundaryKilledDensity 0 (fun _ ↦ 1) gluedWienerProcess stdWienerInfinitePi t x`, and the
finite-part hitting measure restricted to `(0, 1]` has exact Lévy density
`τ⁻¹ * G(τ, 1)` (`levyPDFReal 0 1 τ`). -/
theorem exists_gluedWiener_movingBoundary_killedDensity_witness :
    let u : ℝ → ℝ → ℝ := fun t x ↦ brownianHeatKernel t x - brownianHeatKernel t (2 - x)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x < (1 : ℝ),
        u t x = movingBoundaryKilledDensity 0 (fun _ ↦ 1) gluedWienerProcess
          stdWienerInfinitePi t x) ∧
      (movingBoundaryPassageLaw 0 (fun _ ↦ 1) gluedWienerProcess
          stdWienerInfinitePi).restrict (Set.Ioc (0 : ℝ) 1) =
        (volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity
          (fun τ ↦ ENNReal.ofReal (τ⁻¹ * brownianHeatKernel τ 1)) ∧
      stdWienerInfinitePi.real
          {ω | movingBoundaryPassageTime 0 (fun _ ↦ 1) gluedWienerProcess ω ≤
            ((1 : ℝ≥0) : WithTop ℝ≥0)} =
        ∫ τ in Set.Ioc (0 : ℝ) 1, τ⁻¹ * brownianHeatKernel τ 1 := by
  intro u
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hmeas
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hcont := continuous_gluedWienerProcess
  have h0 := gluedWienerProcess_zero
  let F : ℝ → ℝ := fun _ ↦ 1
  let ux : ℝ → ℝ → ℝ := fun t x ↦
    -(x / t) * brownianHeatKernel t x - ((2 - x) / t) * brownianHeatKernel t (2 - x)
  let ut : ℝ → ℝ → ℝ := fun t x ↦
    (1 / 2 : ℝ) * (x ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t x -
      (1 / 2 : ℝ) * ((2 - x) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (2 - x)
  have hF_cont : Continuous F := continuous_const
  have hF_lip : LipschitzOnWith 0 F (Set.Icc 0 1) :=
    (LipschitzWith.const' 1).lipschitzOnWith
  have hF_diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (0 : ℝ) t :=
    fun t _ ↦ hasDerivAt_const t 1
  have hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ≤ F p.1} := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2)
        {p : ℝ × ℝ | 0 < p.1} := continuousOn_brownianHeatKernel
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 (2 - p.2))
        {p : ℝ × ℝ | 0 < p.1} :=
      h1.comp (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
        fun p hp ↦ hp
    exact (h1.sub h2).mono fun p hp ↦ hp.1.1
  have hux_cont : ContinuousOn (Function.uncurry ux)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ≤ F p.1} := by
    have hsub : {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ≤ F p.1} ⊆
        {p : ℝ × ℝ | 0 < p.1} := fun p hp ↦ hp.1.1
    refine ContinuousOn.mono ?_ hsub
    have hG1 : ContinuousOn (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2)
        {p : ℝ × ℝ | 0 < p.1} := continuousOn_brownianHeatKernel
    have hG2 : ContinuousOn (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 (2 - p.2))
        {p : ℝ × ℝ | 0 < p.1} :=
      hG1.comp (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
        fun p hp ↦ hp
    have hq1 : ContinuousOn (fun p : ℝ × ℝ ↦ -(p.2 / p.1)) {p : ℝ × ℝ | 0 < p.1} :=
      (continuousOn_snd.div continuousOn_fst fun p hp ↦ ne_of_gt hp).neg
    have hq2 : ContinuousOn (fun p : ℝ × ℝ ↦ (2 - p.2) / p.1) {p : ℝ × ℝ | 0 < p.1} :=
      (continuousOn_const.sub continuousOn_snd).div continuousOn_fst fun p hp ↦ ne_of_gt hp
    exact (hq1.mul hG1).sub (hq2.mul hG2)
  have hut_cont : ContinuousOn (Function.uncurry ut)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ≤ F p.1} := by
    have hsub : {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ≤ F p.1} ⊆
        {p : ℝ × ℝ | 0 < p.1} := fun p hp ↦ hp.1.1
    refine ContinuousOn.mono ?_ hsub
    have hG1 : ContinuousOn (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2)
        {p : ℝ × ℝ | 0 < p.1} := continuousOn_brownianHeatKernel
    have hG2 : ContinuousOn (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 (2 - p.2))
        {p : ℝ × ℝ | 0 < p.1} :=
      hG1.comp (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
        fun p hp ↦ hp
    have hinv : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / p.1)) {p : ℝ × ℝ | 0 < p.1} :=
      continuousOn_const.div continuousOn_fst fun p hp ↦ ne_of_gt hp
    have hinv2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ 2) {p : ℝ × ℝ | 0 < p.1} :=
      continuousOn_fst.pow 2
    have hq1 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (p.2 ^ 2 / p.1 ^ 2 - 1 / p.1))
        {p : ℝ × ℝ | 0 < p.1} :=
      continuousOn_const.mul
        (((continuousOn_snd.pow 2).div hinv2 fun p hp ↦ pow_ne_zero 2 (ne_of_gt hp)).sub hinv)
    have hq2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ((2 - p.2) ^ 2 / p.1 ^ 2 - 1 / p.1))
        {p : ℝ × ℝ | 0 < p.1} :=
      continuousOn_const.mul
        ((((continuousOn_const.sub continuousOn_snd).pow 2).div hinv2
          fun p hp ↦ pow_ne_zero 2 (ne_of_gt hp)).sub hinv)
    exact (hq1.mul hG1).sub (hq2.mul hG2)
  have hu_diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x < F t,
      DifferentiableAt ℝ (Function.uncurry u) (t, x) := fun t ht x _ ↦ by
    have h1 := differentiableAt_brownianHeatKernel_pair (x := x) ht.1
    have h2 := (differentiableAt_brownianHeatKernel_pair (x := 2 - x) ht.1).comp (t, x)
      ((differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, x))).prodMk
        ((differentiableAt_const (2 : ℝ)).sub
          (differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, x)))))
    exact h1.sub h2
  have hu_space : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x < F t, ContDiffAt ℝ 2 (u t) x := fun t _ x _ ↦
    ((contDiff_brownianHeatKernel (k := 2) t).contDiffAt).sub
      (((contDiff_brownianHeatKernel (k := 2) t).comp (contDiff_const.sub contDiff_id)).contDiffAt)
  have hu_dt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x < F t,
      HasDerivAt (fun s ↦ u s x) (ut t x) t := fun t ht x _ ↦
    (hasDerivAt_brownianHeatKernel_time ht.1 x).sub
      (hasDerivAt_brownianHeatKernel_time ht.1 (2 - x))
  have hu_dx : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x < F t,
      HasDerivAt (fun y ↦ u t y) (ux t x) x := fun t ht x _ ↦ by
    have h1 := hasDerivAt_brownianHeatKernel_space ht.1 x
    have h2 := (hasDerivAt_brownianHeatKernel_space ht.1 (2 - x)).comp x
      ((hasDerivAt_id x).const_sub 2)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [ux]; ring
  have hu_dxx : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x < F t,
      HasDerivAt (fun y ↦ ux t y) (2 * ut t x) x := fun t ht x _ ↦ by
    have h1 := ((hasDerivAt_id x).div_const t).neg.mul
      (hasDerivAt_brownianHeatKernel_space ht.1 x)
    have h2 := (((hasDerivAt_id x).const_sub 2).div_const t).mul
      ((hasDerivAt_brownianHeatKernel_space ht.1 (2 - x)).comp x
        ((hasDerivAt_id x).const_sub 2))
    refine (h1.sub h2).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, Function.comp_apply, ut]
    field_simp [ht.1.ne']
    ring
  have hu_heat : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x < F t,
      deriv (fun s ↦ u s x) t = (1 / 2 : ℝ) * deriv (deriv (u t)) x := fun t ht x hx ↦ by
    have h_ev : deriv (u t) =ᶠ[𝓝 x] ux t := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact (hu_dx t ht y hy).deriv
    rw [(hu_dt t ht x hx).deriv, h_ev.deriv_eq, (hu_dxx t ht x hx).deriv]
    ring
  have hright : ∀ t ∈ Set.Ioc (0 : ℝ) 1, u t (F t) = 0 := fun t _ ↦ by
    dsimp only [u, F]; norm_num
  have hneg_inf : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ t ∈ Set.Icc t₀ 1,
      |u t (F t - R)| ≤ ε := by
    intro t₀ ht₀ ε hε
    let δ : ℝ := max (2 / (ε / 2)) ((Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ + 1)
    have hδ : 0 < δ := lt_of_lt_of_le (div_pos two_pos (half_pos hε)) (le_max_left _ _)
    refine ⟨δ + 1, fun R hR t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht₀.1.trans_le ht.1
    have hz1 : δ ≤ |F t - R| := by
      have h1 : F t - R ≤ -δ := by dsimp [F]; linarith
      exact (by linarith : δ ≤ -(F t - R)).trans (neg_le_abs _)
    have hz2 : δ ≤ |2 - (F t - R)| := by
      have h1 : δ ≤ 2 - (F t - R) := by dsimp [F]; linarith
      exact h1.trans (le_abs_self _)
    have h_bd : ∀ z : ℝ, δ ≤ |z| → brownianHeatKernel t z ≤ ε / 2 := fun z hz ↦ by
      have hG := brownianHeatKernel_bound_of_ge ht_pos hδ hz
      have h_left : (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ ≤ ε / 2 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le, inv_le_comm₀ (by positivity)
          (half_pos hε)]
        have hδ_ge : (Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ ≤ δ :=
          (by linarith : (Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ ≤
            (Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ + 1).trans (le_max_right _ _)
        have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        calc (ε / 2)⁻¹ = Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ := by
              field_simp [hpi_ne, (half_pos hε).ne']
          _ ≤ Real.sqrt (2 * Real.pi) * δ :=
              mul_le_mul_of_nonneg_left hδ_ge (Real.sqrt_nonneg _)
      have h_right : 2 / δ ≤ ε / 2 := by
        rw [div_le_iff₀ hδ]
        have h2 : 2 / (ε / 2) ≤ δ := le_max_left _ _
        exact (div_le_iff₀ (half_pos hε)).mp h2 |>.trans_eq (mul_comm δ (ε / 2))
      exact hG.trans (max_le h_left h_right)
    have h1 := h_bd (F t - R) hz1
    have h2 := h_bd (2 - (F t - R)) hz2
    have htri : |u t (F t - R)| ≤
        |brownianHeatKernel t (F t - R)| + |brownianHeatKernel t (2 - (F t - R))| :=
      abs_sub _ _
    rw [abs_of_nonneg (brownianHeatKernel_nonneg _ _),
      abs_of_nonneg (brownianHeatKernel_nonneg _ _)] at htri
    linarith
  have hinit : ∀ ε > 0, ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ∀ x ≤ F t,
      |u t x - brownianHeatKernel t (x - 0)| ≤ ε := by
    intro ε hε
    let C : ℝ := 8 / Real.sqrt (2 * Real.pi)
    have hC_pos : 0 < C := by positivity
    let t₁ : ℝ := min (1 / 2 : ℝ) (ε / C)
    have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (div_pos hε hC_pos)
    have ht₁_lt : t₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨t₁, ⟨ht₁_pos, ht₁_lt⟩, fun t ht x hx ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    have ht_le1 : t ≤ 1 := ht.2.trans ht₁_lt.le
    have hz : 1 ≤ 2 - x := by dsimp [F] at hx; linarith
    have hexp_le : Real.exp (-(2 - x) ^ 2 / (2 * t)) ≤ 8 * t ^ 2 := by
      have hw : (0 : ℝ) ≤ 1 / (2 * t) := (div_pos one_pos (mul_pos two_pos ht_pos)).le
      have hsum := Real.sum_le_exp_of_nonneg hw 3
      have hterm : (1 / (2 * t)) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (1 / (2 * t)) := by
        have hsingle := Finset.single_le_sum
          (f := fun i ↦ (1 / (2 * t)) ^ i / (Nat.factorial i : ℝ))
          (fun i _ ↦ div_nonneg (pow_nonneg hw i) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (by omega : 2 < 3))
        exact hsingle.trans hsum
      have h1 : 1 / (8 * t ^ 2) ≤ Real.exp (1 / (2 * t)) := by
        refine le_trans (le_of_eq ?_) hterm
        norm_num [Nat.factorial]; ring
      have h2 : Real.exp (-(1 / (2 * t))) ≤ 8 * t ^ 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (mul_pos (by norm_num) (pow_pos ht_pos 2))]
        simpa [one_div] using h1
      have harg : -(2 - x) ^ 2 / (2 * t) ≤ -(1 / (2 * t)) := by
        rw [neg_div, neg_le_neg_iff]
        refine div_le_div_of_nonneg_right ?_ (mul_pos two_pos ht_pos).le
        nlinarith
      exact (Real.exp_le_exp.mpr harg).trans h2
    have hsqrt_ge : Real.sqrt (2 * Real.pi) * t ≤ Real.sqrt (2 * Real.pi * t) := by
      rw [Real.sqrt_mul (mul_pos two_pos Real.pi_pos).le t]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hsq : t ^ 2 ≤ t := by nlinarith [ht_pos]
      exact Real.le_sqrt_of_sq_le hsq
    have hG_bd : brownianHeatKernel t (2 - x) ≤ C * t := by
      rw [brownianHeatKernel_eq_of_pos ht_pos (2 - x)]
      have hinv : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ (Real.sqrt (2 * Real.pi) * t)⁻¹ :=
        inv_anti₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) ht_pos) hsqrt_ge
      calc (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(2 - x) ^ 2 / (2 * t))
          ≤ (Real.sqrt (2 * Real.pi) * t)⁻¹ * (8 * t ^ 2) :=
            mul_le_mul hinv hexp_le (Real.exp_pos _).le
              (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) ht_pos.le))
        _ = C * t := by dsimp [C]; field_simp [ht_pos.ne']
    have hsub_eq : |u t x - brownianHeatKernel t (x - 0)| = brownianHeatKernel t (2 - x) := by
      dsimp only [u]; rw [sub_zero, sub_sub_cancel_left, abs_neg,
        abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
    have ht_eps : C * t ≤ ε := by
      have hle : t ≤ ε / C := ht.2.trans (min_le_right _ _)
      calc C * t ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hle hC_pos.le
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    exact hsub_eq ▸ hG_bd.trans ht_eps
  have hu_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x < F t,
      u t x = movingBoundaryKilledDensity 0 F gluedWienerProcess stdWienerInfinitePi t x :=
    eq_movingBoundaryKilledDensity_of_heat_eq hW hcont h0 hF_cont zero_lt_one one_pos hF_lip
      (fun t ht ↦ (hF_diff t ht).differentiableAt) hu_cont hu_diff hu_space hu_heat hright
      hneg_inf hinit
  have hflux_far : ∀ s₁ s₂, 0 < s₁ → s₁ ≤ s₂ → s₂ < 1 →
      Tendsto (fun a ↦ ∫ τ in s₁..s₂, ux τ a) atBot (𝓝 0) := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂
    let C_flux : ℝ := 4 / Real.sqrt (2 * Real.pi * s₁) * (s₂ - s₁)
    have h_bd_pt : ∀ {τ z : ℝ}, s₁ ≤ τ → z ≠ 0 →
        |(z / τ) * brownianHeatKernel τ z| ≤ (2 / Real.sqrt (2 * Real.pi * s₁)) * |z|⁻¹ := by
      intro τ z hτ hz
      have hτ_pos : 0 < τ := hs₁.trans_le hτ
      have hz_pos : 0 < |z| := abs_pos.mpr hz
      have hexp : Real.exp (-z ^ 2 / (2 * τ)) ≤ 2 * τ / z ^ 2 := by
        have h1 : z ^ 2 / (2 * τ) ≤ Real.exp (z ^ 2 / (2 * τ)) := by
          linarith [Real.add_one_le_exp (z ^ 2 / (2 * τ))]
        rw [show -z ^ 2 / (2 * τ) = -(z ^ 2 / (2 * τ)) by ring, Real.exp_neg,
          inv_le_comm₀ (Real.exp_pos _) (div_pos (by positivity) (sq_pos_iff.mpr hz))]
        simpa [inv_div] using h1
      rw [brownianHeatKernel_eq_of_pos hτ_pos z, abs_mul, abs_mul, abs_div,
        abs_of_pos hτ_pos, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
        abs_of_pos (Real.exp_pos _)]
      have h_mul := mul_le_mul_of_nonneg_left hexp
        (mul_nonneg (div_nonneg hz_pos.le hτ_pos.le) (by positivity))
      have h_eq1 : |z| / τ * (Real.sqrt (2 * Real.pi * τ))⁻¹ * (2 * τ / z ^ 2) =
          (2 / Real.sqrt (2 * Real.pi * τ)) * |z|⁻¹ := by
        have hz2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
        rw [hz2]
        field_simp [hτ_pos.ne', hz_pos.ne',
          (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hτ_pos)).ne']
      have h_inv : 2 / Real.sqrt (2 * Real.pi * τ) ≤ 2 / Real.sqrt (2 * Real.pi * s₁) :=
        div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
      calc |z| / τ * ((Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-z ^ 2 / (2 * τ)))
          ≤ |z| / τ * ((Real.sqrt (2 * Real.pi * τ))⁻¹ * (2 * τ / z ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _)))
              (div_nonneg hz_pos.le hτ_pos.le)
        _ = |z| / τ * (Real.sqrt (2 * Real.pi * τ))⁻¹ * (2 * τ / z ^ 2) := by ring
        _ = (2 / Real.sqrt (2 * Real.pi * τ)) * |z|⁻¹ := h_eq1
        _ ≤ (2 / Real.sqrt (2 * Real.pi * s₁)) * |z|⁻¹ :=
            mul_le_mul_of_nonneg_right h_inv (by positivity)
    have h_ev : ∀ᶠ a : ℝ in atBot,
        ‖(∫ τ in s₁..s₂, ux τ a) - 0‖ ≤ C_flux * (-a)⁻¹ := by
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with a ha
      have ha_neg : a ≤ -1 := ha
      have ha_ne : a ≠ 0 := by linarith
      have h2a_ne : 2 - a ≠ 0 := by linarith
      have h_inv_le : |2 - a|⁻¹ ≤ (-a)⁻¹ := by
        have h1 : -a ≤ |2 - a| := (by linarith : -a ≤ 2 - a).trans (le_abs_self _)
        exact inv_anti₀ (by linarith) h1
      have h_abs_a : |a| = -a := abs_of_neg (by linarith)
      have h_int_bd : ∀ τ ∈ Set.uIoc s₁ s₂,
          ‖ux τ a‖ ≤ 4 / Real.sqrt (2 * Real.pi * s₁) * (-a)⁻¹ := by
        intro τ hτ
        rw [Set.uIoc_of_le hs₁₂] at hτ
        have h1 := h_bd_pt hτ.1.le ha_ne
        have h2 := h_bd_pt hτ.1.le h2a_ne
        rw [h_abs_a] at h1
        have h2' : |((2 - a) / τ) * brownianHeatKernel τ (2 - a)| ≤
            (2 / Real.sqrt (2 * Real.pi * s₁)) * (-a)⁻¹ :=
          h2.trans (mul_le_mul_of_nonneg_left h_inv_le (by positivity))
        rw [Real.norm_eq_abs]
        have htri : |ux τ a| ≤ |-(a / τ) * brownianHeatKernel τ a| +
            |((2 - a) / τ) * brownianHeatKernel τ (2 - a)| := by
          dsimp only [ux]; exact abs_sub _ _
        rw [neg_mul, abs_neg] at htri
        have hsum : (2 / Real.sqrt (2 * Real.pi * s₁)) * (-a)⁻¹ +
            (2 / Real.sqrt (2 * Real.pi * s₁)) * (-a)⁻¹ =
            4 / Real.sqrt (2 * Real.pi * s₁) * (-a)⁻¹ := by ring
        linarith
      simpa [sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs₁₂), C_flux,
        mul_assoc, mul_comm, mul_left_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const h_int_bd
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev ?_
    have h_neg_atTop : Tendsto (fun a : ℝ ↦ -a) atBot atTop := tendsto_neg_atBot_atTop
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h_neg_atTop)
  have h_flux_at_1 : ∀ τ : ℝ, -(1 / 2 : ℝ) * ux τ (F τ) = τ⁻¹ * brownianHeatKernel τ 1 := by
    intro τ
    dsimp only [ux, F]
    have h2 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h2]
    ring
  have hwd := movingBoundaryPassageLaw_restrict_eq_withDensity hW hcont h0 hF_cont zero_lt_one
    one_pos hF_diff continuousOn_const hu_cont hux_cont hut_cont hu_diff hu_dt hu_dx hu_dxx
    hright hu_eq hflux_far
  have hle : stdWienerInfinitePi.real
      {ω | movingBoundaryPassageTime 0 F gluedWienerProcess ω ≤ ((1 : ℝ≥0) : WithTop ℝ≥0)} =
      ∫ τ in Set.Ioc (0 : ℝ) 1, -(1 / 2 : ℝ) * ux τ (F τ) := by
    simpa using probReal_movingBoundaryPassageTime_le_eq_integral_flux hW hcont h0 hF_cont
      zero_lt_one one_pos hF_diff continuousOn_const hu_cont hux_cont hut_cont hu_diff hu_dt
      hu_dx hu_dxx hright hu_eq hflux_far ⟨zero_lt_one, le_rfl⟩
  simp_rw [h_flux_at_1] at hwd hle
  exact ⟨inferInstance, hu_eq, hwd, hle⟩

/-- **Negative sharpness witness for the Dirichlet boundary condition**: on `stdWienerInfinitePi`
with `gluedWienerProcess`, `F ≡ 1`, `x₀ = 0`, and `T = 1`, the free heat kernel
`v t x = brownianHeatKernel t x` satisfies joint continuity, the interior 1D heat PDE, uniform
far-field decay, and exact `t ↓ 0` initial convergence to `brownianHeatKernel t (x - 0)`, yet
`v 1 1 > 0` and
`v 1 0 ≠ movingBoundaryKilledDensity 0 (fun _ ↦ 1) gluedWienerProcess stdWienerInfinitePi 1 0`. -/
theorem exists_gluedWiener_movingBoundary_nonuniqueness_without_boundary :
    let v : ℝ → ℝ → ℝ := fun t x ↦ brownianHeatKernel t x
    ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ≤ (1 : ℝ)} ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x < (1 : ℝ),
        DifferentiableAt ℝ (Function.uncurry v) (t, x) ∧
        ContDiffAt ℝ 2 (v t) x ∧
        deriv (fun s ↦ v s x) t = (1 / 2 : ℝ) * deriv (deriv (v t)) x) ∧
      (∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ t ∈ Set.Icc t₀ 1,
        |v t (1 - R)| ≤ ε) ∧
      (∀ ε > 0, ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ∀ x ≤ (1 : ℝ),
        |v t x - brownianHeatKernel t (x - 0)| ≤ ε) ∧
      0 < v 1 1 ∧
      v 1 0 ≠ movingBoundaryKilledDensity 0 (fun _ ↦ 1) gluedWienerProcess
        stdWienerInfinitePi 1 0 := by
  intro v
  obtain ⟨_, hu_eq, _, _⟩ := exists_gluedWiener_movingBoundary_killedDensity_witness
  refine ⟨?_, ?_, ?_, ?_, brownianHeatKernel_pos one_pos 1, ?_⟩
  · exact continuousOn_brownianHeatKernel.mono fun p hp ↦ hp.1.1
  · intro t ht x _
    refine ⟨differentiableAt_brownianHeatKernel_pair ht.1,
      (contDiff_brownianHeatKernel (k := 2) t).contDiffAt, ?_⟩
    exact brownianHeatKernel_heat_eq ht.1 x
  · intro t₀ ht₀ ε hε
    let δ : ℝ := max (2 / ε) ((Real.sqrt (2 * Real.pi) * ε)⁻¹ + 1)
    have hδ : 0 < δ := lt_of_lt_of_le (div_pos two_pos hε) (le_max_left _ _)
    refine ⟨δ + 1, fun R hR t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht₀.1.trans_le ht.1
    have hz : δ ≤ |1 - R| := by
      have h1 : 1 - R ≤ -δ := by linarith
      exact (by linarith : δ ≤ -(1 - R)).trans (neg_le_abs _)
    have hG := brownianHeatKernel_bound_of_ge ht_pos hδ hz
    have h_left : (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ ≤ ε := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le, inv_le_comm₀ (by positivity) hε]
      have hδ_ge : (Real.sqrt (2 * Real.pi) * ε)⁻¹ ≤ δ :=
        (by linarith : (Real.sqrt (2 * Real.pi) * ε)⁻¹ ≤
          (Real.sqrt (2 * Real.pi) * ε)⁻¹ + 1).trans (le_max_right _ _)
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc ε⁻¹ = Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * ε)⁻¹ := by
            field_simp [hpi_ne, hε.ne']
        _ ≤ Real.sqrt (2 * Real.pi) * δ :=
            mul_le_mul_of_nonneg_left hδ_ge (Real.sqrt_nonneg _)
    have h_right : 2 / δ ≤ ε := by
      rw [div_le_iff₀ hδ]
      have h2 : 2 / ε ≤ δ := le_max_left _ _
      exact (div_le_iff₀ hε).mp h2 |>.trans_eq (mul_comm δ ε)
    rw [abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
    exact hG.trans (max_le h_left h_right)
  · intro ε hε
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ _ x _ ↦ ?_⟩
    simpa [v] using hε.le
  · have h_val := (hu_eq 1 ⟨zero_lt_one, le_rfl⟩ 0 zero_lt_one).symm
    rw [h_val]
    have hpos : 0 < brownianHeatKernel 1 (2 - 0) := brownianHeatKernel_pos one_pos _
    dsimp only [v]
    linarith

end Witnesses

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.probReal_movingBoundaryPassageTime_Ico_eq_integral_flux`. -/
alias probReal_movingBoundaryPassageTime_Ico_eq_integral_flux :=
  ProbabilityTheory.probReal_movingBoundaryPassageTime_Ico_eq_integral_flux

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.movingBoundaryPassageLaw_restrict_eq_withDensity`. -/
alias movingBoundaryPassageLaw_restrict_eq_withDensity :=
  ProbabilityTheory.movingBoundaryPassageLaw_restrict_eq_withDensity

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.probReal_movingBoundaryPassageTime_le_eq_integral_flux`. -/
alias probReal_movingBoundaryPassageTime_le_eq_integral_flux :=
  ProbabilityTheory.probReal_movingBoundaryPassageTime_le_eq_integral_flux

end TauCeti.Probability.IsFilteredPreBrownianReal

end



