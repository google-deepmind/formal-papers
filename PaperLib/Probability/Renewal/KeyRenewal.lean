module

public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Equation
public import TauCeti.Probability.Renewal.Lattice.Basic

import PaperLib.Probability.Renewal.Blackwell.NonLattice
import PaperLib.Probability.Renewal.VectorRadon.NonLattice
import PaperLib.Probability.StochasticProcess.Optional.Cadlag
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.Renewal.IntervalLimit
import TauCeti.Probability.Renewal.Lattice.Blackwell

/-!
# General Key Renewal Theorem and Renewal-Indexed Epoch Expectations

This module establishes the general Key Renewal Theorem on $\mathbb{R}_{\ge 0}$ in both the
non-lattice and lattice (arithmetic) regimes, together with renewal-indexed epoch expectation and
tail convolution identities for i.i.d. increment-mark pairs $(T_n, W_n)$:

1. **General non-lattice Key Renewal Theorem (monotone nonnegative forcing)**: combining
   `MeasureTheory.Measure.tendsto_renewalMeasure_Ioc_of_not_isLattice` with monotone forcing
   transfer (`MeasureTheory.Measure.tendsto_renewalConv_of_tendsto_measureReal_Ioc`).
2. **General non-lattice Key Renewal Theorem (DRI and càdlàg forcing)**: direct Riemann
   integrability criterion for half-line functions a.e. continuous and dominated by an antitone
   integrable envelope, general non-lattice DRI key renewal theorem via the Radon Blackwell
   reduction, and specialization to càdlàg forcing dominated by an antitone integrable envelope.
3. **General lattice Key Renewal Theorem**: exact discrete convolution formula at multiples of a
   lattice span, convergence along lattice multiples via Tannery's dominated convergence theorem for
   sums, lattice summability for antitone integrable forcing, floor-multiple domination, and
   eventual upper bounds along continuous time $t \to \infty$.
4. **Renewal-indexed epoch expectation and tail convolution identities**: for i.i.d. pairs
   $(T_n, W_n)$ with $P(T_0 = 0) < 1$, exact extended-Lebesgue, tail-probability, and dominated
   Bochner-integral formulas evaluating $(t - S_{N_t}, T_{N_t}, W_{N_t})$ as renewal convolutions
   against $U = \sum_{n=0}^\infty F^{*n}$.
5. **Non-vacuity and sharpness witnesses**: concrete unit-rate exponential (`nnrealExpMeasure 1`)
   non-lattice key renewal witness, deterministic unit-step (`Measure.dirac 1`) lattice key
   renewal witness, and sharpness counterexample showing the non-lattice limit fails on
   `Measure.dirac 1`.

## Main declarations

- `MeasureTheory.Measure.tendsto_renewalConv_of_not_isLattice`
- `MeasureTheory.isDirectlyRiemannIntegrable_of_abs_le_antitone`
- `MeasureTheory.Measure.tendsto_renewalConv_of_not_isLattice_of_isDirectlyRiemannIntegrable`
- `MeasureTheory.Measure.tendsto_renewalConv_of_not_isLattice_of_isCadlag_of_abs_le_antitone`
- `MeasureTheory.Measure.IsLatticeSpan.renewalConv_nat_mul_eq_sum`
- `MeasureTheory.Measure.IsLatticeSpan.tendsto_renewalConv_nat_mul`
- `MeasureTheory.summable_nat_mul_of_antitone_integrableOn`
- `MeasureTheory.Measure.IsLatticeSpan.renewalConv_le_renewalConv_floor_mul`
- `MeasureTheory.Measure.IsLatticeSpan.eventually_renewalConv_lt_of_antitone`
- `TauCeti.Probability.lintegral_renewalCountNat_eval_eq`
- `TauCeti.Probability.measureReal_renewalCountNat_mem_eq_renewalConv`
- `TauCeti.Probability.measureReal_renewalCountNat_gt_eq_renewalConv`
- `TauCeti.Probability.integrable_and_integral_renewalCountNat_eq_renewalConv`
- `TauCeti.Probability.integrable_and_integral_eval_renewalCountNat_eq_renewalConv`
- `MeasureTheory.Measure.not_isLattice_nnrealExpMeasure`
- `MeasureTheory.Measure.tendsto_renewalConv_nnrealExpMeasure_one_exp_neg`
- `MeasureTheory.Measure.tendsto_renewalConv_dirac_one_exp_neg`
- `MeasureTheory.Measure.not_tendsto_renewalConv_dirac_one_exp_neg`

## References

* Svante Janson, *On a central limit theorem in renewal theory*, arXiv:2305.13229 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. General Non-Lattice Key Renewal Theorem (Monotone, DRI, and Càdlàg Forcing) -/

section NonLatticeKeyRenewal

private lemma measure_singleton_zero_lt_one_of_not_isLattice {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hF : ¬ F.IsLattice) : F {0} < 1 := by
  by_contra hge
  push Not at hge
  have hae : ∀ᵐ x ∂F, x ∈ ({0} : Set ℝ≥0) :=
    (mem_ae_iff_prob_eq_one (measurableSet_singleton 0)).2 (le_antisymm prob_le_one hge)
  refine hF (Measure.isLattice_iff.2 ⟨1, ⟨one_pos, ?_⟩⟩)
  filter_upwards [hae] with x hx
  exact ⟨0, by simp [mem_singleton_iff.mp hx]⟩

/-- **General Non-Lattice Key Renewal Theorem (monotone nonnegative forcing)**: for a non-lattice
probability measure `F` on `ℝ≥0` and any antitone, nonnegative forcing `h : ℝ≥0 → ℝ` integrable
on `(0, ∞)`, `(h ∗ F.renewalMeasure) t` converges as `t → ∞` to
`((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), h x.toNNReal`. -/
theorem Measure.tendsto_renewalConv_of_not_isLattice
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ¬ F.IsLattice)
    {h : ℝ≥0 → ℝ} (hh : Antitone h) (h₀ : ∀ x, 0 ≤ h x)
    (hint : IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi 0)) :
    Tendsto (TauCeti.Probability.renewalConv h F.renewalMeasure) atTop
      (𝓝 (((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), h x.toNNReal)) :=
  F.tendsto_renewalConv_of_tendsto_measureReal_Ioc
    (measure_singleton_zero_lt_one_of_not_isLattice hF)
    (F.tendsto_renewalMeasure_Ioc_of_not_isLattice hF) hh h₀ hint

/-- Any real function `g : ℝ → ℝ` vanishing on `(-∞, 0)`, almost everywhere continuous on `ℝ`, and
dominated on `[0, ∞)` by `h x.toNNReal` for an antitone, nonnegative, integrable `h : ℝ≥0 → ℝ`
is directly Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_of_abs_le_antitone
    {g : ℝ → ℝ} {h : ℝ≥0 → ℝ} (hvan : ∀ x < 0, g x = 0)
    (hcont : ∀ᵐ x ∂volume, ContinuousAt g x)
    (hle : ∀ x ≥ 0, |g x| ≤ h x.toNNReal)
    (hh : Antitone h) (h₀ : ∀ s, 0 ≤ h s)
    (hint : IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi 0)) :
    IsDirectlyRiemannIntegrable g := by
  have hglob : ∀ x : ℝ, |g x| ≤ h 0 := fun x ↦ by
    by_cases hx : x < 0
    · rw [hvan x hx, abs_zero]
      exact h₀ 0
    · exact (hle x (not_lt.mp hx)).trans (hh bot_le)
  have hR : ∀ a b : ℝ, IsRiemannIntegrableOn g a b := fun a b ↦
    isRiemannIntegrableOn_of_bdd_ae_continuousAt ⟨h 0, fun x _ ↦ hglob x⟩ hcont
  have hanti : AntitoneOn (fun x : ℝ ↦ h x.toNNReal) (Ici 0) :=
    fun _ _ _ _ hab ↦ hh (Real.toNNReal_mono hab)
  have hsum_nat : Summable (fun n : ℕ ↦ h (n : ℝ≥0)) := by
    simpa using hanti.summable_of_integrableOn_Ioi_zero hint (fun x _ ↦ h₀ x.toNNReal)
  have hnat_le (n : ℕ) : unitIntervalSup g (n : ℤ) ≤ h (n : ℝ≥0) := by
    refine unitIntervalSup_le (h₀ n) fun x hx ↦ ?_
    have hx_pos : 0 ≤ x := (Nat.cast_nonneg (α := ℝ) n).trans hx.1.le
    refine (hle x hx_pos).trans (hh ?_)
    rw [← Real.toNNReal_natCast n]
    exact Real.toNNReal_mono hx.1.le
  have hneg_zero (n : ℕ) (hn : 2 ≤ n) : unitIntervalSup g (-(n : ℤ)) = 0 := by
    refine le_antisymm (unitIntervalSup_le le_rfl fun x hx ↦ ?_) (unitIntervalSup_nonneg g _)
    have hx_neg : x < 0 := by
      have hcast : ((-(n : ℤ) : ℤ) : ℝ) + 1 ≤ -1 := by
        push_cast; linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      linarith [hx.2]
    rw [hvan x hx_neg, abs_zero]
  refine isDirectlyRiemannIntegrable_iff_riemann_and_summable.mpr ⟨hR, ?_⟩
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun n ↦ unitIntervalSup_nonneg g (n : ℤ)) hnat_le hsum_nat
  · refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact hneg_zero n (by omega)

/-- **General Non-Lattice Key Renewal Theorem (directly Riemann integrable forcing)**: for a
non-lattice probability measure `F` on `ℝ≥0` and a measurable function `g : ℝ≥0 → ℝ` whose
zero-extension to `ℝ` is directly Riemann integrable,
`TauCeti.Probability.renewalConv g F.renewalMeasure t` converges as `t → ∞` to
`((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), g x.toNNReal`. -/
theorem Measure.tendsto_renewalConv_of_not_isLattice_of_isDirectlyRiemannIntegrable
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ¬ F.IsLattice)
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g)
    (hg_dri : IsDirectlyRiemannIntegrable (fun x : ℝ ↦ if 0 ≤ x then g x.toNNReal else 0)) :
    Tendsto (TauCeti.Probability.renewalConv g F.renewalMeasure) atTop
      (𝓝 (((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), g x.toNNReal)) := by
  have hF0 : F {0} < 1 := measure_singleton_zero_lt_one_of_not_isLattice hF
  have := F.isLocallyFiniteMeasure_renewalMeasure hF0
  let W : Matrix (Fin 1) (Fin 1) (Measure ℝ) :=
    fun _ _ ↦ F.renewalMeasure.map ((↑) : ℝ≥0 → ℝ)
  let B : Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal
  let z : Fin 1 → ℝ → ℝ := fun _ x ↦ if 0 ≤ x then g x.toNNReal else 0
  have hW_loc : ∀ i j : Fin 1, IsLocallyFiniteMeasure (W i j) := fun _ _ ↦ by
    refine ⟨fun x ↦ ⟨Iic (x + 1), Iic_mem_nhds (lt_add_one x), ?_⟩⟩
    dsimp only [W]
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iic]
    have hsub : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic (x + 1) ⊆ Iic (x + 1).toNNReal := fun u hu ↦ by
      by_cases hx : 0 ≤ x + 1
      · exact (Real.le_toNNReal_iff_coe_le hx).2 hu
      · exact False.elim (hx (u.coe_nonneg.trans hu))
    exact (measure_mono hsub).trans_lt (F.renewalMeasure_Iic_lt_top hF0 _)
  have hW_lim : ∀ i j : Fin 1, ∀ h > 0,
      Tendsto (fun x : ℝ ↦ (W i j).real (Ioc x (x + h))) atTop (𝓝 (h * B i j)) := by
    intro _ _ h hh
    let d : ℝ≥0 := ⟨h, hh.le⟩
    have htoNN : Tendsto Real.toNNReal atTop atTop := tendsto_atTop.2 fun b ↦
      eventually_atTop.2 ⟨(b : ℝ), fun x hx ↦
        NNReal.coe_le_coe.1 (hx.trans (Real.le_coe_toNNReal x))⟩
    have hbw : Tendsto ((fun t ↦ F.renewalMeasure.real (Ioc t (t + d))) ∘ Real.toNNReal)
        atTop (𝓝 (h * B 0 0)) := by
      have hmul : (((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * (d : ℝ)) = h * B 0 0 := by
        dsimp only [B]
        change ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * h = h * ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal
        ring
      simpa only [hmul] using (F.tendsto_renewalMeasure_Ioc_of_not_isLattice hF d).comp htoNN
    refine hbw.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, W, Measure.real_def]
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioc]
    congr 2
    ext u
    simp only [mem_preimage, mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
    rw [NNReal.coe_add, Real.coe_toNNReal x hx]
    rfl
  have hz_meas : ∀ j : Fin 1, Measurable (z j) := fun _ ↦
    Measurable.ite measurableSet_Ici (hg_meas.comp measurable_real_toNNReal) measurable_const
  have hvan : ∀ j : Fin 1, ∀ y : ℝ, y < 0 → z j y = 0 := fun _ y hy ↦
    ite_eq_right (not_le.mpr hy)
  have hradon := ProbabilityTheory.tendsto_radonRenewal_nonLattice_of_blackwell
    hW_loc hW_lim (fun _ ↦ hg_dri) hz_meas hvan 0
  have hcomp : Tendsto (fun t : ℝ≥0 ↦ ProbabilityTheory.matrixConvVec W z 0 (t : ℝ)) atTop
      (𝓝 (∑ j : Fin 1, B 0 j * ∫ x in Ioi (0 : ℝ), z j x)) :=
    hradon.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hlim_eq :
      (∑ j : Fin 1, B 0 j * ∫ x in Ioi (0 : ℝ), z j x) =
        ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), g x.toNNReal := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    exact ite_eq_left (le_of_lt hx)
  rw [hlim_eq] at hcomp
  refine hcomp.congr fun t ↦ ?_
  rw [ProbabilityTheory.matrixConvVec_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W]
  rw [NNReal.isClosedEmbedding_coe.setIntegral_map (Ici 0) (f := fun y ↦ z 0 ((t : ℝ) - y)),
    show ((↑) : ℝ≥0 → ℝ) ⁻¹' Ici 0 = univ from eq_univ_of_forall (·.coe_nonneg),
    setIntegral_univ, TauCeti.Probability.renewalConv_eq_integral_indicator]
  congr 1
  ext s
  by_cases hst : s ≤ t
  · have hsub_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have htoNN : ((t : ℝ) - (s : ℝ)).toNNReal = t - s := by
      rw [← NNReal.coe_sub hst, Real.toNNReal_coe]
    rw [indicator_of_mem (mem_Iic.mpr hst)]
    dsimp only [z]
    rw [ite_eq_left hsub_nn, htoNN]
  · have hsub_neg : ¬ 0 ≤ (t : ℝ) - (s : ℝ) := by
      push Not at hst ⊢
      exact sub_neg.mpr (NNReal.coe_lt_coe.mpr hst)
    rw [indicator_of_notMem (by simpa using hst)]
    dsimp only [z]
    exact ite_eq_right hsub_neg

private lemma measurable_of_isRightContinuous_nnreal {g : ℝ≥0 → ℝ}
    (hg : IsRightContinuous g) : Measurable g := by
  let rightSample (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
    (⌈(t : ℝ) * (n + 1)⌉₊ : ℝ≥0) / (n + 1)
  have hm (n : ℕ) : Measurable (fun t : ℝ≥0 ↦ g (rightSample n t)) := by
    have h1 : Measurable (fun k : ℕ ↦ g ((k : ℝ≥0) / (n + 1))) := measurable_from_top
    have h2 : Measurable (fun t : ℝ≥0 ↦ ⌈(t : ℝ) * (n + 1)⌉₊) :=
      (NNReal.continuous_coe.measurable.mul_const (n + 1 : ℝ)).nat_ceil
    exact h1.comp h2
  refine measurable_of_tendsto_metrizable (f := fun n t ↦ g (rightSample n t))
    hm (tendsto_pi_nhds.mpr fun t ↦ ?_)
  refine (continuousWithinAt_Ioi_iff_Ici.mp (hg t)).tendsto.comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ?_⟩
  · apply NNReal.tendsto_coe.mp
    simpa only [Function.comp_def, rightSample, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_add, NNReal.coe_one, Nat.cast_add, Nat.cast_one] using
      (tendsto_nat_ceil_mul_div_atTop t.coe_nonneg).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  · exact (le_div_iff₀ (by positivity : (0 : ℝ≥0) < n + 1)).mpr
      (by exact_mod_cast Nat.le_ceil ((t : ℝ) * (n + 1)))

/-- **General Non-Lattice Key Renewal Theorem (càdlàg forcing with antitone envelope)**: for a
non-lattice probability measure `F` on `ℝ≥0` and any càdlàg function `g : ℝ≥0 → ℝ` dominated in
absolute value by an antitone, nonnegative, integrable `h : ℝ≥0 → ℝ`,
`TauCeti.Probability.renewalConv g F.renewalMeasure t` converges as `t → ∞` to
`((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), g x.toNNReal`. -/
theorem Measure.tendsto_renewalConv_of_not_isLattice_of_isCadlag_of_abs_le_antitone
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ¬ F.IsLattice)
    {g h : ℝ≥0 → ℝ} (hg : IsCadlag g) (hle : ∀ s, |g s| ≤ h s)
    (hh : Antitone h) (h₀ : ∀ s, 0 ≤ h s)
    (hint : IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi 0)) :
    Tendsto (TauCeti.Probability.renewalConv g F.renewalMeasure) atTop
      (𝓝 (((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), g x.toNNReal)) := by
  have hg_meas : Measurable g := measurable_of_isRightContinuous_nnreal hg.isRightContinuous
  let z : ℝ → ℝ := fun x ↦ if 0 ≤ x then g x.toNNReal else 0
  let J : Set ℝ := insert (0 : ℝ) (((↑) : ℝ≥0 → ℝ) '' {t : ℝ≥0 | g t ≠ Function.leftLim g t})
  have hJ_null : volume J = 0 :=
    ((countable_jump_ne_of_isCadlag hg).image ((↑) : ℝ≥0 → ℝ)).insert 0 |>.measure_zero volume
  have hcont : ∀ᵐ x ∂volume, ContinuousAt z x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ by_contra fun hxJ ↦ hx ?_) hJ_null
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hev : z =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx_neg] with y hy
        exact ite_eq_right (not_le.mpr hy)
      exact continuousAt_const.congr hev.symm
    · exact False.elim (hxJ (mem_insert 0 _))
    · let t : ℝ≥0 := x.toNNReal
      have htx : (t : ℝ) = x := Real.coe_toNNReal x hx_pos.le
      have hleft : g t = Function.leftLim g t := by
        by_contra hne
        exact hxJ (mem_insert_of_mem 0 ⟨t, hne, htx⟩)
      have hcont_g : ContinuousAt g t := by
        refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, hg.isRightContinuous t⟩
        rw [ContinuousWithinAt, hleft]
        exact hg.tendsto_nhdsLT_leftLim t
      have hcont_comp : ContinuousAt (fun y : ℝ ↦ g y.toNNReal) x :=
        hcont_g.comp continuous_real_toNNReal.continuousAt
      have hev : z =ᶠ[𝓝 x] fun y : ℝ ↦ g y.toNNReal := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy
        exact ite_eq_left (le_of_lt hy)
      exact hcont_comp.congr hev.symm
  have hz_dri : IsDirectlyRiemannIntegrable z :=
    isDirectlyRiemannIntegrable_of_abs_le_antitone
      (fun x hx ↦ ite_eq_right (not_le.mpr hx)) hcont
      (fun x hx ↦ by simpa only [z, ite_eq_left hx] using hle x.toNNReal)
      hh h₀ hint
  exact F.tendsto_renewalConv_of_not_isLattice_of_isDirectlyRiemannIntegrable hF hg_meas hz_dri

end NonLatticeKeyRenewal

/-! ### 2. General Lattice (Arithmetic) Key Renewal Theorem -/

section LatticeKeyRenewal

/-- At any natural multiple `(n : ℝ≥0) * d` of a lattice span `d` of `F` with `F {0} < 1`, the
renewal convolution against any measurable forcing `g : ℝ≥0 → ℝ` reduces to the finite discrete
convolution sum `∑ j ∈ Finset.range (n + 1), F.renewalMeasure.real {(n - j) * d} * g (j * d)`. -/
theorem Measure.IsLatticeSpan.renewalConv_nat_mul_eq_sum
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {d : ℝ≥0}
    (ha : F.IsLatticeSpan d) (hF : F {0} < 1)
    {g : ℝ≥0 → ℝ} (hg : Measurable g) (n : ℕ) :
    TauCeti.Probability.renewalConv g F.renewalMeasure ((n : ℝ≥0) * d) =
      ∑ j ∈ Finset.range (n + 1),
        F.renewalMeasure.real {((n - j : ℕ) : ℝ≥0) * d} * g ((j : ℝ≥0) * d) := by
  have := F.isLocallyFiniteMeasure_renewalMeasure hF
  have hU_span : F.renewalMeasure.IsLatticeSpan d := ha.renewalMeasure
  let t : ℝ≥0 := (n : ℝ≥0) * d
  let φ : ℝ≥0 → ℝ := (Iic t).indicator (fun s ↦ g (t - s))
  have hφ_meas : Measurable φ := (hg.comp (measurable_const.sub measurable_id)).indicator
    measurableSet_Iic
  let M : ℝ := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩
    fun k ↦ |g (((n - k : ℕ) : ℝ≥0) * d)|
  have hsub_eq (k : ℕ) (hk : k ≤ n) : t - (k : ℝ≥0) * d = ((n - k : ℕ) : ℝ≥0) * d := by
    dsimp only [t]
    apply NNReal.coe_injective
    have hle : (k : ℝ≥0) * d ≤ (n : ℝ≥0) * d :=
      (mul_le_mul_iff_left₀ ha.pos).2 (by exact_mod_cast hk)
    rw [NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub hk]
    ring
  have hφ_int : Integrable φ F.renewalMeasure := by
    have hbd : ∀ᵐ s ∂(F.renewalMeasure.restrict (Iic t)), ‖φ s‖ ≤ M := by
      have hae_mem : ∀ᵐ s ∂(F.renewalMeasure.restrict (Iic t)),
          s ∈ range fun k : ℕ ↦ (k : ℝ≥0) * d :=
        ae_restrict_of_ae hU_span.ae_mem_range
      filter_upwards [hae_mem, ae_restrict_mem measurableSet_Iic] with s ⟨k, hk_eq⟩ hs
      subst hk_eq
      have hkn : k ≤ n := by
        have hle : (k : ℝ≥0) * d ≤ (n : ℝ≥0) * d := hs
        exact Nat.cast_le.1 ((mul_le_mul_iff_left₀ ha.pos).1 hle)
      rw [Real.norm_eq_abs]
      dsimp only [φ]
      rw [indicator_of_mem hs, hsub_eq k hkn]
      exact Finset.le_sup' (fun k ↦ |g (((n - k : ℕ) : ℝ≥0) * d)|) (Finset.mem_range.2 (by omega))
    have hIic : IntegrableOn φ (Iic t) F.renewalMeasure :=
      Measure.integrableOn_of_bounded (F.renewalMeasure_Iic_lt_top hF t).ne
        hφ_meas.aestronglyMeasurable hbd
    rw [show φ = (Iic t).indicator φ from by ext s; by_cases hs : s ∈ Iic t <;> simp [φ, hs]]
    exact (integrable_indicator_iff measurableSet_Iic).2 hIic
  rw [TauCeti.Probability.renewalConv_eq_integral_indicator]
  change ∫ s, φ s ∂F.renewalMeasure = _
  rw [Measure.integral_isLatticeSpan_renewalMeasure hF hU_span hφ_meas hφ_int]
  have hzero_tail : ∀ k ∉ Finset.range (n + 1),
      F.renewalMeasure.real {(k : ℝ≥0) * d} * φ ((k : ℝ≥0) * d) = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    have hnot : (k : ℝ≥0) * d ∉ Iic t := by
      simpa [t, (mul_lt_mul_iff_left₀ ha.pos)] using hk
    simp [φ, indicator_of_notMem hnot]
  rw [tsum_eq_sum hzero_tail]
  have hsimp : ∑ k ∈ Finset.range (n + 1),
        F.renewalMeasure.real {(k : ℝ≥0) * d} * φ ((k : ℝ≥0) * d) =
      ∑ k ∈ Finset.range (n + 1),
        F.renewalMeasure.real {(k : ℝ≥0) * d} * g (((n - k : ℕ) : ℝ≥0) * d) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hmem : (k : ℝ≥0) * d ∈ Iic t := by
      dsimp only [t]
      exact (mul_le_mul_iff_left₀ ha.pos).2 (by exact_mod_cast hk_le)
    simp [φ, indicator_of_mem hmem, hsub_eq k hk_le]
  rw [hsimp, ← Finset.sum_range_reflect
    (fun k ↦ F.renewalMeasure.real {(k : ℝ≥0) * d} * g (((n - k : ℕ) : ℝ≥0) * d)) (n + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hj_le]

/-- **General Lattice Key Renewal Theorem (arithmetic multiples)**: if `F` is a probability measure
with greatest lattice span `d`, `g : ℝ≥0 → ℝ` is measurable, and `∑' k, |g (k * d)| < ∞`, then
`renewalConv g F.renewalMeasure (n * d)` converges as `n → ∞` to
`d * ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∑' k : ℕ, g (k * d)`. -/
theorem Measure.IsLatticeSpan.tendsto_renewalConv_nat_mul
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {d : ℝ≥0}
    (ha : F.IsLatticeSpan d) (hmax : IsGreatest {b | F.IsLatticeSpan b} d)
    {g : ℝ≥0 → ℝ} (hg : Measurable g)
    (hsum : Summable (fun k : ℕ ↦ |g ((k : ℝ≥0) * d)|)) :
    Tendsto (fun n : ℕ ↦ TauCeti.Probability.renewalConv g F.renewalMeasure ((n : ℝ≥0) * d))
      atTop (𝓝 ((d : ℝ) * ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∑' k : ℕ, g ((k : ℝ≥0) * d))) := by
  have hF : F {0} < 1 := Measure.measure_singleton_zero_lt_one_of_isGreatest_isLatticeSpan hmax
  let w : ℕ → ℝ := fun m ↦ F.renewalMeasure.real {(m : ℝ≥0) * d}
  let L : ℝ := (d : ℝ) * ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal
  have hw_lim : Tendsto w atTop (𝓝 L) := ha.tendsto_renewalMeasure_real_mul hmax
  obtain ⟨M, hM⟩ := hw_lim.bddAbove_range
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hw_bdd (m : ℕ) : |w m| ≤ M' := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact (hM ⟨m, rfl⟩).trans (le_max_left M 0)
  let f : ℕ → ℕ → ℝ := fun n j ↦ if j ≤ n then w (n - j) * g ((j : ℝ≥0) * d) else 0
  have hconv_eq (n : ℕ) :
      TauCeti.Probability.renewalConv g F.renewalMeasure ((n : ℝ≥0) * d) = ∑' j : ℕ, f n j := by
    rw [ha.renewalConv_nat_mul_eq_sum hF hg n]
    have hts : (∑' j : ℕ, f n j) = ∑ j ∈ Finset.range (n + 1), f n j := by
      refine tsum_eq_sum fun j hj ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      exact ite_eq_right hj
    rw [hts]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).symm
  have hdom : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, f n j) atTop
      (𝓝 (∑' j : ℕ, L * g ((j : ℝ≥0) * d))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ ↦ M' * |g ((j : ℝ≥0) * d)|)
      (hsum.mul_left M') (fun j ↦ ?_) (Eventually.of_forall fun n j ↦ ?_)
    · have hev : (fun n : ℕ ↦ f n j) =ᶠ[atTop] fun n : ℕ ↦ w (n - j) * g ((j : ℝ≥0) * d) := by
        filter_upwards [eventually_ge_atTop j] with n hn
        exact ite_eq_left hn
      refine ((hw_lim.comp (tendsto_sub_atTop_nat j)).mul_const (g ((j : ℝ≥0) * d))).congr'
        hev.symm
    · rw [Real.norm_eq_abs]
      dsimp only [f]
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bdd _) (abs_nonneg _)
      · rw [abs_zero]
        exact mul_nonneg hM'_nn (abs_nonneg _)
  rw [tsum_mul_left] at hdom
  dsimp only [L] at hdom
  exact hdom.congr fun n ↦ (hconv_eq n).symm

/-- Sampling an antitone, nonnegative, `(0, ∞)`-integrable function `h : ℝ≥0 → ℝ` along
`k ↦ k * d` (`d > 0`) yields a summable sequence on `ℕ`. -/
theorem summable_nat_mul_of_antitone_integrableOn
    {h : ℝ≥0 → ℝ} (hh : Antitone h) (h₀ : ∀ s, 0 ≤ h s)
    (hint : IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi 0))
    {d : ℝ≥0} (hd : 0 < d) :
    Summable (fun k : ℕ ↦ h ((k : ℝ≥0) * d)) := by
  have hanti : AntitoneOn (fun x : ℝ ↦ h x.toNNReal) (Ici 0) :=
    fun _ _ _ _ hab ↦ hh (Real.toNNReal_mono hab)
  have hsum := hanti.summable_mul_natCast hint (fun x _ ↦ h₀ x.toNNReal) (NNReal.coe_pos.mpr hd)
  refine hsum.congr fun k ↦ ?_
  congr 1
  rw [← NNReal.coe_natCast, ← NNReal.coe_mul, Real.toNNReal_coe, mul_comm]

/-- For a lattice probability measure `F` with span `d` (`F {0} < 1`) and antitone nonnegative
forcing `h : ℝ≥0 → ℝ`, the renewal convolution at any `t : ℝ≥0` is bounded above by its value at
the floor lattice multiple `⌊t / d⌋₊ * d`. -/
theorem Measure.IsLatticeSpan.renewalConv_le_renewalConv_floor_mul
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {d : ℝ≥0}
    (ha : F.IsLatticeSpan d) (hF : F {0} < 1)
    {h : ℝ≥0 → ℝ} (hh : Antitone h) (h₀ : ∀ s, 0 ≤ h s) (t : ℝ≥0) :
    TauCeti.Probability.renewalConv h F.renewalMeasure t ≤
      TauCeti.Probability.renewalConv h F.renewalMeasure ((⌊(t : ℝ) / (d : ℝ)⌋₊ : ℝ≥0) * d) := by
  have := F.isLocallyFiniteMeasure_renewalMeasure hF
  let n : ℕ := ⌊(t : ℝ) / (d : ℝ)⌋₊
  let t₀ : ℝ≥0 := (n : ℝ≥0) * d
  have hd_pos : (0 : ℝ) < (d : ℝ) := ha.pos
  have ht₀_le : t₀ ≤ t := by
    rw [← NNReal.coe_le_coe]
    change (⌊(t : ℝ) / (d : ℝ)⌋₊ : ℝ) * (d : ℝ) ≤ (t : ℝ)
    exact (le_div_iff₀ hd_pos).mp (Nat.floor_le (div_nonneg t.coe_nonneg hd_pos.le))
  have ht_lt : t < ((n + 1 : ℕ) : ℝ≥0) * d := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hd_pos).mp (Nat.lt_floor_add_one ((t : ℝ) / (d : ℝ)))
  have hbd (s : ℝ≥0) : |h s| ≤ h 0 := by
    rw [abs_of_nonneg (h₀ s)]
    exact hh bot_le
  have hint_t : Integrable ((Iic t).indicator (fun s ↦ h (t - s))) F.renewalMeasure :=
    (integrable_indicator_iff measurableSet_Iic).2
      (TauCeti.Probability.integrableOn_Iic_sub hh.measurable (fun s _ ↦ hbd s)
        (F.renewalMeasure_Iic_lt_top hF t).ne)
  have hint_t₀ : Integrable ((Iic t₀).indicator (fun s ↦ h (t₀ - s))) F.renewalMeasure :=
    (integrable_indicator_iff measurableSet_Iic).2
      (TauCeti.Probability.integrableOn_Iic_sub hh.measurable (fun s _ ↦ hbd s)
        (F.renewalMeasure_Iic_lt_top hF t₀).ne)
  have hae : (Iic t).indicator (fun s ↦ h (t - s)) ≤ᵐ[F.renewalMeasure]
      (Iic t₀).indicator (fun s ↦ h (t₀ - s)) := by
    filter_upwards [ha.renewalMeasure.ae_mem_range] with s ⟨k, hk_eq⟩
    subst hk_eq
    by_cases hk : k ≤ n
    · have hk₀ : (k : ℝ≥0) * d ∈ Iic t₀ := (mul_le_mul_iff_left₀ ha.pos).2 (by exact_mod_cast hk)
      have hkt : (k : ℝ≥0) * d ∈ Iic t := hk₀.trans ht₀_le
      rw [indicator_of_mem hkt, indicator_of_mem hk₀]
      exact hh (tsub_le_tsub_right ht₀_le _)
    · push Not at hk
      have hnot_t₀ : (k : ℝ≥0) * d ∉ Iic t₀ := by
        dsimp only [t₀]
        simp only [mem_Iic, not_le]
        exact (mul_lt_mul_iff_left₀ ha.pos).2 (by exact_mod_cast hk)
      have hnot_t : (k : ℝ≥0) * d ∉ Iic t := by
        simp only [mem_Iic, not_le]
        have hle_succ : ((n + 1 : ℕ) : ℝ≥0) * d ≤ (k : ℝ≥0) * d :=
          (mul_le_mul_iff_left₀ ha.pos).2 (by exact_mod_cast hk)
        exact ht_lt.trans_le hle_succ
      rw [indicator_of_notMem hnot_t, indicator_of_notMem hnot_t₀]
  rw [TauCeti.Probability.renewalConv_eq_integral_indicator,
    TauCeti.Probability.renewalConv_eq_integral_indicator]
  exact integral_mono_ae hint_t hint_t₀ hae

/-- For a probability measure `F` with greatest lattice span `d` and an antitone, nonnegative,
integrable forcing `h : ℝ≥0 → ℝ` whose lattice limit at multiples of `d` is strictly below `L`,
eventually `TauCeti.Probability.renewalConv h F.renewalMeasure t < L` as `t → ∞`. -/
theorem Measure.IsLatticeSpan.eventually_renewalConv_lt_of_antitone
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {d : ℝ≥0}
    (ha : F.IsLatticeSpan d) (hmax : IsGreatest {b | F.IsLatticeSpan b} d)
    {h : ℝ≥0 → ℝ} (hh : Antitone h) (h₀ : ∀ s, 0 ≤ h s)
    (hint : IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi 0))
    {L : ℝ}
    (hL : (d : ℝ) * ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∑' k : ℕ, h ((k : ℝ≥0) * d) < L) :
    ∀ᶠ t : ℝ≥0 in atTop, TauCeti.Probability.renewalConv h F.renewalMeasure t < L := by
  have hF : F {0} < 1 := Measure.measure_singleton_zero_lt_one_of_isGreatest_isLatticeSpan hmax
  have hsum : Summable (fun k : ℕ ↦ |h ((k : ℝ≥0) * d)|) :=
    (summable_nat_mul_of_antitone_integrableOn hh h₀ hint ha.pos).congr fun k ↦
      (abs_of_nonneg (h₀ _)).symm
  have hlim := ha.tendsto_renewalConv_nat_mul hmax hh.measurable hsum
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hL)
  refine eventually_atTop.2 ⟨(N : ℝ≥0) * d, fun t ht ↦ ?_⟩
  have hn_ge : N ≤ ⌊(t : ℝ) / (d : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (NNReal.coe_pos.mpr ha.pos)]
    exact_mod_cast ht
  exact (ha.renewalConv_le_renewalConv_floor_mul hF hh h₀ t).trans_lt (hN _ hn_ge)

end LatticeKeyRenewal

end MeasureTheory

namespace TauCeti.Probability

/-! ### 3. Renewal-Indexed Epoch Expectation and Tail Convolution Identities -/

section EpochIdentities

private lemma measurable_nat_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n)) {N : Ω → ℕ} (hN : Measurable N) :
    Measurable (fun ω ↦ X (N ω) ω) :=
  (measurable_from_prod_countable_right (f := Function.uncurry X) hX).comp
    (hN.prodMk measurable_id)

private lemma pairwise_disjoint_arrival_window {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) :
    Pairwise (Function.onFun Disjoint
      fun n ↦ {ω | arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω}) := by
  intro m n hmn
  refine disjoint_left.2 fun ω hm hn ↦ ?_
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · have hle := monotone_arrival T ω (Nat.succ_le_of_lt hlt)
    exact (hm.2.trans_le (hle.trans hn.1)).not_ge le_rfl
  · have hle := monotone_arrival T ω (Nat.succ_le_of_lt hlt)
    exact (hn.2.trans_le (hle.trans hm.1)).not_ge le_rfl

/-- **Renewal-indexed epoch expectation identity (`ℝ≥0∞`)**: for i.i.d. pairs `(T n, W n)`
with `P {ω | T 0 ω = 0} < 1` and any jointly measurable `φ : ℝ≥0 → ℝ≥0 → β → ℝ≥0∞`,
`∫⁻ ω, φ (t - arrival T (N t) ω) (T (N t) ω) (W (N t) ω) ∂P` equals
`∫⁻ s in Iic t, (∫⁻ ω, {ω' | t - s < T 0 ω'}.indicator`
`(fun ω' ↦ φ (t - s) (T 0 ω') (W 0 ω')) ω ∂P) ∂(P.map (T 0)).renewalMeasure`. -/
theorem lintegral_renewalCountNat_eval_eq
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {W : ℕ → Ω → β}
    (hT : ∀ n, Measurable (T n)) (hW : ∀ n, Measurable (W n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, W n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, W n ω)) (fun ω ↦ (T 0 ω, W 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {φ : ℝ≥0 → ℝ≥0 → β → ℝ≥0∞}
    (hφ : Measurable (fun p : ℝ≥0 × ℝ≥0 × β ↦ φ p.1 p.2.1 p.2.2)) (t : ℝ≥0) :
    ∫⁻ ω, φ (t - arrival T (renewalCountNat T t ω) ω)
        (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω) ∂P =
      ∫⁻ s in Iic t,
        (∫⁻ ω, {ω' | t - s < T 0 ω'}.indicator
          (fun ω' ↦ φ (t - s) (T 0 ω') (W 0 ω')) ω ∂P)
        ∂(P.map (T 0)).renewalMeasure := by
  have := hindep.isProbabilityMeasure
  have hindepT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hidT : ∀ n, IdentDistrib (T n) (T 0) P P := fun n ↦ (hid n).comp measurable_fst
  let A (n : ℕ) : Set Ω := {ω | arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω}
  have hA_meas (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_le (measurable_arrival hT n) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_arrival hT (n + 1)))
  have hdisj := pairwise_disjoint_arrival_window T t
  have hae_sum :
      (fun ω ↦ φ (t - arrival T (renewalCountNat T t ω) ω)
          (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω)) =ᵐ[P]
        fun ω ↦ ∑' n : ℕ,
          (A n).indicator (fun ω' ↦ φ (t - arrival T n ω') (T n ω') (W n ω')) ω := by
    filter_upwards [ae_tendsto_arrival_atTop hindepT hidT hzero] with ω hω
    have hmem : ω ∈ A (renewalCountNat T t ω) := (renewalCountNat_eq_iff hω).1 rfl
    rw [tsum_eq_single (renewalCountNat T t ω)]
    · rw [indicator_of_mem hmem]
    · intro m hm
      exact indicator_of_notMem (disjoint_left.mp (hdisj hm.symm) hmem) _
  have hterm_meas (n : ℕ) :
      Measurable (fun ω ↦ (A n).indicator
        (fun ω' ↦ φ (t - arrival T n ω') (T n ω') (W n ω')) ω) := by
    refine Measurable.indicator ?_ (hA_meas n)
    exact hφ.comp ((measurable_const.sub (measurable_arrival hT n)).prodMk
      ((hT n).prodMk (hW n)))
  rw [lintegral_congr_ae hae_sum, lintegral_tsum fun n ↦ (hterm_meas n).aemeasurable]
  let Ψ : ℝ≥0 × ℝ≥0 × β → ℝ≥0∞ :=
    {p : ℝ≥0 × ℝ≥0 × β | p.1 ≤ t ∧ t < p.1 + p.2.1}.indicator (fun p ↦ φ (t - p.1) p.2.1 p.2.2)
  have hΨ_set : MeasurableSet {p : ℝ≥0 × ℝ≥0 × β | p.1 ≤ t ∧ t < p.1 + p.2.1} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add (measurable_fst.comp measurable_snd)))
  have hΨ_meas : Measurable Ψ := by
    refine Measurable.indicator ?_ hΨ_set
    exact hφ.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hterm_eq (n : ℕ) :
      (∫⁻ ω, (A n).indicator (fun ω' ↦ φ (t - arrival T n ω') (T n ω') (W n ω')) ω ∂P) =
        ∫⁻ s in Iic t,
          (∫⁻ ω, {ω' | t - s < T 0 ω'}.indicator
            (fun ω' ↦ φ (t - s) (T 0 ω') (W 0 ω')) ω ∂P)
          ∂((P.map (T 0)).convolutionPower n) := by
    have hind_n : IndepFun (arrival T n) (fun ω ↦ (T n ω, W n ω)) P := by
      have hp := hindep.indepFun_prefix (fun k ↦ (hT k).prodMk (hW k)) n
      have harr : arrival T n = (fun (z : Fin n → ℝ≥0 × β) ↦ ∑ i : Fin n, (z i).1) ∘
          (fun ω i ↦ (T i ω, W i ω)) := by
        funext ω
        simp only [Function.comp_apply, arrival_def]
        exact (Fin.sum_univ_eq_sum_range (fun i ↦ T i ω) n).symm
      rw [harr]
      refine hp.comp ?_ measurable_id
      exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)
    have hmap_n : P.map (fun ω ↦ (arrival T n ω, (T n ω, W n ω))) =
        ((P.map (T 0)).convolutionPower n).prod (P.map (fun ω ↦ (T 0 ω, W 0 ω))) := by
      have hpair := (indepFun_iff_map_prod_eq_prod_map_map (measurable_arrival hT n).aemeasurable
        ((hT n).prodMk (hW n)).aemeasurable).1 hind_n
      rw [hpair, (hasLaw_arrival hindepT hidT n).map_eq, (hid n).map_eq]
    have hcomp_ω (ω : Ω) :
        Ψ (arrival T n ω, (T n ω, W n ω)) =
          (A n).indicator (fun ω' ↦ φ (t - arrival T n ω') (T n ω') (W n ω')) ω := by
      dsimp only [Ψ, A]
      by_cases hmem : arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω
      · have hmem' : arrival T n ω ≤ t ∧ t < arrival T n ω + T n ω := by
          simpa [arrival_succ] using hmem
        rw [indicator_of_mem hmem', indicator_of_mem hmem]
      · have hmem' : ¬ (arrival T n ω ≤ t ∧ t < arrival T n ω + T n ω) := by
          simpa [arrival_succ] using hmem
        rw [indicator_of_notMem hmem' _, indicator_of_notMem hmem _]
    have hlhs :
        (∫⁻ ω, (A n).indicator (fun ω' ↦ φ (t - arrival T n ω') (T n ω') (W n ω')) ω ∂P) =
          ∫⁻ p, Ψ p ∂(P.map (fun ω ↦ (arrival T n ω, (T n ω, W n ω)))) := by
      rw [lintegral_map hΨ_meas ((measurable_arrival hT n).prodMk ((hT n).prodMk (hW n)))]
      exact lintegral_congr fun ω ↦ (hcomp_ω ω).symm
    rw [hlhs, hmap_n, lintegral_prod _ hΨ_meas.aemeasurable]
    rw [← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun s ↦ ?_
    have hmap0 := lintegral_map (μ := P) (hΨ_meas.comp (measurable_prodMk_left (x := s)))
      ((hT 0).prodMk (hW 0))
    change (∫⁻ uw, (Ψ ∘ Prod.mk s) uw ∂P.map (fun ω ↦ (T 0 ω, W 0 ω))) = _
    rw [hmap0]
    by_cases hs : s ≤ t
    · rw [indicator_of_mem (mem_Iic.mpr hs)]
      refine lintegral_congr fun ω ↦ ?_
      dsimp only [Function.comp_apply, Ψ]
      have hiff : (s ≤ t ∧ t < s + T 0 ω) ↔ t - s < T 0 ω := by
        simp only [hs, true_and, tsub_lt_iff_left hs]
      by_cases hω : t - s < T 0 ω
      · rw [indicator_of_mem (hiff.2 hω), indicator_of_mem hω]
      · rw [indicator_of_notMem (mt hiff.1 hω) _, indicator_of_notMem hω _]
    · rw [indicator_of_notMem (mem_Iic.not.2 hs) _]
      refine (lintegral_congr fun ω ↦ ?_).trans lintegral_zero
      dsimp only [Function.comp_apply, Ψ]
      exact indicator_of_notMem (show (s, T 0 ω, W 0 ω) ∉
        {p : ℝ≥0 × ℝ≥0 × β | p.1 ≤ t ∧ t < p.1 + p.2.1} from fun h ↦ hs h.1) _
  simp_rw [hterm_eq]
  rw [Measure.renewalMeasure_def, Measure.restrict_sum _ measurableSet_Iic, lintegral_sum_measure]

/-- **Renewal-indexed epoch tail / event probability identity**: for i.i.d. pairs `(T n, W n)`
with `P {ω | T 0 ω = 0} < 1` and any measurable set `S : Set (ℝ≥0 × ℝ≥0 × β)`,
`P.real {ω | (t - arrival T (N t) ω, T (N t) ω, W (N t) ω) ∈ S}` equals
`renewalConv (fun s ↦ P.real {ω | s < T 0 ω ∧ (s, T 0 ω, W 0 ω) ∈ S})`
`  (P.map (T 0)).renewalMeasure t`. -/
theorem measureReal_renewalCountNat_mem_eq_renewalConv
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {W : ℕ → Ω → β}
    (hT : ∀ n, Measurable (T n)) (hW : ∀ n, Measurable (W n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, W n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, W n ω)) (fun ω ↦ (T 0 ω, W 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {S : Set (ℝ≥0 × ℝ≥0 × β)} (hS : MeasurableSet S) (t : ℝ≥0) :
    P.real {ω | (t - arrival T (renewalCountNat T t ω) ω,
        T (renewalCountNat T t ω) ω, W (renewalCountNat T t ω) ω) ∈ S} =
      renewalConv (fun s ↦ P.real {ω | s < T 0 ω ∧ (s, T 0 ω, W 0 ω) ∈ S})
        (P.map (T 0)).renewalMeasure t := by
  have := hindep.isProbabilityMeasure
  let φ : ℝ≥0 → ℝ≥0 → β → ℝ≥0∞ := fun a b c ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b, c)
  have hφ : Measurable (fun p : ℝ≥0 × ℝ≥0 × β ↦ φ p.1 p.2.1 p.2.2) := measurable_const.indicator hS
  have hev_meas : MeasurableSet {ω | (t - arrival T (renewalCountNat T t ω) ω,
      T (renewalCountNat T t ω) ω, W (renewalCountNat T t ω) ω) ∈ S} := by
    refine hS.preimage ?_
    have hm1 : Measurable (fun ω ↦ arrival T (renewalCountNat T t ω) ω) :=
      measurable_nat_comp (measurable_arrival hT) (measurable_renewalCountNat hT t)
    have hm2 : Measurable (fun ω ↦ T (renewalCountNat T t ω) ω) :=
      measurable_nat_comp hT (measurable_renewalCountNat hT t)
    have hm3 : Measurable (fun ω ↦ W (renewalCountNat T t ω) ω) :=
      measurable_nat_comp hW (measurable_renewalCountNat hT t)
    exact (measurable_const.sub hm1).prodMk (hm2.prodMk hm3)
  have hlhs_eq :
      P {ω | (t - arrival T (renewalCountNat T t ω) ω,
          T (renewalCountNat T t ω) ω, W (renewalCountNat T t ω) ω) ∈ S} =
        ∫⁻ ω, φ (t - arrival T (renewalCountNat T t ω) ω)
          (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω) ∂P := by
    rw [← lintegral_indicator_one hev_meas]
    refine lintegral_congr fun ω ↦ ?_
    dsimp only [φ]
    by_cases hmem : (t - arrival T (renewalCountNat T t ω) ω,
        T (renewalCountNat T t ω) ω, W (renewalCountNat T t ω) ω) ∈ S <;> simp [hmem]
  have hrhs_pt (s : ℝ≥0) :
      (∫⁻ ω, {ω' | t - s < T 0 ω'}.indicator
          (fun ω' ↦ φ (t - s) (T 0 ω') (W 0 ω')) ω ∂P) =
        P {ω | t - s < T 0 ω ∧ (t - s, T 0 ω, W 0 ω) ∈ S} := by
    have hset : MeasurableSet {ω | t - s < T 0 ω ∧ (t - s, T 0 ω, W 0 ω) ∈ S} :=
      (measurableSet_lt measurable_const (hT 0)).inter
        (hS.preimage (measurable_const.prodMk ((hT 0).prodMk (hW 0))))
    rw [← lintegral_indicator_one hset]
    refine lintegral_congr fun ω ↦ ?_
    dsimp only [φ]
    by_cases h1 : t - s < T 0 ω <;> by_cases h2 : (t - s, T 0 ω, W 0 ω) ∈ S <;>
      simp [h1, h2]
  let p : ℝ≥0 → ℝ := fun s ↦ P.real {ω | s < T 0 ω ∧ (s, T 0 ω, W 0 ω) ∈ S}
  have hp_meas : Measurable p := by
    have hjoint : MeasurableSet {q : ℝ≥0 × Ω | q.1 < T 0 q.2 ∧ (q.1, T 0 q.2, W 0 q.2) ∈ S} :=
      (measurableSet_lt measurable_fst ((hT 0).comp measurable_snd)).inter
        (hS.preimage (measurable_fst.prodMk (((hT 0).comp measurable_snd).prodMk
          ((hW 0).comp measurable_snd))))
    have hm_enn : Measurable (fun s : ℝ≥0 ↦
        ∫⁻ ω, {q : ℝ≥0 × Ω | q.1 < T 0 q.2 ∧ (q.1, T 0 q.2, W 0 q.2) ∈ S}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (s, ω) ∂P) :=
      (measurable_const.indicator hjoint).lintegral_prod_right'
    have hp_eq : p = fun s ↦ (∫⁻ ω, {q : ℝ≥0 × Ω | q.1 < T 0 q.2 ∧
        (q.1, T 0 q.2, W 0 q.2) ∈ S}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, ω) ∂P).toReal := by
      ext s
      have hset : MeasurableSet {ω | s < T 0 ω ∧ (s, T 0 ω, W 0 ω) ∈ S} :=
        (measurableSet_lt measurable_const (hT 0)).inter
          (hS.preimage (measurable_const.prodMk ((hT 0).prodMk (hW 0))))
      dsimp only [p]
      rw [Measure.real_def, ← lintegral_indicator_one hset]
      rfl
    exact hp_eq ▸ hm_enn.ennreal_toReal
  have hmain := lintegral_renewalCountNat_eval_eq hT hW hindep hid hzero hφ t
  rw [← hlhs_eq] at hmain
  simp_rw [hrhs_pt] at hmain
  have hconv_eq : renewalConv p (P.map (T 0)).renewalMeasure t =
      (∫⁻ s in Iic t, P {ω | t - s < T 0 ω ∧ (t - s, T 0 ω, W 0 ω) ∈ S}
        ∂(P.map (T 0)).renewalMeasure).toReal := by
    have hp_nonneg : (0 : ℝ≥0 → ℝ) ≤ᵐ[(P.map (T 0)).renewalMeasure.restrict (Iic t)]
        fun s ↦ p (t - s) := ae_of_all _ fun _ ↦ measureReal_nonneg
    rw [renewalConv_def, integral_eq_lintegral_of_nonneg_ae hp_nonneg
      (hp_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Iic fun s _ ↦ ofReal_measureReal
  rw [Measure.real_def, hmain, hconv_eq]

/-- **Renewal-indexed mark tail identity**: specializing
`measureReal_renewalCountNat_mem_eq_renewalConv` to real-valued marks `Y : ℕ → Ω → ℝ` and
threshold `c : ℝ`, `P.real {ω | c < Y (renewalCountNat T t ω) ω}` equals
`renewalConv (fun s ↦ P.real {ω | s < T 0 ω ∧ c < Y 0 ω}) (P.map (T 0)).renewalMeasure t`. -/
theorem measureReal_renewalCountNat_gt_eq_renewalConv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (c : ℝ) (t : ℝ≥0) :
    P.real {ω | c < Y (renewalCountNat T t ω) ω} =
      renewalConv (fun s ↦ P.real {ω | s < T 0 ω ∧ c < Y 0 ω})
        (P.map (T 0)).renewalMeasure t := by
  let S : Set (ℝ≥0 × ℝ≥0 × ℝ) := {p | c < p.2.2}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)
  simpa only [S, mem_ofPred_eq] using
    measureReal_renewalCountNat_mem_eq_renewalConv hT hY hindep hid hzero hS t

private lemma indicator_slice_nonneg {Ω β : Type*} {T₀ : Ω → ℝ≥0} {W₀ : Ω → β}
    {f : ℝ≥0 → ℝ≥0 → β → ℝ} (hf_nn : ∀ s u w, 0 ≤ f s u w) (s : ℝ≥0) (ω : Ω) :
    0 ≤ {ω' | s < T₀ ω'}.indicator (fun ω' ↦ f s (T₀ ω') (W₀ ω')) ω := by
  by_cases hlt : s < T₀ ω
  · rw [indicator_of_mem hlt]; exact hf_nn _ _ _
  · rw [indicator_of_notMem hlt _]

private lemma integrable_indicator_slice {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {T₀ : Ω → ℝ≥0} {W₀ : Ω → β} (hT₀ : Measurable T₀) (hW₀ : Measurable W₀)
    {f : ℝ≥0 → ℝ≥0 → β → ℝ} {B : ℝ≥0 → β → ℝ}
    (hf : Measurable (fun p : ℝ≥0 × ℝ≥0 × β ↦ f p.1 p.2.1 p.2.2))
    (hle : ∀ s u w, s < u → |f s u w| ≤ B u w)
    (hB_int : Integrable (fun ω ↦ B (T₀ ω) (W₀ ω)) P) (s : ℝ≥0) :
    Integrable ({ω' | s < T₀ ω'}.indicator (fun ω' ↦ f s (T₀ ω') (W₀ ω'))) P := by
  have hm : Measurable ({ω' | s < T₀ ω'}.indicator (fun ω' ↦ f s (T₀ ω') (W₀ ω'))) :=
    (hf.comp (measurable_const.prodMk (hT₀.prodMk hW₀))).indicator
      (measurableSet_lt measurable_const hT₀)
  refine hB_int.abs.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hlt : s < T₀ ω
  · rw [indicator_of_mem hlt]; exact (hle _ _ _ hlt).trans (le_abs_self _)
  · rw [indicator_of_notMem hlt _, abs_zero]; exact abs_nonneg _

private lemma measurable_and_le_integral_indicator_nonneg
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [SFinite P] {T₀ : Ω → ℝ≥0} {W₀ : Ω → β}
    (hT₀ : Measurable T₀) (hW₀ : Measurable W₀)
    {f : ℝ≥0 → ℝ≥0 → β → ℝ} {B : ℝ≥0 → β → ℝ}
    (hf : Measurable (fun p : ℝ≥0 × ℝ≥0 × β ↦ f p.1 p.2.1 p.2.2))
    (hf_nn : ∀ s u w, 0 ≤ f s u w)
    (hle : ∀ s u w, s < u → f s u w ≤ B u w)
    (hB_int : Integrable (fun ω ↦ B (T₀ ω) (W₀ ω)) P) :
    Measurable (fun s ↦
        ∫ ω, {ω' | s < T₀ ω'}.indicator (fun ω' ↦ f s (T₀ ω') (W₀ ω')) ω ∂P) ∧
      ∀ s, |∫ ω, {ω' | s < T₀ ω'}.indicator (fun ω' ↦ f s (T₀ ω') (W₀ ω')) ω ∂P| ≤
        ∫ ω, |B (T₀ ω) (W₀ ω)| ∂P := by
  have hle_abs (s u : ℝ≥0) (w : β) (hsu : s < u) : |f s u w| ≤ B u w := by
    rw [abs_of_nonneg (hf_nn s u w)]; exact hle s u w hsu
  have hslice (s : ℝ≥0) := integrable_indicator_slice hT₀ hW₀ hf hle_abs hB_int s
  have hjoint : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal
      ({q : ℝ≥0 × Ω | q.1 < T₀ q.2}.indicator (fun q ↦ f q.1 (T₀ q.2) (W₀ q.2)) p)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.indicator ?_ (measurableSet_lt measurable_fst (hT₀.comp measurable_snd))
    exact hf.comp (measurable_fst.prodMk ((hT₀.comp measurable_snd).prodMk
      (hW₀.comp measurable_snd)))
  have h_eq : (fun s : ℝ≥0 ↦
        ∫ ω, {ω' | s < T₀ ω'}.indicator (fun ω' ↦ f s (T₀ ω') (W₀ ω')) ω ∂P) =
      fun s : ℝ≥0 ↦ (∫⁻ ω, ENNReal.ofReal ({q : ℝ≥0 × Ω | q.1 < T₀ q.2}.indicator
        (fun q ↦ f q.1 (T₀ q.2) (W₀ q.2)) (s, ω)) ∂P).toReal := by
    ext s
    have hpt :
        (fun ω ↦ ENNReal.ofReal ({q : ℝ≥0 × Ω | q.1 < T₀ q.2}.indicator
          (fun q ↦ f q.1 (T₀ q.2) (W₀ q.2)) (s, ω))) =
          fun ω ↦ ENNReal.ofReal
            ({ω' | s < T₀ ω'}.indicator (fun ω' ↦ f s (T₀ ω') (W₀ ω')) ω) := by
      ext ω; by_cases hlt : s < T₀ ω <;> simp [hlt]
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal (hslice s)
        (Eventually.of_forall (indicator_slice_nonneg hf_nn s)),
      ENNReal.toReal_ofReal (integral_nonneg (indicator_slice_nonneg hf_nn s))]
  refine ⟨h_eq ▸ hjoint.lintegral_prod_right'.ennreal_toReal, fun s ↦ ?_⟩
  rw [abs_of_nonneg (integral_nonneg (indicator_slice_nonneg hf_nn s))]
  refine integral_mono_of_nonneg (Eventually.of_forall (indicator_slice_nonneg hf_nn s))
    hB_int.abs (Eventually.of_forall fun ω ↦ ?_)
  by_cases hlt : s < T₀ ω
  · rw [indicator_of_mem hlt]; exact (hle _ _ _ hlt).trans (le_abs_self _)
  · rw [indicator_of_notMem hlt _]; exact abs_nonneg _

private lemma integrable_and_integral_nonneg_renewalCountNat_eq_renewalConv
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {W : ℕ → Ω → β}
    (hT : ∀ n, Measurable (T n)) (hW : ∀ n, Measurable (W n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, W n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, W n ω)) (fun ω ↦ (T 0 ω, W 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {f : ℝ≥0 → ℝ≥0 → β → ℝ} {B : ℝ≥0 → β → ℝ}
    (hf : Measurable (fun p : ℝ≥0 × ℝ≥0 × β ↦ f p.1 p.2.1 p.2.2))
    (hf_nn : ∀ s u w, 0 ≤ f s u w)
    (hle : ∀ s u w, s < u → f s u w ≤ B u w)
    (hB_int : Integrable (fun ω ↦ B (T 0 ω) (W 0 ω)) P) (t : ℝ≥0) :
    Integrable (fun ω ↦ f (t - arrival T (renewalCountNat T t ω) ω)
        (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω)) P ∧
      ∫ ω, f (t - arrival T (renewalCountNat T t ω) ω)
        (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω) ∂P =
      renewalConv (fun s ↦ ∫ ω, {ω' | s < T 0 ω'}.indicator
        (fun ω' ↦ f s (T 0 ω') (W 0 ω')) ω ∂P) (P.map (T 0)).renewalMeasure t := by
  have := hindep.isProbabilityMeasure
  have hF0 : (P.map (T 0)) {0} < 1 := by
    rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hU_fin : (P.map (T 0)).renewalMeasure (Iic t) < ∞ :=
    (P.map (T 0)).renewalMeasure_Iic_lt_top hF0 t
  let Z (ω : Ω) : ℝ := f (t - arrival T (renewalCountNat T t ω) ω)
    (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω)
  have hZ_meas : Measurable Z :=
    hf.comp ((measurable_const.sub (measurable_nat_comp (measurable_arrival hT)
      (measurable_renewalCountNat hT t))).prodMk ((measurable_nat_comp hT
      (measurable_renewalCountNat hT t)).prodMk (measurable_nat_comp hW
      (measurable_renewalCountNat hT t))))
  let φ : ℝ≥0 → ℝ≥0 → β → ℝ≥0∞ := fun a b c ↦ ENNReal.ofReal (f a b c)
  have hφ : Measurable (fun p : ℝ≥0 × ℝ≥0 × β ↦ φ p.1 p.2.1 p.2.2) :=
    ENNReal.measurable_ofReal.comp hf
  have hlint_eq := lintegral_renewalCountNat_eval_eq hT hW hindep hid hzero hφ t
  have hZ_fin : HasFiniteIntegral Z P := by
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ ‖Z ω‖ₑ) =
        fun ω ↦ φ (t - arrival T (renewalCountNat T t ω) ω)
          (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω) := by
      ext ω; exact Real.eNorm_of_nonneg (hf_nn _ _ _)
    rw [hnorm, hlint_eq]
    have hbound_le :
        (∫⁻ s in Iic t, ∫⁻ ω, {ω' | t - s < T 0 ω'}.indicator
          (fun ω' ↦ φ (t - s) (T 0 ω') (W 0 ω')) ω ∂P ∂(P.map (T 0)).renewalMeasure) ≤
          ∫⁻ _ in Iic t, (∫⁻ ω, ‖B (T 0 ω) (W 0 ω)‖ₑ ∂P) ∂(P.map (T 0)).renewalMeasure := by
      refine setLIntegral_mono' measurableSet_Iic fun s _ ↦ lintegral_mono fun ω ↦ ?_
      by_cases hlt : t - s < T 0 ω
      · rw [indicator_of_mem hlt]; dsimp only [φ]; rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hle _ _ _ hlt).trans (le_abs_self _))
      · rw [indicator_of_notMem hlt _]; exact zero_le
    refine hbound_le.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hB_int.hasFiniteIntegral hU_fin
  have hZ_int : Integrable Z P := ⟨hZ_meas.aestronglyMeasurable, hZ_fin⟩
  refine ⟨hZ_int, ?_⟩
  let g (s : ℝ≥0) : ℝ := ∫ ω, {ω' | s < T 0 ω'}.indicator (fun ω' ↦ f s (T 0 ω') (W 0 ω')) ω ∂P
  have hle_abs (s u : ℝ≥0) (w : β) (hsu : s < u) : |f s u w| ≤ B u w := by
    rw [abs_of_nonneg (hf_nn s u w)]; exact hle s u w hsu
  obtain ⟨hg_meas, hg_le⟩ :=
    measurable_and_le_integral_indicator_nonneg (hT 0) (hW 0) hf hf_nn hle hB_int
  have hg_enn_eq (s : ℝ≥0) :
      (∫⁻ ω, {ω' | s < T 0 ω'}.indicator (fun ω' ↦ φ s (T 0 ω') (W 0 ω')) ω ∂P) =
        ENNReal.ofReal (g s) := by
    have hpt : {ω' | s < T 0 ω'}.indicator (fun ω' ↦ φ s (T 0 ω') (W 0 ω')) =
        fun ω ↦ ENNReal.ofReal
          ({ω' | s < T 0 ω'}.indicator (fun ω' ↦ f s (T 0 ω') (W 0 ω')) ω) := by
      ext ω; by_cases hlt : s < T 0 ω <;> simp [φ, hlt]
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_indicator_slice (hT 0) (hW 0) hf hle_abs hB_int s)
      (Eventually.of_forall (indicator_slice_nonneg hf_nn s))]
  have hg_intOn : IntegrableOn (fun s ↦ g (t - s)) (Iic t) (P.map (T 0)).renewalMeasure :=
    integrableOn_Iic_sub hg_meas (fun s _ ↦ hg_le s) hU_fin.ne
  have hofReal_eq : ENNReal.ofReal (∫ ω, Z ω ∂P) =
      ENNReal.ofReal (renewalConv g (P.map (T 0)).renewalMeasure t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZ_int (Eventually.of_forall fun ω ↦ hf_nn _ _ _)]
    change ∫⁻ ω, φ (t - arrival T (renewalCountNat T t ω) ω)
        (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω) ∂P = _
    rw [hlint_eq]
    simp_rw [hg_enn_eq]
    rw [renewalConv_def, ← ofReal_integral_eq_lintegral_ofReal hg_intOn
      (Eventually.of_forall fun s ↦ integral_nonneg (indicator_slice_nonneg hf_nn (t - s)))]
  have hlhs_nn : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg fun ω ↦ hf_nn _ _ _
  have hrhs_nn : 0 ≤ renewalConv g (P.map (T 0)).renewalMeasure t := by
    rw [renewalConv_def]
    exact setIntegral_nonneg measurableSet_Iic fun s _ ↦
      integral_nonneg (indicator_slice_nonneg hf_nn (t - s))
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).1 hofReal_eq

/-- **Renewal-indexed epoch expectation identity (signed dominated Bochner form)**: for i.i.d.
pairs `(T n, W n)` with `P {ω | T 0 ω = 0} < 1`, jointly measurable `f : ℝ≥0 → ℝ≥0 → β → ℝ`
and `B : ℝ≥0 → β → ℝ` satisfying `∀ s u w, s < u → |f s u w| ≤ B u w` and
`Integrable (fun ω ↦ B (T 0 ω) (W 0 ω)) P`, the renewal-indexed random variable
`ω ↦ f (t - arrival T (N t) ω) (T (N t) ω) (W (N t) ω)` is integrable and its expectation equals
`renewalConv (fun s ↦ ∫ ω, {ω' | s < T 0 ω'}.indicator`
`  (fun ω' ↦ f s (T 0 ω') (W 0 ω')) ω ∂P) (P.map (T 0)).renewalMeasure t`. -/
theorem integrable_and_integral_renewalCountNat_eq_renewalConv
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {W : ℕ → Ω → β}
    (hT : ∀ n, Measurable (T n)) (hW : ∀ n, Measurable (W n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, W n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, W n ω)) (fun ω ↦ (T 0 ω, W 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {f : ℝ≥0 → ℝ≥0 → β → ℝ} {B : ℝ≥0 → β → ℝ}
    (hf : Measurable (fun p : ℝ≥0 × ℝ≥0 × β ↦ f p.1 p.2.1 p.2.2))
    (_hB : Measurable (fun p : ℝ≥0 × β ↦ B p.1 p.2))
    (hle : ∀ s u w, s < u → |f s u w| ≤ B u w)
    (hB_int : Integrable (fun ω ↦ B (T 0 ω) (W 0 ω)) P) (t : ℝ≥0) :
    Integrable (fun ω ↦ f (t - arrival T (renewalCountNat T t ω) ω)
        (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω)) P ∧
      ∫ ω, f (t - arrival T (renewalCountNat T t ω) ω)
        (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω) ∂P =
      renewalConv (fun s ↦ ∫ ω, {ω' | s < T 0 ω'}.indicator
        (fun ω' ↦ f s (T 0 ω') (W 0 ω')) ω ∂P) (P.map (T 0)).renewalMeasure t := by
  have := hindep.isProbabilityMeasure
  let fpos : ℝ≥0 → ℝ≥0 → β → ℝ := fun s u w ↦ max (f s u w) 0
  let fneg : ℝ≥0 → ℝ≥0 → β → ℝ := fun s u w ↦ max (-f s u w) 0
  have hfpos_meas : Measurable (fun p : ℝ≥0 × ℝ≥0 × β ↦ fpos p.1 p.2.1 p.2.2) :=
    hf.max measurable_const
  have hfneg_meas : Measurable (fun p : ℝ≥0 × ℝ≥0 × β ↦ fneg p.1 p.2.1 p.2.2) :=
    hf.neg.max measurable_const
  have hpos_le (s u : ℝ≥0) (w : β) (hsu : s < u) : fpos s u w ≤ B u w :=
    max_le ((le_abs_self _).trans (hle s u w hsu))
      ((abs_nonneg (f s u w)).trans (hle s u w hsu))
  have hneg_le (s u : ℝ≥0) (w : β) (hsu : s < u) : fneg s u w ≤ B u w :=
    max_le ((neg_le_abs _).trans (hle s u w hsu))
      ((abs_nonneg (f s u w)).trans (hle s u w hsu))
  obtain ⟨hint_pos, heq_pos⟩ := integrable_and_integral_nonneg_renewalCountNat_eq_renewalConv
    hT hW hindep hid hzero hfpos_meas (fun _ _ _ ↦ le_max_right _ _) hpos_le hB_int t
  obtain ⟨hint_neg, heq_neg⟩ := integrable_and_integral_nonneg_renewalCountNat_eq_renewalConv
    hT hW hindep hid hzero hfneg_meas (fun _ _ _ ↦ le_max_right _ _) hneg_le hB_int t
  have hsub_eq (s u : ℝ≥0) (w : β) : f s u w = fpos s u w - fneg s u w := by
    dsimp only [fpos, fneg]
    rcases le_total 0 (f s u w) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hZ_eq :
      (fun ω ↦ f (t - arrival T (renewalCountNat T t ω) ω)
          (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω)) =
        (fun ω ↦ fpos (t - arrival T (renewalCountNat T t ω) ω)
            (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω)) -
          fun ω ↦ fneg (t - arrival T (renewalCountNat T t ω) ω)
            (T (renewalCountNat T t ω) ω) (W (renewalCountNat T t ω) ω) := by
    ext ω; exact hsub_eq _ _ _
  refine ⟨hZ_eq ▸ hint_pos.sub hint_neg, ?_⟩
  rw [hZ_eq, Pi.sub_def, integral_sub hint_pos hint_neg, heq_pos, heq_neg]
  have hF0 : (P.map (T 0)) {0} < 1 := by
    rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hU_fin := (P.map (T 0)).renewalMeasure_Iic_lt_top hF0 t
  let gpos (s : ℝ≥0) : ℝ :=
    ∫ ω, {ω' | s < T 0 ω'}.indicator (fun ω' ↦ fpos s (T 0 ω') (W 0 ω')) ω ∂P
  let gneg (s : ℝ≥0) : ℝ :=
    ∫ ω, {ω' | s < T 0 ω'}.indicator (fun ω' ↦ fneg s (T 0 ω') (W 0 ω')) ω ∂P
  have hpos_bd (s u : ℝ≥0) (w : β) (hsu : s < u) : |fpos s u w| ≤ B u w := by
    rw [abs_of_nonneg (le_max_right _ _)]; exact hpos_le s u w hsu
  have hneg_bd (s u : ℝ≥0) (w : β) (hsu : s < u) : |fneg s u w| ≤ B u w := by
    rw [abs_of_nonneg (le_max_right _ _)]; exact hneg_le s u w hsu
  have hg_sub (s : ℝ≥0) :
      (∫ ω, {ω' | s < T 0 ω'}.indicator (fun ω' ↦ f s (T 0 ω') (W 0 ω')) ω ∂P) =
        gpos s - gneg s := by
    have hind_sub : {ω' | s < T 0 ω'}.indicator (fun ω' ↦ f s (T 0 ω') (W 0 ω')) =
        {ω' | s < T 0 ω'}.indicator (fun ω' ↦ fpos s (T 0 ω') (W 0 ω')) -
          {ω' | s < T 0 ω'}.indicator (fun ω' ↦ fneg s (T 0 ω') (W 0 ω')) := by
      ext ω; by_cases hlt : s < T 0 ω <;> simp [hlt, hsub_eq]
    rw [hind_sub, Pi.sub_def, integral_sub
      (integrable_indicator_slice (hT 0) (hW 0) hfpos_meas hpos_bd hB_int s)
      (integrable_indicator_slice (hT 0) (hW 0) hfneg_meas hneg_bd hB_int s)]
  obtain ⟨hgpos_meas, hgpos_bd⟩ := measurable_and_le_integral_indicator_nonneg
    (hT 0) (hW 0) hfpos_meas (fun _ _ _ ↦ le_max_right _ _) hpos_le hB_int
  obtain ⟨hgneg_meas, hgneg_bd⟩ := measurable_and_le_integral_indicator_nonneg
    (hT 0) (hW 0) hfneg_meas (fun _ _ _ ↦ le_max_right _ _) hneg_le hB_int
  rw [show (fun s ↦ ∫ ω, {ω' | s < T 0 ω'}.indicator
      (fun ω' ↦ f s (T 0 ω') (W 0 ω')) ω ∂P) = gpos - gneg from funext hg_sub]
  exact (renewalConv_sub (integrableOn_Iic_sub hgpos_meas (fun s _ ↦ hgpos_bd s) hU_fin.ne)
    (integrableOn_Iic_sub hgneg_meas (fun s _ ↦ hgneg_bd s) hU_fin.ne)).symm

/-- **Renewal-indexed mark expectation identity**: specializing
`integrable_and_integral_renewalCountNat_eq_renewalConv` to real-valued marks `Y : ℕ → Ω → ℝ` with
`Integrable (Y 0) P`, `ω ↦ Y (renewalCountNat T t ω) ω` is integrable and its expectation equals
`renewalConv (fun s ↦ ∫ ω, {ω' | s < T 0 ω'}.indicator (Y 0) ω ∂P) (P.map (T 0)).renewalMeasure t`.
-/
theorem integrable_and_integral_eval_renewalCountNat_eq_renewalConv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hY_int : Integrable (Y 0) P) (t : ℝ≥0) :
    Integrable (fun ω ↦ Y (renewalCountNat T t ω) ω) P ∧
      ∫ ω, Y (renewalCountNat T t ω) ω ∂P =
      renewalConv (fun s ↦ ∫ ω, {ω' | s < T 0 ω'}.indicator (Y 0) ω ∂P)
        (P.map (T 0)).renewalMeasure t :=
  integrable_and_integral_renewalCountNat_eq_renewalConv (f := fun _ _ y ↦ y) (B := fun _ y ↦ |y|)
    hT hY hindep hid hzero (measurable_snd.comp measurable_snd) measurable_snd.norm
    (fun _ _ _ _ ↦ le_rfl) hY_int.abs t

end EpochIdentities

end TauCeti.Probability

namespace MeasureTheory.Measure

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open TauCeti.Probability

private lemma map_coe_nnrealExpMeasure (r : ℝ) :
    (nnrealExpMeasure r).map ((↑) : ℝ≥0 → ℝ) = expMeasure r := by
  rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[expMeasure r] id := by
    filter_upwards [ae_pos_expMeasure r] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

private lemma lintegral_coe_nnrealExpMeasure_one :
    ∫⁻ u, (u : ℝ≥0∞) ∂nnrealExpMeasure 1 = 1 := by
  have := isProbabilityMeasure_nnrealExpMeasure one_pos
  have hint : ∫ ω, (ω : ℝ) ∂nnrealExpMeasure 1 = 1 := by
    change ∫ ω, id (ω : ℝ) ∂nnrealExpMeasure 1 = 1
    rw [← integral_map measurable_coe_nnreal_real.aemeasurable aestronglyMeasurable_id,
      map_coe_nnrealExpMeasure 1]
    simp [integral_id_expMeasure one_pos]
  have h1 := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u : ℝ≥0 ↦ u.coe_nonneg)
    measurable_coe_nnreal_real.aestronglyMeasurable (μ := nnrealExpMeasure 1)
  rw [hint] at h1
  have hfin : ∫⁻ u, (u : ℝ≥0∞) ∂nnrealExpMeasure 1 ≠ ∞ := by
    have hmap : Integrable id (expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 1).congr (Eventually.of_forall fun x ↦ by simp)
    have hmem : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (nnrealExpMeasure 1) :=
      (integrable_map_measure aestronglyMeasurable_id
        measurable_coe_nnreal_real.aemeasurable).mp (map_coe_nnrealExpMeasure 1 ▸ hmap)
    have hf := hmem.hasFiniteIntegral.ne
    simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal] using hf
  rw [← ENNReal.toReal_eq_one_iff]
  simpa only [ENNReal.ofReal_coe_nnreal] using h1.symm

/-- For every positive rate `r > 0`, `nnrealExpMeasure r` is a non-lattice probability measure on
`ℝ≥0`. -/
theorem not_isLattice_nnrealExpMeasure {r : ℝ} (hr : 0 < r) :
    ¬ (nnrealExpMeasure r).IsLattice := by
  have := isProbabilityMeasure_nnrealExpMeasure hr
  have hnull : NullSingletonClass (nnrealExpMeasure r) := by
    refine ⟨fun x ↦ ?_⟩
    have hinj : ((↑) : ℝ≥0 → ℝ) ⁻¹' {(x : ℝ)} = {x} := by
      ext y; simp [NNReal.coe_inj]
    have hac : expMeasure r ≪ volume := by
      rw [expMeasure_eq_withDensity]
      exact withDensity_absolutelyContinuous _ _
    rw [← hinj, ← Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton (x : ℝ)),
      map_coe_nnrealExpMeasure r]
    exact hac (Real.volume_singleton)
  exact Measure.not_isLattice (μ := nnrealExpMeasure r) (IsProbabilityMeasure.ne_zero _)

private lemma integrableOn_exp_neg_toNNReal :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-((x.toNNReal : ℝ≥0) : ℝ))) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun ?_ measurableSet_Ioi
  intro x hx; dsimp only; rw [neg_one_mul, Real.coe_toNNReal x (le_of_lt hx)]

private lemma setIntegral_exp_neg_toNNReal :
    ∫ x in Ioi (0 : ℝ), Real.exp (-((x.toNNReal : ℝ≥0) : ℝ)) = 1 := by
  have heq : EqOn (fun x : ℝ ↦ Real.exp (-((x.toNNReal : ℝ≥0) : ℝ)))
      (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) := fun x hx ↦ by
    dsimp only; rw [Real.coe_toNNReal x (le_of_lt hx)]
  rw [setIntegral_congr_fun measurableSet_Ioi heq]; exact integral_exp_neg_Ioi_zero

/-- **Positive non-lattice key renewal witness**: for the unit-rate exponential law
`nnrealExpMeasure 1` and forcing `h s = Real.exp (-(s : ℝ))`,
`renewalConv h (nnrealExpMeasure 1).renewalMeasure t → 1` as `t → ∞`. -/
theorem tendsto_renewalConv_nnrealExpMeasure_one_exp_neg :
    Tendsto (TauCeti.Probability.renewalConv (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)))
      (nnrealExpMeasure 1).renewalMeasure) atTop (𝓝 1) := by
  have := isProbabilityMeasure_nnrealExpMeasure one_pos
  have hh : Antitone (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ))) := fun _ _ h ↦
    Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr h))
  have hlim := (nnrealExpMeasure 1).tendsto_renewalConv_of_not_isLattice
    (not_isLattice_nnrealExpMeasure one_pos) hh (fun _ ↦ (Real.exp_pos _).le)
    integrableOn_exp_neg_toNNReal
  simpa only [lintegral_coe_nnrealExpMeasure_one, inv_one, ENNReal.toReal_one,
    setIntegral_exp_neg_toNNReal, mul_one] using hlim

/-- **Positive lattice key renewal witness**: for `Measure.dirac (1 : ℝ≥0)` (greatest span `1`)
and forcing `g s = Real.exp (-(s : ℝ))`, along natural times `n : ℕ` the renewal convolution
converges to `(1 - Real.exp (-1))⁻¹`. -/
theorem tendsto_renewalConv_dirac_one_exp_neg :
    Tendsto (fun n : ℕ ↦ TauCeti.Probability.renewalConv (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)))
      (Measure.dirac (1 : ℝ≥0)).renewalMeasure (n : ℝ≥0)) atTop
      (𝓝 (1 - Real.exp (-1))⁻¹) := by
  have hspan : (Measure.dirac (1 : ℝ≥0)).IsLatticeSpan 1 := isLatticeSpan_dirac one_pos
  have hmax : IsGreatest {b | (Measure.dirac (1 : ℝ≥0)).IsLatticeSpan b} 1 :=
    isGreatest_setOf_isLatticeSpan_dirac one_pos
  have hg_meas : Measurable (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ))) :=
    (Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).measurable
  have hgeom_eq (k : ℕ) : |Real.exp (-(((k : ℝ≥0) * 1 : ℝ≥0) : ℝ))| = (Real.exp (-1)) ^ k := by
    rw [abs_of_nonneg (Real.exp_pos _).le, mul_one, NNReal.coe_natCast, ← Real.exp_natCast_mul]
    congr 1; ring
  have hsum_abs : Summable (fun k : ℕ ↦ |Real.exp (-(((k : ℝ≥0) * 1 : ℝ≥0) : ℝ))|) := by
    simp_rw [hgeom_eq]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have htsum_val : (∑' k : ℕ, Real.exp (-((k : ℝ)))) = (1 - Real.exp (-1))⁻¹ := by
    have h2 : (fun k : ℕ ↦ Real.exp (-((k : ℝ)))) = fun k : ℕ ↦ (Real.exp (-1)) ^ k := by
      ext k; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [h2, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
  have hmean : (∫⁻ u, (u : ℝ≥0∞) ∂Measure.dirac (1 : ℝ≥0)) = 1 := by
    rw [lintegral_dirac' _ measurable_coe_nnreal_ennreal]; simp
  have hlim := hspan.tendsto_renewalConv_nat_mul hmax hg_meas hsum_abs
  rw [hmean, inv_one, ENNReal.toReal_one, NNReal.coe_one, one_mul, one_mul] at hlim
  simp_rw [mul_one, NNReal.coe_natCast] at hlim
  rwa [htsum_val] at hlim

/-- **Lattice sharpness counterexample**: on `Measure.dirac (1 : ℝ≥0)`, the antitone, nonnegative,
integrable forcing `h s = Real.exp (-(s : ℝ))` fails the non-lattice key renewal limit formula
`((∫⁻ u, u ∂F)⁻¹).toReal * ∫ x in Ioi 0, h x.toNNReal = 1`. -/
theorem not_tendsto_renewalConv_dirac_one_exp_neg :
    let F : Measure ℝ≥0 := Measure.dirac 1
    let h : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(s : ℝ))
    IsProbabilityMeasure F ∧
      Antitone h ∧
      (∀ s, 0 ≤ h s) ∧
      IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi 0) ∧
      ¬ Tendsto (TauCeti.Probability.renewalConv h F.renewalMeasure) atTop
          (𝓝 (((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), h x.toNNReal)) := by
  intro F h
  have hh : Antitone h := fun _ _ hle ↦
    Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hle))
  refine ⟨inferInstance, hh, fun _ ↦ (Real.exp_pos _).le, integrableOn_exp_neg_toNNReal,
    fun hlim ↦ ?_⟩
  have hmean : (∫⁻ u, (u : ℝ≥0∞) ∂F) = 1 := by
    rw [lintegral_dirac' _ measurable_coe_nnreal_ennreal]; simp
  rw [hmean, inv_one, ENNReal.toReal_one, setIntegral_exp_neg_toNNReal, mul_one] at hlim
  have hsub : Tendsto (fun n : ℕ ↦ TauCeti.Probability.renewalConv h F.renewalMeasure (n : ℝ≥0))
      atTop (𝓝 1) := hlim.comp tendsto_natCast_atTop_atTop
  have heq : (1 : ℝ) = (1 - Real.exp (-1))⁻¹ :=
    tendsto_nhds_unique hsub tendsto_renewalConv_dirac_one_exp_neg
  have hne : (1 - Real.exp (-1)) ≠ 1 := by linarith [Real.exp_pos (-1)]
  exact hne (by calc 1 - Real.exp (-1) = ((1 - Real.exp (-1))⁻¹)⁻¹ := (inv_inv _).symm
    _ = 1 := by rw [← heq, inv_one])

end Witnesses

end MeasureTheory.Measure

end
