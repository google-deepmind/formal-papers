module

public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonShift

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Poisson Clock Superposition via Competing Exponentials

This module constructs an explicit measurable superposition map `mergeStream` pushing
`poissonStreamMeasure.prod poissonStreamMeasure` to `poissonStreamMeasure` via iterated
competing-exponential steps, together with its coordinatewise graphical lift `superposeSample`.
On a full-measure set of pairs `(ω₁, ω₂)`, the arrow arrivals of `superposeSample rate₁ δ ω₁ ω₂`
at rate `rate₁ + δ` coincide identically with the union of the arrow arrivals of `ω₁` at rate
`rate₁` and `ω₂` at rate `δ`, while recovery clocks are inherited verbatim from `ω₁`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Head–tail decomposition of `poissonStreamMeasure` -/

section HeadTail

/-- Split an infinite clock stream into its head inter-arrival and tail stream. -/
def splitStream (w : ℕ → ℝ) : ℝ × (ℕ → ℝ) := (w 0, fun k ↦ w (k + 1))

/-- Prepend a head inter-arrival onto a tail clock stream. -/
def consStream (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => p.1
  | k + 1 => p.2 k

theorem measurable_splitStream : Measurable splitStream :=
  (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))

theorem measurable_consStream : Measurable consStream :=
  measurable_pi_iff.mpr fun n ↦ match n with
    | 0 => measurable_fst
    | k + 1 => (measurable_pi_apply k).comp measurable_snd

@[simp]
theorem splitStream_consStream (p : ℝ × (ℕ → ℝ)) : splitStream (consStream p) = p := by
  rcases p with ⟨x, u⟩
  rfl

@[simp]
theorem consStream_splitStream (w : ℕ → ℝ) : consStream (splitStream w) = w := by
  funext n
  cases n <;> rfl

theorem measurePreserving_consStream :
    MeasurePreserving consStream ((expMeasure 1).prod poissonStreamMeasure)
      poissonStreamMeasure where
  measurable := measurable_consStream
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    refine Eq.trans ?_ poissonStreamMeasure_def.symm
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ expMeasure 1) fun s A hA ↦ ?_
    classical
    let s' : Finset ℕ := s.preimage Nat.succ (Nat.succ_injective.injOn)
    let A0 : Set ℝ := if 0 ∈ s then A 0 else Set.univ
    have hA0 : MeasurableSet A0 := by
      dsimp [A0]; split_ifs with h0 <;> [exact hA 0 h0; exact MeasurableSet.univ]
    have hpre : consStream ⁻¹' (s : Set ℕ).pi A =
        A0 ×ˢ ((s' : Set ℕ).pi fun k ↦ A (k + 1)) := by
      ext ⟨x, u⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A0, s',
        Finset.mem_preimage]
      constructor
      · intro h
        refine ⟨?_, fun k hk ↦ h (k + 1) hk⟩
        split_ifs with h0
        · exact h 0 h0
        · trivial
      · rintro ⟨hx, hu⟩ n hn
        cases n with
        | zero => simpa [consStream, hn] using hx
        | succ k => exact hu k hn
    rw [Measure.map_apply measurable_consStream
        (MeasurableSet.pi s.countable_toSet fun i hi ↦ hA i hi),
      hpre, Measure.prod_prod, poissonStreamMeasure_def,
      Measure.infinitePi_pi _ fun k hk ↦ hA (k + 1) ((Finset.mem_preimage (f := Nat.succ)).mp hk)]
    have hprod_s' : ∏ k ∈ s', expMeasure 1 (A (k + 1)) =
        ∏ n ∈ s.erase 0, expMeasure 1 (A n) := by
      refine Finset.prod_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
          (Finset.mem_preimage (f := Nat.succ)).mp hk⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨hne, hns⟩ := Finset.mem_erase.mp hn
      cases n with
      | zero => exact False.elim (hne rfl)
      | succ k => exact ⟨k, Finset.mem_preimage.mpr hns, rfl⟩
    rw [hprod_s']
    by_cases h0 : 0 ∈ s
    · simp only [A0, h0, ↓reduceIte]
      exact Finset.mul_prod_erase s (fun n ↦ expMeasure 1 (A n)) h0
    · simp only [A0, h0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

theorem measurePreserving_splitStream :
    MeasurePreserving splitStream poissonStreamMeasure
      ((expMeasure 1).prod poissonStreamMeasure) where
  measurable := measurable_splitStream
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    calc poissonStreamMeasure.map splitStream
        = (((expMeasure 1).prod poissonStreamMeasure).map consStream).map splitStream := by
            rw [measurePreserving_consStream.map_eq]
      _ = ((expMeasure 1).prod poissonStreamMeasure).map (splitStream ∘ consStream) :=
            Measure.map_map measurable_splitStream measurable_consStream
      _ = (expMeasure 1).prod poissonStreamMeasure := by
            have hcomp : splitStream ∘ consStream = id := funext splitStream_consStream
            rw [hcomp, Measure.map_id]

end HeadTail

/-! ### Competing-exponential kernel and stream merging -/

section CompetingExp

private theorem exponentialPDF_one_eq {x : ℝ} (hx : 0 < x) :
    exponentialPDF 1 x = ENNReal.ofReal (Real.exp (-x)) := by
  simp [exponentialPDF_eq, hx.le]

private theorem lintegral_competing_exp_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ x, (∫⁻ y,
        (if x / p ≤ y / (1 - p) then f (x / p) (y - ((1 - p) / p) * x) else 0) ∂(expMeasure 1))
        ∂(expMeasure 1) =
      ENNReal.ofReal p * ∫⁻ t, (∫⁻ r, f t r ∂(expMeasure 1)) ∂(expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hmeas_pdf : Measurable (exponentialPDF 1) := by
    have heq : exponentialPDF 1 =
        fun x ↦ ENNReal.ofReal (if 0 ≤ x then 1 * Real.exp (-(1 * x)) else 0) :=
      funext fun x ↦ exponentialPDF_eq 1 x
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_neg.comp (measurable_const.mul measurable_id)))) measurable_const)
  have h1 : ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      ∫⁻ x, g x ∂(expMeasure 1) =
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) * g x := fun g hg ↦ by
    rw [expMeasure_eq_withDensity_restrict_Ioi 1,
      lintegral_withDensity_eq_lintegral_mul _ hmeas_pdf hg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [Pi.mul_apply, exponentialPDF_one_eq hx]
  have hmeas_inner : Measurable fun x : ℝ ↦
      ∫⁻ y,
        (if x / p ≤ y / q then f (x / p) (y - (q / p) * x) else 0) ∂(expMeasure 1) := by
    refine Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦
      if z.1 / p ≤ z.2 / q then f (z.1 / p) (z.2 - (q / p) * z.1) else 0) ?_
    have hcond : MeasurableSet {z : ℝ × ℝ | z.1 / p ≤ z.2 / q} :=
      measurableSet_le (measurable_fst.div_const p) (measurable_snd.div_const q)
    refine Measurable.ite hcond ?_ measurable_const
    exact hf.comp ((measurable_fst.div_const p).prodMk
      (measurable_snd.sub (measurable_fst.const_mul (q / p))))
  rw [h1 _ hmeas_inner]
  have hstep_x : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-x)) *
        ∫⁻ y,
          (if x / p ≤ y / q then f (x / p) (y - (q / p) * x) else 0) ∂(expMeasure 1) =
      ENNReal.ofReal (Real.exp (-(x / p))) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r)) * f (x / p) r := by
    intro x hx
    have hqx : 0 < (q / p) * x := mul_pos (div_pos hq0 hp0) hx
    have hmy : Measurable fun y : ℝ ↦
        if x / p ≤ y / q then f (x / p) (y - (q / p) * x) else 0 := by
      refine Measurable.ite (measurableSet_le measurable_const (measurable_id.div_const q)) ?_
        measurable_const
      exact hf.comp (measurable_const.prodMk (measurable_id.sub_const _))
    rw [h1 _ hmy]
    have hcond_iff : ∀ y : ℝ, (0 < y ∧ x / p ≤ y / q) ↔ (q / p) * x ≤ y := fun y ↦ by
      constructor
      · rintro ⟨_, hle⟩
        have := (div_le_div_iff₀ hp0 hq0).mp hle
        rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
        linarith
      · intro hle
        refine ⟨hqx.trans_le hle, (div_le_div_iff₀ hp0 hq0).mpr ?_⟩
        rw [div_mul_eq_mul_div, div_le_iff₀ hp0] at hle
        linarith
    have hind : ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-y)) *
            (if x / p ≤ y / q then f (x / p) (y - (q / p) * x) else 0) =
        ∫⁻ y, (if (q / p) * x ≤ y then
            ENNReal.ofReal (Real.exp (-y)) * f (x / p) (y - (q / p) * x) else 0) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : 0 < y
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
        by_cases hle : x / p ≤ y / q
        · have hle' : (q / p) * x ≤ y := (hcond_iff y).mp ⟨hy, hle⟩
          simp [hle, hle']
        · have hle' : ¬ (q / p) * x ≤ y := fun h ↦ hle ((hcond_iff y).mpr h).2
          simp [hle, hle']
      · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy)]
        have hle' : ¬ (q / p) * x ≤ y := fun h ↦ hy ((hcond_iff y).mpr h).1
        simp [hle']
    rw [hind, ← lintegral_add_right_eq_self _ ((q / p) * x)]
    have hshift : (fun r : ℝ ↦
        if (q / p) * x ≤ r + (q / p) * x then
          ENNReal.ofReal (Real.exp (-(r + (q / p) * x))) *
            f (x / p) (r + (q / p) * x - (q / p) * x) else 0) =
        fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-((q / p) * x))) *
          (Set.Ici (0 : ℝ)).indicator
            (fun r ↦ ENNReal.ofReal (Real.exp (-r)) * f (x / p) r) r := by
      funext r
      by_cases hr : 0 ≤ r
      · have hr' : (q / p) * x ≤ r + (q / p) * x := by linarith
        rw [ite_eq_left hr', add_sub_cancel_right, Set.indicator_of_mem (Set.mem_Ici.mpr hr),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 3; ring
      · have hr' : ¬ (q / p) * x ≤ r + (q / p) * x := by linarith
        rw [ite_eq_right hr', Set.indicator_of_notMem (show r ∉ Set.Ici (0 : ℝ) from hr), mul_zero]
    rw [hshift, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Ici, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have hexp : -x + -((q / p) * x) = -(x / p) := by
      dsimp [q]; field_simp [hp0.ne']; ring
    rw [hexp, restrict_Ioi_eq_restrict_Ici.symm]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep_x]
  let G : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (Real.exp (-t)) *
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r)) * f t r
  have hG_meas : Measurable G := by
    refine (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg)).mul
      (Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦
        ENNReal.ofReal (Real.exp (-z.2)) * f z.1 z.2) ?_)
    exact (ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp measurable_neg).comp measurable_snd)).mul hf
  change ∫⁻ x in Set.Ioi (0 : ℝ), G (x / p) = _
  have hscale : ∫⁻ x in Set.Ioi (0 : ℝ), G (x / p) =
      ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), G t := by
    have hmap := Real.map_volume_mul_left (inv_ne_zero hp0.ne')
    have hpre : (fun x : ℝ ↦ p⁻¹ * x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext x; simp [Set.mem_Ioi, mul_pos_iff_of_pos_left (inv_pos.mpr hp0)]
    have h1' : ∫⁻ x, (Set.Ioi (0 : ℝ)).indicator G (p⁻¹ * x) ∂volume =
        ∫⁻ t, (Set.Ioi (0 : ℝ)).indicator G t ∂(volume.map (fun x ↦ p⁻¹ * x)) :=
      (lintegral_map (hG_meas.indicator measurableSet_Ioi)
        (measurable_const_mul p⁻¹)).symm
    rw [hmap, lintegral_smul_measure, inv_inv, abs_of_pos hp0] at h1'
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have heq : (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun y ↦ G (y / p)) x) =
        fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator G (p⁻¹ * x) := by
      funext x
      have hx_iff : x ∈ Set.Ioi (0 : ℝ) ↔ p⁻¹ * x ∈ Set.Ioi (0 : ℝ) := by
        simpa using Set.ext_iff.mp hpre.symm x
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx_iff.mp hx), div_eq_inv_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx_iff.mpr hx)]
    rw [heq, h1', smul_eq_mul]
  rw [hscale]
  congr 1
  rw [h1 (fun t ↦ ∫⁻ r, f t r ∂(expMeasure 1)) (Measurable.lintegral_prod_right' hf)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp [G]
  congr 1
  exact (h1 (fun r ↦ f t r) (hf.comp (measurable_const.prodMk measurable_id))).symm

/-- Advance a pair of unit-rate exponential streams by one competing-exponential step with
splitting probability `p ∈ (0, 1)`. -/
def nextPair (p : ℝ) (z : (ℕ → ℝ) × (ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) :=
  let x := max (z.1 0) 0
  let y := max (z.2 0) 0
  if x / p ≤ y / (1 - p) then
    (fun k ↦ z.1 (k + 1), consStream (y - ((1 - p) / p) * x, fun k ↦ z.2 (k + 1)))
  else
    (consStream (x - (p / (1 - p)) * y, fun k ↦ z.1 (k + 1)), fun k ↦ z.2 (k + 1))

/-- Single competing-exponential step returning the next merged inter-arrival time and the
residual pair of streams. -/
def mergeStep (p : ℝ) (z : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (min (max (z.1 0) 0 / p) (max (z.2 0) 0 / (1 - p)), nextPair p z)

theorem measurable_nextPair (p : ℝ) : Measurable (nextPair p) := by
  have hx : Measurable fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ max (z.1 0) 0 :=
    ((measurable_pi_apply 0).comp measurable_fst).max measurable_const
  have hy : Measurable fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ max (z.2 0) 0 :=
    ((measurable_pi_apply 0).comp measurable_snd).max measurable_const
  have hcond : MeasurableSet
      {z : (ℕ → ℝ) × (ℕ → ℝ) | max (z.1 0) 0 / p ≤ max (z.2 0) 0 / (1 - p)} :=
    measurableSet_le (hx.div_const p) (hy.div_const (1 - p))
  have ht1 : Measurable fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ z.1 (k + 1) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_fst
  have ht2 : Measurable fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ z.2 (k + 1) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_snd
  refine Measurable.ite hcond ?_ ?_
  · exact ht1.prodMk (measurable_consStream.comp ((hy.sub (hx.const_mul _)).prodMk ht2))
  · exact (measurable_consStream.comp ((hx.sub (hy.const_mul _)).prodMk ht1)).prodMk ht2

theorem measurable_mergeStep (p : ℝ) : Measurable (mergeStep p) := by
  have hx : Measurable fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ max (z.1 0) 0 :=
    ((measurable_pi_apply 0).comp measurable_fst).max measurable_const
  have hy : Measurable fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ max (z.2 0) 0 :=
    ((measurable_pi_apply 0).comp measurable_snd).max measurable_const
  exact ((hx.div_const p).min (hy.div_const (1 - p))).prodMk (measurable_nextPair p)

theorem measurePreserving_mergeStep {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    MeasurePreserving (mergeStep p)
      (poissonStreamMeasure.prod poissonStreamMeasure)
      ((expMeasure 1).prod (poissonStreamMeasure.prod poissonStreamMeasure)) where
  measurable := measurable_mergeStep p
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let P := poissonStreamMeasure
    let E := expMeasure 1
    have hsplit2 : MeasurePreserving (Prod.map splitStream splitStream) (P.prod P)
        ((E.prod P).prod (E.prod P)) :=
      measurePreserving_splitStream.prod measurePreserving_splitStream
    let reorder : (ℝ × (ℕ → ℝ)) × (ℝ × (ℕ → ℝ)) → (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) :=
      fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))
    have hreord_meas : Measurable reorder :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have hreord_mp : MeasurePreserving reorder ((E.prod P).prod (E.prod P))
        ((E.prod E).prod (P.prod P)) := by
      refine ⟨hreord_meas, ?_⟩
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hreord_meas (hA.prod hB),
        Measure.prod_apply (hreord_meas (hA.prod hB))]
      have hind_meas : Measurable (fun z : (ℝ × (ℕ → ℝ)) × (ℝ × (ℕ → ℝ)) ↦
          (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (reorder z)) :=
        (measurable_const.indicator (hA.prod hB)).comp hreord_meas
      have hsec : ∀ a : ℝ × (ℕ → ℝ),
          (E.prod P) (Prod.mk a ⁻¹' (reorder ⁻¹' (A ×ˢ B))) =
            ∫⁻ y, (∫⁻ v, (A ×ˢ B).indicator (fun _ ↦ 1) ((a.1, y), (a.2, v)) ∂P) ∂E := fun a ↦ by
        rw [Measure.prod_apply (measurable_prodMk_left (hreord_meas (hA.prod hB)))]
        refine lintegral_congr fun y ↦ ?_
        rw [← lintegral_indicator_one
          (measurable_prodMk_left (measurable_prodMk_left (hreord_meas (hA.prod hB))))]
        rfl
      simp_rw [hsec]
      rw [lintegral_prod (fun x : ℝ × (ℕ → ℝ) ↦
            ∫⁻ y, (∫⁻ v, (A ×ˢ B).indicator (fun _ ↦ 1) ((x.1, y), (x.2, v)) ∂P) ∂E)
        (Measurable.lintegral_prod_right' (f := fun p : (ℝ × (ℕ → ℝ)) × ℝ ↦
            ∫⁻ v, (A ×ˢ B).indicator (fun _ ↦ 1) ((p.1.1, p.2), (p.1.2, v)) ∂P)
          (Measurable.lintegral_prod_right' (f := fun p : ((ℝ × (ℕ → ℝ)) × ℝ) × (ℕ → ℝ) ↦
            (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1.1.1, p.1.2), (p.1.1.2, p.2)))
          (by
            exact (measurable_const.indicator (hA.prod hB)).comp
              ((((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
                (measurable_snd.comp measurable_fst)).prodMk
                ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
                  measurable_snd)))))).aemeasurable]
      have hswap : ∫⁻ x, (∫⁻ u, (∫⁻ y, (∫⁻ v,
            (A ×ˢ B).indicator (fun _ ↦ 1) ((x, y), (u, v)) ∂P) ∂E) ∂P) ∂E =
          ∫⁻ x, (∫⁻ y, (∫⁻ u, (∫⁻ v,
            (A ×ˢ B).indicator (fun _ ↦ 1) ((x, y), (u, v)) ∂P) ∂P) ∂E) ∂E := by
        refine lintegral_congr fun x ↦ ?_
        have hmx : Measurable fun p : ((ℕ → ℝ) × ℝ) × (ℕ → ℝ) ↦
            (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x, p.1.2), (p.1.1, p.2)) :=
          (measurable_const.indicator (hA.prod hB)).comp
            ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        exact lintegral_lintegral_swap (Measurable.lintegral_prod_right' hmx).aemeasurable
      rw [hswap]
      have hfact : ∀ x y : ℝ,
          ∫⁻ u, (∫⁻ v, (A ×ˢ B).indicator (fun _ ↦ 1) ((x, y), (u, v)) ∂P) ∂P =
            A.indicator 1 (x, y) * (P.prod P) B := fun x y ↦ by
        by_cases hxy : (x, y) ∈ A
        · simp only [Set.indicator_of_mem hxy, Pi.one_apply, one_mul]
          rw [Measure.prod_apply hB]
          refine lintegral_congr fun u ↦ ?_
          rw [← lintegral_indicator_one (measurable_prodMk_left hB)]
          refine lintegral_congr fun v ↦ ?_
          by_cases huv : (u, v) ∈ B <;> simp [hxy, huv]
        · simp only [Set.indicator_of_notMem hxy, zero_mul]
          have hz : ∀ u v, (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x, y), (u, v)) = 0 :=
            fun u v ↦ Set.indicator_of_notMem (fun h : ((x, y), (u, v)) ∈ A ×ˢ B ↦ hxy h.1) _
          simp [hz]
      simp_rw [hfact, lintegral_mul_const' _ _ (measure_ne_top _ _)]
      rw [← lintegral_prod _ (measurable_one.indicator hA).aemeasurable,
        lintegral_indicator_one hA]
    let step' : (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) := fun ⟨⟨x, y⟩, ⟨u₁, u₂⟩⟩ ↦
      let x' := max x 0
      let y' := max y 0
      if x' / p ≤ y' / (1 - p) then
        (x' / p, (u₁, consStream (y' - ((1 - p) / p) * x', u₂)))
      else
        (y' / (1 - p), (consStream (x' - (p / (1 - p)) * y', u₁), u₂))
    have hstep'_meas : Measurable step' := by
      have hx : Measurable fun z : (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) ↦ max z.1.1 0 :=
        ((measurable_fst.comp measurable_fst).max measurable_const)
      have hy : Measurable fun z : (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) ↦ max z.1.2 0 :=
        ((measurable_snd.comp measurable_fst).max measurable_const)
      have hu1 : Measurable fun z : (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) ↦ z.2.1 :=
        measurable_fst.comp measurable_snd
      have hu2 : Measurable fun z : (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) ↦ z.2.2 :=
        measurable_snd.comp measurable_snd
      refine Measurable.ite (measurableSet_le (hx.div_const p) (hy.div_const (1 - p))) ?_ ?_
      · exact (hx.div_const p).prodMk
          (hu1.prodMk (measurable_consStream.comp ((hy.sub (hx.const_mul _)).prodMk hu2)))
      · exact (hy.div_const (1 - p)).prodMk
          ((measurable_consStream.comp ((hx.sub (hy.const_mul _)).prodMk hu1)).prodMk hu2)
    have hcomp_eq : mergeStep p = step' ∘ reorder ∘ Prod.map splitStream splitStream := by
      funext ⟨w₁, w₂⟩
      simp only [Function.comp_apply, mergeStep, nextPair, step', reorder, Prod.map_apply,
        splitStream]
      by_cases h : max (w₁ 0) 0 / p ≤ max (w₂ 0) 0 / (1 - p)
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)]
    rw [hcomp_eq, ← Measure.map_map hstep'_meas (hreord_mp.measurable.comp hsplit2.measurable),
      (hreord_mp.comp hsplit2).map_eq]
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply hstep'_meas (hA.prod hB), Measure.prod_apply (hstep'_meas (hA.prod hB)),
      lintegral_prod _ (measurable_measure_prodMk_left (hstep'_meas (hA.prod hB))).aemeasurable]
    let φ₁ : ℝ → ℝ → ℝ≥0∞ := fun t r ↦
      A.indicator 1 t * (P.prod P) {u | (u.1, consStream (r, u.2)) ∈ B}
    let φ₂ : ℝ → ℝ → ℝ≥0∞ := fun t r ↦
      A.indicator 1 t * (P.prod P) {u | (consStream (r, u.1), u.2) ∈ B}
    have hφ₁_meas : Measurable (Function.uncurry φ₁) := by
      refine (measurable_const.indicator hA |>.comp measurable_fst).mul ?_
      have hset : MeasurableSet {z : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) |
          (z.2.1, consStream (z.1, z.2.2)) ∈ B} :=
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_consStream.comp (measurable_fst.prodMk
            (measurable_snd.comp measurable_snd)))) hB
      exact (measurable_measure_prodMk_left hset).comp measurable_snd
    have hφ₂_meas : Measurable (Function.uncurry φ₂) := by
      refine (measurable_const.indicator hA |>.comp measurable_fst).mul ?_
      have hset : MeasurableSet {z : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) |
          (consStream (z.1, z.2.1), z.2.2) ∈ B} :=
        ((measurable_consStream.comp (measurable_fst.prodMk
            (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd)) hB
      exact (measurable_measure_prodMk_left hset).comp measurable_snd
    have hsec_pos : ∀ᵐ x ∂E, ∀ᵐ y ∂E,
        (P.prod P) (Prod.mk (x, y) ⁻¹' (step' ⁻¹' (A ×ˢ B))) =
          (if x / p ≤ y / (1 - p) then φ₁ (x / p) (y - ((1 - p) / p) * x) else 0) +
          (if y / (1 - p) < x / p then φ₂ (y / (1 - p)) (x - (p / (1 - p)) * y) else 0) := by
      filter_upwards [ae_pos_expMeasure 1] with x hx
      filter_upwards [ae_pos_expMeasure 1] with y hy
      have hx' : max x 0 = x := max_eq_left hx.le
      have hy' : max y 0 = y := max_eq_left hy.le
      by_cases hle : x / p ≤ y / (1 - p)
      · have hnot : ¬ y / (1 - p) < x / p := not_lt.mpr hle
        simp only [hle, ↓reduceIte, hnot, add_zero, φ₁]
        by_cases hA_mem : x / p ∈ A
        · simp only [Set.indicator_of_mem hA_mem, Pi.one_apply, one_mul]
          congr 1; ext u; simp [step', hx', hy', hle, hA_mem]
        · simp only [Set.indicator_of_notMem hA_mem, zero_mul]
          have hempty : Prod.mk (x, y) ⁻¹' (step' ⁻¹' (A ×ˢ B)) = ∅ := by
            ext u; simp [step', hx', hy', hle, hA_mem]
          rw [hempty, measure_empty]
      · have hlt : y / (1 - p) < x / p := lt_of_not_ge hle
        simp only [hle, ↓reduceIte, hlt, zero_add, φ₂]
        by_cases hA_mem : y / (1 - p) ∈ A
        · simp only [Set.indicator_of_mem hA_mem, Pi.one_apply, one_mul]
          congr 1; ext u; simp [step', hx', hy', hle, hA_mem]
        · simp only [Set.indicator_of_notMem hA_mem, zero_mul]
          have hempty : Prod.mk (x, y) ⁻¹' (step' ⁻¹' (A ×ˢ B)) = ∅ := by
            ext u; simp [step', hx', hy', hle, hA_mem]
          rw [hempty, measure_empty]
    have hlhs : ∫⁻ x, (∫⁻ y, (P.prod P) (Prod.mk (x, y) ⁻¹' (step' ⁻¹' (A ×ˢ B))) ∂E) ∂E =
        (∫⁻ x, (∫⁻ y,
          (if x / p ≤ y / (1 - p) then φ₁ (x / p) (y - ((1 - p) / p) * x) else 0) ∂E) ∂E) +
        (∫⁻ x, (∫⁻ y, (if y / (1 - p) < x / p then
          φ₂ (y / (1 - p)) (x - (p / (1 - p)) * y) else 0) ∂E) ∂E) := by
      have hcongr : ∫⁻ x, (∫⁻ y, (P.prod P) (Prod.mk (x, y) ⁻¹' (step' ⁻¹' (A ×ˢ B))) ∂E) ∂E =
          ∫⁻ x, (∫⁻ y,
            ((if x / p ≤ y / (1 - p) then φ₁ (x / p) (y - ((1 - p) / p) * x) else 0) +
             (if y / (1 - p) < x / p then
               φ₂ (y / (1 - p)) (x - (p / (1 - p)) * y) else 0)) ∂E) ∂E := by
        refine lintegral_congr_ae ?_
        filter_upwards [hsec_pos] with x hx
        exact lintegral_congr_ae hx
      rw [hcongr]
      have hm1 : Measurable fun z : ℝ × ℝ ↦
          if z.1 / p ≤ z.2 / (1 - p) then φ₁ (z.1 / p) (z.2 - ((1 - p) / p) * z.1) else 0 :=
        Measurable.ite (measurableSet_le (measurable_fst.div_const p)
          (measurable_snd.div_const (1 - p)))
          (hφ₁_meas.comp ((measurable_fst.div_const p).prodMk
            (measurable_snd.sub (measurable_fst.const_mul _)))) measurable_const
      have hsplit_inner : ∀ x : ℝ,
          ∫⁻ y, ((if x / p ≤ y / (1 - p) then φ₁ (x / p) (y - ((1 - p) / p) * x) else 0) +
              (if y / (1 - p) < x / p then φ₂ (y / (1 - p)) (x - (p / (1 - p)) * y) else 0)) ∂E =
            (∫⁻ y, (if x / p ≤ y / (1 - p) then
              φ₁ (x / p) (y - ((1 - p) / p) * x) else 0) ∂E) +
            (∫⁻ y, (if y / (1 - p) < x / p then
              φ₂ (y / (1 - p)) (x - (p / (1 - p)) * y) else 0) ∂E) := fun x ↦
        lintegral_add_left (hm1.comp (measurable_const.prodMk measurable_id)) _
      simp_rw [hsplit_inner]
      exact lintegral_add_left (Measurable.lintegral_prod_right' hm1) _
    rw [hlhs, lintegral_competing_exp_le hp0 hp1 hφ₁_meas]
    have hterm2 : ∫⁻ x, (∫⁻ y,
          (if y / (1 - p) < x / p then φ₂ (y / (1 - p)) (x - (p / (1 - p)) * y) else 0) ∂E) ∂E =
        ENNReal.ofReal (1 - p) * ∫⁻ t, (∫⁻ r, φ₂ t r ∂E) ∂E := by
      rw [lintegral_lintegral_swap (by
        refine (Measurable.ite (measurableSet_lt (measurable_snd.div_const (1 - p))
          (measurable_fst.div_const p))
          (hφ₂_meas.comp ((measurable_snd.div_const (1 - p)).prodMk
            (measurable_fst.sub (measurable_snd.const_mul _)))) measurable_const).aemeasurable)]
      have hae_eq : ∀ y : ℝ,
          (fun x : ℝ ↦ if y / (1 - p) < x / p then
              φ₂ (y / (1 - p)) (x - (p / (1 - p)) * y) else 0) =ᵐ[E]
          (fun x : ℝ ↦ if y / (1 - p) ≤ x / (1 - (1 - p)) then
              φ₂ (y / (1 - p)) (x - ((1 - (1 - p)) / (1 - p)) * y) else 0) := fun y ↦ by
        have hzero : E {p * (y / (1 - p))} = 0 := measure_singleton _
        filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
        have hne : y / (1 - p) ≠ x / p := by
          intro heq
          apply hx
          rw [Set.mem_singleton_iff, heq, mul_div_cancel₀ _ hp0.ne']
        have hiff : y / (1 - p) < x / p ↔ y / (1 - p) ≤ x / (1 - (1 - p)) := by
          rw [sub_sub_cancel]; exact lt_iff_le_and_ne.trans (and_iff_left hne)
        by_cases h : y / (1 - p) < x / p
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h), sub_sub_cancel]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      rw [lintegral_congr fun y ↦ lintegral_congr_ae (hae_eq y)]
      exact lintegral_competing_exp_le (sub_pos.mpr hp1) (sub_lt_self 1 hp0) hφ₂_meas
    rw [hterm2]
    have hint1 : ∫⁻ t, (∫⁻ r, φ₁ t r ∂E) ∂E = E A * (P.prod P) B := by
      have hinner : ∀ t : ℝ, ∫⁻ r, φ₁ t r ∂E = A.indicator 1 t * (P.prod P) B := fun t ↦ by
        dsimp [φ₁]
        rw [lintegral_const_mul _ (by
          have hset : MeasurableSet {z : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) |
              (z.2.1, consStream (z.1, z.2.2)) ∈ B} :=
            ((measurable_fst.comp measurable_snd).prodMk
              (measurable_consStream.comp (measurable_fst.prodMk
                (measurable_snd.comp measurable_snd)))) hB
          exact measurable_measure_prodMk_left hset)]
        congr 1
        let f₁ : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) → (ℕ → ℝ) × (ℕ → ℝ) :=
          fun z ↦ (z.2.1, consStream (z.1, z.2.2))
        have hf₁_meas : Measurable f₁ :=
          (measurable_fst.comp measurable_snd).prodMk
            (measurable_consStream.comp (measurable_fst.prodMk
              (measurable_snd.comp measurable_snd)))
        have hf₁_mp : MeasurePreserving f₁ (E.prod (P.prod P)) (P.prod P) := by
          refine ⟨hf₁_meas, ?_⟩
          refine (Measure.prod_eq fun C₁ C₂ hC₁ hC₂ ↦ ?_).symm
          rw [Measure.map_apply hf₁_meas (hC₁.prod hC₂),
            Measure.prod_apply (hf₁_meas (hC₁.prod hC₂))]
          have hsec' : ∀ r : ℝ,
              (P.prod P) (Prod.mk r ⁻¹' (f₁ ⁻¹' (C₁ ×ˢ C₂))) =
                P C₁ * P {u₂ | consStream (r, u₂) ∈ C₂} := fun r ↦ by
            have hpre : Prod.mk r ⁻¹' (f₁ ⁻¹' (C₁ ×ˢ C₂)) =
                C₁ ×ˢ {u₂ | consStream (r, u₂) ∈ C₂} := by ext ⟨u₁, u₂⟩; simp [f₁]
            rw [hpre, Measure.prod_prod]
          simp_rw [hsec']
          rw [lintegral_const_mul' _ _ (measure_ne_top _ _)]
          congr 1
          change ∫⁻ r, P (Prod.mk r ⁻¹' (consStream ⁻¹' C₂)) ∂E = P C₂
          rw [← Measure.prod_apply (measurable_consStream hC₂),
            ← Measure.map_apply measurable_consStream hC₂, measurePreserving_consStream.map_eq]
        change ∫⁻ r, (P.prod P) (Prod.mk r ⁻¹' (f₁ ⁻¹' B)) ∂E = (P.prod P) B
        rw [← Measure.prod_apply (hf₁_mp.measurable hB), ← Measure.map_apply hf₁_mp.measurable hB,
          hf₁_mp.map_eq]
      simp_rw [hinner]
      rw [lintegral_mul_const' _ _ (measure_ne_top _ _), lintegral_indicator_one hA]
    have hint2 : ∫⁻ t, (∫⁻ r, φ₂ t r ∂E) ∂E = E A * (P.prod P) B := by
      have hinner : ∀ t : ℝ, ∫⁻ r, φ₂ t r ∂E = A.indicator 1 t * (P.prod P) B := fun t ↦ by
        dsimp [φ₂]
        rw [lintegral_const_mul _ (by
          have hset : MeasurableSet {z : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) |
              (consStream (z.1, z.2.1), z.2.2) ∈ B} :=
            ((measurable_consStream.comp (measurable_fst.prodMk
                (measurable_fst.comp measurable_snd))).prodMk
              (measurable_snd.comp measurable_snd)) hB
          exact measurable_measure_prodMk_left hset)]
        congr 1
        let f₂ : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) → (ℕ → ℝ) × (ℕ → ℝ) :=
          fun z ↦ (consStream (z.1, z.2.1), z.2.2)
        have hf₂_meas : Measurable f₂ :=
          (measurable_consStream.comp (measurable_fst.prodMk
              (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd)
        have hf₂_mp : MeasurePreserving f₂ (E.prod (P.prod P)) (P.prod P) := by
          refine ⟨hf₂_meas, ?_⟩
          refine (Measure.prod_eq fun C₁ C₂ hC₁ hC₂ ↦ ?_).symm
          rw [Measure.map_apply hf₂_meas (hC₁.prod hC₂),
            Measure.prod_apply (hf₂_meas (hC₁.prod hC₂))]
          have hsec' : ∀ r : ℝ,
              (P.prod P) (Prod.mk r ⁻¹' (f₂ ⁻¹' (C₁ ×ˢ C₂))) =
                P {u₁ | consStream (r, u₁) ∈ C₁} * P C₂ := fun r ↦ by
            have hpre : Prod.mk r ⁻¹' (f₂ ⁻¹' (C₁ ×ˢ C₂)) =
                {u₁ | consStream (r, u₁) ∈ C₁} ×ˢ C₂ := by ext ⟨u₁, u₂⟩; simp [f₂]
            rw [hpre, Measure.prod_prod]
          simp_rw [hsec']
          rw [lintegral_mul_const' _ _ (measure_ne_top _ _)]
          congr 1
          change ∫⁻ r, P (Prod.mk r ⁻¹' (consStream ⁻¹' C₁)) ∂E = P C₁
          rw [← Measure.prod_apply (measurable_consStream hC₁),
            ← Measure.map_apply measurable_consStream hC₁, measurePreserving_consStream.map_eq]
        change ∫⁻ r, (P.prod P) (Prod.mk r ⁻¹' (f₂ ⁻¹' B)) ∂E = (P.prod P) B
        rw [← Measure.prod_apply (hf₂_mp.measurable hB), ← Measure.map_apply hf₂_mp.measurable hB,
          hf₂_mp.map_eq]
      simp_rw [hinner]
      rw [lintegral_mul_const' _ _ (measure_ne_top _ _), lintegral_indicator_one hA]
    rw [hint1, hint2, ← add_mul, ← ENNReal.ofReal_add hp0.le (sub_nonneg.mpr hp1.le),
      add_sub_cancel, ENNReal.ofReal_one, one_mul]

/-- Superposition of two independent unit-rate exponential streams with splitting weight `p`. -/
def mergeStream (p : ℝ) (z : (ℕ → ℝ) × (ℕ → ℝ)) (n : ℕ) : ℝ :=
  (mergeStep p ((nextPair p)^[n] z)).1

theorem measurable_mergeStream (p : ℝ) : Measurable (mergeStream p) :=
  measurable_pi_iff.mpr fun n ↦
    (measurable_fst.comp (measurable_mergeStep p)).comp ((measurable_nextPair p).iterate n)

theorem measurePreserving_mergeStream {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    MeasurePreserving (mergeStream p)
      (poissonStreamMeasure.prod poissonStreamMeasure) poissonStreamMeasure where
  measurable := measurable_mergeStream p
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let P := poissonStreamMeasure
    let E := expMeasure 1
    have hprefix : ∀ N : ℕ, MeasurePreserving
        (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦
          (fun i : Fin N ↦ mergeStream p z i.val, (nextPair p)^[N] z))
        (P.prod P) ((Measure.pi fun _ : Fin N ↦ E).prod (P.prod P)) := fun N ↦ by
      induction N with
      | zero =>
        dsimp only [Function.iterate_zero, id_eq]
        have hm0 : Measurable fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦
            (fun i : Fin 0 ↦ mergeStream p z i.val, z) :=
          (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i).prodMk measurable_id
        refine ⟨hm0, ?_⟩
        refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
        rw [Measure.map_apply hm0 (hA.prod hB)]
        by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ A
        · have hA_univ : A = Set.univ := Set.eq_univ_of_forall fun f ↦ by
            have : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
            rwa [this]
          have hpre : (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ (fun i : Fin 0 ↦ mergeStream p z i.val, z)) ⁻¹'
              (A ×ˢ B) = B := by
            ext z; simp [hA_univ]
          rw [hpre, hA_univ, measure_univ, one_mul]
        · have hA_emp : A = ∅ := Set.eq_empty_of_forall_notMem fun f hf ↦ h0 (by
            have : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
            rwa [← this])
          rw [hA_emp, Set.empty_prod, Set.preimage_empty, measure_empty, measure_empty, zero_mul]
      | succ N ih =>
        let extend : (Fin N → ℝ) × (ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) →
            (Fin (N + 1) → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) :=
          fun ⟨v, t, z⟩ ↦ (Fin.snoc v t, z)
        have hsnoc_meas : Measurable
            (fun q : (Fin N → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) := by
          refine measurable_pi_iff.mpr fun i ↦ ?_
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · change Measurable fun q : (Fin N → ℝ) × ℝ ↦
              Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2 (Fin.last N)
            simp_rw [Fin.snoc_last]
            exact measurable_snd
          · change Measurable fun q : (Fin N → ℝ) × ℝ ↦
              Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2 j.castSucc
            simp_rw [Fin.snoc_castSucc]
            exact (measurable_pi_apply j).comp measurable_fst
        have hsnoc_mp : MeasurePreserving
            (fun q : (Fin N → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2)
            ((Measure.pi fun _ : Fin N ↦ E).prod E)
            (Measure.pi fun _ : Fin (N + 1) ↦ E) := by
          refine ⟨hsnoc_meas, ?_⟩
          refine (Measure.pi_eq fun s hs ↦ ?_).symm
          rw [Measure.map_apply hsnoc_meas (MeasurableSet.univ_pi hs)]
          have hpre : (fun q : (Fin N → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) ⁻¹'
                Set.univ.pi s =
              (Set.univ.pi fun j : Fin N ↦ s j.castSucc) ×ˢ s (Fin.last N) := by
            ext ⟨v, t⟩
            simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
              Set.mem_prod]
            exact ⟨fun h ↦ ⟨fun j ↦ by simpa [Fin.snoc_castSucc] using h j.castSucc,
              by simpa [Fin.snoc_last] using h (Fin.last N)⟩,
              fun ⟨hv, ht⟩ i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using ht)
                (fun j ↦ by simpa [Fin.snoc_castSucc] using hv j) i⟩
          rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
        let assocL : (Fin N → ℝ) × (ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) →
            ((Fin N → ℝ) × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) :=
          fun x ↦ ((x.1, x.2.1), x.2.2)
        have hassoc_meas : Measurable assocL :=
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd)
        have hassoc : MeasurePreserving assocL
            ((Measure.pi fun _ : Fin N ↦ E).prod (E.prod (P.prod P)))
            (((Measure.pi fun _ : Fin N ↦ E).prod E).prod (P.prod P)) := by
          refine ⟨hassoc_meas, ?_⟩
          refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
          rw [Measure.map_apply hassoc_meas (hA.prod hB),
            Measure.prod_apply (hassoc_meas (hA.prod hB))]
          have hsec : ∀ v : Fin N → ℝ,
              (E.prod (P.prod P)) (Prod.mk v ⁻¹' (assocL ⁻¹' (A ×ˢ B))) =
                E (Prod.mk v ⁻¹' A) * (P.prod P) B := fun v ↦ by
            have hpre : Prod.mk v ⁻¹' (assocL ⁻¹' (A ×ˢ B)) = (Prod.mk v ⁻¹' A) ×ˢ B := by
              ext ⟨t, z⟩; simp [assocL]
            rw [hpre, Measure.prod_prod]
          simp_rw [hsec]
          rw [lintegral_mul_const _ (measurable_measure_prodMk_left hA),
            ← Measure.prod_apply hA]
        have hext_mp : MeasurePreserving extend
            ((Measure.pi fun _ : Fin N ↦ E).prod (E.prod (P.prod P)))
            ((Measure.pi fun _ : Fin (N + 1) ↦ E).prod (P.prod P)) :=
          (hsnoc_mp.prod (MeasurePreserving.id (P.prod P))).comp hassoc
        have hstepN : MeasurePreserving (Prod.map id (mergeStep p))
            ((Measure.pi fun _ : Fin N ↦ E).prod (P.prod P))
            ((Measure.pi fun _ : Fin N ↦ E).prod (E.prod (P.prod P))) :=
          (MeasurePreserving.id _).prod (measurePreserving_mergeStep hp0 hp1)
        have hcomp : (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦
            (fun i : Fin (N + 1) ↦ mergeStream p z i.val, (nextPair p)^[N + 1] z)) =
            extend ∘ Prod.map id (mergeStep p) ∘
              fun z ↦ (fun i : Fin N ↦ mergeStream p z i.val, (nextPair p)^[N] z) := by
          funext z
          simp only [Function.comp_apply, Prod.map_apply, id_eq, extend,
            Function.iterate_succ_apply']
          refine Prod.ext (funext fun i ↦ ?_) rfl
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [Fin.snoc_last, mergeStream]
          · simp [Fin.snoc_castSucc]
        rw [hcomp]
        exact hext_mp.comp (hstepN.comp ih)
    refine Eq.trans ?_ poissonStreamMeasure_def.symm
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ E) fun s A hA ↦ ?_
    let N : ℕ := s.sup id + 1
    have hlt : ∀ k ∈ s, k < N := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    have hproj_mp : MeasurePreserving
        (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun i : Fin N ↦ mergeStream p z i.val)
        (P.prod P) (Measure.pi fun _ : Fin N ↦ E) :=
      (MeasureTheory.measurePreserving_fst (μ := Measure.pi fun _ : Fin N ↦ E)
        (ν := P.prod P)).comp (hprefix N)
    let B : Fin N → Set ℝ := fun i ↦ if i.val ∈ s then A i.val else Set.univ
    have hB : ∀ i : Fin N, MeasurableSet (B i) := fun i ↦ by
      dsimp [B]; split_ifs with hi <;> [exact hA i.val hi; exact MeasurableSet.univ]
    have hpre : mergeStream p ⁻¹' (s : Set ℕ).pi A =
        (fun z ↦ fun i : Fin N ↦ mergeStream p z i.val) ⁻¹' Set.univ.pi B := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_true_left, B]
      constructor
      · intro h i
        split_ifs with hi <;> [exact h i.val hi; trivial]
      · intro h k hk
        simpa [hk] using h ⟨k, hlt k hk⟩
    rw [Measure.map_apply (measurable_mergeStream p)
        (MeasurableSet.pi s.countable_toSet fun i hi ↦ hA i hi),
      hpre, ← Measure.map_apply hproj_mp.measurable (MeasurableSet.univ_pi hB),
      hproj_mp.map_eq, Measure.pi_pi]
    have hprod_eq : ∏ i : Fin N, E (B i) = ∏ k ∈ s, E (A k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ i.val ∈ s)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val ∉ s), E (B i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          simp [B, (Finset.mem_filter.mp hi).2]
      rw [h1, mul_one]
      refine Finset.prod_bij (fun i _ ↦ i.val)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, hlt k hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
        (fun i hi ↦ by simp [B, (Finset.mem_filter.mp hi).2])
    exact hprod_eq

private theorem nextPair_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w₁ w₂ : ℕ → ℝ} (h₁ : ∀ k, 0 ≤ w₁ k) (h₂ : ∀ k, 0 ≤ w₂ k) :
    (∀ k, 0 ≤ (nextPair p (w₁, w₂)).1 k) ∧ (∀ k, 0 ≤ (nextPair p (w₁, w₂)).2 k) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  simp only [nextPair, max_eq_left (h₁ 0), max_eq_left (h₂ 0)]
  split_ifs with hle
  · refine ⟨fun k ↦ h₁ (k + 1), fun k ↦ ?_⟩
    cases k with
    | zero =>
      simp only [consStream, sub_nonneg]
      have := (div_le_div_iff₀ hp0 hq0).mp hle
      rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
      linarith
    | succ k => exact h₂ (k + 1)
  · have hlt : w₂ 0 / (1 - p) < w₁ 0 / p := lt_of_not_ge hle
    refine ⟨fun k ↦ ?_, fun k ↦ h₂ (k + 1)⟩
    cases k with
    | zero =>
      simp only [consStream, sub_nonneg]
      have := (div_lt_div_iff₀ hq0 hp0).mp hlt
      rw [div_mul_eq_mul_div, div_le_iff₀ hq0]
      linarith
    | succ k => exact h₁ (k + 1)

private theorem arrivalSet_step_eq {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {w₁ w₂ : ℕ → ℝ} (h₁ : ∀ k, 0 ≤ w₁ k) (h₂ : ∀ k, 0 ≤ w₂ k) :
    let p := rate₁ / (rate₁ + δ)
    let t₁ := (mergeStep p (w₁, w₂)).1 / (rate₁ + δ)
    let v := nextPair p (w₁, w₂)
    ({τ | ∃ n, streamArrival rate₁ n w₁ = τ} ∪ {τ | ∃ n, streamArrival δ n w₂ = τ}) =
      {t₁} ∪ ((t₁ + ·) ''
        ({τ | ∃ n, streamArrival rate₁ n v.1 = τ} ∪ {τ | ∃ n, streamArrival δ n v.2 = τ})) := by
  intro p t₁ v
  have hr₂ : 0 < rate₁ + δ := add_pos hr₁ hδ
  have hp0 : 0 < p := div_pos hr₁ hr₂
  have hp1 : p < 1 := (div_lt_one hr₂).mpr (by linarith)
  have hq : 1 - p = δ / (rate₁ + δ) := by dsimp [p]; field_simp [hr₂.ne']; ring
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hdivp : ∀ x : ℝ, (x / p) / (rate₁ + δ) = x / rate₁ := fun x ↦ by
    dsimp [p]; field_simp [hr₁.ne', hr₂.ne']
  have hdivq : ∀ y : ℝ, (y / (1 - p)) / (rate₁ + δ) = y / δ := fun y ↦ by
    rw [hq]; field_simp [hδ.ne', hr₂.ne']
  have hqp : (1 - p) / p = δ / rate₁ := by
    rw [hq]; dsimp [p]; field_simp [hr₁.ne', hr₂.ne']
  have hpq : p / (1 - p) = rate₁ / δ := by
    rw [hq]; dsimp [p]; field_simp [hδ.ne', hr₂.ne']
  have hnonneg_v := nextPair_nonneg hp0 hp1 h₁ h₂
  have hshift_tail : ∀ (r : ℝ) (hr : 0 < r) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k),
      {τ | ∃ n, streamArrival r n w = τ} =
        {w 0 / r} ∪ ((w 0 / r + ·) '' {τ | ∃ n, streamArrival r n (fun k ↦ w (k + 1)) = τ}) := by
    intro r hr w hw
    have hps_tail : ∀ m : ℕ,
        streamPartialSum (m + 1) w = w 0 + streamPartialSum m (fun k ↦ w (k + 1)) := fun m ↦ by
      induction m with
      | zero => simp [streamPartialSum_succ, max_eq_left (hw 0)]
      | succ m ih =>
        rw [streamPartialSum_succ (m + 1), ih, streamPartialSum_succ m, add_assoc]
    ext τ
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred]
    constructor
    · rintro ⟨n, rfl⟩
      cases n with
      | zero =>
        left; simp [streamArrival_def, hr, streamPartialSum_succ, max_eq_left (hw 0)]
      | succ m =>
        right
        refine ⟨streamArrival r m (fun k ↦ w (k + 1)), ⟨m, rfl⟩, ?_⟩
        simp only [streamArrival_def, hr, ↓reduceIte]
        rw [hps_tail (m + 1), add_div]
    · rintro (rfl | ⟨σ, ⟨m, rfl⟩, rfl⟩)
      · exact ⟨0, by simp [streamArrival_def, hr, streamPartialSum_succ, max_eq_left (hw 0)]⟩
      · refine ⟨m + 1, ?_⟩
        simp only [streamArrival_def, hr, ↓reduceIte]
        rw [hps_tail (m + 1), add_div]
  have hshift_sub : ∀ (r : ℝ) (hr : 0 < r) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (c : ℝ),
      0 ≤ c → c ≤ w 0 / r →
      {τ | ∃ n, streamArrival r n w = τ} =
        (c + ·) ''
          {τ | ∃ n, streamArrival r n (consStream (w 0 - r * c, fun k ↦ w (k + 1))) = τ} := by
    intro r hr w hw c _ hcle
    have h0' : 0 ≤ w 0 - r * c := by nlinarith [(le_div_iff₀ hr).mp hcle]
    have hps_sub : ∀ m : ℕ,
        streamPartialSum (m + 1) (consStream (w 0 - r * c, fun k ↦ w (k + 1))) =
          streamPartialSum (m + 1) w - r * c := fun m ↦ by
      induction m with
      | zero =>
        simp [streamPartialSum_succ, consStream, max_eq_left (hw 0), max_eq_left h0']
      | succ m ih =>
        rw [streamPartialSum_succ (m + 1), streamPartialSum_succ (m + 1), ih]
        simp only [consStream]; ring
    ext τ
    simp only [Set.mem_image, Set.mem_ofPred]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨streamArrival r n (consStream (w 0 - r * c, fun k ↦ w (k + 1))), ⟨n, rfl⟩, ?_⟩
      simp only [streamArrival_def, hr, ↓reduceIte]
      rw [hps_sub n, sub_div, mul_div_cancel_left₀ _ hr.ne']
      ring
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      simp only [streamArrival_def, hr, ↓reduceIte]
      rw [hps_sub n, sub_div, mul_div_cancel_left₀ _ hr.ne']
      ring
  by_cases hle : w₁ 0 / p ≤ w₂ 0 / (1 - p)
  · have ht1 : t₁ = w₁ 0 / rate₁ := by
      dsimp [t₁, mergeStep]
      rw [max_eq_left (h₁ 0), max_eq_left (h₂ 0), min_eq_left hle, hdivp]
    have hv1 : v.1 = fun k ↦ w₁ (k + 1) := by
      dsimp [v, nextPair]; rw [max_eq_left (h₁ 0), max_eq_left (h₂ 0), ite_eq_left hle]
    have hv2 : v.2 = consStream (w₂ 0 - δ * t₁, fun k ↦ w₂ (k + 1)) := by
      dsimp [v, nextPair]
      rw [max_eq_left (h₁ 0), max_eq_left (h₂ 0), ite_eq_left hle, hqp, ht1]
      exact congrArg (fun a ↦ consStream (a, fun k ↦ w₂ (k + 1))) (by ring)
    have hle_t1 : t₁ ≤ w₂ 0 / δ := by
      rw [ht1, ← hdivp, ← hdivq]; exact div_le_div_of_nonneg_right hle hr₂.le
    rw [hv1, hv2, hshift_tail rate₁ hr₁ w₁ h₁, ← ht1,
      hshift_sub δ hδ w₂ h₂ t₁ (div_nonneg (h₁ 0) hr₁.le |>.trans_eq ht1.symm) hle_t1,
      Set.image_union, Set.union_assoc]
  · have hlt : w₂ 0 / (1 - p) < w₁ 0 / p := lt_of_not_ge hle
    have ht1 : t₁ = w₂ 0 / δ := by
      dsimp [t₁, mergeStep]
      rw [max_eq_left (h₁ 0), max_eq_left (h₂ 0), min_eq_right hlt.le, hdivq]
    have hv1 : v.1 = consStream (w₁ 0 - rate₁ * t₁, fun k ↦ w₁ (k + 1)) := by
      dsimp [v, nextPair]
      rw [max_eq_left (h₁ 0), max_eq_left (h₂ 0), ite_eq_right hle, hpq, ht1]
      exact congrArg (fun a ↦ consStream (a, fun k ↦ w₁ (k + 1))) (by ring)
    have hv2 : v.2 = fun k ↦ w₂ (k + 1) := by
      dsimp [v, nextPair]; rw [max_eq_left (h₁ 0), max_eq_left (h₂ 0), ite_eq_right hle]
    have hle_t1 : t₁ ≤ w₁ 0 / rate₁ := by
      rw [ht1, ← hdivp, ← hdivq]; exact div_le_div_of_nonneg_right hlt.le hr₂.le
    rw [hv1, hv2, hshift_tail δ hδ w₂ h₂, ← ht1,
      hshift_sub rate₁ hr₁ w₁ h₁ t₁ (div_nonneg (h₂ 0) hδ.le |>.trans_eq ht1.symm) hle_t1,
      Set.image_union]
    ext τ; simp only [Set.mem_union]; tauto

theorem mem_range_streamArrival_mergeStream_iff {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {w₁ w₂ : ℕ → ℝ} (h₁ : ∀ k, 0 ≤ w₁ k) (h₂ : ∀ k, 0 ≤ w₂ k)
    (hdiv : Tendsto (fun n ↦ streamPartialSum n (mergeStream (rate₁ / (rate₁ + δ)) (w₁, w₂)))
      atTop atTop) (τ : ℝ) :
    (∃ n : ℕ, streamArrival (rate₁ + δ) n (mergeStream (rate₁ / (rate₁ + δ)) (w₁, w₂)) = τ) ↔
      (∃ n : ℕ, streamArrival rate₁ n w₁ = τ) ∨ (∃ n : ℕ, streamArrival δ n w₂ = τ) := by
  let p := rate₁ / (rate₁ + δ)
  let r₂ := rate₁ + δ
  have hr₂ : 0 < r₂ := add_pos hr₁ hδ
  have hp0 : 0 < p := div_pos hr₁ hr₂
  have hp1 : p < 1 := (div_lt_one hr₂).mpr (by linarith)
  have hnonneg_iter : ∀ n : ℕ,
      (∀ k, 0 ≤ ((nextPair p)^[n] (w₁, w₂)).1 k) ∧
      (∀ k, 0 ≤ ((nextPair p)^[n] (w₁, w₂)).2 k) := fun n ↦ by
    induction n with
    | zero => exact ⟨h₁, h₂⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact nextPair_nonneg hp0 hp1 ih.1 ih.2
  have hm_nonneg : ∀ k : ℕ, 0 ≤ mergeStream p (w₁, w₂) k := fun k ↦ by
    dsimp [mergeStream, mergeStep]
    exact le_min (div_nonneg (le_max_right _ 0) hp0.le)
      (div_nonneg (le_max_right _ 0) (sub_pos.mpr hp1).le)
  have hinv : ∀ n : ℕ,
      ({t | ∃ m, streamArrival rate₁ m w₁ = t} ∪ {t | ∃ m, streamArrival δ m w₂ = t}) =
        {t | ∃ j < n, streamArrival r₂ j (mergeStream p (w₁, w₂)) = t} ∪
        ((streamPartialSum n (mergeStream p (w₁, w₂)) / r₂ + ·) ''
          ({t | ∃ m, streamArrival rate₁ m ((nextPair p)^[n] (w₁, w₂)).1 = t} ∪
           {t | ∃ m, streamArrival δ m ((nextPair p)^[n] (w₁, w₂)).2 = t})) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      let z := (nextPair p)^[n] (w₁, w₂)
      have hz := hnonneg_iter n
      have hstep := arrivalSet_step_eq hr₁ hδ hz.1 hz.2
      have hnext : (nextPair p)^[n + 1] (w₁, w₂) = nextPair p z :=
        Function.iterate_succ_apply' _ _ _
      rw [ih, hstep, hnext, Set.image_union, Set.image_singleton, Set.image_image]
      have hm_n : 0 ≤ (mergeStep p z).1 := hm_nonneg n
      have hsum_eq : streamPartialSum n (mergeStream p (w₁, w₂)) / r₂ +
          (mergeStep p z).1 / r₂ = streamArrival r₂ n (mergeStream p (w₁, w₂)) := by
        simp only [streamArrival_def, hr₂, ↓reduceIte, streamPartialSum_succ, add_div, mergeStream,
          z, max_eq_left hm_n]
      have hsum_eq' : streamPartialSum (n + 1) (mergeStream p (w₁, w₂)) / r₂ =
          streamArrival r₂ n (mergeStream p (w₁, w₂)) := by
        simp [streamArrival_def, hr₂]
      rw [hsum_eq, ← Set.union_assoc]
      congr 1
      · ext t
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred]
        constructor
        · rintro (⟨j, hj, rfl⟩ | rfl)
          · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
          · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inl ⟨j, hlt, rfl⟩
          · exact Or.inr rfl
      · congr 1
        funext x
        rw [← add_assoc, hsum_eq, ← hsum_eq']
  constructor
  · rintro ⟨n, rfl⟩
    have hmem : streamArrival r₂ n (mergeStream p (w₁, w₂)) ∈
        {t | ∃ j < n + 1, streamArrival r₂ j (mergeStream p (w₁, w₂)) = t} :=
      ⟨n, Nat.lt_succ_self n, rfl⟩
    have hmem' : streamArrival r₂ n (mergeStream p (w₁, w₂)) ∈
        {t | ∃ m, streamArrival rate₁ m w₁ = t} ∪ {t | ∃ m, streamArrival δ m w₂ = t} := by
      rw [hinv (n + 1)]
      exact Or.inl hmem
    exact hmem'
  · intro hmem
    have hdiv_r : Tendsto (fun n ↦ streamPartialSum n (mergeStream p (w₁, w₂)) / r₂) atTop atTop :=
      hdiv.atTop_div_const hr₂
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hdiv_r (τ + 1)).exists
    have hmem' : τ ∈ {t | ∃ m, streamArrival rate₁ m w₁ = t} ∪
        {t | ∃ m, streamArrival δ m w₂ = t} := hmem
    rw [hinv N] at hmem'
    rcases hmem' with ⟨j, _, rfl⟩ | ⟨σ, hσ, hsum⟩
    · exact ⟨j, rfl⟩
    · have hσ_nn : 0 ≤ σ := by
        rcases hσ with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · simp only [streamArrival_def, hr₁, ↓reduceIte]
          exact div_nonneg (streamPartialSum_nonneg _ _) hr₁.le
        · simp only [streamArrival_def, hδ, ↓reduceIte]
          exact div_nonneg (streamPartialSum_nonneg _ _) hδ.le
      linarith

end CompetingExp

/-! ### Graphical-space arrow superposition -/

section GraphicalSuperposition

/-- Coordinatewise graphical superposition inheriting recovery clocks from `ω₁` and merging the
arrow clocks of `ω₁` (rate `rate₁`) and `ω₂` (rate `δ`) into a rate-`rate₁ + δ` sample. -/
def superposeSample {V : Type*} (rate₁ δ : ℝ)
    (ω₁ ω₂ : ContactGraphicalSample V) : ContactGraphicalSample V
  | .inl u => ω₁ (.inl u)
  | .inr e => mergeStream (rate₁ / (rate₁ + δ)) (ω₁ (.inr e), ω₂ (.inr e))

theorem measurable_superposeSample {V : Type*} (rate₁ δ : ℝ) :
    Measurable (fun z : ContactGraphicalSample V × ContactGraphicalSample V ↦
      superposeSample rate₁ δ z.1 z.2) :=
  measurable_pi_iff.mpr fun i ↦ match i with
    | .inl u => (measurable_pi_apply (Sum.inl u)).comp measurable_fst
    | .inr e => (measurable_mergeStream _).comp
        (((measurable_pi_apply (Sum.inr e)).comp measurable_fst).prodMk
          ((measurable_pi_apply (Sum.inr e)).comp measurable_snd))

theorem measurePreserving_superposeSample {V : Type*} {rate₁ δ : ℝ}
    (hr₁ : 0 < rate₁) (hδ : 0 < δ) :
    MeasurePreserving
      (fun z : ContactGraphicalSample V × ContactGraphicalSample V ↦
        superposeSample rate₁ δ z.1 z.2)
      ((contactGraphicalMeasure V).prod (contactGraphicalMeasure V))
      (contactGraphicalMeasure V) where
  measurable := measurable_superposeSample rate₁ δ
  map_eq := by
    have hr₂ : 0 < rate₁ + δ := add_pos hr₁ hδ
    have hp0 : 0 < rate₁ / (rate₁ + δ) := div_pos hr₁ hr₂
    have hp1 : rate₁ / (rate₁ + δ) < 1 := (div_lt_one hr₂).mpr (by linarith)
    let μ := contactGraphicalMeasure V
    refine Eq.trans ?_ (contactGraphicalMeasure_def V).symm
    refine Measure.eq_infinitePi (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure)
      fun s A hA ↦ ?_
    rw [Measure.map_apply (measurable_superposeSample rate₁ δ)
      (MeasurableSet.pi s.countable_toSet fun i hi ↦ hA i hi)]
    let f (i : ContactStreamIndex V) : (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ) := match i with
      | .inl _ => Prod.fst
      | .inr _ => mergeStream (rate₁ / (rate₁ + δ))
    have hf_mp : ∀ i, MeasurePreserving (f i)
        (poissonStreamMeasure.prod poissonStreamMeasure) poissonStreamMeasure := fun i ↦ by
      cases i with
      | inl _ => exact MeasureTheory.measurePreserving_fst
      | inr _ => exact measurePreserving_mergeStream hp0 hp1
    let zip : ContactGraphicalSample V × ContactGraphicalSample V →
        ContactStreamIndex V → (ℕ → ℝ) × (ℕ → ℝ) := fun z i ↦ (z.1 i, z.2 i)
    have hzip_meas : Measurable zip :=
      measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
    have hzip_mp : MeasurePreserving zip (μ.prod μ)
        (Measure.infinitePi fun _ : ContactStreamIndex V ↦
          poissonStreamMeasure.prod poissonStreamMeasure) := by
      refine ⟨hzip_meas, ?_⟩
      refine Measure.eq_infinitePi _ fun I B hB ↦ ?_
      rw [Measure.map_apply hzip_meas
        (MeasurableSet.pi I.countable_toSet fun i hi ↦ hB i hi)]
      let P2 := Measure.pi fun _ : I ↦ poissonStreamMeasure.prod poissonStreamMeasure
      let rI : ContactGraphicalSample V → (I → (ℕ → ℝ)) := fun ω i ↦ ω i.val
      have hrI_mp : MeasurePreserving rI μ (Measure.pi fun _ : I ↦ poissonStreamMeasure) := by
        refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val, ?_⟩
        refine (Measure.pi_eq fun E hE ↦ ?_).symm
        rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
          (MeasurableSet.univ_pi hE)]
        classical
        let E' (i : ContactStreamIndex V) : Set (ℕ → ℝ) :=
          if hi : i ∈ I then E ⟨i, hi⟩ else Set.univ
        have hpre : rI ⁻¹' Set.univ.pi E = (I : Set (ContactStreamIndex V)).pi E' := by
          ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
            Finset.mem_coe, rI, E']
          exact ⟨fun h i hi ↦ by simpa [hi] using h ⟨i, hi⟩,
            fun h i ↦ by simpa [i.property] using h i.val i.property⟩
        rw [hpre, show μ = Measure.infinitePi fun _ ↦ poissonStreamMeasure from
          contactGraphicalMeasure_def V, Measure.infinitePi_pi _ fun i hi ↦ by
            simp only [E', hi, ↓reduceDIte]; exact hE ⟨i, hi⟩]
        exact (Finset.prod_coe_sort I fun i ↦ poissonStreamMeasure (E' i)).symm.trans
          (Finset.prod_congr rfl fun i _ ↦ by simp [E', i.property])
      let swapI : (I → (ℕ → ℝ)) × (I → (ℕ → ℝ)) → I → (ℕ → ℝ) × (ℕ → ℝ) :=
        fun p i ↦ (p.1 i, p.2 i)
      have hswap_meas : Measurable swapI :=
        measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
      have hswap_mp : MeasurePreserving swapI
          ((Measure.pi fun _ : I ↦ poissonStreamMeasure).prod
            (Measure.pi fun _ : I ↦ poissonStreamMeasure)) P2 := by
        refine ⟨hswap_meas, ?_⟩
        refine (Measure.pi_eq_generateFrom
          (C := fun _ : I ↦ Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t})
          (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
          (fun _ ↦ ⟨fun _ ↦ Set.univ ×ˢ Set.univ,
            fun _ ↦ ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, rfl⟩,
            fun _ ↦ by simp, by simp [Set.iUnion_const]⟩)
          fun C hC ↦ ?_).symm
        have hC_meas : ∀ i : I, MeasurableSet (C i) := fun i ↦ by
          rcases hC i with ⟨s₁, hs₁, s₂, hs₂, hEq⟩
          exact hEq ▸ hs₁.prod hs₂
        rw [Measure.map_apply hswap_meas (MeasurableSet.univ_pi hC_meas)]
        choose s₁ hs₁ s₂ hs₂ hEq using hC
        have hpre : swapI ⁻¹' Set.univ.pi C = (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
          ext ⟨x, y⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
            swapI]
          constructor
          · intro h
            refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
            · have hi := h i; rw [← hEq i] at hi; exact hi.1
            · have hi := h i; rw [← hEq i] at hi; exact hi.2
          · rintro ⟨hx, hy⟩ i
            rw [← hEq i]
            exact ⟨hx i, hy i⟩
        rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← hEq i, Measure.prod_prod]
      have hpre_I : zip ⁻¹' (I : Set (ContactStreamIndex V)).pi B =
          (swapI ∘ Prod.map rI rI) ⁻¹' Set.univ.pi fun i : I ↦ B i.val := by
        ext ⟨ω₁, ω₂⟩; simp [zip, swapI, rI]
      rw [hpre_I, ← Measure.map_apply (hswap_mp.measurable.comp (hrI_mp.prod hrI_mp).measurable)
        (MeasurableSet.univ_pi fun i ↦ hB i.val i.property),
        (hswap_mp.comp (hrI_mp.prod hrI_mp)).map_eq, Measure.pi_pi]
      exact Finset.prod_coe_sort I fun i ↦ (poissonStreamMeasure.prod poissonStreamMeasure) (B i)
    have hpre_s : (fun z : ContactGraphicalSample V × ContactGraphicalSample V ↦
          superposeSample rate₁ δ z.1 z.2) ⁻¹' (s : Set (ContactStreamIndex V)).pi A =
        zip ⁻¹' (s : Set (ContactStreamIndex V)).pi fun i ↦ f i ⁻¹' A i := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, zip]
      refine forall₂_congr fun i _ ↦ ?_
      cases i <;> rfl
    rw [hpre_s, ← Measure.map_apply hzip_mp.measurable
      (MeasurableSet.pi s.countable_toSet fun i hi ↦ (hf_mp i).measurable (hA i hi)),
      hzip_mp.map_eq, Measure.infinitePi_pi _ fun i hi ↦ (hf_mp i).measurable (hA i hi)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Measure.map_apply (hf_mp i).measurable (hA i hi), (hf_mp i).map_eq]

end GraphicalSuperposition

end ProbabilityTheory
