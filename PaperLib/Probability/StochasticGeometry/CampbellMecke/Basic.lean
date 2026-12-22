module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Law

import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Void Probabilities, Campbell's Theorem, and Giry Measurability Helpers

This module develops the void-probability API for general random measures, proves Campbell's
first-moment formulas and uniqueness in law for Poisson random measures without sigma-finiteness
hypotheses on the intensity, establishes the canonical realization under `Λ.poissonLaw`, and
provides Giry-measurability lemmas for measure addition, Dirac insertion, and truncated kernel
integration.

## Main declarations

- `MeasureTheory.Measure.voidProb`, `MeasureTheory.Measure.voidProb_dirac_dirac_real`: void
  probability `P {ω | N ω A = 0}` of a random measure on a set `A` and its nontrivial Dirac witness
  on `ℝ`.
- `ProbabilityTheory.IdentDistrib.voidProb_eq`: invariance of void probabilities under equality in
  distribution.
- `TauCeti.Probability.isPoissonRandomMeasure_poissonLaw`: canonical realization of a Poisson
  random measure with sigma-finite intensity `Λ` under `Λ.poissonLaw`.
- `TauCeti.Probability.IsPoissonRandomMeasure.bind_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_integrable`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integrable_integral`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_integral_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.voidProb_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.map_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.map_eq_poissonLaw`: unconditional intensity,
  Campbell's Lebesgue and Bochner integral formulas, void probability, and uniqueness in law.
- `MeasureTheory.Measure.measurable_add_measure`,
  `MeasureTheory.Measure.measurable_add_dirac`,
  `MeasureTheory.Measure.measurable_indicator_lt_top_setLIntegral_param`,
  `MeasureTheory.Measure.measurable_indicator_lt_top_setLIntegral`: Giry-measurability of measure
  addition, Dirac insertion, and truncated kernel integration.

## References

* Yuri Kondratiev, *Random zeros entire functions*, arXiv:2208.00515 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Void probabilities of random measures -/

namespace MeasureTheory.Measure

section VoidProb

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N M : Ω → Measure X}

/-- The void probability of a random measure `N` on a set `A`, defined as the sample-space measure
of `{ω | N ω A = 0}`. -/
def voidProb (P : Measure Ω) (N : Ω → Measure X) (A : Set X) : ℝ≥0∞ :=
  P {ω | N ω A = 0}

/-- Defining equation for `MeasureTheory.Measure.voidProb`. -/
theorem voidProb_def (P : Measure Ω) (N : Ω → Measure X) (A : Set X) :
    P.voidProb N A = P {ω | N ω A = 0} := (rfl)

/-- The void probability under the zero sample-space measure vanishes on every set. -/
@[simp, grind =]
theorem voidProb_zero_measure (N : Ω → Measure X) (A : Set X) :
    (0 : Measure Ω).voidProb N A = 0 := by simp [voidProb_def]

/-- Every random measure assigns void probability `P univ` to the empty set. -/
@[simp, grind =]
theorem voidProb_empty (P : Measure Ω) (N : Ω → Measure X) :
    P.voidProb N ∅ = P univ := by simp [voidProb_def]

/-- The identically zero random measure has void probability `P univ` on every set. -/
@[simp, grind =]
theorem voidProb_zero_fun (P : Measure Ω) (A : Set X) :
    P.voidProb (fun _ ↦ (0 : Measure X)) A = P univ := by simp [voidProb_def]

/-- Larger test sets have smaller void probability. -/
theorem voidProb_antitone (P : Measure Ω) (N : Ω → Measure X) :
    Antitone (P.voidProb N) :=
  fun _ _ hAB ↦ measure_mono fun _ hω ↦ measure_mono_null hAB hω

/-- Almost-surely equal random measures have identical void probabilities on every set. -/
theorem voidProb_congr_ae (hNM : N =ᵐ[P] M) (A : Set X) :
    P.voidProb N A = P.voidProb M A :=
  measure_congr (hNM.mono fun _ hω ↦ by simp [hω])

/-- On any measurable set, the void probability coincides with the Laplace functional evaluated at
the `∞`-valued indicator of that set. -/
theorem voidProb_eq_laplaceFunctional_indicator_top (hN : Measurable N)
    {A : Set X} (hA : MeasurableSet A) :
    P.voidProb N A = P.laplaceFunctional N (A.indicator fun _ ↦ ∞) :=
  (P.laplaceFunctional_indicator_top hN hA).symm

/-- Nontrivial witness on `ℝ`: the deterministic single-atom random measure `δ_{δ_0}` assigns void
probability `0` to `{0}` and `1` to `{1}`. -/
theorem voidProb_dirac_dirac_real :
    (Measure.dirac (Measure.dirac (0 : ℝ))).voidProb id {(0 : ℝ)} = 0 ∧
      (Measure.dirac (Measure.dirac (0 : ℝ))).voidProb id {(1 : ℝ)} = 1 := by
  have hm (x : ℝ) : MeasurableSet {ω : Measure ℝ | id ω {x} = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe (measurableSet_singleton x)) measurable_const
  constructor
  · rw [voidProb_def, Measure.dirac_apply' _ (hm 0)]
    simp
  · rw [voidProb_def, Measure.dirac_apply' _ (hm 1)]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))]

end VoidProb

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- Equally distributed random measures assign the same void probability to every measurable set. -/
theorem IdentDistrib.voidProb_eq {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] {P : Measure Ω} {Q : Measure Ω'}
    {N : Ω → Measure X} {M : Ω' → Measure X} (h : IdentDistrib N M P Q)
    {A : Set X} (hA : MeasurableSet A) :
    P.voidProb N A = Q.voidProb M A := by
  rw [Measure.voidProb_def, Measure.voidProb_def]
  exact (h.comp (Measure.measurable_coe hA)).measure_mem_eq (measurableSet_singleton (0 : ℝ≥0∞))

end ProbabilityTheory

/-! ### Unconditional intensity, Campbell's theorem, and canonical Poisson law -/

namespace TauCeti.Probability

section Campbell

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- For any sigma-finite measure `Λ`, the coordinate identity map under `Λ.poissonLaw` is a
Poisson random measure with intensity `Λ`. -/
theorem isPoissonRandomMeasure_poissonLaw (Λ : Measure X) [SigmaFinite Λ] :
    IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw Λ hf)

/-- The mean measure `P.bind N` of any Poisson random measure equals its intensity `Λ`, without
requiring sigma-finiteness of `Λ`. -/
theorem IsPoissonRandomMeasure.bind_eq (h : IsPoissonRandomMeasure P N Λ) :
    P.bind N = Λ := by
  let := h.isProbabilityMeasure
  ext A hA
  rw [Measure.bind_apply hA h.measurable.aemeasurable]
  by_cases hfin : Λ A < ∞
  · have hcomp := (h.hasLaw hA hfin).lintegral_comp (f := fun y : ℝ≥0∞ ↦ y)
      measurable_id.aemeasurable
    have hmap : ∫⁻ y, y ∂((poissonMeasure (Λ A).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) =
        ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure (Λ A).toNNReal :=
      lintegral_map measurable_id Measurable.of_discrete
    rw [hcomp, hmap, lintegral_natCast_poissonMeasure, ENNReal.coe_toNNReal hfin.ne]
  · have hΛ : Λ A = ∞ := top_unique (not_lt.mp hfin)
    rw [hΛ, lintegral_congr_ae (h.ae_eq_top hA hΛ)]
    simp

/-- **Campbell's theorem for nonnegative measurable functions.** No sigma-finiteness assumption on
the intensity measure `Λ` is needed. -/
theorem IsPoissonRandomMeasure.lintegral_lintegral_eq (h : IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂Λ := by
  rw [← Measure.lintegral_bind h.measurable.aemeasurable (h.bind_eq ▸ hf.aemeasurable), h.bind_eq]

/-- If `g : X → ℝ` is measurable and `Λ`-integrable, then `g` is almost surely `N ω`-integrable
for any Poisson random measure `N` with intensity `Λ`. -/
theorem IsPoissonRandomMeasure.ae_integrable (h : IsPoissonRandomMeasure P N Λ)
    {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ) :
    ∀ᵐ ω ∂P, Integrable g (N ω) := by
  have hmeas : Measurable fun ω ↦ ∫⁻ x, ‖g x‖ₑ ∂N ω :=
    (Measure.measurable_lintegral hg.eNorm).comp h.measurable
  have hlt : ∫⁻ ω, (∫⁻ x, ‖g x‖ₑ ∂N ω) ∂P < ∞ := by
    rw [h.lintegral_lintegral_eq hg.eNorm]; exact hint.2
  filter_upwards [MeasureTheory.ae_lt_top hmeas hlt.ne] with ω hω
  exact ⟨hg.aestronglyMeasurable, hω⟩

private lemma integrable_and_integral_nonneg (h : IsPoissonRandomMeasure P N Λ)
    {u : X → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (huint : Integrable u Λ) :
    Integrable (fun ω ↦ ∫ x, u x ∂N ω) P ∧ ∫ ω, (∫ x, u x ∂N ω) ∂P = ∫ x, u x ∂Λ := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (u x) ∂N ω
  have hF_meas : Measurable F :=
    (Measure.measurable_lintegral hu.ennreal_ofReal).comp h.measurable
  have heq_u : ∀ x, ENNReal.ofReal (u x) = ‖u x‖ₑ := fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (hu0 x)]
  have hF_lt : ∫⁻ ω, F ω ∂P < ∞ := by
    dsimp [F]; rw [h.lintegral_lintegral_eq hu.ennreal_ofReal]
    simpa only [heq_u] using (show ∫⁻ x, ‖u x‖ₑ ∂Λ < ∞ from huint.2)
  have hpoint (ω : Ω) : ∫ x, u x ∂N ω = (F ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable
  simp_rw [hpoint]
  refine ⟨integrable_toReal_of_lintegral_ne_top hF_meas.aemeasurable hF_lt.ne, ?_⟩
  rw [integral_toReal hF_meas.aemeasurable (MeasureTheory.ae_lt_top hF_meas hF_lt.ne)]
  dsimp [F]
  rw [h.lintegral_lintegral_eq hu.ennreal_ofReal,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable]

private lemma integrable_and_integral_signed (h : IsPoissonRandomMeasure P N Λ)
    {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ) :
    Integrable (fun ω ↦ ∫ x, g x ∂N ω) P ∧ ∫ ω, (∫ x, g x ∂N ω) ∂P = ∫ x, g x ∂Λ := by
  let uPos : X → ℝ := fun x ↦ max (g x) 0
  let uNeg : X → ℝ := fun x ↦ max (-g x) 0
  have huPos : Measurable uPos := hg.max measurable_const
  have huNeg : Measurable uNeg := hg.neg.max measurable_const
  have h1 := integrable_and_integral_nonneg h huPos (fun _ ↦ le_max_right _ _) hint.pos_part
  have h2 := integrable_and_integral_nonneg h huNeg (fun _ ↦ le_max_right _ _) hint.neg_part
  have hae : (fun ω ↦ ∫ x, g x ∂N ω) =ᵐ[P] fun ω ↦ (∫ x, uPos x ∂N ω) - ∫ x, uNeg x ∂N ω := by
    filter_upwards [h.ae_integrable huPos hint.pos_part,
      h.ae_integrable huNeg hint.neg_part] with ω hω1 hω2
    rw [← integral_sub hω1 hω2]
    congr 1 with x
    exact (max_zero_sub_max_neg_zero_eq_self (g x)).symm
  refine ⟨(h1.1.sub h2.1).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub h1.1 h2.1, h1.2, h2.2,
    ← integral_sub hint.pos_part hint.neg_part]
  congr 1 with x
  exact max_zero_sub_max_neg_zero_eq_self (g x)

/-- For a measurable `Λ`-integrable function `g : X → ℝ`, the linear functional
`ω ↦ ∫ x, g x ∂N ω` is `P`-integrable, without assuming sigma-finiteness of `Λ`. -/
theorem IsPoissonRandomMeasure.integrable_integral (h : IsPoissonRandomMeasure P N Λ)
    {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ) :
    Integrable (fun ω ↦ ∫ x, g x ∂N ω) P :=
  (integrable_and_integral_signed h hg hint).1

/-- **Campbell's theorem for real-valued Bochner integrals.** No sigma-finiteness assumption on the
intensity `Λ` is needed. -/
theorem IsPoissonRandomMeasure.integral_integral_eq (h : IsPoissonRandomMeasure P N Λ)
    {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ) :
    ∫ ω, (∫ x, g x ∂N ω) ∂P = ∫ x, g x ∂Λ :=
  (integrable_and_integral_signed h hg hint).2

/-- The void probability of a Poisson random measure on any measurable set `A` is `exp(-Λ A)`,
with `exp(-∞) = 0`. -/
theorem IsPoissonRandomMeasure.voidProb_eq (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) :
    P.voidProb N A = (ENNReal.expNeg (Λ A) : ℝ≥0∞) := by
  rw [Measure.voidProb_eq_laplaceFunctional_indicator_top h.measurable hA,
    h.laplaceFunctional_eq_expNeg (measurable_const.indicator hA)]
  have hfun : (fun x ↦ 1 - (ENNReal.expNeg (A.indicator (fun _ ↦ (∞ : ℝ≥0∞)) x) : ℝ≥0∞)) =
      A.indicator 1 := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [hfun, lintegral_indicator_one hA]

/-- Any two Poisson random measures sharing an arbitrary intensity `Λ` (without assuming
sigma-finiteness of `Λ`) induce identical Giry probability laws on `Measure X`. -/
theorem IsPoissonRandomMeasure.map_eq {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {M : Ω' → Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) (hM : IsPoissonRandomMeasure Q M Λ) :
    P.map N = Q.map M := by
  let := hN.isProbabilityMeasure
  let := hM.isProbabilityMeasure
  exact Measure.map_eq_of_laplaceFunctional_eq hN.measurable.aemeasurable
    hM.measurable.aemeasurable fun _ hf ↦ by
      rw [hN.laplaceFunctional_eq_expNeg hf, hM.laplaceFunctional_eq_expNeg hf]

/-- Every Poisson random measure with sigma-finite intensity `Λ` has law `Λ.poissonLaw`. -/
theorem IsPoissonRandomMeasure.map_eq_poissonLaw [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) :
    P.map N = Λ.poissonLaw := by
  simpa only [Measure.map_id] using h.map_eq (isPoissonRandomMeasure_poissonLaw Λ)

end Campbell

end TauCeti.Probability

/-! ### Giry measurability helpers -/

namespace MeasureTheory.Measure

section GiryHelpers

variable {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]

/-- Addition of measures is jointly measurable for the Giry sigma-algebra. -/
@[fun_prop]
theorem measurable_add_measure :
    Measurable fun p : Measure X × Measure X ↦ p.1 + p.2 :=
  measurable_add

/-- Palm insertion `(x, μ) ↦ μ + Measure.dirac x` is jointly measurable. -/
@[fun_prop]
theorem measurable_add_dirac :
    Measurable fun p : X × Measure X ↦ p.2 + Measure.dirac p.1 :=
  measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)

private lemma measurable_indicator_le_nat_setLIntegral_indicator {B : Set X} (hB : MeasurableSet B)
    (k : ℕ) {s : Set (X × (α × Measure X))} (hs : MeasurableSet s) :
    Measurable fun p : α × Measure X ↦
      {p : α × Measure X | p.2 B ≤ k}.indicator
        (fun p ↦ ∫⁻ x in B, s.indicator 1 (x, p) ∂p.2) p := by
  let E : Set (α × Measure X) := {p | p.2 B ≤ k}
  have hE : MeasurableSet E := measurableSet_le ((measurable_coe hB).comp measurable_snd)
    measurable_const
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    rcases hs with ⟨A, hA, M, hM, rfl⟩
    have heq : (fun p : α × Measure X ↦ E.indicator
        (fun p ↦ ∫⁻ x in B, (A ×ˢ M).indicator 1 (x, p) ∂p.2) p) =
        E.indicator (M.indicator fun p ↦ p.2 (A ∩ B)) := by
      ext p
      by_cases hpE : p ∈ E
      · by_cases hpM : p ∈ M
        · have hsec : (fun x ↦ (A ×ˢ M).indicator (1 : X × (α × Measure X) → ℝ≥0∞) (x, p)) =
              A.indicator 1 := by ext x; by_cases hx : x ∈ A <;> simp [hx, hpM]
          simp [hpE, hpM, hsec, lintegral_indicator_one hA, Measure.restrict_apply hA, inter_comm]
        · simp [hpE, hpM]
      · simp [hpE]
    rw [heq]
    exact (((measurable_coe (hA.inter hB)).comp measurable_snd).indicator hM).indicator hE
  | compl s hsm ih =>
    have heq : (fun p : α × Measure X ↦ E.indicator
        (fun p ↦ ∫⁻ x in B, sᶜ.indicator 1 (x, p) ∂p.2) p) =
        fun p ↦ E.indicator (fun p ↦ p.2 B) p -
          E.indicator (fun p ↦ ∫⁻ x in B, s.indicator 1 (x, p) ∂p.2) p := by
      ext p
      by_cases hpE : p ∈ E
      · have hfin : p.2 B ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) hpE
        have hmsec : MeasurableSet {x : X | (x, p) ∈ s} := measurable_prodMk_right hsm
        have h1 : (∫⁻ x in B, sᶜ.indicator (1 : X × (α × Measure X) → ℝ≥0∞) (x, p) ∂p.2) =
            (p.2.restrict B) {x | (x, p) ∈ s}ᶜ := lintegral_indicator_one hmsec.compl
        have h2 : (∫⁻ x in B, s.indicator (1 : X × (α × Measure X) → ℝ≥0∞) (x, p) ∂p.2) =
            (p.2.restrict B) {x | (x, p) ∈ s} := lintegral_indicator_one hmsec
        have : IsFiniteMeasure (p.2.restrict B) := isFiniteMeasure_restrict.mpr hfin
        simp only [hpE, indicator_of_mem, h1, h2, measure_compl hmsec (measure_ne_top _ _),
          Measure.restrict_apply_univ]
      · simp [hpE]
    rw [heq]
    exact (((measurable_coe hB).comp measurable_snd).indicator hE).sub ih
  | iUnion f hfd hfm ih =>
    have heq : (fun p : α × Measure X ↦ E.indicator
        (fun p ↦ ∫⁻ x in B, (⋃ n, f n).indicator 1 (x, p) ∂p.2) p) =
        fun p ↦ ∑' n, E.indicator (fun p ↦ ∫⁻ x in B, (f n).indicator 1 (x, p) ∂p.2) p := by
      ext p
      by_cases hpE : p ∈ E
      · simp only [hpE, indicator_of_mem]
        have hpt (x : X) : (⋃ n, f n).indicator (1 : X × (α × Measure X) → ℝ≥0∞) (x, p) =
            ∑' n, (f n).indicator 1 (x, p) := by
          by_cases hx : ∃ n, (x, p) ∈ f n
          · obtain ⟨n₀, hn₀⟩ := hx
            rw [tsum_eq_single n₀ (fun n hn ↦ indicator_of_notMem
              (fun hfn ↦ (hfd hn).le_bot ⟨hfn, hn₀⟩) _),
              indicator_of_mem (mem_iUnion.mpr ⟨n₀, hn₀⟩), indicator_of_mem hn₀]
          · push Not at hx
            have hnot : (x, p) ∉ ⋃ n, f n := by simpa using hx
            simp [hx, hnot]
        simp_rw [hpt]
        exact lintegral_tsum fun n ↦
          ((measurable_one.indicator (hfm n)).comp measurable_prodMk_right).aemeasurable
      · simp [hpE]
    rw [heq]
    exact Measurable.tsum ih

/-- Parametric Giry measurability of `p ↦ ∫⁻ x in B, g (p.1, x, p.2) ∂p.2` on the event
`{p | p.2 B < ∞}` for any measurable `B : Set X` and jointly measurable `g`. -/
theorem measurable_indicator_lt_top_setLIntegral_param {B : Set X} (hB : MeasurableSet B)
    {g : α × X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : α × Measure X ↦
      {p : α × Measure X | p.2 B < ∞}.indicator
        (fun p ↦ ∫⁻ x in B, g (p.1, x, p.2) ∂p.2) p := by
  let swapArgs : X × (α × Measure X) → α × X × Measure X := fun q ↦ (q.2.1, q.1, q.2.2)
  have hswap : Measurable swapArgs :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let g' : X × (α × Measure X) → ℝ≥0∞ := g ∘ swapArgs
  have hg' : Measurable g' := hg.comp hswap
  have hset (s : Set (X × (α × Measure X))) (hs : MeasurableSet s) :
      Measurable fun p : α × Measure X ↦
        {p : α × Measure X | p.2 B < ∞}.indicator
          (fun p ↦ ∫⁻ x in B, s.indicator 1 (x, p) ∂p.2) p := by
    have hsup : (fun p : α × Measure X ↦
        {p : α × Measure X | p.2 B < ∞}.indicator
          (fun p ↦ ∫⁻ x in B, s.indicator 1 (x, p) ∂p.2) p) =
        fun p ↦ ⨆ k : ℕ, {p : α × Measure X | p.2 B ≤ k}.indicator
          (fun p ↦ ∫⁻ x in B, s.indicator 1 (x, p) ∂p.2) p := by
      ext p
      by_cases hlt : p.2 B < ∞
      · simp only [mem_ofPred_eq, hlt, indicator_of_mem]
        refine le_antisymm ?_ (iSup_le fun k ↦ indicator_le_self _ _ p)
        obtain ⟨k, hk⟩ := exists_nat_ge (p.2 B).toReal
        have hpk : p.2 B ≤ k := by
          rw [← ENNReal.ofReal_toReal hlt.ne]
          exact ENNReal.ofReal_le_ofReal hk |>.trans (by simp)
        exact le_iSup_of_le k (by simp [hpk])
      · simp [top_unique (not_lt.mp hlt)]
    rw [hsup]
    exact Measurable.iSup fun k ↦ measurable_indicator_le_nat_setLIntegral_indicator hB k hs
  have hsimple (φ : SimpleFunc (X × (α × Measure X)) ℝ≥0∞) :
      Measurable fun p : α × Measure X ↦
        {p : α × Measure X | p.2 B < ∞}.indicator
          (fun p ↦ ∫⁻ x in B, φ (x, p) ∂p.2) p := by
    classical
    have heq : (fun p : α × Measure X ↦
        {p : α × Measure X | p.2 B < ∞}.indicator
          (fun p ↦ ∫⁻ x in B, φ (x, p) ∂p.2) p) =
        fun p ↦ ∑ c ∈ φ.range, c *
          {p : α × Measure X | p.2 B < ∞}.indicator
            (fun p ↦ ∫⁻ x in B, (φ ⁻¹' {c}).indicator 1 (x, p) ∂p.2) p := by
      ext p
      by_cases hlt : p.2 B < ∞
      · simp only [mem_ofPred_eq, hlt, indicator_of_mem]
        have hφ (x : X) : φ (x, p) =
            ∑ c ∈ φ.range, c * (φ ⁻¹' {c}).indicator
              (1 : X × (α × Measure X) → ℝ≥0∞) (x, p) := by
          rw [Finset.sum_eq_single (φ (x, p))]
          · simp
          · intro c _ hc; simp [hc.symm]
          · intro hmem; exact False.elim (hmem (φ.mem_range_self _))
        simp_rw [hφ]
        have hm (c : ℝ≥0∞) : Measurable fun x : X ↦
            c * (φ ⁻¹' {c}).indicator (1 : X × (α × Measure X) → ℝ≥0∞) (x, p) :=
          ((measurable_one.indicator (φ.measurableSet_preimage {c})).comp
            measurable_prodMk_right).const_mul c
        rw [lintegral_finsetSum (μ := p.2.restrict B) φ.range (fun c _ ↦ hm c)]
        exact Finset.sum_congr rfl fun c _ ↦ lintegral_const_mul c
          ((measurable_one.indicator (φ.measurableSet_preimage {c})).comp measurable_prodMk_right)
      · simp [hlt]
    rw [heq]
    exact Finset.measurable_sum _ fun c _ ↦
      (hset _ (φ.measurableSet_preimage {c})).const_mul c
  have happrox : (fun p : α × Measure X ↦
      {p : α × Measure X | p.2 B < ∞}.indicator
        (fun p ↦ ∫⁻ x in B, g (p.1, x, p.2) ∂p.2) p) =
      fun p ↦ ⨆ n : ℕ, {p : α × Measure X | p.2 B < ∞}.indicator
        (fun p ↦ ∫⁻ x in B, SimpleFunc.eapprox g' n (x, p) ∂p.2) p := by
    ext p
    by_cases hlt : p.2 B < ∞
    · simp only [mem_ofPred_eq, hlt, indicator_of_mem]
      have hpt (x : X) : g (p.1, x, p.2) = ⨆ n, SimpleFunc.eapprox g' n (x, p) := by
        simpa [g', swapArgs] using (SimpleFunc.iSup_eapprox_apply hg' (x, p)).symm
      simp_rw [hpt]
      exact lintegral_iSup
        (fun n ↦ (SimpleFunc.eapprox g' n).measurable.comp measurable_prodMk_right)
        fun _ _ hij x ↦ SimpleFunc.monotone_eapprox g' hij (x, p)
    · simp [hlt]
  rw [happrox]
  exact Measurable.iSup fun n ↦ hsimple (SimpleFunc.eapprox g' n)

/-- Giry measurability of `μ ↦ ({μ | μ B < ∞}.indicator (fun μ ↦ ∫⁻ x in B, g (x, μ) ∂μ) μ)` for
any measurable set `B : Set X` and jointly measurable `g : X × Measure X → ℝ≥0∞`. -/
theorem measurable_indicator_lt_top_setLIntegral {B : Set X} (hB : MeasurableSet B)
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun μ : Measure X ↦
      {μ : Measure X | μ B < ∞}.indicator (fun μ ↦ ∫⁻ x in B, g (x, μ) ∂μ) μ := by
  have h := measurable_indicator_lt_top_setLIntegral_param (α := Unit) hB
    (g := fun q ↦ g (q.2.1, q.2.2)) (hg.comp measurable_snd)
  convert h.comp ((measurable_const (a := ())).prodMk measurable_id) using 1
  ext μ
  rfl

end GiryHelpers

end MeasureTheory.Measure
