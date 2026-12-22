module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Notation

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Independence.CondExp
public import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Sup

/-!
# Liggett–Schonmann–Stacey Domination Base: Threshold, Conditional Tools, and Pre-Thinning

This module develops the foundational definitions, conditional-expectation propagation tools,
single-step quantile thinning, and division-free pre-thinning induction for the
Liggett–Schonmann–Stacey domination theorem (*Ann. Probab.* **25** (1997), 71–95) under standard
Lean axioms (`PaperLib.Probability.Percolation.DependentDomination` completes the main
theorems and specializes them to `SimpleGraph.natLineGraph` and
`ProbabilityTheory.movingConjField`):

1. **Explicit threshold and graph-dependent random fields**:
   the failure threshold `ProbabilityTheory.lssThreshold`, conditional $G$-dependence
   `ProbabilityTheory.IsCondGraphDependent` given a sub-$\sigma$-algebra $\mathcal{G}$,
   unconditional $G$-dependence `ProbabilityTheory.IsGraphDependent`, and the bridge
   `ProbabilityTheory.IsGraphDependent.isCondGraphDependent_bot`.
2. **Finite cylinder, conditional-expectation, and quantile-thinning infrastructure**:
   cylinder events `ProbabilityTheory.boolCylEvent`, conditional expectation factorization and
   $\pi$-$\lambda$ independence invariance `ProbabilityTheory.condExp_indicator_inter_indep_left`
   and `ProbabilityTheory.condExp_indicator_sup_eq_of_indep`, cylinder test criteria
   `ProbabilityTheory.forall_measurableSet_sup_blockSigma_bool`, and single-step quantile thinning
   `ProbabilityTheory.quantileThinThreshold` / `ProbabilityTheory.quantileThin_step_measure`.
3. **Division-free pre-thinning cylinder lower bound**:
   auxiliary thinning factor `ProbabilityTheory.lssPreThinFactor`, pre-thinned field
   `ProbabilityTheory.lssPreThinField`, and inductive lower bound
   `ProbabilityTheory.lssPreThin_openLower`.

## Main declarations

- `ProbabilityTheory.lssThreshold`, `ProbabilityTheory.lssThreshold_pos`,
  `ProbabilityTheory.lssThreshold_antiOn`: explicit domination failure threshold.
- `ProbabilityTheory.IsCondGraphDependent`, `ProbabilityTheory.IsGraphDependent`,
  `ProbabilityTheory.IsGraphDependent.isCondGraphDependent_bot`: conditional and unconditional
  graph-dependent Boolean random fields.
- `ProbabilityTheory.boolCylEvent`, `ProbabilityTheory.condExp_indicator_inter_indep_left`,
  `ProbabilityTheory.condExp_indicator_sup_eq_of_indep`,
  `ProbabilityTheory.ae_le_condExp_indicator_of_forall_measureReal_ge`,
  `ProbabilityTheory.forall_measurableSet_sup_blockSigma_bool`: cylinder and conditional-expectation
  propagation tools.
- `ProbabilityTheory.quantileThinThreshold`, `ProbabilityTheory.quantileThin_step_measure`:
  single-step conditional quantile thinning.
- `ProbabilityTheory.lssPreThinFactor`, `ProbabilityTheory.lssPreThinField`,
  `ProbabilityTheory.lssPreThin_openLower`: division-free pre-thinning cylinder bound.

## References

* Lucas Leproult, Maria Eulália Vares, *Critical oriented percolation enhanced along random
  supercritical horizontal lines*, arXiv:2610.18312 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter unitInterval
open scoped ENNReal NNReal

/-! ### Explicit domination threshold and graph-dependent random fields -/

section Definitions

/-- Explicit Liggett–Schonmann–Stacey failure threshold
$\delta_{\mathrm{LSS}}(\Delta, p) = ((1 - \max(p, 1/2)) / 2)^{\Delta + 1}$ for a dependency graph of
maximum degree at most $\Delta$ and target Bernoulli density $p$. -/
noncomputable def lssThreshold (Δ : ℕ) (p : ℝ) : ℝ :=
  ((1 - max p (1 / 2)) / 2) ^ (Δ + 1)

/-- Definitional expansion of `lssThreshold`. -/
@[simp, grind =]
theorem lssThreshold_def (Δ : ℕ) (p : ℝ) :
    lssThreshold Δ p = ((1 - max p (1 / 2)) / 2) ^ (Δ + 1) := rfl

/-- For every $p < 1$ and $\Delta \in \mathbb{N}$, `lssThreshold Δ p` is strictly positive. -/
theorem lssThreshold_pos (Δ : ℕ) {p : ℝ} (hp : p < 1) : 0 < lssThreshold Δ p := by
  rw [lssThreshold_def]
  refine pow_pos ?_ (Δ + 1)
  have hmax : max p (1 / 2) < 1 := max_lt hp (by norm_num)
  linarith

/-- For every $p \le 1$ and $\Delta \in \mathbb{N}$, `lssThreshold Δ p` is nonnegative. -/
theorem lssThreshold_nonneg (Δ : ℕ) {p : ℝ} (hp : p ≤ 1) : 0 ≤ lssThreshold Δ p := by
  rw [lssThreshold_def]
  refine pow_nonneg ?_ (Δ + 1)
  have hmax : max p (1 / 2) ≤ 1 := max_le hp (by norm_num)
  linarith

/-- `lssThreshold Δ p` is antitone in the target density $p$ on $(-\infty, 1]$. -/
theorem lssThreshold_antiOn (Δ : ℕ) {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1) :
    lssThreshold Δ q ≤ lssThreshold Δ p := by
  rw [lssThreshold_def, lssThreshold_def]
  refine pow_le_pow_left₀ ?_ ?_ (Δ + 1)
  · have hmax : max q (1 / 2) ≤ 1 := max_le hq (by norm_num)
    linarith
  · have hmax : max p (1 / 2) ≤ max q (1 / 2) := max_le_max_right (1 / 2) hpq
    linarith

/-- Conditional $G$-dependence of a Boolean random field $Y : V \to \Omega \to \mathrm{Bool}$ given
a sub-$\sigma$-algebra `mG` under `P`: every coordinate `Y v` is measurable and, for every vertex
`v` and finite set `S` of vertices non-adjacent to and distinct from `v`, the conditional
probability of `{Y v = false} ∩ {Y|_S = η}` given `mG` factors almost surely. -/
def IsCondGraphDependent {V Ω : Type*} (G : SimpleGraph V) (mG : MeasurableSpace Ω)
    [m0 : MeasurableSpace Ω] (Y : V → Ω → Bool) (P : Measure Ω) : Prop :=
  (∀ v : V, Measurable (Y v)) ∧
    ∀ (v : V) (S : Finset V), v ∉ S → (∀ u ∈ S, ¬G.Adj v u) → ∀ η : S → Bool,
      P[Set.indicator ({ω | Y v ω = false} ∩ {ω | ∀ u : S, Y u.val ω = η u}) (1 : Ω → ℝ) | mG]
        =ᵐ[P]
      P[Set.indicator {ω | Y v ω = false} (1 : Ω → ℝ) | mG] *
        P[Set.indicator {ω | ∀ u : S, Y u.val ω = η u} (1 : Ω → ℝ) | mG]

/-- Unfolding characterization of `IsCondGraphDependent`. -/
@[simp, grind =]
theorem isCondGraphDependent_iff {V Ω : Type*} (G : SimpleGraph V) (mG : MeasurableSpace Ω)
    [m0 : MeasurableSpace Ω] (Y : V → Ω → Bool) (P : Measure Ω) :
    IsCondGraphDependent G mG Y P ↔
      (∀ v : V, Measurable (Y v)) ∧
        ∀ (v : V) (S : Finset V), v ∉ S → (∀ u ∈ S, ¬G.Adj v u) → ∀ η : S → Bool,
          P[Set.indicator ({ω | Y v ω = false} ∩ {ω | ∀ u : S, Y u.val ω = η u}) (1 : Ω → ℝ) | mG]
            =ᵐ[P]
          P[Set.indicator {ω | Y v ω = false} (1 : Ω → ℝ) | mG] *
            P[Set.indicator {ω | ∀ u : S, Y u.val ω = η u} (1 : Ω → ℝ) | mG] := Iff.rfl

/-- Unconditional $G$-dependence of a Boolean random field $Y : V \to \Omega \to \mathrm{Bool}$
under `P`: every coordinate `Y v` is measurable and `Y v` is independent of `(Y u)_{u ∈ S}`
whenever `S` contains neither `v` nor any neighbor of `v` in `G`. -/
def IsGraphDependent {V Ω : Type*} [MeasurableSpace Ω] (G : SimpleGraph V)
    (Y : V → Ω → Bool) (P : Measure Ω) : Prop :=
  (∀ v : V, Measurable (Y v)) ∧
    ∀ (v : V) (S : Finset V), v ∉ S → (∀ u ∈ S, ¬G.Adj v u) →
      IndepFun (Y v) (fun ω (u : S) ↦ Y u.val ω) P

/-- Unfolding characterization of `IsGraphDependent`. -/
@[simp, grind =]
theorem isGraphDependent_iff {V Ω : Type*} [MeasurableSpace Ω] (G : SimpleGraph V)
    (Y : V → Ω → Bool) (P : Measure Ω) :
    IsGraphDependent G Y P ↔
      (∀ v : V, Measurable (Y v)) ∧
        ∀ (v : V) (S : Finset V), v ∉ S → (∀ u ∈ S, ¬G.Adj v u) →
          IndepFun (Y v) (fun ω (u : S) ↦ Y u.val ω) P := Iff.rfl

/-- Every unconditionally $G$-dependent Boolean field under a probability measure `P` is
conditionally $G$-dependent given the trivial $\sigma$-algebra `⊥`. -/
theorem IsGraphDependent.isCondGraphDependent_bot {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {Y : V → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : IsGraphDependent G Y P) :
    IsCondGraphDependent G ⊥ Y P := by
  refine ⟨hY.1, fun v S hvS hadj η ↦ ?_⟩
  have hind := hY.2 v S hvS hadj
  have hm1 : MeasurableSet {ω | Y v ω = false} :=
    (measurableSet_singleton false).preimage (hY.1 v)
  have hmS : Measurable (fun ω (u : S) ↦ Y u.val ω) :=
    measurable_pi_iff.mpr fun u ↦ hY.1 u.val
  have hpreS : {ω | ∀ u : S, Y u.val ω = η u} = (fun ω (u : S) ↦ Y u.val ω) ⁻¹' {η} := by
    ext ω; simp [funext_iff]
  have hm2 : MeasurableSet {ω | ∀ u : S, Y u.val ω = η u} := by
    rw [hpreS]; exact (measurableSet_singleton η).preimage hmS
  have hmul : P ({ω | Y v ω = false} ∩ {ω | ∀ u : S, Y u.val ω = η u}) =
      P {ω | Y v ω = false} * P {ω | ∀ u : S, Y u.val ω = η u} := by
    rw [hpreS]
    exact hind.measure_inter_preimage_eq_mul {false} {η}
      (measurableSet_singleton false) (measurableSet_singleton η)
  rw [condExp_bot, condExp_bot, condExp_bot]
  refine Eventually.of_forall fun _ ↦ ?_
  change ∫ x, Set.indicator ({ω | Y v ω = false} ∩ {ω | ∀ u : S, Y u.val ω = η u})
      (fun _ ↦ (1 : ℝ)) x ∂P =
    (∫ x, Set.indicator {ω | Y v ω = false} (fun _ ↦ (1 : ℝ)) x ∂P) *
      (∫ x, Set.indicator {ω | ∀ u : S, Y u.val ω = η u} (fun _ ↦ (1 : ℝ)) x ∂P)
  rw [integral_indicator (hm1.inter hm2), integral_indicator hm1, integral_indicator hm2]
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hmul, ENNReal.toReal_mul]

end Definitions

/-! ### Conditional expectation, π-λ, and sequential coupling tools -/

section ConditionalQuantileAndPreThinning

/-- Finite cylinder event `{ω | ∀ u : S, Z u.1 ω = η u}` of a Boolean family `Z` on `S`. -/
def boolCylEvent {V Ω : Type*} (Z : V → Ω → Bool) (S : Finset V) (η : S → Bool) :
    Set Ω :=
  {ω | ∀ u : S, Z u.val ω = η u}

/-- Membership characterization for finite Boolean cylinder events `boolCylEvent`. -/
@[simp]
theorem mem_boolCylEvent {V Ω : Type*} {Z : V → Ω → Bool} {S : Finset V} {η : S → Bool}
    {ω : Ω} :
    ω ∈ boolCylEvent Z S η ↔ ∀ u : S, Z u.val ω = η u :=
  Iff.rfl

/-- Every finite Boolean cylinder event `boolCylEvent Z S η` is measurable whenever all
coordinates `Z u` for `u ∈ S` are `m`-measurable. -/
theorem measurableSet_boolCylEvent {V Ω : Type*} {m : MeasurableSpace Ω}
    {Z : V → Ω → Bool} (S : Finset V) (hZ : ∀ u ∈ S, Measurable[m] (Z u)) (η : S → Bool) :
    MeasurableSet[m] (boolCylEvent Z S η) := by
  have heq : boolCylEvent Z S η = ⋂ u ∈ S.attach, {ω | Z u.val ω = η u} := by
    ext ω; simp [boolCylEvent]
  rw [heq]
  exact @Finset.measurableSet_biInter Ω S m _ S.attach fun u _ ↦
    (measurableSet_singleton (η u)).preimage (hZ u.val u.property)

/-- Every finite Boolean cylinder event supported on `S ⊆ T` is measurable with respect to
`TauCeti.Probability.blockSigma Z T`. -/
theorem measurableSet_blockSigma_boolCylEvent {V Ω : Type*} {Z : V → Ω → Bool}
    {T : Set V} (S : Finset V) (hST : (S : Set V) ⊆ T) (η : S → Bool) :
    MeasurableSet[TauCeti.Probability.blockSigma Z T] (boolCylEvent Z S η) :=
  measurableSet_boolCylEvent S
    (fun _ hu ↦ TauCeti.Probability.measurable_blockSigma_of_mem (hST hu)) η

/-- The indicator function of a measurable set is integrable under any finite measure. -/
theorem integrable_indicator_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    Integrable (A.indicator (1 : Ω → ℝ)) P :=
  (integrable_const (1 : ℝ)).indicator hA

/-- If `mInd` is independent of `mBig` and `mG ≤ mBig`, while `A` is `mInd`-measurable and `B` is
`mBig`-measurable, then `P[indicator (A ∩ B) 1 | mG] =ᵐ[P] P.real A • P[indicator B 1 | mG]`. -/
theorem condExp_indicator_inter_indep_left {Ω : Type*}
    {mG mBig mInd : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hmG_le : mG ≤ mBig) (hmBig : mBig ≤ m0) (hmInd : mInd ≤ m0)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : Indep mInd mBig P) {A B : Set Ω} (hA : MeasurableSet[mInd] A)
    (hB : MeasurableSet[mBig] B) :
    P[(A ∩ B).indicator (1 : Ω → ℝ) | mG] =ᵐ[P] (P.real A) • P[B.indicator (1 : Ω → ℝ) | mG] := by
  have hA0 : MeasurableSet A := hmInd _ hA
  have hB0 : MeasurableSet B := hmBig _ hB
  have hprod : (A ∩ B).indicator (1 : Ω → ℝ) =
      B.indicator (1 : Ω → ℝ) * A.indicator (1 : Ω → ℝ) := by
    ext ω; by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB]
  have htower : P[(A ∩ B).indicator (1 : Ω → ℝ) | mG] =ᵐ[P]
      P[P[(A ∩ B).indicator (1 : Ω → ℝ) | mBig] | mG] :=
    (condExp_condExp_of_le hmG_le hmBig).symm
  have hB_sm : StronglyMeasurable[mBig] (B.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator hB
  have hA_sm : StronglyMeasurable[mInd] (A.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator hA
  have hpul : P[(A ∩ B).indicator (1 : Ω → ℝ) | mBig] =ᵐ[P]
      B.indicator (1 : Ω → ℝ) * P[A.indicator (1 : Ω → ℝ) | mBig] := by
    rw [hprod]
    exact condExp_mul_of_aestronglyMeasurable_left hB_sm.aestronglyMeasurable
      (by rw [← hprod]; exact integrable_indicator_one (hA0.inter hB0))
      (integrable_indicator_one hA0)
  have hind_ce : P[A.indicator (1 : Ω → ℝ) | mBig] =ᵐ[P]
      fun _ ↦ ∫ x, A.indicator (1 : Ω → ℝ) x ∂P :=
    condExp_indep_eq hmInd hmBig hA_sm hind
  have hintA : (∫ x, A.indicator (1 : Ω → ℝ) x ∂P) = P.real A := by
    change (∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂P) = P.real A
    rw [integral_indicator hA0, setIntegral_const, smul_eq_mul, mul_one]
  have hmid : P[(A ∩ B).indicator (1 : Ω → ℝ) | mBig] =ᵐ[P]
      (P.real A) • B.indicator (1 : Ω → ℝ) := by
    filter_upwards [hpul, hind_ce] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, hintA, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact htower.trans ((condExp_congr_ae hmid).trans (condExp_smul (P.real A) _ mG))

/-- Uniform `[0, 1]` probability of `{u : unitInterval | (u : ℝ) < t}` for `t ∈ [0, 1]`. -/
theorem uniform_real_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → unitInterval} (hW_meas : Measurable W) (hW_law : P.map W = volume)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    P.real {ω | (W ω : ℝ) < t} = t := by
  let tI : unitInterval := ⟨t, ht0, ht1⟩
  have hpre : {ω | (W ω : ℝ) < t} = W ⁻¹' Set.Iio tI := rfl
  have hm : MeasurableSet (Set.Iio tI) := measurableSet_Iio
  rw [measureReal_def, hpre, ← Measure.map_apply hW_meas hm, hW_law, unitInterval.volume_Iio,
    ENNReal.toReal_ofReal ht0]

/-- Uniform `[0, 1]` probability of `{u : unitInterval | ¬ (u : ℝ) < t}` for `t ∈ [0, 1]`. -/
theorem uniform_real_not_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → unitInterval} (hW_meas : Measurable W)
    (hW_law : P.map W = volume) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    P.real {ω | ¬ (W ω : ℝ) < t} = 1 - t := by
  have heq : {ω | ¬ (W ω : ℝ) < t} = {ω | (W ω : ℝ) < t}ᶜ := rfl
  have hm : MeasurableSet {ω | (W ω : ℝ) < t} := by
    let tI : unitInterval := ⟨t, ht0, ht1⟩
    change MeasurableSet (W ⁻¹' Set.Iio tI)
    exact measurableSet_Iio.preimage hW_meas
  rw [heq, probReal_compl_eq_one_sub hm, uniform_real_lt hW_meas hW_law ht0 ht1]

/-- Finite-cylinder decomposition of `mG ⊔ blockSigma Z S` for a finite Boolean block `S`: if an
integral inequality holds on every `G₀ ∩ {Z|_S = η}` (`G₀ ∈ mG`, `η : S → Bool`), then it holds on
every event in `mG ⊔ blockSigma Z S`. -/
theorem forall_measurableSet_sup_blockSigma_bool {V Ω : Type*} {mG : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hmG : mG ≤ m0) {Z : V → Ω → Bool} (S : Finset V)
    (hZ : ∀ u ∈ S, Measurable (Z u)) {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hrect : ∀ (G₀ : Set Ω), MeasurableSet[mG] G₀ → ∀ η : S → Bool,
      ∫ ω in G₀ ∩ boolCylEvent Z S η, f ω ∂P ≤ ∫ ω in G₀ ∩ boolCylEvent Z S η, g ω ∂P) :
    ∀ E : Set Ω, MeasurableSet[mG ⊔ TauCeti.Probability.blockSigma Z (S : Set V)] E →
      ∫ ω in E, f ω ∂P ≤ ∫ ω in E, g ω ∂P := by
  classical
  have hdecomp : ∀ E : Set Ω,
      MeasurableSet[mG ⊔ TauCeti.Probability.blockSigma Z (S : Set V)] E →
      MeasurableSet[m0] E ∧ ∀ η : S → Bool, ∃ G₀ : Set Ω, MeasurableSet[mG] G₀ ∧
        E ∩ boolCylEvent Z S η = G₀ ∩ boolCylEvent Z S η := by
    let M : MeasurableSpace Ω :=
      { MeasurableSet' := fun E ↦ MeasurableSet[m0] E ∧
          ∀ η : S → Bool, ∃ G₀ : Set Ω, MeasurableSet[mG] G₀ ∧
            E ∩ boolCylEvent Z S η = G₀ ∩ boolCylEvent Z S η
        measurableSet_empty := ⟨@MeasurableSet.empty Ω m0,
          fun _ ↦ ⟨∅, @MeasurableSet.empty Ω mG, rfl⟩⟩
        measurableSet_compl := fun s ⟨hs0, hs⟩ ↦ ⟨hs0.compl, fun η ↦ by
          rcases hs η with ⟨G₀, hG₀, hEq⟩
          refine ⟨G₀ᶜ, hG₀.compl, ?_⟩
          ext ω
          simp only [mem_inter_iff, mem_compl_iff]
          exact ⟨fun ⟨hnE, hC⟩ ↦ ⟨fun hG ↦ hnE ((Set.ext_iff.mp hEq ω).mpr ⟨hG, hC⟩).1, hC⟩,
            fun ⟨hnG, hC⟩ ↦ ⟨fun hE ↦ hnG ((Set.ext_iff.mp hEq ω).mp ⟨hE, hC⟩).1, hC⟩⟩⟩
        measurableSet_iUnion := fun fn hfn ↦
          ⟨@MeasurableSet.iUnion Ω ℕ m0 _ fn fun n ↦ (hfn n).1, fun η ↦ by
            choose G₀ hG₀ hEq using fun n ↦ (hfn n).2 η
            refine ⟨⋃ n, G₀ n, @MeasurableSet.iUnion Ω ℕ mG _ G₀ hG₀, ?_⟩
            ext ω
            simp only [mem_inter_iff, mem_iUnion]
            exact ⟨fun ⟨⟨n, hn⟩, hC⟩ ↦ ⟨⟨n, ((Set.ext_iff.mp (hEq n) ω).mp ⟨hn, hC⟩).1⟩, hC⟩,
              fun ⟨⟨n, hn⟩, hC⟩ ↦ ⟨⟨n, ((Set.ext_iff.mp (hEq n) ω).mpr ⟨hn, hC⟩).1⟩, hC⟩⟩⟩ }
    have hmG_M : mG ≤ M := fun s hs ↦ ⟨hmG _ hs, fun _ ↦ ⟨s, hs, rfl⟩⟩
    have hmS_M : TauCeti.Probability.blockSigma Z (S : Set V) ≤ M := by
      rw [TauCeti.Probability.blockSigma_le_iff]
      intro u hu
      have huS : u ∈ S := Finset.mem_coe.mp hu
      intro B hB
      refine ⟨(hZ u huS) hB, fun η ↦ ?_⟩
      by_cases hη : η ⟨u, huS⟩ ∈ B
      · refine ⟨Set.univ, @MeasurableSet.univ Ω mG, ?_⟩
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_univ, true_and]
        exact ⟨fun ⟨_, hC⟩ ↦ hC, fun hC ↦ ⟨by rw [hC ⟨u, huS⟩]; exact hη, hC⟩⟩
      · refine ⟨∅, @MeasurableSet.empty Ω mG, ?_⟩
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, false_and, iff_false, not_and]
        intro hBu hC
        rw [hC ⟨u, huS⟩] at hBu
        exact hη hBu
    exact sup_le hmG_M hmS_M
  intro E hE
  obtain ⟨hE0, hE_decomp⟩ := hdecomp E hE
  choose G₀ hG₀ hEq using hE_decomp
  have hpart : E = ⋃ η : S → Bool, (E ∩ boolCylEvent Z S η) := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hω ↦ ⟨fun u ↦ Z u.val ω, hω, fun _ ↦ rfl⟩, fun ⟨_, hω, _⟩ ↦ hω⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun η : S → Bool ↦ E ∩ boolCylEvent Z S η) := by
    intro η₁ η₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    apply hne
    ext u
    rw [← h1 u, h2 u]
  have hm_piece : ∀ η : S → Bool, MeasurableSet (E ∩ boolCylEvent Z S η) :=
    fun η ↦ hE0.inter (measurableSet_boolCylEvent S hZ η)
  rw [hpart, integral_iUnion_fintype hm_piece hdisj (fun _ ↦ hf.integrableOn),
    integral_iUnion_fintype hm_piece hdisj (fun _ ↦ hg.integrableOn)]
  refine Finset.sum_le_sum fun η _ ↦ ?_
  rw [hEq η]
  exact hrect (G₀ η) (hG₀ η) η

/-- If `m₂` is independent of `m₁ ⊔ σ(B)`, then conditioning `B.indicator 1` on `m₁ ⊔ m₂` agrees
almost everywhere with conditioning on `m₁` (without any `StandardBorelSpace` assumption). -/
theorem condExp_indicator_sup_eq_of_indep {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm₁ : m₁ ≤ m0) (hm₂ : m₂ ≤ m0) {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Set Ω} (hB : MeasurableSet B)
    (hind : Indep m₂ (m₁ ⊔ MeasurableSpace.generateFrom {B}) P) :
    P[B.indicator (1 : Ω → ℝ) | m₁ ⊔ m₂] =ᵐ[P] P[B.indicator (1 : Ω → ℝ) | m₁] := by
  have hmSup : m₁ ⊔ m₂ ≤ m0 := sup_le hm₁ hm₂
  let g := P[B.indicator (1 : Ω → ℝ) | m₁]
  have hg_sm : StronglyMeasurable[m₁] g := stronglyMeasurable_condExp
  have hg_sm_sup : StronglyMeasurable[m₁ ⊔ m₂] g := hg_sm.mono le_sup_left
  have hg_nn : 0 ≤ᵐ[P] g :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hf_int : Integrable (B.indicator (1 : Ω → ℝ)) P := integrable_indicator_one hB
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmSup hf_int
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun E hE _ ↦ ?_)
    hg_sm_sup.aestronglyMeasurable).symm
  -- Compare the two finite measures `P.withDensity (ofReal g)` and `P.restrict B` directly on
  -- `m₁ ⊔ m₂` via `ext_on_measurableSpace_of_generate_finite`!
  let μ₁ : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (g ω)
  let μ₂ : Measure Ω := P.restrict B
  have hrect_eq : ∀ (A₁ A₂ : Set Ω), MeasurableSet[m₁] A₁ → MeasurableSet[m₂] A₂ →
      μ₁ (A₁ ∩ A₂) = μ₂ (A₁ ∩ A₂) := by
    intro A₁ A₂ hA₁ hA₂
    have hA₁0 : MeasurableSet A₁ := hm₁ _ hA₁
    have hA₂0 : MeasurableSet A₂ := hm₂ _ hA₂
    have hB_gen : MeasurableSet[MeasurableSpace.generateFrom {B}] B :=
      MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton B)
    have hA₁B_sup : MeasurableSet[m₁ ⊔ MeasurableSpace.generateFrom {B}] (A₁ ∩ B) :=
      (le_sup_left (b := MeasurableSpace.generateFrom {B}) _ hA₁).inter
        (le_sup_right (a := m₁) _ hB_gen)
    have rhs_eq : μ₂ (A₁ ∩ A₂) = P (A₂ ∩ (A₁ ∩ B)) := by
      rw [Measure.restrict_apply (hA₁0.inter hA₂0)]
      congr 1; ext ω; simp only [mem_inter_iff]; tauto
    rw [rhs_eq, (Indep_iff _ _ P).mp hind A₂ (A₁ ∩ B) hA₂ hA₁B_sup]
    have hind₁₂ : Indep m₁ m₂ P :=
      (indep_of_indep_of_le_right hind (le_sup_left : m₁ ≤ m₁ ⊔ _)).symm
    have h1 : μ₁ (A₁ ∩ A₂) =
        ∫⁻ ω, (A₁.indicator (fun ω ↦ ENNReal.ofReal (g ω)) ω) *
          (A₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P := by
      rw [withDensity_apply _ (hA₁0.inter hA₂0), ← lintegral_indicator (hA₁0.inter hA₂0)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases h1 : ω ∈ A₁ <;> by_cases h2 : ω ∈ A₂ <;> simp [h1, h2]
    have hm_f1 : Measurable[m₁] (A₁.indicator fun ω ↦ ENNReal.ofReal (g ω)) :=
      (ENNReal.measurable_ofReal.comp hg_sm.measurable).indicator hA₁
    have hm_f2 : Measurable[m₂] (A₂.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
      measurable_const.indicator hA₂
    rw [h1, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hm₁ hm₂ hind₁₂
      hm_f1 hm_f2]
    have hint_A₂ : ∫⁻ ω, A₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P = P A₂ := by
      rw [lintegral_indicator hA₂0, setLIntegral_one]
    have hint_A₁ : ∫⁻ ω, A₁.indicator (fun ω ↦ ENNReal.ofReal (g ω)) ω ∂P = P (A₁ ∩ B) := by
      rw [lintegral_indicator hA₁0,
        ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
          (ae_restrict_of_ae hg_nn),
        setIntegral_condExp hm₁ hf_int hA₁]
      change ENNReal.ofReal (∫ x in A₁, B.indicator (fun _ ↦ (1 : ℝ)) x ∂P) = P (A₁ ∩ B)
      rw [setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [hint_A₁, hint_A₂, mul_comm]
  have hμ₁_fin : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    have heq := hrect_eq Set.univ Set.univ (@MeasurableSet.univ Ω m₁) (@MeasurableSet.univ Ω m₂)
    rw [Set.univ_inter] at heq
    rw [heq]
    exact measure_lt_top _ _
  have hE_eq : μ₁ E = μ₂ E :=
    ext_on_measurableSpace_of_generate_finite (μ := μ₁) (ν := μ₂) m0
      {s : Set Ω | ∃ t₁ t₂, MeasurableSet[m₁] t₁ ∧ MeasurableSet[m₂] t₂ ∧ s = t₁ ∩ t₂}
      (by rintro _ ⟨t₁, t₂, ht₁, ht₂, rfl⟩; exact hrect_eq t₁ t₂ ht₁ ht₂)
      hmSup
      (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m₁ m₂)
      (MeasurableSpace.isPiSystem_inter_measurableSet m₁ m₂)
      (by rw [← Set.univ_inter Set.univ]
          exact hrect_eq Set.univ Set.univ (@MeasurableSet.univ Ω m₁) (@MeasurableSet.univ Ω m₂))
      hE
  rw [withDensity_apply _ (hmSup _ hE),
    ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae hg_nn),
    Measure.restrict_apply (hmSup _ hE), Set.inter_comm] at hE_eq
  have hint_nn : 0 ≤ ∫ x in E, g x ∂P :=
    setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hg_nn)
  have hRHS : ∫ x in E, B.indicator (1 : Ω → ℝ) x ∂P = P.real (B ∩ E) := by
    change ∫ x in E, B.indicator (fun _ ↦ (1 : ℝ)) x ∂P = P.real (B ∩ E)
    rw [setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have hLHS : ∫ x in E, g x ∂P = P.real (B ∩ E) := by
    have hto := congrArg ENNReal.toReal hE_eq
    rwa [ENNReal.toReal_ofReal hint_nn, ← measureReal_def] at hto
  exact hLHS.trans hRHS.symm

/-- If `c * P.real E ≤ P.real (E ∩ B)` holds for all `m`-measurable events `E`, then
`(fun _ ↦ c) ≤ᵐ[P] P[B.indicator 1 | m]`. -/
theorem ae_le_condExp_indicator_of_forall_measureReal_ge {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Set Ω} (hB : MeasurableSet B) {c : ℝ}
    (hge : ∀ E : Set Ω, MeasurableSet[m] E → c * P.real E ≤ P.real (E ∩ B)) :
    (fun _ : Ω ↦ c) ≤ᵐ[P] P[B.indicator (1 : Ω → ℝ) | m] := by
  let g := P[B.indicator (1 : Ω → ℝ) | m]
  have hg_sm : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  let E₀ : Set Ω := {ω | g ω < c}
  have hE₀_m : MeasurableSet[m] E₀ := by
    change MeasurableSet[m] (g ⁻¹' Set.Iio c)
    exact hg_sm.measurable measurableSet_Iio
  have hE₀_0 : MeasurableSet E₀ := hm _ hE₀_m
  by_contra hnot
  have hpos : P E₀ ≠ 0 := by
    intro hzero
    apply hnot
    rw [Filter.EventuallyLE, eventually_iff_exists_mem]
    refine ⟨E₀ᶜ, mem_ae_iff.mpr (by simpa using hzero), fun ω hω ↦ not_lt.mp hω⟩
  have hint_eq : ∫ ω in E₀, g ω ∂P = P.real (E₀ ∩ B) := by
    rw [setIntegral_condExp hm (integrable_indicator_one hB) hE₀_m]
    change ∫ ω in E₀, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (E₀ ∩ B)
    rw [setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hc_int : Integrable (fun _ : Ω ↦ c) P := integrable_const c
  have hg_int : Integrable g P := integrable_condExp
  have hstrict : ∫ ω in E₀, g ω ∂P < ∫ ω in E₀, c ∂P := by
    have hsub_pos : 0 < ∫ ω in E₀, (c - g ω) ∂P := by
      have hpos_ae : ∀ᵐ ω ∂(P.restrict E₀), 0 < c - g ω :=
        (ae_restrict_iff' hE₀_0).mpr (Eventually.of_forall fun _ hω ↦ sub_pos.mpr hω)
      have h_int_sub : IntegrableOn (fun ω ↦ c - g ω) E₀ P :=
        (hc_int.sub hg_int).integrableOn
      exact (integral_pos_iff_support_of_nonneg_ae (μ := P.restrict E₀)
        (hpos_ae.mono fun _ h ↦ h.le) h_int_sub).mpr
        (by
          have hsupp : Function.support (fun ω ↦ c - g ω) ∩ E₀ = E₀ := by
            ext ω; simp only [Function.mem_support, ne_eq, mem_inter_iff, and_iff_right_iff_imp]
            intro hω; exact (sub_pos.mpr hω).ne'
          rw [Measure.restrict_apply₀' hE₀_0.nullMeasurableSet, hsupp]
          exact pos_iff_ne_zero.mpr hpos)
    have hsub_eq : ∫ ω in E₀, (c - g ω) ∂P = (∫ ω in E₀, c ∂P) - ∫ ω in E₀, g ω ∂P :=
      integral_sub hc_int.integrableOn hg_int.integrableOn
    linarith
  rw [setIntegral_const, smul_eq_mul, mul_comm (P.real E₀) c, hint_eq] at hstrict
  linarith [hge E₀ hE₀_m]

/-- Conditional quantile thinning threshold `min 1 (max 0 (p / P[1_{Z = true} | mK]))`. -/
noncomputable def quantileThinThreshold {Ω : Type*} (mK : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Bool) (p : ℝ) (ω : Ω) : ℝ :=
  min 1 (max 0 (p / P[{ω' | Z ω' = true}.indicator (1 : Ω → ℝ) | mK] ω))

/-- Measurability of `quantileThinThreshold mK P Z p` with respect to `mK`. -/
theorem measurable_quantileThinThreshold {Ω : Type*} {mK : MeasurableSpace Ω}
    [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Bool) (p : ℝ) :
    Measurable[mK] (quantileThinThreshold mK P Z p) := by
  unfold quantileThinThreshold
  have hq : Measurable[mK] (P[{ω' | Z ω' = true}.indicator (1 : Ω → ℝ) | mK]) :=
    stronglyMeasurable_condExp.measurable
  exact (@measurable_const ℝ Ω _ mK 1).min
    ((@measurable_const ℝ Ω _ mK 0).max ((@measurable_const ℝ Ω _ mK p).div hq))

/-- Pointwise `[0, 1]` range bound for `quantileThinThreshold`. -/
theorem quantileThinThreshold_mem_Icc {Ω : Type*} (mK : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Bool) (p : ℝ) (ω : Ω) :
    quantileThinThreshold mK P Z p ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Single-step conditional quantile thinning: given `Z` measurable, `W ~ Unif[0, 1]` independent
of `mK ⊔ σ(Z)`, and `p ≤ P[1_{Z = true} | mK]` a.s., thresholding `W` at
`quantileThinThreshold mK P Z p` produces a `mK ⊔ σ(Z) ⊔ σ(W)`-measurable thinning `ψ ≤ Z`
whose conditional law given `mK` is `Ber(p)`. -/
theorem quantileThin_step_measure {Ω : Type*} {mK : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hmK : mK ≤ m0) {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Bool} (hZ : Measurable Z) {W : Ω → unitInterval} (hW : Measurable W)
    (hW_law : P.map W = volume)
    (hind : Indep (MeasurableSpace.comap W inferInstance)
      (mK ⊔ MeasurableSpace.comap Z inferInstance) P)
    (p : unitInterval)
    (hq_ge : (fun _ : Ω ↦ (p : ℝ)) ≤ᵐ[P] P[{ω | Z ω = true}.indicator (1 : Ω → ℝ) | mK]) :
    let ψ : Ω → Bool := fun ω ↦
      Z ω && @decide ((W ω : ℝ) < quantileThinThreshold mK P Z (p : ℝ) ω) (Classical.dec _)
    (∀ ω, ψ ω ≤ Z ω) ∧
      Measurable[mK ⊔ MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap W inferInstance] ψ ∧
      ∀ (E : Set Ω), MeasurableSet[mK] E → ∀ b : Bool,
        P (E ∩ {ω | ψ ω = b}) =
          P E * (if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) := by
  intro ψ
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  have hle : ∀ ω, ψ ω ≤ Z ω := by
    intro ω; simp only [ψ]; cases Z ω <;> simp
  have hθ_mK : Measurable[mK] (quantileThinThreshold mK P Z (p : ℝ)) :=
    measurable_quantileThinThreshold P Z (p : ℝ)
  have hψ_meas_all : Measurable[mK ⊔ MeasurableSpace.comap Z inferInstance ⊔
      MeasurableSpace.comap W inferInstance] ψ := by
    have hZ_all : Measurable[mK ⊔ MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap W inferInstance] Z :=
      (@Measurable.of_comap_le Ω Bool (MeasurableSpace.comap Z inferInstance) _ Z le_rfl).mono
        (le_sup_right.trans le_sup_left) le_rfl
    have hW_all : Measurable[mK ⊔ MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap W inferInstance] W :=
      (@Measurable.of_comap_le Ω unitInterval (MeasurableSpace.comap W inferInstance) _ W
        le_rfl).mono le_sup_right le_rfl
    have hθ_all : Measurable[mK ⊔ MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap W inferInstance] (quantileThinThreshold mK P Z (p : ℝ)) :=
      hθ_mK.mono (le_sup_left.trans le_sup_left) le_rfl
    have hpair_all : Measurable[mK ⊔ MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap W inferInstance]
        (fun ω ↦ ((W ω : ℝ), quantileThinThreshold mK P Z (p : ℝ) ω)) :=
      (measurable_subtypeVal.comp hW_all).prodMk hθ_all
    have hlt_set : MeasurableSet[mK ⊔ MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap W inferInstance]
        {ω | (W ω : ℝ) < quantileThinThreshold mK P Z (p : ℝ) ω} :=
      hpair_all (measurableSet_lt measurable_fst measurable_snd)
    have hdec_all : Measurable[mK ⊔ MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap W inferInstance] (fun ω ↦
        @decide ((W ω : ℝ) < quantileThinThreshold mK P Z (p : ℝ) ω) (Classical.dec _)) := by
      refine @measurable_to_bool Ω (mK ⊔ MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap W inferInstance) _ ?_
      convert hlt_set using 1
      ext ω; simp
    exact (measurable_of_countable fun q : Bool × Bool ↦ q.1 && q.2).comp
      (hZ_all.prodMk hdec_all)
  have hψ_meas0 : Measurable ψ :=
    hψ_meas_all.mono (sup_le (sup_le hmK hZ.comap_le) hW.comap_le) le_rfl
  refine ⟨hle, hψ_meas_all, fun E hE b ↦ ?_⟩
  have htrue : P (E ∩ {ω | ψ ω = true}) = P E * ENNReal.ofReal (p : ℝ) := by
    have hmKZ : mK ⊔ MeasurableSpace.comap Z inferInstance ≤ m0 := sup_le hmK hZ.comap_le
    let E' : Set Ω := E ∩ {ω | Z ω = true}
    have hZ_true_mKZ : MeasurableSet[mK ⊔ MeasurableSpace.comap Z inferInstance]
        {ω | Z ω = true} :=
      le_sup_right (a := mK) _ ⟨{true}, measurableSet_singleton true, rfl⟩
    have hE'_mKZ : MeasurableSet[mK ⊔ MeasurableSpace.comap Z inferInstance] E' :=
      (le_sup_left (b := MeasurableSpace.comap Z inferInstance) _ hE).inter hZ_true_mKZ
    let θI : Ω → unitInterval := fun ω ↦
      ⟨quantileThinThreshold mK P Z (p : ℝ) ω, quantileThinThreshold_mem_Icc mK P Z (p : ℝ) ω⟩
    have hθI_mK : Measurable[mK] θI := hθ_mK.subtype_mk
    have hθI_mKZ : Measurable[mK ⊔ MeasurableSpace.comap Z inferInstance] θI :=
      hθI_mK.mono le_sup_left le_rfl
    have hθI_0 : Measurable θI := hθI_mK.mono hmK le_rfl
    have hprod := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep hmKZ hθI_mKZ hW
      hind hE'_mKZ
    have hev_eq : E ∩ {ω | ψ ω = true} = E' ∩ {ω | (W ω : ℝ) < (θI ω : ℝ)} := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, ψ, E', θI, Bool.and_eq_true,
        decide_eq_true_eq]
      tauto
    let S_lt : Set (unitInterval × unitInterval) := {z | (z.2 : ℝ) < (z.1 : ℝ)}
    have hS_lt_meas : MeasurableSet S_lt :=
      measurableSet_lt (measurable_subtypeVal.comp measurable_snd)
        (measurable_subtypeVal.comp measurable_fst)
    have hmap_eval : P (E' ∩ {ω | (W ω : ℝ) < (θI ω : ℝ)}) =
        ((P.restrict E').map (fun ω ↦ (θI ω, W ω))) S_lt := by
      rw [Measure.map_apply (hθI_0.prodMk hW) hS_lt_meas, Measure.restrict_apply, Set.inter_comm]
      · rfl
      · exact hS_lt_meas.preimage (hθI_0.prodMk hW)
    rw [hev_eq, hmap_eval, hprod, hW_law, Measure.prod_apply hS_lt_meas]
    have hslice : ∀ x : unitInterval,
        (volume : Measure unitInterval) (Prod.mk x ⁻¹' S_lt) = ENNReal.ofReal (x : ℝ) := by
      intro x
      have hpre : Prod.mk x ⁻¹' S_lt = Set.Iio x := rfl
      rw [hpre, unitInterval.volume_Iio]
    simp_rw [hslice]
    rw [lintegral_map (f := fun x : unitInterval ↦ ENNReal.ofReal (x : ℝ))
      (ENNReal.measurable_ofReal.comp measurable_subtypeVal) hθI_0]
    let q := P[{ω | Z ω = true}.indicator (1 : Ω → ℝ) | mK]
    have hq_le1 : q ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      refine condExp_le_nonneg_const zero_le_one (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : Z ω = true <;> simp [hω]
    have hθq_ae : (fun ω ↦ (θI ω : ℝ) * q ω) =ᵐ[P] fun _ ↦ (p : ℝ) := by
      filter_upwards [hq_ge, hq_le1] with ω hqp _
      change quantileThinThreshold mK P Z (p : ℝ) ω * q ω = (p : ℝ)
      unfold quantileThinThreshold
      rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
      · rw [← hp_zero]; simp
      · have hq_pos : 0 < q ω := hp_pos.trans_le hqp
        have hdiv_le1 : (p : ℝ) / q ω ≤ 1 := (div_le_one hq_pos).mpr hqp
        have hdiv_nn : 0 ≤ (p : ℝ) / q ω := div_nonneg hp0 hq_pos.le
        rw [max_eq_right hdiv_nn, min_eq_right hdiv_le1, div_mul_cancel₀ _ hq_pos.ne']
    have hθ_int : Integrable (fun ω ↦ (θI ω : ℝ)) P :=
      Integrable.of_mem_Icc 0 1 (measurable_subtypeVal.comp hθI_0).aemeasurable
        (Eventually.of_forall fun ω ↦ (θI ω).property)
    rw [← ofReal_integral_eq_lintegral_ofReal hθ_int.integrableOn
      (Eventually.of_forall fun ω ↦ (θI ω).property.1)]
    have hset_int : ∫ ω in E', (θI ω : ℝ) ∂P =
        ∫ ω in E, (θI ω : ℝ) * {ω' | Z ω' = true}.indicator (1 : Ω → ℝ) ω ∂P := by
      have heq_ind : ∀ ω, (θI ω : ℝ) * {ω' | Z ω' = true}.indicator (1 : Ω → ℝ) ω =
          ({ω' | Z ω' = true}.indicator fun ω ↦ (θI ω : ℝ)) ω := by
        intro ω; by_cases hω : Z ω = true <;> simp [hω]
      simp_rw [heq_ind]
      have hZ_true_meas : MeasurableSet {ω' | Z ω' = true} :=
        (measurableSet_singleton true).preimage hZ
      rw [setIntegral_indicator hZ_true_meas]
    have hprod_int : Integrable (fun ω ↦ (θI ω : ℝ) *
        {ω' | Z ω' = true}.indicator (1 : Ω → ℝ) ω) P := by
      refine Integrable.of_mem_Icc 0 1
        ((measurable_subtypeVal.comp hθI_0).mul
          (measurable_const.indicator ((measurableSet_singleton true).preimage hZ))).aemeasurable
        (Eventually.of_forall fun ω ↦ ⟨?_, ?_⟩)
      · exact mul_nonneg (θI ω).property.1 (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      · by_cases hω : Z ω = true <;> simp [hω, (θI ω).property.2]
    have hpul : P[fun ω ↦ (θI ω : ℝ) * {ω' | Z ω' = true}.indicator (1 : Ω → ℝ) ω | mK] =ᵐ[P]
        fun ω ↦ (θI ω : ℝ) * q ω :=
      condExp_mul_of_aestronglyMeasurable_left
        (measurable_subtypeVal.comp hθI_mK).stronglyMeasurable.aestronglyMeasurable
        hprod_int (integrable_indicator_one ((measurableSet_singleton true).preimage hZ))
    have hint_p : ∫ ω in E', (θI ω : ℝ) ∂P = (p : ℝ) * P.real E := by
      rw [hset_int, ← setIntegral_condExp hmK hprod_int hE,
        setIntegral_congr_ae (hmK _ hE) ((hpul.trans hθq_ae).mono fun _ h _ ↦ h),
        setIntegral_const, smul_eq_mul, mul_comm]
    rw [hint_p, ENNReal.ofReal_mul hp0, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P E), mul_comm]
  cases b with
  | true => simpa using htrue
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hE0 : MeasurableSet E := hmK _ hE
    have hpart : E = (E ∩ {ω | ψ ω = true}) ∪ (E ∩ {ω | ψ ω = false}) := by
      ext ω; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      cases ψ ω <;> simp
    have hdisj : Disjoint (E ∩ {ω | ψ ω = true}) (E ∩ {ω | ψ ω = false}) := by
      rw [Set.disjoint_left]
      rintro ω ⟨_, h1⟩ ⟨_, h2⟩
      change ψ ω = true at h1
      change ψ ω = false at h2
      rw [h1] at h2
      exact Bool.false_ne_true h2.symm
    have hm_false : MeasurableSet (E ∩ {ω | ψ ω = false}) :=
      hE0.inter ((measurableSet_singleton false).preimage hψ_meas0)
    have hsum : P E = P (E ∩ {ω | ψ ω = true}) + P (E ∩ {ω | ψ ω = false}) := by
      conv_lhs => rw [hpart]
      exact measure_union hdisj hm_false
    have h1 : ENNReal.ofReal (p : ℝ) + ENNReal.ofReal (1 - (p : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    have hrhs_sum : P (E ∩ {ω | ψ ω = true}) + P E * ENNReal.ofReal (1 - (p : ℝ)) = P E := by
      rw [htrue, ← mul_add, h1, mul_one]
    exact (ENNReal.add_right_inj (measure_ne_top P _)).mp (hsum.symm.trans hrhs_sum.symm)

/-- Bernoulli pre-thinning factor used in Step 1 of Liggett–Schonmann–Stacey domination:
`lssPreThinFactor enc U p v ω` is `true` iff `(U (2 * enc v) ω : ℝ) < 1 - (1 - max p (1 / 2)) / 2`.
-/
noncomputable def lssPreThinFactor {V Ω : Type*} (enc : V → ℕ) (U : ℕ → Ω → unitInterval)
    (p : ℝ) (v : V) (ω : Ω) : Bool :=
  @decide ((U (2 * enc v) ω : ℝ) < 1 - (1 - max p (1 / 2)) / 2) (Classical.dec _)

/-- Pre-thinned field `Z = α && Y` used in Step 1 of Liggett–Schonmann–Stacey domination. -/
noncomputable def lssPreThinField {V Ω : Type*} (enc : V → ℕ) (Y : V → Ω → Bool)
    (U : ℕ → Ω → unitInterval) (p : ℝ) (v : V) (ω : Ω) : Bool :=
  lssPreThinFactor enc U p v ω && Y v ω

/-- Division-free pre-thinning cylinder lower bound for conditional Liggett–Schonmann–Stacey
domination: under conditional failure bound `lssThreshold Δ p`, `Z := lssPreThinField enc Y U p`
satisfies `p • P[1_{Z|_S = η} | mG] ≤ᵐ[P] P[1_{Z_v = true, Z|_S = η} | mG]` for `v ∉ S`. -/
theorem lssPreThin_openLower {V Ω : Type*} {mG : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hmG : mG ≤ m0) {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ Δ)
    {Y : V → Ω → Bool} (hY : IsCondGraphDependent G mG Y P)
    (p : unitInterval) (hp : (p : ℝ) < 1)
    (hmarg : ∀ v : V,
      P[Set.indicator {ω | Y v ω = false} (1 : Ω → ℝ) | mG] ≤ᵐ[P]
        fun _ ↦ lssThreshold Δ (p : ℝ))
    {U : ℕ → Ω → unitInterval} (hU_meas : ∀ n : ℕ, Measurable (U n))
    (hU_indep : iIndepFun U P) (hU_law : ∀ n : ℕ, P.map (U n) = volume)
    (hU_ext : Indep (mG ⊔ ⨆ v : V, MeasurableSpace.comap (Y v) inferInstance)
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance) P)
    {enc : V → ℕ} (henc_inj : Function.Injective enc) :
    (∀ v : V,
      MeasurableSpace.comap (lssPreThinFactor enc U (p : ℝ) v) inferInstance ≤
        MeasurableSpace.comap (U (2 * enc v)) inferInstance) ∧
      (∀ v : V, Measurable (lssPreThinField enc Y U (p : ℝ) v)) ∧
      (∀ (v : V) (ω : Ω), lssPreThinField enc Y U (p : ℝ) v ω ≤ Y v ω) ∧
      (∀ (S : Finset V) (η : S → Bool) (v : V), v ∉ S →
        (p : ℝ) • P[Set.indicator (boolCylEvent (lssPreThinField enc Y U (p : ℝ)) S η)
          (1 : Ω → ℝ) | mG] ≤ᵐ[P]
          P[Set.indicator ({ω | lssPreThinField enc Y U (p : ℝ) v ω = true} ∩
            boolCylEvent (lssPreThinField enc Y U (p : ℝ)) S η) (1 : Ω → ℝ) | mG]) := by
  classical
  let mY : Unit → MeasurableSpace Ω := fun _ ↦ ⨆ w : V, MeasurableSpace.comap (Y w) inferInstance
  have hmY0 : mY () ≤ m0 := iSup_le fun w ↦ (hY.1 w).comap_le
  have hmGY0 : mG ⊔ mY () ≤ m0 := sup_le hmG hmY0
  let U₁ : ℕ → Ω → unitInterval := fun n ↦ U (2 * n)
  have hU₁_meas : ∀ n, Measurable (U₁ n) := fun n ↦ hU_meas (2 * n)
  have hU₁_law : ∀ n, P.map (U₁ n) = volume := fun n ↦ hU_law (2 * n)
  have hind_U_blocks : ∀ {A B : Set ℕ}, Disjoint A B →
      Indep (TauCeti.Probability.blockSigma U A)
        ((mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U B) P := by
    intro A B hAB
    have hAB_ind : Indep (TauCeti.Probability.blockSigma U B)
        (TauCeti.Probability.blockSigma U A) P :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hU_indep hU_meas hAB.symm
    have hGY_AB : Indep (mG ⊔ mY ())
        (TauCeti.Probability.blockSigma U B ⊔ TauCeti.Probability.blockSigma U A) P := by
      refine indep_of_indep_of_le_right hU_ext (sup_le ?_ ?_) <;>
        exact TauCeti.Probability.blockSigma_le_iff.mpr fun n _ ↦
          Measurable.of_comap_le (le_iSup (fun k ↦ MeasurableSpace.comap (U k) inferInstance) n)
    have hB_le : TauCeti.Probability.blockSigma U B ≤ m0 :=
      TauCeti.Probability.blockSigma_le B fun n _ ↦ hU_meas n
    have hA_le : TauCeti.Probability.blockSigma U A ≤ m0 :=
      TauCeti.Probability.blockSigma_le A fun n _ ↦ hU_meas n
    have hsup := Indep.sup_left hAB_ind hGY_AB hB_le hmGY0 hA_le
    rw [sup_comm] at hsup
    exact hsup.symm
  let p' : ℝ := max (p : ℝ) (1 / 2)
  let γ' : ℝ := 1 - p'
  let r : ℝ := γ' / 2
  let δ : ℝ := lssThreshold Δ (p : ℝ)
  have hp'_ge_half : 1 / 2 ≤ p' := le_max_right _ _
  have hp'_lt_one : p' < 1 := max_lt hp (by norm_num)
  have hp_le_p' : (p : ℝ) ≤ p' := le_max_left _ _
  have hγ'_pos : 0 < γ' := by dsimp [γ']; linarith
  have hγ'_le_half : γ' ≤ 1 / 2 := by dsimp [γ']; linarith
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_le_one : r ≤ 1 := by dsimp [r]; linarith
  have h1mr_nn : 0 ≤ 1 - r := by linarith
  have h1mr_le1 : 1 - r ≤ 1 := by linarith
  have hr_le_one_sub_γ' : r ≤ 1 - γ' := by dsimp [r, γ']; linarith
  have hδ_eq : δ = (γ' / 2) * r ^ Δ := by
    dsimp [δ, r, γ', p']; rw [pow_succ']
  let α : V → Ω → Bool := fun v ω ↦
    @decide ((U₁ (enc v) ω : ℝ) < 1 - r) (Classical.dec _)
  let Z : V → Ω → Bool := fun v ω ↦ α v ω && Y v ω
  have hα_comap_le : ∀ v : V,
      MeasurableSpace.comap (α v) inferInstance ≤
        MeasurableSpace.comap (U (2 * enc v)) inferInstance := by
    intro v
    have hm : Measurable[MeasurableSpace.comap (U (2 * enc v)) inferInstance] (α v) := by
      refine @measurable_to_bool Ω (MeasurableSpace.comap (U (2 * enc v)) inferInstance) _ ?_
      let tI : unitInterval := ⟨1 - r, h1mr_nn, h1mr_le1⟩
      have hpre : α v ⁻¹' {true} = U (2 * enc v) ⁻¹' Set.Iio tI := by
        ext ω; change decide ((U₁ (enc v) ω : ℝ) < 1 - r) = true ↔ (U (2 * enc v) ω : ℝ) < 1 - r
        simp [U₁]
      rw [hpre]
      exact ⟨Set.Iio tI, measurableSet_Iio, rfl⟩
    exact hm.comap_le
  have hα_meas : ∀ v : V, Measurable (α v) :=
    fun v ↦ Measurable.of_comap_le ((hα_comap_le v).trans (hU_meas (2 * enc v)).comap_le)
  have hZ_meas : ∀ v : V, Measurable (Z v) :=
    fun v ↦ (measurable_of_countable fun q : Bool × Bool ↦ q.1 && q.2).comp
      ((hα_meas v).prodMk (hY.1 v))
  have hZ_le_Y : ∀ v ω, Z v ω ≤ Y v ω := by
    intro v ω; simp only [Z]; cases α v ω <;> cases Y v ω <;> simp
  have hα_true_prob : ∀ v : V, P.real {ω | α v ω = true} = 1 - r := by
    intro v
    have heq : {ω | α v ω = true} = {ω | (U₁ (enc v) ω : ℝ) < 1 - r} := by ext ω; simp [α]
    rw [heq]
    exact uniform_real_lt (hU₁_meas (enc v)) (hU₁_law (enc v)) h1mr_nn h1mr_le1
  have hα_false_prob : ∀ v : V, P.real {ω | α v ω = false} = r := by
    intro v
    have heq : {ω | α v ω = false} = {ω | ¬ (U₁ (enc v) ω : ℝ) < 1 - r} := by ext ω; simp [α]
    rw [heq, uniform_real_not_lt (hU₁_meas (enc v)) (hU₁_law (enc v)) h1mr_nn h1mr_le1]
    ring
  have hind_α_blocks : ∀ {A B : Set V}, Disjoint A B →
      Indep (TauCeti.Probability.blockSigma α A)
        ((mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma α B) P := by
    intro A B hAB
    let imgEven : Set V → Set ℕ := fun T ↦ (fun u : V ↦ 2 * enc u) '' T
    have hinj_even : Function.Injective (fun u : V ↦ 2 * enc u) :=
      fun u₁ u₂ h ↦ henc_inj (Nat.mul_left_cancel (by norm_num) h)
    have hdisj_nat : Disjoint (imgEven A) (imgEven B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
      exact Set.disjoint_left.mp hAB ha (hinj_even heq ▸ hb)
    have hle_block : ∀ T : Set V,
        TauCeti.Probability.blockSigma α T ≤ TauCeti.Probability.blockSigma U (imgEven T) :=
      fun T ↦ TauCeti.Probability.blockSigma_le_iff.mpr fun u hu ↦
        Measurable.of_comap_le ((hα_comap_le u).trans
          ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := U) (S := imgEven T)
          (i := 2 * enc u) ⟨u, hu, rfl⟩).comap_le))
    exact indep_of_indep_of_le (hind_U_blocks hdisj_nat) (hle_block A)
      (sup_le_sup_left (hle_block B) _)
  have hZ_meas_GYα : ∀ {B : Set V} {u : V}, u ∈ B →
      Measurable[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma α B] (Z u) := by
    intro B u hu
    have hαu : Measurable[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma α B] (α u) :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := α) hu).mono le_sup_right le_rfl
    have hYu : Measurable[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma α B] (Y u) :=
      (@Measurable.of_comap_le Ω Bool (MeasurableSpace.comap (Y u) inferInstance) _ (Y u)
        le_rfl).mono ((le_iSup (fun w ↦ MeasurableSpace.comap (Y w) inferInstance) u).trans
        (le_sup_right.trans le_sup_left)) le_rfl
    exact (measurable_of_countable fun q : Bool × Bool ↦ q.1 && q.2).comp (hαu.prodMk hYu)
  have hmGYα_le : ∀ B : Set V, (mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma α B ≤ m0 :=
    fun B ↦ sup_le hmGY0 (TauCeti.Probability.blockSigma_le B fun u _ ↦ hα_meas u)
  have hα_all_false_prob : ∀ A : Finset V,
      P.real (⋂ a ∈ A, {ω | α a ω = false}) = r ^ A.card := by
    intro A
    induction A using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      have hbi : (⋂ x ∈ Finset.cons a s has, {ω | α x ω = false}) =
          {ω | α a ω = false} ∩ ⋂ u ∈ s, {ω | α u ω = false} := by
        ext ω; simp
      rw [hbi, Finset.card_cons, pow_succ']
      have hind_as := hind_α_blocks (A := ({a} : Set V)) (B := (s : Set V))
        (Set.disjoint_singleton_left.mpr has)
      have hm1 : MeasurableSet[TauCeti.Probability.blockSigma α ({a} : Set V)]
          {ω | α a ω = false} :=
        (measurableSet_singleton false).preimage
          (TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton a))
      have hm2 : MeasurableSet[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma α (s : Set V)]
          (⋂ u ∈ s, {ω | α u ω = false}) := by
        have hm_sub : MeasurableSet[TauCeti.Probability.blockSigma α (s : Set V)]
            (⋂ u ∈ s, {ω | α u ω = false}) :=
          @Finset.measurableSet_biInter Ω V (TauCeti.Probability.blockSigma α (s : Set V)) _
            s fun u hu ↦ (measurableSet_singleton false).preimage
              (TauCeti.Probability.measurable_blockSigma_of_mem hu)
        exact le_sup_right (a := mG ⊔ mY ())
          (b := TauCeti.Probability.blockSigma α (s : Set V)) _ hm_sub
      have hmul : P ({ω | α a ω = false} ∩ ⋂ u ∈ s, {ω | α u ω = false}) =
          P {ω | α a ω = false} * P (⋂ u ∈ s, {ω | α u ω = false}) :=
        (Indep_iff _ _ P).mp hind_as _ _ hm1 hm2
      rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hα_false_prob a, ih]
  have hStep1 : ∀ (n : ℕ) (S : Finset V), S.card = n → ∀ (η : S → Bool) (v : V), v ∉ S →
      P[Set.indicator ({ω | Z v ω = false} ∩ boolCylEvent Z S η) (1 : Ω → ℝ) | mG] ≤ᵐ[P]
        γ' • P[Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) | mG] := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hScard η v hvS
      let Ev_α0 : Set Ω := {ω | α v ω = false} ∩ boolCylEvent Z S η
      let Ev_α1 : Set Ω := ({ω | α v ω = true} ∩ {ω | Y v ω = false}) ∩ boolCylEvent Z S η
      have hsplit_ind : Set.indicator ({ω | Z v ω = false} ∩ boolCylEvent Z S η) (1 : Ω → ℝ) =
          Set.indicator Ev_α0 (1 : Ω → ℝ) + Set.indicator Ev_α1 (1 : Ω → ℝ) := by
        ext ω
        by_cases hC : ω ∈ boolCylEvent Z S η
        · by_cases hαv : α v ω = true <;> by_cases hYv : Y v ω = true <;>
            simp [Ev_α0, Ev_α1, Z, hC, hαv, hYv]
        · simp [Ev_α0, Ev_α1, hC]
      have hm_ZS : MeasurableSet (boolCylEvent Z S η) :=
        measurableSet_boolCylEvent S (fun u _ ↦ hZ_meas u) η
      have hm_Ev0 : MeasurableSet Ev_α0 :=
        ((measurableSet_singleton false).preimage (hα_meas v)).inter hm_ZS
      have hm_Ev1 : MeasurableSet Ev_α1 :=
        (((measurableSet_singleton true).preimage (hα_meas v)).inter
          ((measurableSet_singleton false).preimage (hY.1 v))).inter hm_ZS
      have hPart1a : P[Set.indicator Ev_α0 (1 : Ω → ℝ) | mG] =ᵐ[P]
          (γ' / 2) • P[Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) | mG] := by
        have hind_vS := hind_α_blocks (A := ({v} : Set V)) (B := (S : Set V))
          (Set.disjoint_singleton_left.mpr hvS)
        have hmA : MeasurableSet[TauCeti.Probability.blockSigma α ({v} : Set V)]
            {ω | α v ω = false} :=
          (measurableSet_singleton false).preimage
            (TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton v))
        have hmB : MeasurableSet[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma α (S : Set V)]
            (boolCylEvent Z S η) :=
          measurableSet_boolCylEvent S (fun u hu ↦ hZ_meas_GYα hu) η
        have hce := condExp_indicator_inter_indep_left (le_sup_left.trans le_sup_left)
          (hmGYα_le (S : Set V))
          (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hα_meas u)
          hind_vS hmA hmB
        rw [hα_false_prob v] at hce
        exact hce
      let S₁ : Finset V := S.filter fun u ↦ G.Adj v u
      let S₀ : Finset V := S.filter fun u ↦ ¬G.Adj v u
      have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ S
      have hS₀_sub : S₀ ⊆ S := Finset.filter_subset _ S
      let η₀ : S₀ → Bool := fun u ↦ η ⟨u.val, hS₀_sub u.property⟩
      have hS₁_card_le : S₁.card ≤ Δ := by
        have hsub_nbhd : (S₁ : Set V) ⊆ G.neighborSet v :=
          fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
        have hnc := Set.ncard_le_ncard hsub_nbhd (hdeg v).1
        rw [Set.ncard_coe_finset] at hnc
        exact hnc.trans (hdeg v).2
      have hv_not_S₀ : v ∉ S₀ := fun hv0 ↦ hvS (hS₀_sub hv0)
      have hadj_S₀ : ∀ u ∈ S₀, ¬G.Adj v u := fun u hu ↦ (Finset.mem_filter.mp hu).2
      have hNum_le_S₀ : P[Set.indicator Ev_α1 (1 : Ω → ℝ) | mG] ≤ᵐ[P]
          δ • P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] := by
        let F_top : Set Ω :=
          {ω | α v ω = true} ∩ ({ω | Y v ω = false} ∩ boolCylEvent Z S₀ η₀)
        have hm_ZS₀ : MeasurableSet (boolCylEvent Z S₀ η₀) :=
          measurableSet_boolCylEvent S₀ (fun u _ ↦ hZ_meas u) η₀
        have hm_Ftop : MeasurableSet F_top :=
          ((measurableSet_singleton true).preimage (hα_meas v)).inter
            (((measurableSet_singleton false).preimage (hY.1 v)).inter hm_ZS₀)
        have hle_pt : Set.indicator Ev_α1 (1 : Ω → ℝ) ≤ Set.indicator F_top (1 : Ω → ℝ) := by
          intro ω
          refine Set.indicator_le_indicator_of_subset ?_ (fun _ ↦ zero_le_one) ω
          rintro ω' ⟨⟨hαv, hYv⟩, hZS⟩
          exact ⟨hαv, hYv, fun u ↦ hZS ⟨u.val, hS₀_sub u.property⟩⟩
        have hmono1 : P[Set.indicator Ev_α1 (1 : Ω → ℝ) | mG] ≤ᵐ[P]
            P[Set.indicator F_top (1 : Ω → ℝ) | mG] :=
          condExp_mono (integrable_indicator_one hm_Ev1) (integrable_indicator_one hm_Ftop)
            (Eventually.of_forall hle_pt)
        have hind_vS₀ := hind_α_blocks (A := ({v} : Set V)) (B := (S₀ : Set V))
          (Set.disjoint_singleton_left.mpr hv_not_S₀)
        have hmA_v : MeasurableSet[TauCeti.Probability.blockSigma α ({v} : Set V)]
            {ω | α v ω = true} :=
          (measurableSet_singleton true).preimage
            (TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton v))
        have hmB_S₀ : MeasurableSet[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma α (S₀ : Set V)]
            ({ω | Y v ω = false} ∩ boolCylEvent Z S₀ η₀) := by
          have hmYv : MeasurableSet[mG ⊔ mY ()] {ω | Y v ω = false} :=
            le_sup_right (a := mG) _ (le_iSup (fun w ↦ MeasurableSpace.comap (Y w) inferInstance)
              v _ ⟨{false}, measurableSet_singleton false, rfl⟩)
          exact (le_sup_left (b := TauCeti.Probability.blockSigma α (S₀ : Set V)) _ hmYv).inter
            (measurableSet_boolCylEvent S₀ (fun u hu ↦ hZ_meas_GYα hu) η₀)
        have hpul_v := condExp_indicator_inter_indep_left (le_sup_left.trans le_sup_left)
          (hmGYα_le (S₀ : Set V))
          (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hα_meas u)
          hind_vS₀ hmA_v hmB_S₀
        rw [hα_true_prob v] at hpul_v
        let A_α : (S₀ → Bool) → Set Ω := fun ξ ↦
          {ω | ∀ u : S₀, (α u.val ω && ξ u) = η₀ u}
        have hm_Aα : ∀ ξ : S₀ → Bool,
            MeasurableSet[TauCeti.Probability.blockSigma α (S₀ : Set V)] (A_α ξ) := by
          intro ξ
          have heq : A_α ξ = ⋂ u ∈ S₀.attach, {ω | (α u.val ω && ξ u) = η₀ u} := by
            ext ω; simp [A_α]
          rw [heq]
          exact @Finset.measurableSet_biInter Ω S₀
            (TauCeti.Probability.blockSigma α (S₀ : Set V)) _ S₀.attach fun u _ ↦
            (measurableSet_singleton (η₀ u)).preimage
              ((measurable_of_countable fun b : Bool ↦ b && ξ u).comp
                (TauCeti.Probability.measurable_blockSigma_of_mem u.property))
        have hm_Aα0 : ∀ ξ, MeasurableSet (A_α ξ) :=
          fun ξ ↦ TauCeti.Probability.blockSigma_le (S₀ : Set V) (fun u _ ↦ hα_meas u) _ (hm_Aα ξ)
        have hm_Yξ_GY : ∀ ξ : S₀ → Bool, MeasurableSet[mG ⊔ mY ()] (boolCylEvent Y S₀ ξ) := by
          intro ξ
          refine measurableSet_boolCylEvent S₀ (fun u _ ↦ ?_) ξ
          exact (@Measurable.of_comap_le Ω Bool (MeasurableSpace.comap (Y u) inferInstance) _
            (Y u) le_rfl).mono
            ((le_iSup (fun w ↦ MeasurableSpace.comap (Y w) inferInstance) u).trans le_sup_right)
            le_rfl
        have hm_Yξ0 : ∀ ξ, MeasurableSet (boolCylEvent Y S₀ ξ) :=
          fun ξ ↦ hmGY0 _ (hm_Yξ_GY ξ)
        have hind_S₀_GY : Indep (TauCeti.Probability.blockSigma α (S₀ : Set V)) (mG ⊔ mY ()) P := by
          simpa using hind_α_blocks (A := (S₀ : Set V)) (B := (∅ : Set V)) disjoint_bot_right
        have hdecomp_ZS₀ : Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) =
            ∑ ξ : S₀ → Bool, Set.indicator (A_α ξ ∩ boolCylEvent Y S₀ ξ) (1 : Ω → ℝ) := by
          ext ω
          rw [Finset.sum_apply]
          let ξ_ω : S₀ → Bool := fun u ↦ Y u.val ω
          have huniq : ∀ ξ : S₀ → Bool, ξ ≠ ξ_ω → ω ∉ A_α ξ ∩ boolCylEvent Y S₀ ξ := by
            rintro ξ hne ⟨_, hYξ⟩
            exact hne (funext fun u ↦ (hYξ u).symm)
          rw [Finset.sum_eq_single ξ_ω
            (fun ξ _ hne ↦ Set.indicator_of_notMem (huniq ξ hne) _)
            (fun habs ↦ (habs (Finset.mem_univ _)).elim)]
          by_cases hω : ω ∈ boolCylEvent Z S₀ η₀
          · have hmem : ω ∈ A_α ξ_ω ∩ boolCylEvent Y S₀ ξ_ω :=
              ⟨fun u ↦ hω u, fun _ ↦ rfl⟩
            simp [hω, hmem]
          · have hnmem : ω ∉ A_α ξ_ω ∩ boolCylEvent Y S₀ ξ_ω :=
              fun ⟨hA, _⟩ ↦ hω fun u ↦ hA u
            simp [hω, hnmem]
        have hdecomp_YvZS₀ :
            Set.indicator ({ω | Y v ω = false} ∩ boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) =
            ∑ ξ : S₀ → Bool,
              Set.indicator (A_α ξ ∩ ({ω | Y v ω = false} ∩ boolCylEvent Y S₀ ξ)) (1 : Ω → ℝ) := by
          ext ω
          rw [Finset.sum_apply]
          by_cases hYv : Y v ω = false
          · have h1 : Set.indicator ({ω' | Y v ω' = false} ∩ boolCylEvent Z S₀ η₀)
                (1 : Ω → ℝ) ω = Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) ω := by
              by_cases hZω : ω ∈ boolCylEvent Z S₀ η₀ <;> simp [hYv, hZω]
            rw [h1, hdecomp_ZS₀, Finset.sum_apply]
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            by_cases hmem : ω ∈ A_α ξ ∩ boolCylEvent Y S₀ ξ
            · rcases hmem with ⟨h1', h2'⟩; simp [h1', h2', hYv]
            · have hn : ω ∉ A_α ξ ∩ ({ω' | Y v ω' = false} ∩ boolCylEvent Y S₀ ξ) :=
                fun ⟨h1', _, h2'⟩ ↦ hmem ⟨h1', h2'⟩
              simp [hmem, hn]
          · simp [hYv]
        have hterm_le : ∀ ξ : S₀ → Bool,
            P[Set.indicator (A_α ξ ∩ ({ω | Y v ω = false} ∩ boolCylEvent Y S₀ ξ))
                (1 : Ω → ℝ) | mG] ≤ᵐ[P]
              δ • P[Set.indicator (A_α ξ ∩ boolCylEvent Y S₀ ξ) (1 : Ω → ℝ) | mG] := by
          intro ξ
          have hmYv_GY : MeasurableSet[mG ⊔ mY ()] {ω | Y v ω = false} :=
            le_sup_right (a := mG) _ (le_iSup (fun w ↦ MeasurableSpace.comap (Y w) inferInstance)
              v _ ⟨{false}, measurableSet_singleton false, rfl⟩)
          have hce1 := condExp_indicator_inter_indep_left le_sup_left hmGY0
            (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hα_meas u)
            hind_S₀_GY (hm_Aα ξ) (hmYv_GY.inter (hm_Yξ_GY ξ))
          have hce2 := condExp_indicator_inter_indep_left le_sup_left hmGY0
            (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hα_meas u)
            hind_S₀_GY (hm_Aα ξ) (hm_Yξ_GY ξ)
          have hY_cond := hY.2 v S₀ hv_not_S₀ hadj_S₀ ξ
          have hY_marg := hmarg v
          have hY_S₀_nn : 0 ≤ᵐ[P] P[Set.indicator (boolCylEvent Y S₀ ξ) (1 : Ω → ℝ) | mG] :=
            condExp_nonneg (Eventually.of_forall fun ω ↦
              Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
          have hA_nn : 0 ≤ P.real (A_α ξ) := measureReal_nonneg
          filter_upwards [hce1, hce2, hY_cond, hY_marg, hY_S₀_nn,
            condExp_smul δ (Set.indicator (A_α ξ ∩ boolCylEvent Y S₀ ξ) (1 : Ω → ℝ)) mG] with
            ω h1 h2 hcond hmg hnn _
          rw [h1, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, h2, Pi.smul_apply,
            smul_eq_mul]
          have hcond' : P[Set.indicator ({ω' | Y v ω' = false} ∩ boolCylEvent Y S₀ ξ)
              (1 : Ω → ℝ) | mG] ω =
              P[Set.indicator {ω' | Y v ω' = false} (1 : Ω → ℝ) | mG] ω *
                P[Set.indicator (boolCylEvent Y S₀ ξ) (1 : Ω → ℝ) | mG] ω := hcond
          rw [hcond']
          have hle_mul : P[Set.indicator {ω' | Y v ω' = false} (1 : Ω → ℝ) | mG] ω *
              P[Set.indicator (boolCylEvent Y S₀ ξ) (1 : Ω → ℝ) | mG] ω ≤
              δ * P[Set.indicator (boolCylEvent Y S₀ ξ) (1 : Ω → ℝ) | mG] ω :=
            mul_le_mul_of_nonneg_right hmg hnn
          nlinarith
        have hsum_L := condExp_finsetSum (s := (Finset.univ : Finset (S₀ → Bool)))
          (f := fun ξ ↦ Set.indicator (A_α ξ ∩ ({ω | Y v ω = false} ∩ boolCylEvent Y S₀ ξ))
            (1 : Ω → ℝ))
          (fun ξ _ ↦ integrable_indicator_one (P := P) ((hm_Aα0 ξ).inter
            (((measurableSet_singleton false).preimage (hY.1 v)).inter (hm_Yξ0 ξ)))) mG
        have hsum_R := condExp_finsetSum (s := (Finset.univ : Finset (S₀ → Bool)))
          (f := fun ξ ↦ Set.indicator (A_α ξ ∩ boolCylEvent Y S₀ ξ) (1 : Ω → ℝ))
          (fun ξ _ ↦ integrable_indicator_one (P := P) ((hm_Aα0 ξ).inter (hm_Yξ0 ξ))) mG
        have hall_ξ : ∀ᵐ ω ∂P, ∀ ξ : S₀ → Bool,
            P[Set.indicator (A_α ξ ∩ ({ω' | Y v ω' = false} ∩ boolCylEvent Y S₀ ξ))
                (1 : Ω → ℝ) | mG] ω ≤
              (δ • P[Set.indicator (A_α ξ ∩ boolCylEvent Y S₀ ξ) (1 : Ω → ℝ) | mG]) ω :=
          ae_all_iff.mpr hterm_le
        have hZS₀_nn : 0 ≤ᵐ[P] P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] :=
          condExp_nonneg (Eventually.of_forall fun ω ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        have hδ_nn : 0 ≤ δ := lssThreshold_nonneg Δ p.property.2
        refine hmono1.trans ?_
        filter_upwards [hpul_v,
          condExp_congr_ae (Eventually.of_forall (congrFun hdecomp_YvZS₀)),
          condExp_congr_ae (Eventually.of_forall (congrFun hdecomp_ZS₀)),
          hsum_L, hsum_R, hall_ξ, hZS₀_nn] with ω hpv hcL hcR hsL hsR hξ hZnn
        have hsum_ineq : P[Set.indicator ({ω' | Y v ω' = false} ∩ boolCylEvent Z S₀ η₀)
            (1 : Ω → ℝ) | mG] ω ≤
            δ * P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ω := by
          rw [hcL, hsL, hcR, hsR, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
          exact Finset.sum_le_sum fun ξ _ ↦ hξ ξ
        have h1mr_le_one : 1 - r ≤ 1 := h1mr_le1
        have h1mr_nn' : 0 ≤ 1 - r := h1mr_nn
        have hZnn' : 0 ≤ P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ω := hZnn
        have hprod1 : (1 - r) *
            P[Set.indicator ({ω' | Y v ω' = false} ∩ boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ω ≤
            (1 - r) * (δ * P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ω) :=
          mul_le_mul_of_nonneg_left hsum_ineq h1mr_nn'
        have hprod2 : (1 - r) * (δ * P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ω) ≤
            1 * (δ * P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ω) :=
          mul_le_mul_of_nonneg_right h1mr_le_one (mul_nonneg hδ_nn hZnn')
        rw [hpv, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
        linarith
      let A : Finset V := S₁.filter fun u ↦
        if hu : u ∈ S then η ⟨u, hu⟩ = false else false
      let B : Finset V := S₁.filter fun u ↦
        if hu : u ∈ S then η ⟨u, hu⟩ = true else false
      have hA_sub_S₁ : A ⊆ S₁ := Finset.filter_subset _ S₁
      have hB_sub_S₁ : B ⊆ S₁ := Finset.filter_subset _ S₁
      have hA_sub_S : A ⊆ S := hA_sub_S₁.trans hS₁_sub
      have hB_sub_S : B ⊆ S := hB_sub_S₁.trans hS₁_sub
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro u huA huB
        have h1 := (Finset.mem_filter.mp huA).2
        have h2 := (Finset.mem_filter.mp huB).2
        have huS : u ∈ S := hA_sub_S huA
        simp only [huS, ↓reduceDIte] at h1 h2
        rw [h1] at h2; exact Bool.false_ne_true h2
      have hAB_union : A ∪ B = S₁ := by
        ext u
        simp only [Finset.mem_union, A, B, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hu1 ↦ ?_⟩
        have huS : u ∈ S := hS₁_sub hu1
        cases hηu : η ⟨u, huS⟩
        · exact Or.inl ⟨hu1, by simp [huS, hηu]⟩
        · exact Or.inr ⟨hu1, by simp [huS, hηu]⟩
      have hAB_card_le : A.card + B.card ≤ Δ := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
        exact hS₁_card_le
      have hS₀_S₁_disj : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        intro u hu0 hu1
        exact (Finset.mem_filter.mp hu0).2 (Finset.mem_filter.mp hu1).2
      have hS₀_S₁_union : S₀ ∪ S₁ = S := by
        ext u
        simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter]
        by_cases hadj : G.Adj v u <;> simp [hadj]
      let T_B : Finset V := S₀ ∪ B
      have hTB_sub_S : T_B ⊆ S := Finset.union_subset hS₀_sub hB_sub_S
      let η_TB : T_B → Bool := fun u ↦ η ⟨u.val, hTB_sub_S u.property⟩
      have hA_TB_disj : Disjoint A T_B :=
        Finset.disjoint_union_right.mpr
          ⟨(hS₀_S₁_disj.mono_right hA_sub_S₁).symm, hAB_disj⟩
      have hA_TB_union : A ∪ T_B = S := by
        rw [← Finset.union_assoc, Finset.union_comm A S₀, Finset.union_assoc, hAB_union,
          hS₀_S₁_union]
      have hLowerA : (r ^ A.card) • P[Set.indicator (boolCylEvent Z T_B η_TB) (1 : Ω → ℝ) | mG]
          ≤ᵐ[P] P[Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) | mG] := by
        let E_A0 : Set Ω := (⋂ a ∈ A, {ω | α a ω = false}) ∩ boolCylEvent Z T_B η_TB
        have hm_A0 : MeasurableSet[TauCeti.Probability.blockSigma α (A : Set V)]
            (⋂ a ∈ A, {ω | α a ω = false}) :=
          @Finset.measurableSet_biInter Ω V (TauCeti.Probability.blockSigma α (A : Set V)) _
            A fun a ha ↦ (measurableSet_singleton false).preimage
              (TauCeti.Probability.measurable_blockSigma_of_mem ha)
        have hm_TB : MeasurableSet[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma α (T_B : Set V)]
            (boolCylEvent Z T_B η_TB) :=
          measurableSet_boolCylEvent T_B (fun u hu ↦ hZ_meas_GYα hu) η_TB
        have hind_ATB := hind_α_blocks (A := (A : Set V)) (B := (T_B : Set V))
          (Finset.disjoint_coe.mpr hA_TB_disj)
        have hce_A := condExp_indicator_inter_indep_left (le_sup_left.trans le_sup_left)
          (hmGYα_le (T_B : Set V))
          (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hα_meas u)
          hind_ATB hm_A0 hm_TB
        rw [hα_all_false_prob A] at hce_A
        have hsub_EA : E_A0 ⊆ boolCylEvent Z S η := by
          rintro ω ⟨hαA, hZTB⟩ ⟨u, huS⟩
          have hu_un : u ∈ A ∪ T_B := hA_TB_union.symm ▸ huS
          rcases Finset.mem_union.mp hu_un with huA | huTB
          · have hη_false : η ⟨u, huS⟩ = false := by
              have hflt := (Finset.mem_filter.mp huA).2
              simpa [huS] using hflt
            have hαu_false : α u ω = false := Set.mem_iInter₂.mp hαA u huA
            simp [Z, hαu_false, hη_false]
          · exact hZTB ⟨u, huTB⟩
        have hm_EA0 : MeasurableSet E_A0 :=
          (TauCeti.Probability.blockSigma_le _ (fun u _ ↦ hα_meas u) _ hm_A0).inter
            (measurableSet_boolCylEvent T_B (fun u _ ↦ hZ_meas u) η_TB)
        have hmono_A : P[Set.indicator E_A0 (1 : Ω → ℝ) | mG] ≤ᵐ[P]
            P[Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) | mG] :=
          condExp_mono (integrable_indicator_one hm_EA0) (integrable_indicator_one hm_ZS)
            (Eventually.of_forall fun ω ↦
              Set.indicator_le_indicator_of_subset hsub_EA (fun _ ↦ zero_le_one) ω)
        exact hce_A.symm.trans_le hmono_A
      have hLowerB : ∀ (B' : Finset V) (hB' : B' ⊆ B),
          ((1 - γ') ^ B'.card) • P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ≤ᵐ[P]
            P[Set.indicator (boolCylEvent Z (S₀ ∪ B')
              (fun u ↦ η ⟨u.val, Finset.union_subset hS₀_sub (hB'.trans hB_sub_S) u.property⟩))
              (1 : Ω → ℝ) | mG] := by
        intro B'
        induction B' using Finset.cons_induction with
        | empty =>
          intro _
          simp only [Finset.card_empty, pow_zero, one_smul]
          have heq_set : boolCylEvent Z S₀ η₀ =
              boolCylEvent Z (S₀ ∪ ∅)
                (fun u ↦ η ⟨u.val, Finset.union_subset hS₀_sub (Finset.empty_subset B |>.trans
                  hB_sub_S) u.property⟩) := by
            ext ω; simp [boolCylEvent, η₀]
          rw [heq_set]
        | cons b s hbs ihB =>
          intro hbsB
          have hbB : b ∈ B := hbsB (Finset.mem_cons_self b s)
          have hsB : s ⊆ B := (Finset.subset_cons hbs).trans hbsB
          have hbS : b ∈ S := hB_sub_S hbB
          have hηb : η ⟨b, hbS⟩ = true := by
            have hflt := (Finset.mem_filter.mp hbB).2
            simpa [hbS] using hflt
          let T_s : Finset V := S₀ ∪ s
          have hTs_sub_S : T_s ⊆ S := Finset.union_subset hS₀_sub (hsB.trans hB_sub_S)
          have hb_not_Ts : b ∉ T_s := by
            rw [Finset.mem_union, not_or]
            refine ⟨fun hb0 ↦ Finset.disjoint_left.mp hS₀_S₁_disj hb0 (hB_sub_S₁ hbB), hbs⟩
          have hTs_card_lt : T_s.card < n := by
            rw [← hScard]
            exact Finset.card_lt_card
              (Finset.ssubset_iff_of_subset hTs_sub_S |>.mpr ⟨b, hbS, hb_not_Ts⟩)
          let η_Ts : T_s → Bool := fun u ↦ η ⟨u.val, hTs_sub_S u.property⟩
          have h_ih_b := ih T_s.card hTs_card_lt T_s rfl η_Ts b hb_not_Ts
          let T_next : Finset V := S₀ ∪ Finset.cons b s hbs
          have hTnext_sub_S : T_next ⊆ S := Finset.union_subset hS₀_sub (hbsB.trans hB_sub_S)
          let η_next : T_next → Bool := fun u ↦ η ⟨u.val, hTnext_sub_S u.property⟩
          have hpart_ind : Set.indicator (boolCylEvent Z T_s η_Ts) (1 : Ω → ℝ) =
              Set.indicator ({ω | Z b ω = false} ∩ boolCylEvent Z T_s η_Ts) (1 : Ω → ℝ) +
                Set.indicator (boolCylEvent Z T_next η_next) (1 : Ω → ℝ) := by
            ext ω
            by_cases hTsω : ω ∈ boolCylEvent Z T_s η_Ts
            · cases hZb : Z b ω
              · have hn_next : ω ∉ boolCylEvent Z T_next η_next := by
                  intro hnext
                  have hbm : b ∈ T_next :=
                    Finset.mem_union_right _ (Finset.mem_cons_self b s)
                  have h := hnext ⟨b, hbm⟩
                  change Z b ω = η ⟨b, hTnext_sub_S hbm⟩ at h
                  rw [hZb, hηb] at h
                  exact Bool.false_ne_true h
                simp [hTsω, hZb, hn_next]
              · have h_next : ω ∈ boolCylEvent Z T_next η_next := by
                  rintro ⟨u, hu⟩
                  rcases Finset.mem_union.mp hu with hu0 | huc
                  · exact hTsω ⟨u, Finset.mem_union_left _ hu0⟩
                  · rcases Finset.mem_cons.mp huc with rfl | hus
                    · change Z u ω = η ⟨u, hTnext_sub_S hu⟩
                      rw [hZb, hηb]
                    · exact hTsω ⟨u, Finset.mem_union_right _ hus⟩
                simp [hTsω, hZb, h_next]
            · have hn_next : ω ∉ boolCylEvent Z T_next η_next := by
                intro hnext
                apply hTsω
                rintro ⟨u, hu⟩
                have hu' : u ∈ T_next := by
                  rcases Finset.mem_union.mp hu with hu0 | hus
                  · exact Finset.mem_union_left _ hu0
                  · exact Finset.mem_union_right _ (Finset.mem_cons_of_mem hus)
                exact hnext ⟨u, hu'⟩
              simp [hTsω, hn_next]
          have hm_Ts : MeasurableSet (boolCylEvent Z T_s η_Ts) :=
            measurableSet_boolCylEvent T_s (fun u _ ↦ hZ_meas u) η_Ts
          have hm_next : MeasurableSet (boolCylEvent Z T_next η_next) :=
            measurableSet_boolCylEvent T_next (fun u _ ↦ hZ_meas u) η_next
          have hm_bfalse : MeasurableSet ({ω | Z b ω = false} ∩ boolCylEvent Z T_s η_Ts) :=
            ((measurableSet_singleton false).preimage (hZ_meas b)).inter hm_Ts
          have hce_add : P[Set.indicator (boolCylEvent Z T_s η_Ts) (1 : Ω → ℝ) | mG] =ᵐ[P]
              P[Set.indicator ({ω | Z b ω = false} ∩ boolCylEvent Z T_s η_Ts) (1 : Ω → ℝ) | mG] +
                P[Set.indicator (boolCylEvent Z T_next η_next) (1 : Ω → ℝ) | mG] :=
            (condExp_congr_ae (Eventually.of_forall (congrFun hpart_ind))).trans
              (condExp_add (integrable_indicator_one hm_bfalse)
                (integrable_indicator_one hm_next) mG)
          have h_step_s := ihB hsB
          have h1mγ_nn : 0 ≤ 1 - γ' := by linarith
          filter_upwards [h_ih_b, hce_add, h_step_s] with ω h1 h2 h3
          rw [Finset.card_cons, pow_succ', Pi.smul_apply, smul_eq_mul]
          rw [Pi.smul_apply, smul_eq_mul] at h1 h3
          rw [Pi.add_apply] at h2
          have hstep1 : (1 - γ') * P[Set.indicator (boolCylEvent Z T_s η_Ts) (1 : Ω → ℝ) | mG] ω ≤
              P[Set.indicator (boolCylEvent Z T_next η_next) (1 : Ω → ℝ) | mG] ω := by linarith
          have hstep2 : (1 - γ') * (((1 - γ') ^ s.card) *
              P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ω) ≤
              (1 - γ') * P[Set.indicator (boolCylEvent Z T_s η_Ts) (1 : Ω → ℝ) | mG] ω :=
            mul_le_mul_of_nonneg_left h3 h1mγ_nn
          linarith
      have hZS₀_nn : 0 ≤ᵐ[P] P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] :=
        condExp_nonneg (Eventually.of_forall fun ω ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      have hpow_cmp : r ^ Δ ≤ r ^ A.card * (1 - γ') ^ B.card := by
        calc r ^ Δ
          _ ≤ r ^ (A.card + B.card) :=
              pow_le_pow_of_le_one hr_pos.le hr_le_one hAB_card_le
          _ = r ^ A.card * r ^ B.card := pow_add r A.card B.card
          _ ≤ r ^ A.card * (1 - γ') ^ B.card :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hr_pos.le hr_le_one_sub_γ' B.card) (pow_nonneg hr_pos.le _)
      have hPart1b : P[Set.indicator Ev_α1 (1 : Ω → ℝ) | mG] ≤ᵐ[P]
          (γ' / 2) • P[Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) | mG] := by
        have hLB := hLowerB B Finset.Subset.rfl
        filter_upwards [hNum_le_S₀, hLowerA, hLB, hZS₀_nn] with ω hnum hA hB_ev hnn
        rw [Pi.smul_apply, smul_eq_mul] at hnum hA hB_ev ⊢
        have hrA_nn : 0 ≤ r ^ A.card := pow_nonneg hr_pos.le _
        have hAB_comb : (r ^ A.card * (1 - γ') ^ B.card) *
            P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ω ≤
            P[Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) | mG] ω := by
          have hm := mul_le_mul_of_nonneg_left hB_ev hrA_nn
          linarith
        have hrΔ_comb : r ^ Δ * P[Set.indicator (boolCylEvent Z S₀ η₀) (1 : Ω → ℝ) | mG] ω ≤
            P[Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) | mG] ω :=
          (mul_le_mul_of_nonneg_right hpow_cmp hnn).trans hAB_comb
        have hγ2_nn : 0 ≤ γ' / 2 := by linarith
        have hmul_γ2 := mul_le_mul_of_nonneg_left hrΔ_comb hγ2_nn
        rw [← mul_assoc, ← hδ_eq] at hmul_γ2
        exact hnum.trans hmul_γ2
      have hce_split : P[Set.indicator ({ω | Z v ω = false} ∩ boolCylEvent Z S η) (1 : Ω → ℝ) | mG]
          =ᵐ[P] P[Set.indicator Ev_α0 (1 : Ω → ℝ) | mG] +
            P[Set.indicator Ev_α1 (1 : Ω → ℝ) | mG] :=
        (condExp_congr_ae (Eventually.of_forall (congrFun hsplit_ind))).trans
          (condExp_add (integrable_indicator_one hm_Ev0) (integrable_indicator_one hm_Ev1) mG)
      filter_upwards [hce_split, hPart1a, hPart1b] with ω hsp ha hb
      rw [hsp, Pi.add_apply, ha]
      rw [Pi.smul_apply, smul_eq_mul] at hb
      simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
      linarith
  have hOpenLower : ∀ (S : Finset V) (η : S → Bool) (v : V), v ∉ S →
      (p : ℝ) • P[Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) | mG] ≤ᵐ[P]
        P[Set.indicator ({ω | Z v ω = true} ∩ boolCylEvent Z S η) (1 : Ω → ℝ) | mG] := by
    intro S η v hvS
    have hfalse := hStep1 S.card S rfl η v hvS
    have hpart_ind : Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) =
        Set.indicator ({ω | Z v ω = false} ∩ boolCylEvent Z S η) (1 : Ω → ℝ) +
          Set.indicator ({ω | Z v ω = true} ∩ boolCylEvent Z S η) (1 : Ω → ℝ) := by
      ext ω
      by_cases hC : ω ∈ boolCylEvent Z S η
      · cases hZv : Z v ω <;> simp [hC, hZv]
      · simp [hC]
    have hm_ZS : MeasurableSet (boolCylEvent Z S η) :=
      measurableSet_boolCylEvent S (fun u _ ↦ hZ_meas u) η
    have hm_f : MeasurableSet ({ω | Z v ω = false} ∩ boolCylEvent Z S η) :=
      ((measurableSet_singleton false).preimage (hZ_meas v)).inter hm_ZS
    have hm_t : MeasurableSet ({ω | Z v ω = true} ∩ boolCylEvent Z S η) :=
      ((measurableSet_singleton true).preimage (hZ_meas v)).inter hm_ZS
    have hce_add := (condExp_congr_ae (Eventually.of_forall (congrFun hpart_ind))).trans
      (condExp_add (integrable_indicator_one (P := P) hm_f)
        (integrable_indicator_one (P := P) hm_t) mG)
    have hZS_nn : 0 ≤ᵐ[P] P[Set.indicator (boolCylEvent Z S η) (1 : Ω → ℝ) | mG] :=
      condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    filter_upwards [hfalse, hce_add, hZS_nn] with ω hf hadd hnn
    rw [Pi.smul_apply, smul_eq_mul] at hf ⊢
    rw [Pi.add_apply] at hadd
    have hp_le_1mγ : (p : ℝ) ≤ 1 - γ' := by dsimp [γ']; linarith
    have h1 := mul_le_mul_of_nonneg_right hp_le_1mγ hnn
    linarith
  refine ⟨hα_comap_le, hZ_meas, hZ_le_Y, hOpenLower⟩

end ConditionalQuantileAndPreThinning

end ProbabilityTheory
