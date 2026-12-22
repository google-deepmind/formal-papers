module

public import PaperLib.InformationTheory.Entropy.DistributedTesting.Marginals
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.LiminfLimsup
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Distributed Hypothesis Testing Schemes and Stein-Regime Operational Quantities

Operational definitions and structural results for distributed hypothesis testing in the Stein
regime:

- **Block schemes and error probabilities**: `DistributedTestScheme`, `acceptSet`, `rejectSet`,
  `typeIErrorProb`, `typeIIErrorProb`, `one_sub_typeIErrorProb`, and finite-sum formulas.
- **I.i.d. product blocks and Stein-regime achievability**: `iidBlockPMF` (`map_fst_iidBlockPMF`,
  `map_snd_iidBlockPMF`), `DistributedTestSeq`, `negDivLog`, `testSeqRate`,
  `IsAchievableSteinPair`, `achievableRegion`, `maxExponent`, `criticalRate`,
  `trivialTestSeq`, `isAchievableSteinPair_zero`, `maxExponent_nonneg`, and `criticalRate_nonneg`.
- **Closedness of the achievable region**: diagonalization across blocklengths
  (`isAchievableSteinPair_of_tendsto`) and attainment of the supremum exponent
  (`isAchievableSteinPair_maxExponent`).

## Main declarations

- `PaperLib.InformationTheory.DistributedTestScheme`, `PaperLib.InformationTheory.acceptSet`,
  `PaperLib.InformationTheory.rejectSet`, `PaperLib.InformationTheory.typeIErrorProb`,
  `PaperLib.InformationTheory.typeIIErrorProb`, `PaperLib.InformationTheory.iidBlockPMF`,
  `PaperLib.InformationTheory.DistributedTestSeq`, `PaperLib.InformationTheory.negDivLog`,
  `PaperLib.InformationTheory.testSeqRate`, `PaperLib.InformationTheory.IsAchievableSteinPair`,
  `PaperLib.InformationTheory.achievableRegion`, `PaperLib.InformationTheory.maxExponent`,
  `PaperLib.InformationTheory.criticalRate`,
  `PaperLib.InformationTheory.isAchievableSteinPair_zero`,
  `PaperLib.InformationTheory.maxExponent_nonneg`,
  `PaperLib.InformationTheory.criticalRate_nonneg`,
  `PaperLib.InformationTheory.isAchievableSteinPair_of_tendsto`,
  `PaperLib.InformationTheory.isAchievableSteinPair_maxExponent`.

## References

* Shun Watanabe, *On Sub-optimality of Random Binning for Distributed Hypothesis Testing*,
  arXiv:2201.13005 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace PaperLib.InformationTheory

section DistributedTestSchemesAndSteinRegime

/-- A distributed hypothesis testing scheme on `X` and `Y` with message alphabet `M`. -/
@[ext]
structure DistributedTestScheme (X Y M : Type*) where
  /-- Encoder at the first terminal mapping observation `x : X` to a message `M`. -/
  encode : X → M
  /-- Decoder at the second terminal combining the message and `y : Y` (`true` accepts $H_0$). -/
  decode : M → Y → Bool

section ErrorProbabilities

variable {X Y M : Type*}

/-- Acceptance region `acceptSet S ⊆ X × Y` where `S.decode (S.encode x) y = true`. -/
@[expose] def acceptSet (S : DistributedTestScheme X Y M) : Set (X × Y) :=
  {z : X × Y | S.decode (S.encode z.1) z.2 = true}

/-- Definitional unfolding of `acceptSet`. -/
lemma acceptSet_def (S : DistributedTestScheme X Y M) :
    acceptSet S = {z : X × Y | S.decode (S.encode z.1) z.2 = true} := rfl

@[simp, grind =] theorem mem_acceptSet_iff (S : DistributedTestScheme X Y M) (x : X) (y : Y) :
    (x, y) ∈ acceptSet S ↔ S.decode (S.encode x) y = true := Iff.rfl

/-- Rejection region `rejectSet S ⊆ X × Y` where `S.decode (S.encode x) y = false`. -/
@[expose] def rejectSet (S : DistributedTestScheme X Y M) : Set (X × Y) :=
  {z : X × Y | S.decode (S.encode z.1) z.2 = false}

/-- Definitional unfolding of `rejectSet`. -/
lemma rejectSet_def (S : DistributedTestScheme X Y M) :
    rejectSet S = {z : X × Y | S.decode (S.encode z.1) z.2 = false} := rfl

@[simp, grind =] theorem mem_rejectSet_iff (S : DistributedTestScheme X Y M) (x : X) (y : Y) :
    (x, y) ∈ rejectSet S ↔ S.decode (S.encode x) y = false := Iff.rfl

/-- `rejectSet S` is the set complement of `acceptSet S`. -/
theorem rejectSet_eq_compl_acceptSet (S : DistributedTestScheme X Y M) :
    rejectSet S = (acceptSet S)ᶜ := by ext ⟨x, y⟩; simp

/-- `acceptSet S` is the set complement of `rejectSet S`. -/
theorem acceptSet_eq_compl_rejectSet (S : DistributedTestScheme X Y M) :
    acceptSet S = (rejectSet S)ᶜ := by ext ⟨x, y⟩; simp

/-- Type I error probability $\alpha(P, S) = P(\mathrm{rejectSet}\,S)$ under `P`. -/
@[expose] def typeIErrorProb (P : PMF (X × Y)) (S : DistributedTestScheme X Y M) : ℝ :=
  (@PMF.toMeasure (X × Y) ⊤ P).real (rejectSet S)

/-- Definitional unfolding of `typeIErrorProb`. -/
lemma typeIErrorProb_def (P : PMF (X × Y)) (S : DistributedTestScheme X Y M) :
    typeIErrorProb P S = (@PMF.toMeasure (X × Y) ⊤ P).real (rejectSet S) := rfl

@[simp] theorem typeIErrorProb_nonneg (P : PMF (X × Y)) (S : DistributedTestScheme X Y M) :
    0 ≤ typeIErrorProb P S := measureReal_nonneg

@[simp] theorem typeIErrorProb_le_one (P : PMF (X × Y)) (S : DistributedTestScheme X Y M) :
    typeIErrorProb P S ≤ 1 := by
  let _ : MeasurableSpace (X × Y) := ⊤
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Type II error probability $\beta(Q, S) = Q(\mathrm{acceptSet}\,S)$ under `Q`. -/
@[expose] def typeIIErrorProb (Q : PMF (X × Y)) (S : DistributedTestScheme X Y M) : ℝ :=
  (@PMF.toMeasure (X × Y) ⊤ Q).real (acceptSet S)

/-- Definitional unfolding of `typeIIErrorProb`. -/
lemma typeIIErrorProb_def (Q : PMF (X × Y)) (S : DistributedTestScheme X Y M) :
    typeIIErrorProb Q S = (@PMF.toMeasure (X × Y) ⊤ Q).real (acceptSet S) := rfl

@[simp] theorem typeIIErrorProb_nonneg (Q : PMF (X × Y)) (S : DistributedTestScheme X Y M) :
    0 ≤ typeIIErrorProb Q S := measureReal_nonneg

@[simp] theorem typeIIErrorProb_le_one (Q : PMF (X × Y)) (S : DistributedTestScheme X Y M) :
    typeIIErrorProb Q S ≤ 1 := by
  let _ : MeasurableSpace (X × Y) := ⊤
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Complement identity: `1 - typeIErrorProb P S = typeIIErrorProb P S`. -/
theorem one_sub_typeIErrorProb (P : PMF (X × Y)) (S : DistributedTestScheme X Y M) :
    1 - typeIErrorProb P S = typeIIErrorProb P S := by
  let _ : MeasurableSpace (X × Y) := ⊤
  have huniv : P.toMeasure (acceptSet S) + P.toMeasure (acceptSet S)ᶜ = 1 := by
    rw [measure_add_measure_compl MeasurableSet.of_discrete, measure_univ]
  have hreal := congrArg ENNReal.toReal huniv
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
  rw [typeIErrorProb_def, typeIIErrorProb_def, rejectSet_eq_compl_acceptSet]
  change 1 - P.toMeasure.real (acceptSet S)ᶜ = P.toMeasure.real (acceptSet S)
  rw [Measure.real, Measure.real]; linarith

private lemma pmf_toMeasure_real_eq_sum {α : Type*} [Fintype α] (p : PMF α) (s : Set α) :
    (@PMF.toMeasure α ⊤ p).real s =
      ∑ a : α, @ite ℝ (a ∈ s) (Classical.propDecidable _) (p a).toReal 0 := by
  classical
  let _ : MeasurableSpace α := ⊤
  have hs : s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) := by ext a; simp
  rw [hs, Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun a _ ↦ measure_ne_top p.toMeasure _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ s <;> simp [ha, p.toMeasure_apply_singleton a trivial]

/-- Finite-sum formula for `typeIErrorProb P S`. -/
theorem typeIErrorProb_eq_sum [Fintype X] [Fintype Y] (P : PMF (X × Y))
    (S : DistributedTestScheme X Y M) :
    typeIErrorProb P S =
      ∑ z : X × Y, if S.decode (S.encode z.1) z.2 = false then (P z).toReal else 0 := by
  rw [typeIErrorProb_def, pmf_toMeasure_real_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : S.decode (S.encode z.1) z.2 = false
  · have hmem : z ∈ rejectSet S := hz; rw [ite_eq_left hmem, ite_eq_left hz]
  · have hnmem : z ∉ rejectSet S := hz; rw [ite_eq_right hnmem, ite_eq_right hz]

/-- Finite-sum formula for `typeIIErrorProb Q S`. -/
theorem typeIIErrorProb_eq_sum [Fintype X] [Fintype Y] (Q : PMF (X × Y))
    (S : DistributedTestScheme X Y M) :
    typeIIErrorProb Q S =
      ∑ z : X × Y, if S.decode (S.encode z.1) z.2 = true then (Q z).toReal else 0 := by
  rw [typeIIErrorProb_def, pmf_toMeasure_real_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : S.decode (S.encode z.1) z.2 = true
  · have hmem : z ∈ acceptSet S := hz; rw [ite_eq_left hmem, ite_eq_left hz]
  · have hnmem : z ∉ acceptSet S := hz; rw [ite_eq_right hnmem, ite_eq_right hz]

/-- Finite-sum formula for `1 - typeIErrorProb P S`. -/
theorem one_sub_typeIErrorProb_eq_sum [Fintype X] [Fintype Y] (P : PMF (X × Y))
    (S : DistributedTestScheme X Y M) :
    1 - typeIErrorProb P S =
      ∑ z : X × Y, if S.decode (S.encode z.1) z.2 = true then (P z).toReal else 0 := by
  rw [one_sub_typeIErrorProb, typeIIErrorProb_eq_sum]

end ErrorProbabilities

section SteinRegimeDefinitions

/-- $n$-fold i.i.d. product distribution `iidBlockPMF μ n` on `(Fin n → X) × (Fin n → Y)`. -/
@[expose] def iidBlockPMF {X Y : Type*} (μ : PMF (X × Y)) (n : ℕ) :
    PMF ((Fin n → X) × (Fin n → Y)) :=
  (PMF.pi (fun _ : Fin n ↦ μ)).map fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)

/-- Definitional unfolding of `iidBlockPMF`. -/
lemma iidBlockPMF_def {X Y : Type*} (μ : PMF (X × Y)) (n : ℕ) :
    iidBlockPMF μ n =
      (PMF.pi (fun _ : Fin n ↦ μ)).map fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2) := rfl

/-- Pointwise evaluation of `iidBlockPMF μ n` at `(x, y)` equals `∏ i : Fin n, μ (x i, y i)`. -/
@[simp, grind =]
theorem iidBlockPMF_apply {X Y : Type*} (μ : PMF (X × Y)) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    iidBlockPMF μ n (x, y) = ∏ i : Fin n, μ (x i, y i) := by
  classical
  rw [iidBlockPMF_def, PMF.map_apply, tsum_eq_single (fun i : Fin n ↦ (x i, y i))]
  · rw [ite_eq_left rfl, PMF.pi_apply]
  · intro z hz
    have hne : (x, y) ≠ (fun i ↦ (z i).1, fun i ↦ (z i).2) := by
      intro h; apply hz; funext i
      exact Prod.ext (congrFun (Prod.ext_iff.mp h).1 i).symm
        (congrFun (Prod.ext_iff.mp h).2 i).symm
    rw [ite_eq_right hne]

private lemma ennreal_tsum_pi_eq_prod {β : Type*} : ∀ (n : ℕ) (f : Fin n → β → ℝ≥0∞),
    (∑' y : Fin n → β, ∏ i : Fin n, f i (y i)) = ∏ i : Fin n, ∑' b : β, f i b
  | 0, f => by
      classical
      rw [tsum_fintype, Fintype.sum_unique, Fin.prod_univ_zero]
      exact Fin.prod_univ_zero (f := fun i : Fin 0 ↦ ∑' b : β, f i b)
  | n + 1, f => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ β).tsum_eq, _root_.tsum_prod']
      have hprod : ∀ (b : β) (g : Fin n → β),
          (∏ i : Fin (n + 1), f i (Fin.consEquiv (fun _ ↦ β) (b, g) i)) =
            f 0 b * ∏ j : Fin n, f j.succ (g j) := fun _ _ ↦ Fin.prod_univ_succ _
      have ih := ennreal_tsum_pi_eq_prod n fun j ↦ f j.succ
      simp_rw [hprod, ENNReal.tsum_mul_left, ih]
      rw [ENNReal.tsum_mul_right]
      exact (Fin.prod_univ_succ (f := fun i : Fin (n + 1) ↦ ∑' b : β, f i b)).symm

/-- First coordinate marginal of `iidBlockPMF μ n` equals `PMF.pi (fun _ ↦ μ.map Prod.fst)`. -/
@[simp]
theorem map_fst_iidBlockPMF {X Y : Type*} (μ : PMF (X × Y)) (n : ℕ) :
    (iidBlockPMF μ n).map Prod.fst = PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) := by
  classical
  ext x
  rw [PMF.map_apply, PMF.pi_apply, _root_.tsum_prod', tsum_eq_single x]
  · simp only [↓reduceIte, iidBlockPMF_apply]
    rw [ennreal_tsum_pi_eq_prod n fun i b ↦ μ (x i, b)]
    exact Finset.prod_congr rfl fun i _ ↦ (PMF.map_fst_apply μ (x i)).symm
  · intro x' hx'; refine tsum_eq_zero_iff.mpr fun y ↦ ?_; rw [ite_eq_right hx'.symm]

/-- Second coordinate marginal of `iidBlockPMF μ n` equals `PMF.pi (fun _ ↦ μ.map Prod.snd)`. -/
@[simp]
theorem map_snd_iidBlockPMF {X Y : Type*} (μ : PMF (X × Y)) (n : ℕ) :
    (iidBlockPMF μ n).map Prod.snd = PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) := by
  classical
  ext y
  rw [PMF.map_apply, PMF.pi_apply, _root_.tsum_prod', tsum_comm]
  rw [tsum_eq_single y]
  · simp only [↓reduceIte, iidBlockPMF_apply]
    rw [ennreal_tsum_pi_eq_prod n fun i a ↦ μ (a, y i)]
    exact Finset.prod_congr rfl fun i _ ↦ (PMF.map_snd_apply μ (y i)).symm
  · intro y' hy'; exact tsum_eq_zero_iff.mpr fun x ↦ by rw [ite_eq_right hy'.symm]

/-- Blocklength-indexed sequence of distributed testing schemes with finite nonempty messages. -/
structure DistributedTestSeq.{u, v, w} (X : Type u) (Y : Type v) where
  /-- Message alphabet at blocklength `n`. -/
  Msg : ℕ → Type w
  /-- Finiteness of each blocklength message alphabet `Msg n`. -/
  instFintype : ∀ n, Fintype (Msg n)
  /-- Nonemptiness of each blocklength message alphabet `Msg n`. -/
  instNonempty : ∀ n, Nonempty (Msg n)
  /-- Blocklength-`n` distributed hypothesis testing scheme. -/
  scheme : ∀ n, DistributedTestScheme (Fin n → X) (Fin n → Y) (Msg n)

attribute [instance] DistributedTestSeq.instFintype DistributedTestSeq.instNonempty

/-- Normalized negative log-error $-\frac{1}{n} \log p \in [0, \infty]$ (`∞` when `p ≤ 0`). -/
@[expose] def negDivLog (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  if p ≤ 0 then ∞ else ENNReal.ofReal (-Real.log p / (n : ℝ))

/-- Definitional unfolding of `negDivLog`. -/
lemma negDivLog_def (n : ℕ) (p : ℝ) :
    negDivLog n p = if p ≤ 0 then ∞ else ENNReal.ofReal (-Real.log p / (n : ℝ)) := rfl

/-- For `p ≤ 0`, `negDivLog n p = ∞`. -/
theorem negDivLog_of_nonpos (n : ℕ) {p : ℝ} (hp : p ≤ 0) : negDivLog n p = ∞ :=
  by rw [negDivLog_def, ite_eq_left hp]

@[simp, grind =] theorem negDivLog_zero (n : ℕ) : negDivLog n 0 = ∞ := negDivLog_of_nonpos n le_rfl

/-- For strictly positive `p > 0`, `negDivLog n p = ENNReal.ofReal (-Real.log p / (n : ℝ))`. -/
theorem negDivLog_of_pos (n : ℕ) {p : ℝ} (hp : 0 < p) :
    negDivLog n p = ENNReal.ofReal (-Real.log p / (n : ℝ)) :=
  by rw [negDivLog_def, ite_eq_right (not_le.mpr hp)]

@[simp, grind =] theorem negDivLog_one (n : ℕ) : negDivLog n 1 = 0 :=
  by rw [negDivLog_of_pos n zero_lt_one]; simp

/-- `negDivLog n` is antitone on `ℝ`. -/
theorem negDivLog_antitone (n : ℕ) : Antitone (negDivLog n) := by
  intro p₁ p₂ hp
  rcases le_or_gt p₁ 0 with hp₁ | hp₁
  · rw [negDivLog_of_nonpos n hp₁]; exact le_top
  · have hp₂ : 0 < p₂ := hp₁.trans_le hp
    rw [negDivLog_of_pos n hp₁, negDivLog_of_pos n hp₂]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hp₁ hp)) (Nat.cast_nonneg n))

/-- Exponential threshold characterization of `negDivLog` for `n ≥ 1` and `0 ≤ p ≤ 1`. -/
theorem le_negDivLog_iff {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : ℝ} :
    ENNReal.ofReal E ≤ negDivLog n p ↔ p ≤ Real.exp (-E * n) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp [(Real.exp_pos _).le]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnn : 0 ≤ -Real.log p / (n : ℝ) :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp1)) hn_pos.le
    rw [negDivLog_of_pos n hp_pos, ENNReal.ofReal_le_ofReal_iff hnn,
      le_div_iff₀ hn_pos, le_neg, ← Real.exp_le_exp, Real.exp_log hp_pos, neg_mul]

/-- Asymptotic communication rate $\limsup_{n \to \infty} \frac{1}{n} \log |\mathcal{M}_n|$. -/
@[expose] def testSeqRate.{u, v, w} {X : Type u} {Y : Type v}
    (S : DistributedTestSeq.{u, v, w} X Y) : ℝ≥0∞ :=
  Filter.limsup (fun n ↦ ENNReal.ofReal (Real.log (Fintype.card (S.Msg n)) / (n : ℝ)))
    Filter.atTop

/-- Definitional unfolding of `testSeqRate`. -/
lemma testSeqRate_def.{u, v, w} {X : Type u} {Y : Type v} (S : DistributedTestSeq.{u, v, w} X Y) :
    testSeqRate S = Filter.limsup
      (fun n ↦ ENNReal.ofReal (Real.log (Fintype.card (S.Msg n)) / (n : ℝ))) Filter.atTop := rfl

/-- Stein-regime achievability: `0 ≤ R` and a test sequence achieves rate `≤ R`, vanishing
Type I error, and asymptotic Type II error exponent at least `E`. -/
@[expose] def IsAchievableSteinPair.{u, v} {X : Type u} {Y : Type v}
    (P Q : PMF (X × Y)) (R : ℝ) (E : ℝ≥0∞) : Prop :=
  0 ≤ R ∧ ∃ S : DistributedTestSeq.{u, v, 0} X Y,
    testSeqRate S ≤ ENNReal.ofReal R ∧
      Filter.Tendsto (fun n ↦ typeIErrorProb (iidBlockPMF P n) (S.scheme n))
        Filter.atTop (nhds 0) ∧
      E ≤ Filter.liminf
        (fun n ↦ negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n))) Filter.atTop

/-- Definitional unfolding of `IsAchievableSteinPair`. -/
lemma isAchievableSteinPair_def.{u, v} {X : Type u} {Y : Type v}
    (P Q : PMF (X × Y)) (R : ℝ) (E : ℝ≥0∞) :
    IsAchievableSteinPair P Q R E =
      (0 ≤ R ∧ ∃ S : DistributedTestSeq.{u, v, 0} X Y,
        testSeqRate S ≤ ENNReal.ofReal R ∧
          Filter.Tendsto (fun n ↦ typeIErrorProb (iidBlockPMF P n) (S.scheme n))
            Filter.atTop (nhds 0) ∧
          E ≤ Filter.liminf
            (fun n ↦ negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n)))
            Filter.atTop) := rfl

/-- Equivalence characterization of `IsAchievableSteinPair`. -/
@[grind =]
theorem isAchievableSteinPair_iff.{u, v} {X : Type u} {Y : Type v}
    {P Q : PMF (X × Y)} {R : ℝ} {E : ℝ≥0∞} :
    IsAchievableSteinPair P Q R E ↔
      0 ≤ R ∧ ∃ S : DistributedTestSeq.{u, v, 0} X Y,
        testSeqRate S ≤ ENNReal.ofReal R ∧
          Filter.Tendsto (fun n ↦ typeIErrorProb (iidBlockPMF P n) (S.scheme n))
            Filter.atTop (nhds 0) ∧
          E ≤ Filter.liminf
            (fun n ↦ negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n)))
            Filter.atTop := Iff.rfl

/-- Any universe-polymorphic `DistributedTestSeq.{u, v, w}` witnesses `IsAchievableSteinPair`. -/
theorem isAchievableSteinPair_of_seq.{u, v, w} {X : Type u} {Y : Type v}
    {P Q : PMF (X × Y)} {R : ℝ} {E : ℝ≥0∞} (hR : 0 ≤ R)
    (S : DistributedTestSeq.{u, v, w} X Y)
    (hrate : testSeqRate S ≤ ENNReal.ofReal R)
    (h1 : Filter.Tendsto (fun n ↦ typeIErrorProb (iidBlockPMF P n) (S.scheme n))
      Filter.atTop (nhds 0))
    (h2 : E ≤ Filter.liminf
      (fun n ↦ negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n))) Filter.atTop) :
    IsAchievableSteinPair P Q R E := by
  let S₀ : DistributedTestSeq.{u, v, 0} X Y :=
    { Msg := fun n ↦ Fin (Fintype.card (S.Msg n))
      instFintype := fun _ ↦ inferInstance
      instNonempty := fun n ↦
        ⟨Fintype.equivFin (S.Msg n) (Classical.arbitrary (S.Msg n))⟩
      scheme := fun n ↦
        { encode := fun x ↦ Fintype.equivFin (S.Msg n) ((S.scheme n).encode x)
          decode := fun m y ↦ (S.scheme n).decode ((Fintype.equivFin (S.Msg n)).symm m) y } }
  have hcard : ∀ n, Fintype.card (S₀.Msg n) = Fintype.card (S.Msg n) := fun n ↦
    Fintype.card_fin _
  have hacc : ∀ n, acceptSet (S₀.scheme n) = acceptSet (S.scheme n) := fun n ↦ by
    ext ⟨x, y⟩; simp [S₀]
  have hrej : ∀ n, rejectSet (S₀.scheme n) = rejectSet (S.scheme n) := fun n ↦ by
    ext ⟨x, y⟩; simp [S₀]
  refine ⟨hR, S₀, ?_, ?_, ?_⟩
  · simpa only [testSeqRate_def, hcard] using hrate
  · simpa only [typeIErrorProb_def, hrej] using h1
  · simpa only [typeIIErrorProb_def, hacc] using h2

/-- Sufficient condition for `IsAchievableSteinPair` from an eventual per-block rate bound. -/
theorem isAchievableSteinPair_of_eventually_rate_le.{u, v, w} {X : Type u} {Y : Type v}
    {P Q : PMF (X × Y)} {R : ℝ} {E : ℝ≥0∞} (hR : 0 ≤ R)
    (S : DistributedTestSeq.{u, v, w} X Y)
    (hrate : ∀ᶠ n in Filter.atTop, Real.log (Fintype.card (S.Msg n)) / (n : ℝ) ≤ R)
    (h1 : Filter.Tendsto (fun n ↦ typeIErrorProb (iidBlockPMF P n) (S.scheme n))
      Filter.atTop (nhds 0))
    (h2 : E ≤ Filter.liminf
      (fun n ↦ negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n))) Filter.atTop) :
    IsAchievableSteinPair P Q R E := by
  refine isAchievableSteinPair_of_seq hR S ?_ h1 h2
  rw [testSeqRate_def]
  exact Filter.limsup_le_of_le (by isBoundedDefault)
    (hrate.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn)

/-- Sufficient condition for `IsAchievableSteinPair` from a uniform per-block rate bound. -/
theorem isAchievableSteinPair_of_forall_rate_le.{u, v, w} {X : Type u} {Y : Type v}
    {P Q : PMF (X × Y)} {R : ℝ} {E : ℝ≥0∞} (hR : 0 ≤ R)
    (S : DistributedTestSeq.{u, v, w} X Y)
    (hrate : ∀ n, 1 ≤ n → Real.log (Fintype.card (S.Msg n)) / (n : ℝ) ≤ R)
    (h1 : Filter.Tendsto (fun n ↦ typeIErrorProb (iidBlockPMF P n) (S.scheme n))
      Filter.atTop (nhds 0))
    (h2 : E ≤ Filter.liminf
      (fun n ↦ negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n))) Filter.atTop) :
    IsAchievableSteinPair P Q R E :=
  isAchievableSteinPair_of_eventually_rate_le hR S (eventually_atTop.mpr ⟨1, hrate⟩) h1 h2

/-- Rate monotonicity of `IsAchievableSteinPair`. -/
theorem IsAchievableSteinPair.mono_rate {X Y : Type*} {P Q : PMF (X × Y)}
    {R₁ R₂ : ℝ} {E : ℝ≥0∞} (h : IsAchievableSteinPair P Q R₁ E) (hR : R₁ ≤ R₂) :
    IsAchievableSteinPair P Q R₂ E := by
  obtain ⟨hR₁, S, hrate, h1, h2⟩ := h
  exact ⟨hR₁.trans hR, S, hrate.trans (ENNReal.ofReal_le_ofReal hR), h1, h2⟩

/-- Exponent monotonicity of `IsAchievableSteinPair`. -/
theorem IsAchievableSteinPair.mono_exponent {X Y : Type*} {P Q : PMF (X × Y)}
    {R : ℝ} {E₁ E₂ : ℝ≥0∞} (h : IsAchievableSteinPair P Q R E₁) (hE : E₂ ≤ E₁) :
    IsAchievableSteinPair P Q R E₂ := by
  obtain ⟨hR, S, hrate, h1, h2⟩ := h
  exact ⟨hR, S, hrate, h1, hE.trans h2⟩

/-- The Stein-regime achievable rate-exponent region $\mathcal{R}(P, Q)$. -/
@[expose] def achievableRegion {X Y : Type*} (P Q : PMF (X × Y)) : Set (ℝ × ℝ≥0∞) :=
  {p : ℝ × ℝ≥0∞ | IsAchievableSteinPair P Q p.1 p.2}

/-- Definitional unfolding of `achievableRegion`. -/
lemma achievableRegion_def {X Y : Type*} (P Q : PMF (X × Y)) :
    achievableRegion P Q = {p : ℝ × ℝ≥0∞ | IsAchievableSteinPair P Q p.1 p.2} := rfl

@[simp, grind =]
theorem mem_achievableRegion_iff {X Y : Type*} {P Q : PMF (X × Y)} {R : ℝ} {E : ℝ≥0∞} :
    (R, E) ∈ achievableRegion P Q ↔ IsAchievableSteinPair P Q R E := Iff.rfl

/-- The Stein-regime rate-exponent function $E(R)$. -/
@[expose] def maxExponent {X Y : Type*} (P Q : PMF (X × Y)) (R : ℝ) : ℝ≥0∞ :=
  sSup {E : ℝ≥0∞ | IsAchievableSteinPair P Q R E}

/-- Definitional unfolding of `maxExponent`. -/
lemma maxExponent_def {X Y : Type*} (P Q : PMF (X × Y)) (R : ℝ) :
    maxExponent P Q R = sSup {E : ℝ≥0∞ | IsAchievableSteinPair P Q R E} := rfl

/-- Every achievable exponent `E` at rate `R` satisfies `E ≤ maxExponent P Q R`. -/
theorem IsAchievableSteinPair.le_maxExponent {X Y : Type*} {P Q : PMF (X × Y)}
    {R : ℝ} {E : ℝ≥0∞} (h : IsAchievableSteinPair P Q R E) :
    E ≤ maxExponent P Q R := le_sSup h

/-- Monotonicity of `maxExponent P Q R` in the communication rate `R`. -/
theorem maxExponent_mono {X Y : Type*} (P Q : PMF (X × Y)) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    maxExponent P Q R₁ ≤ maxExponent P Q R₂ :=
  sSup_le_sSup fun _ h ↦ h.mono_rate hR

/-- The critical rate $R_{\mathrm{crit}}(P, Q) = \inf \{R \ge 0 : E(R) = D(P \Vert Q)\}$. -/
@[expose] def criticalRate {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ maxExponent P Q R = klDiv P.toMeasure Q.toMeasure}

/-- Definitional unfolding of `criticalRate`. -/
lemma criticalRate_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) :
    criticalRate P Q =
      sInf {R : ℝ | 0 ≤ R ∧ maxExponent P Q R = klDiv P.toMeasure Q.toMeasure} := rfl

/-- Trivial constant-message testing sequence sending `ULift.up ()` and accepting $H_0$. -/
@[expose] def trivialTestSeq.{u, v, w} (X : Type u) (Y : Type v) :
    DistributedTestSeq.{u, v, w} X Y where
  Msg := fun _ ↦ ULift.{w} Unit
  instFintype := fun _ ↦ inferInstance
  instNonempty := fun _ ↦ inferInstance
  scheme := fun _ ↦ { encode := fun _ ↦ ULift.up (), decode := fun _ _ ↦ true }

@[simp]
theorem typeIErrorProb_trivialTestSeq.{u, v, w} {X : Type u} {Y : Type v}
    (P : PMF (X × Y)) (n : ℕ) :
    typeIErrorProb (iidBlockPMF P n) ((trivialTestSeq.{u, v, w} X Y).scheme n) = 0 := by
  have hrej : rejectSet ((trivialTestSeq.{u, v, w} X Y).scheme n) = ∅ := by
    ext ⟨x, y⟩; rw [mem_rejectSet_iff]; simp [trivialTestSeq]
  rw [typeIErrorProb_def, hrej, measureReal_empty]

@[simp]
theorem typeIIErrorProb_trivialTestSeq.{u, v, w} {X : Type u} {Y : Type v}
    (Q : PMF (X × Y)) (n : ℕ) :
    typeIIErrorProb (iidBlockPMF Q n) ((trivialTestSeq.{u, v, w} X Y).scheme n) = 1 := by
  have hacc : acceptSet ((trivialTestSeq.{u, v, w} X Y).scheme n) = Set.univ := by
    ext ⟨x, y⟩; rw [mem_acceptSet_iff]; simp [trivialTestSeq]
  rw [typeIIErrorProb_def, hacc]
  exact @probReal_univ ((Fin n → X) × (Fin n → Y)) ⊤
    (@PMF.toMeasure ((Fin n → X) × (Fin n → Y)) ⊤ (iidBlockPMF Q n))
    (@PMF.toMeasure.isProbabilityMeasure ((Fin n → X) × (Fin n → Y)) ⊤ (iidBlockPMF Q n))

/-- **Zero-exponent non-vacuity witness**: `(R, 0)` is achievable for every `R ≥ 0`. -/
theorem isAchievableSteinPair_zero {X Y : Type*} (P Q : PMF (X × Y)) {R : ℝ} (hR : 0 ≤ R) :
    IsAchievableSteinPair P Q R 0 := by
  refine isAchievableSteinPair_of_forall_rate_le hR (trivialTestSeq.{_, _, 0} X Y)
    (fun n _ ↦ ?_) ?_ bot_le
  · have hcard : Fintype.card ((trivialTestSeq.{_, _, 0} X Y).Msg n) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨()⟩, fun ⟨()⟩ ↦ rfl⟩
    rw [hcard, Nat.cast_one, Real.log_one, zero_div]; exact hR
  · simp_rw [typeIErrorProb_trivialTestSeq.{_, _, 0}]; exact tendsto_const_nhds

/-- For any joint distributions `P, Q : PMF (X × Y)` and rate `R`, `0 ≤ maxExponent P Q R`. -/
theorem maxExponent_nonneg {X Y : Type*} (P Q : PMF (X × Y)) (R : ℝ) :
    0 ≤ maxExponent P Q R := by
  rcases le_or_gt 0 R with hR | _
  · exact (isAchievableSteinPair_zero P Q hR).le_maxExponent
  · exact bot_le

/-- For any joint distributions `P, Q : PMF (X × Y)`, `0 ≤ criticalRate P Q`. -/
theorem criticalRate_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) :
    0 ≤ criticalRate P Q := by
  rw [criticalRate_def]
  rcases Set.eq_empty_or_nonempty
      {R : ℝ | 0 ≤ R ∧ maxExponent P Q R = klDiv P.toMeasure Q.toMeasure} with he | hne
  · rw [he, Real.sInf_empty]
  · exact le_csInf hne fun R ⟨hR, _⟩ ↦ hR

/-- **Sequential closedness of the Stein-regime achievable region**: if `(R_ k, E_ k)` is
achievable for every `k : ℕ`, `R_ k → R` with `0 ≤ R`, and `E_ k → E` in `[0, ∞]`, then `(R, E)`
is achievable. -/
theorem isAchievableSteinPair_of_tendsto {X Y : Type*} {P Q : PMF (X × Y)}
    {R : ℝ} {E : ℝ≥0∞} (hR_nn : 0 ≤ R) {R_ : ℕ → ℝ} {E_ : ℕ → ℝ≥0∞}
    (hR_lim : Filter.Tendsto R_ Filter.atTop (nhds R))
    (hE_lim : Filter.Tendsto E_ Filter.atTop (nhds E))
    (hAch : ∀ k, IsAchievableSteinPair P Q (R_ k) (E_ k)) :
    IsAchievableSteinPair P Q R E := by
  classical
  choose hR_k S_ hrate_k h1_k h2_k using hAch
  let t_ : ℕ → ℝ := fun k ↦ max 0 ((min (E_ k) (k : ℝ≥0∞)).toReal - 1 / (k + 1 : ℝ))
  have ht_nn : ∀ k, 0 ≤ t_ k := fun _ ↦ le_max_left _ _
  have ht_lt : ∀ k, E_ k ≠ 0 → ENNReal.ofReal (t_ k) < E_ k := fun k hEk0 ↦ by
    have hEk_pos : 0 < E_ k := pos_iff_ne_zero.mpr hEk0
    rcases le_or_gt ((min (E_ k) (k : ℝ≥0∞)).toReal - 1 / (k + 1 : ℝ)) 0 with hle | hpos
    · have ht0 : t_ k = 0 := max_eq_left hle
      simpa [ht0] using hEk_pos
    · have hm_lt : min (E_ k) (k : ℝ≥0∞) < ∞ :=
        (min_le_right _ _).trans_lt (ENNReal.natCast_lt_top k)
      have hsub : 0 < (1 : ℝ) / (k + 1 : ℝ) := by positivity
      have ht_eq : t_ k = (min (E_ k) (k : ℝ≥0∞)).toReal - 1 / (k + 1 : ℝ) :=
        max_eq_right hpos.le
      have hlt_real : t_ k < (min (E_ k) (k : ℝ≥0∞)).toReal := by linarith
      have hm_pos : 0 < (min (E_ k) (k : ℝ≥0∞)).toReal := by linarith
      have hlt_enn : ENNReal.ofReal (t_ k) < min (E_ k) (k : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hm_lt.ne]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ht_nn k) |>.mpr hlt_real
      exact hlt_enn.trans_le (min_le_left _ _)
  have ht_lim : Filter.Tendsto (fun k ↦ ENNReal.ofReal (t_ k)) Filter.atTop (nhds E) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨c, hac, hcE⟩ := exists_between ha
      have hc_top : c ≠ ∞ := ne_top_of_lt hcE
      have ha_top : a ≠ ∞ := ne_top_of_lt hac
      have hac_real : a.toReal < c.toReal := (ENNReal.toReal_lt_toReal ha_top hc_top).mpr hac
      set δ : ℝ := (c.toReal - a.toReal) / 2
      have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hac_real)
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt c.toReal
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt δ⁻¹
      have hev_E : ∀ᶠ k in Filter.atTop, c < E_ k := hE_lim.eventually (Ioi_mem_nhds hcE)
      filter_upwards [hev_E, eventually_ge_atTop (max K₁ K₂)] with k hEk hk_ge
      have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk_ge
      have hk2 : K₂ ≤ k := (le_max_right _ _).trans hk_ge
      have hc_le_k : c ≤ (k : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hc_top]
        exact (ENNReal.ofReal_le_ofReal (hK₁.le.trans (Nat.cast_le.mpr hk1))).trans_eq
          (ENNReal.ofReal_natCast k)
      have hc_le_m : c ≤ min (E_ k) (k : ℝ≥0∞) := le_min hEk.le hc_le_k
      have hm_top : min (E_ k) (k : ℝ≥0∞) ≠ ∞ :=
        ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top k)).ne
      have hc_real_le : c.toReal ≤ (min (E_ k) (k : ℝ≥0∞)).toReal :=
        (ENNReal.toReal_le_toReal hc_top hm_top).mpr hc_le_m
      have hk_inv : (1 : ℝ) / (k + 1 : ℝ) < δ := by
        have hK2_lt : δ⁻¹ < (k : ℝ) + 1 :=
          lt_of_lt_of_le hK₂ (by exact_mod_cast (hk2.trans (Nat.le_succ k)))
        exact (one_div ((k : ℝ) + 1)).symm ▸ inv_lt_of_inv_lt₀ hδ_pos hK2_lt
      have ha_lt_t : a.toReal < t_ k := by
        have h1 : a.toReal < c.toReal - δ := by dsimp [δ]; linarith
        exact h1.trans_le ((by linarith : c.toReal - δ ≤
          (min (E_ k) (k : ℝ≥0∞)).toReal - 1 / (k + 1 : ℝ)).trans (le_max_right _ _))
      have ht_pos : 0 < t_ k := by linarith [ENNReal.toReal_nonneg (a := a)]
      rw [← ENNReal.ofReal_toReal ha_top]
      exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr ha_lt_t
    · obtain ⟨c, hEc, hcb⟩ := exists_between hb
      have hc_top : c ≠ ∞ := ne_top_of_lt hcb
      have hc_pos : 0 < c.toReal := ENNReal.toReal_pos (bot_le.trans_lt hEc).ne' hc_top
      have hev_E : ∀ᶠ k in Filter.atTop, E_ k < c := hE_lim.eventually (Iio_mem_nhds hEc)
      filter_upwards [hev_E] with k hEk
      have hm_lt_c : min (E_ k) (k : ℝ≥0∞) < c := (min_le_left _ _).trans_lt hEk
      have hm_real_lt : (min (E_ k) (k : ℝ≥0∞)).toReal < c.toReal :=
        (ENNReal.toReal_lt_toReal (hm_lt_c.trans_le le_top).ne hc_top).mpr hm_lt_c
      have hinv_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have ht_le_c : t_ k ≤ c.toReal := max_le hc_pos.le (by linarith)
      exact (ENNReal.ofReal_le_ofReal ht_le_c).trans_lt (by simpa [hc_top] using hcb)
  have hM_exists : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M,
      1 ≤ n ∧
      Real.log (Fintype.card ((S_ k).Msg n)) / (n : ℝ) ≤ R_ k + 1 / (k + 1 : ℝ) ∧
      typeIErrorProb (iidBlockPMF P n) ((S_ k).scheme n) ≤ 1 / (k + 1 : ℝ) ∧
      ENNReal.ofReal (t_ k) ≤
        negDivLog n (typeIIErrorProb (iidBlockPMF Q n) ((S_ k).scheme n)) := by
    intro k
    have hRk_lt : ENNReal.ofReal (R_ k) < ENNReal.ofReal (R_ k + 1 / (k + 1 : ℝ)) := by
      have hpos1 : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hR_k k])).mpr (by linarith)
    have hr_ev : ∀ᶠ n in Filter.atTop,
        Real.log (Fintype.card ((S_ k).Msg n)) / (n : ℝ) ≤ R_ k + 1 / (k + 1 : ℝ) := by
      have hlt_ev := Filter.eventually_lt_of_limsup_lt ((hrate_k k).trans_lt hRk_lt)
      refine hlt_ev.mono fun n hn ↦ ?_
      by_cases hle : Real.log (Fintype.card ((S_ k).Msg n)) / (n : ℝ) ≤ R_ k + 1 / (k + 1 : ℝ)
      · exact hle
      · exfalso; exact hn.not_ge (ENNReal.ofReal_le_ofReal (not_le.mp hle).le)
    have h1_ev : ∀ᶠ n in Filter.atTop,
        typeIErrorProb (iidBlockPMF P n) ((S_ k).scheme n) ≤ 1 / (k + 1 : ℝ) :=
      ((h1_k k).eventually_lt_const (by positivity)).mono fun _ h ↦ h.le
    have h2_ev : ∀ᶠ n in Filter.atTop,
        ENNReal.ofReal (t_ k) ≤
          negDivLog n (typeIIErrorProb (iidBlockPMF Q n) ((S_ k).scheme n)) := by
      by_cases hEk0 : E_ k = 0
      · have ht0 : t_ k = 0 := by
          refine max_eq_left ?_
          have hm0 : min (E_ k) (k : ℝ≥0∞) = 0 := by simp [hEk0]
          rw [hm0, ENNReal.toReal_zero, zero_sub, neg_nonpos]; positivity
        exact Eventually.of_forall fun n ↦ by simp [ht0]
      · exact (Filter.eventually_lt_of_lt_liminf
          ((ht_lt k hEk0).trans_le (h2_k k))).mono fun _ h ↦ h.le
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((eventually_ge_atTop 1).and (hr_ev.and (h1_ev.and h2_ev)))
    exact ⟨M, fun n hn ↦ ⟨(hM n hn).1, (hM n hn).2.1, (hM n hn).2.2.1, (hM n hn).2.2.2⟩⟩
  choose M hM using hM_exists
  let N : ℕ → ℕ := Nat.rec (M 0) fun k nk ↦ max (nk + 1) (M (k + 1))
  have hN_mono : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_le_N : ∀ k, M k ≤ N k
    | 0 => le_rfl
    | k + 1 => le_max_right _ _
  have hex_idx : ∀ n : ℕ, ∃ k : ℕ, (N 0 ≤ n → N k ≤ n) ∧ (∀ m, N m ≤ n → m ≤ k) := by
    intro n
    rcases le_or_gt (N 0) n with hn | hn
    · let s : Finset ℕ :=
        @Finset.filter ℕ (fun k ↦ N k ≤ n) (Classical.decPred _) (Finset.range (n + 1))
      have hmem_s : ∀ {k}, k ∈ s ↔ k ∈ Finset.range (n + 1) ∧ N k ≤ n :=
        @Finset.mem_filter ℕ (fun k ↦ N k ≤ n) (Classical.decPred _) (Finset.range (n + 1))
      have h0 : 0 ∈ s := hmem_s.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn⟩
      refine ⟨s.max' ⟨0, h0⟩, fun _ ↦ (hmem_s.mp (Finset.max'_mem s ⟨0, h0⟩)).2,
        fun m hm ↦ Finset.le_max' s m (hmem_s.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hN_mono.id_le m).trans hm)), hm⟩)⟩
    · refine ⟨0, fun h ↦ absurd h hn.not_ge,
        fun m hm ↦ absurd ((hN_mono.monotone (Nat.zero_le m)).trans hm) hn.not_ge⟩
  choose idx hN_idx hle_idx using hex_idx
  have hidx_tend : Filter.Tendsto idx Filter.atTop Filter.atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨N K, fun n hn ↦ hle_idx n K hn⟩
  let S : DistributedTestSeq X Y :=
    { Msg := fun n ↦ (S_ (idx n)).Msg n
      instFintype := fun n ↦ (S_ (idx n)).instFintype n
      instNonempty := fun n ↦ (S_ (idx n)).instNonempty n
      scheme := fun n ↦ (S_ (idx n)).scheme n }
  refine ⟨hR_nn, S, ?_, ?_, ?_⟩
  · have h_ev : ∀ᶠ n in Filter.atTop,
        ENNReal.ofReal (Real.log (Fintype.card (S.Msg n)) / (n : ℝ)) ≤
          ENNReal.ofReal (R_ (idx n) + 1 / (idx n + 1 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (N 0)] with n hn
      exact ENNReal.ofReal_le_ofReal
        (hM (idx n) n ((hM_le_N (idx n)).trans (hN_idx n hn))).2.1
    have h_lim_ub : Filter.Tendsto
        (fun n ↦ ENNReal.ofReal (R_ (idx n) + 1 / (idx n + 1 : ℝ)))
        Filter.atTop (nhds (ENNReal.ofReal R)) := by
      have h_inv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h_sum : Filter.Tendsto (fun k : ℕ ↦ R_ k + 1 / (k + 1 : ℝ))
          Filter.atTop (nhds (R + 0)) := hR_lim.add h_inv
      rw [add_zero] at h_sum
      exact (ENNReal.continuous_ofReal.tendsto R).comp (h_sum.comp hidx_tend)
    rw [testSeqRate_def]
    exact (Filter.limsup_le_limsup h_ev).trans_eq h_lim_ub.limsup_eq
  · have h_ub_lim : Filter.Tendsto (fun n ↦ (1 : ℝ) / (idx n + 1 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub_lim
      (Eventually.of_forall fun _ ↦ typeIErrorProb_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact (hM (idx n) n ((hM_le_N (idx n)).trans (hN_idx n hn))).2.2.1
  · have h_ev : ∀ᶠ n in Filter.atTop,
        ENNReal.ofReal (t_ (idx n)) ≤
          negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n)) := by
      filter_upwards [eventually_ge_atTop (N 0)] with n hn
      exact (hM (idx n) n ((hM_le_N (idx n)).trans (hN_idx n hn))).2.2.2
    have h_lb_lim : Filter.Tendsto (fun n ↦ ENNReal.ofReal (t_ (idx n))) Filter.atTop (nhds E) :=
      ht_lim.comp hidx_tend
    exact h_lb_lim.liminf_eq.symm.trans_le (Filter.liminf_le_liminf h_ev)

/-- **Attainment of the supremum exponent**: for every `P, Q : PMF (X × Y)` and `R ≥ 0`,
`(R, maxExponent P Q R)` is itself achievable in the Stein regime. -/
theorem isAchievableSteinPair_maxExponent {X Y : Type*} (P Q : PMF (X × Y)) {R : ℝ} (hR : 0 ≤ R) :
    IsAchievableSteinPair P Q R (maxExponent P Q R) := by
  classical
  set A : Set ℝ≥0∞ := {E : ℝ≥0∞ | IsAchievableSteinPair P Q R E}
  have hE_eq : maxExponent P Q R = sSup A := rfl
  rw [hE_eq]
  by_cases hmem : sSup A ∈ A
  · exact hmem
  · have hE_pos : 0 < sSup A := by
      rcases eq_or_lt_of_le (bot_le : 0 ≤ sSup A) with h0 | hpos
      · exfalso; apply hmem; rw [← h0]; exact isAchievableSteinPair_zero P Q hR
      · exact hpos
    have hex : ∀ k : ℕ, ∃ e ∈ A,
        (if sSup A = ∞ then (k : ℝ≥0∞)
          else ENNReal.ofReal ((sSup A).toReal - 1 / (k + 1 : ℝ))) < e := by
      intro k
      refine lt_sSup_iff.mp ?_
      split_ifs with htop
      · rw [htop]; exact ENNReal.natCast_lt_top k
      · have hE_real : 0 < (sSup A).toReal := ENNReal.toReal_pos hE_pos.ne' htop
        have hlt : (sSup A).toReal - 1 / (k + 1 : ℝ) < (sSup A).toReal := by
          have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
          linarith
        rcases le_or_gt ((sSup A).toReal - 1 / (k + 1 : ℝ)) 0 with hle | hpos
        · rw [ENNReal.ofReal_of_nonpos hle]; exact hE_pos
        · conv_rhs => rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpos.le).mpr hlt
    choose E_ hE_mem hE_gt using hex
    have hE_lim : Filter.Tendsto E_ Filter.atTop (nhds (sSup A)) := by
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦
        Eventually.of_forall fun k ↦ (le_sSup (hE_mem k)).trans_lt hb⟩
      by_cases htop : sSup A = ∞
      · rw [htop] at ha
        obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt ha.ne
        filter_upwards [eventually_ge_atTop K] with k hk
        have h1 : (K : ℝ≥0∞) ≤ (k : ℝ≥0∞) := Nat.cast_le.mpr hk
        have h2 := hE_gt k
        simp only [htop, ↓reduceIte] at h2
        exact hK.trans_le (h1.trans h2.le)
      · have ha_top : a ≠ ∞ := ne_top_of_lt ha
        have ha_lt : a.toReal < (sSup A).toReal := (ENNReal.toReal_lt_toReal ha_top htop).mpr ha
        obtain ⟨K, hK⟩ := exists_nat_gt ((sSup A).toReal - a.toReal)⁻¹
        filter_upwards [eventually_ge_atTop K] with k hk
        have hdiff_pos : 0 < (sSup A).toReal - a.toReal := by linarith
        have hinv : (1 : ℝ) / (k + 1 : ℝ) < (sSup A).toReal - a.toReal := by
          have h1 : ((sSup A).toReal - a.toReal)⁻¹ < (k : ℝ) + 1 :=
            lt_of_lt_of_le hK (by exact_mod_cast (hk.trans (Nat.le_succ k)))
          exact (one_div ((k : ℝ) + 1)).symm ▸ inv_lt_of_inv_lt₀ hdiff_pos h1
        have ha_le : a ≤ ENNReal.ofReal ((sSup A).toReal - 1 / (k + 1 : ℝ)) := by
          rw [← ENNReal.ofReal_toReal ha_top]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have h2 := hE_gt k
        simp only [htop, ↓reduceIte] at h2
        exact ha_le.trans_lt h2
    exact isAchievableSteinPair_of_tendsto hR tendsto_const_nhds hE_lim hE_mem

end SteinRegimeDefinitions

end DistributedTestSchemesAndSteinRegime

end PaperLib.InformationTheory

end
