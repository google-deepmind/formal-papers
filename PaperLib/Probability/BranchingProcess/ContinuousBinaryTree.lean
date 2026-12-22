module

public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Function.Floor

/-!
# Continuous-Time Binary Birth–Death Trees and Neutral Site Frequency Spectra

Constructs the Ulam–Harris genealogical continuous-time linear birth–death branching tree with
neutral birth mutations and establishes its measurability, subtree-shift properties, and
root–children product disintegration under standard Lean axioms:

- Subtree shift `ProbabilityTheory.ctBinaryShift`, binary offspring projection
  `ProbabilityTheory.ctBinaryOffspring`, genealogical aliveness `ProbabilityTheory.ctBinaryAlive`,
  nonnegative holding times `ProbabilityTheory.ctHoldingTime`, birth times
  `ProbabilityTheory.ctBirthTime`, and time-$t$ aliveness `ProbabilityTheory.ctAliveAt`.
- Born and alive vertex sets `ProbabilityTheory.ctBornSet` and `ProbabilityTheory.ctAliveSet`,
  population count `ProbabilityTheory.ctPopSize`, clade count
  `ProbabilityTheory.ctSubtreePopSize`, neutral site frequency spectrum
  `ProbabilityTheory.ctNeutralSFS`, product law `ProbabilityTheory.ctBinaryTreeMeasure`, and
  root–children disintegration `ProbabilityTheory.ctBinaryTreeMeasure_map_root_children`.

## Main declarations

- `ProbabilityTheory.ctBinaryShift`, `ProbabilityTheory.ctBinaryOffspring`,
  `ProbabilityTheory.ctBinaryAlive`, `ProbabilityTheory.ctHoldingTime`,
  `ProbabilityTheory.ctBirthTime`, `ProbabilityTheory.ctAliveAt`.
- `ProbabilityTheory.ctBornSet`, `ProbabilityTheory.ctAliveSet`, `ProbabilityTheory.ctPopSize`,
  `ProbabilityTheory.ctSubtreePopSize`, `ProbabilityTheory.ctNeutralSFS`,
  `ProbabilityTheory.ctBinaryTreeMeasure`.
- `ProbabilityTheory.lt_two_of_ctBinaryAlive`, `ProbabilityTheory.ctBirthTime_append`,
  `ProbabilityTheory.ctAliveAt_append`, `ProbabilityTheory.ctSubtreePopSize_eq_ctPopSize_shift`,
  `ProbabilityTheory.measurePreserving_eval_ctBinaryTreeMeasure`,
  `ProbabilityTheory.iIndepFun_eval_ctBinaryTreeMeasure`,
  `ProbabilityTheory.measurePreserving_ctBinaryShift`,
  `ProbabilityTheory.ctBinaryTreeMeasure_map_root_children`.

## References

* Céline Bonnet, Hélène Leman, *Site frequency spectrum of a rescued population under rare
  resistant mutations*, arXiv:2303.04069 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Continuous-time binary birth–death tree and neutral site frequency spectrum -/

section TreeAndSFS

/-- Subtree shift $\theta_v \omega$ on continuous-time binary configurations
$\omega : \mathrm{List}\;\mathbb{N} \to \mathbb{R} \times \mathrm{Bool} \times \mathbb{N}$. -/
def ctBinaryShift (v : List ℕ) (ω : List ℕ → ℝ × Bool × ℕ) : List ℕ → ℝ × Bool × ℕ :=
  fun u ↦ ω (v ++ u)

/-- Definitional unfolding of `ProbabilityTheory.ctBinaryShift`. -/
theorem ctBinaryShift_def (v : List ℕ) (ω : List ℕ → ℝ × Bool × ℕ) :
    ctBinaryShift v ω = fun u ↦ ω (v ++ u) := by rfl

@[simp, grind =]
theorem ctBinaryShift_apply (v : List ℕ) (ω : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) :
    ctBinaryShift v ω u = ω (v ++ u) := by rfl

@[simp, grind =]
theorem ctBinaryShift_nil (ω : List ℕ → ℝ × Bool × ℕ) :
    ctBinaryShift [] ω = ω := by rfl

@[simp, grind =]
theorem ctBinaryShift_append (v w : List ℕ) (ω : List ℕ → ℝ × Bool × ℕ) :
    ctBinaryShift (v ++ w) ω = ctBinaryShift w (ctBinaryShift v ω) := by
  ext u <;> simp [List.append_assoc]

/-- Measurability of `ProbabilityTheory.ctBinaryShift` for the product $\sigma$-algebra. -/
@[fun_prop]
theorem measurable_ctBinaryShift (v : List ℕ) : Measurable (ctBinaryShift v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u)

/-- Embedded discrete binary offspring count
$u \mapsto 2\,\mathbf{1}_{\{\xi_u = \mathrm{true}\}}$. -/
def ctBinaryOffspring (ω : List ℕ → ℝ × Bool × ℕ) : List ℕ → ℕ :=
  fun u ↦ if (ω u).2.1 then 2 else 0

/-- Definitional unfolding of `ProbabilityTheory.ctBinaryOffspring`. -/
theorem ctBinaryOffspring_def (ω : List ℕ → ℝ × Bool × ℕ) :
    ctBinaryOffspring ω = fun u ↦ if (ω u).2.1 then 2 else 0 := by rfl

@[simp, grind =]
theorem ctBinaryOffspring_apply (ω : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) :
    ctBinaryOffspring ω u = if (ω u).2.1 then 2 else 0 := by rfl

@[simp, grind =]
theorem ulamHarrisShift_ctBinaryOffspring (v : List ℕ) (ω : List ℕ → ℝ × Bool × ℕ) :
    ulamHarrisShift v (ctBinaryOffspring ω) = ctBinaryOffspring (ctBinaryShift v ω) := by
  ext u; simp

/-- Measurability of `ProbabilityTheory.ctBinaryOffspring`. -/
@[fun_prop]
theorem measurable_ctBinaryOffspring : Measurable ctBinaryOffspring :=
  measurable_pi_iff.mpr fun u ↦
    (measurable_of_countable (fun b : Bool ↦ if b then 2 else 0)).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply u)))

/-- Genealogical aliveness $A(\omega, u)$ in the continuous-time binary birth–death tree. -/
def ctBinaryAlive (ω : List ℕ → ℝ × Bool × ℕ) : List ℕ → Bool :=
  ulamHarrisAlive (ctBinaryOffspring ω)

/-- Definitional unfolding of `ProbabilityTheory.ctBinaryAlive`. -/
theorem ctBinaryAlive_def (ω : List ℕ → ℝ × Bool × ℕ) :
    ctBinaryAlive ω = ulamHarrisAlive (ctBinaryOffspring ω) := by rfl

@[simp, grind =]
theorem ctBinaryAlive_nil (ω : List ℕ → ℝ × Bool × ℕ) :
    ctBinaryAlive ω [] = true := by
  rw [ctBinaryAlive_def, ulamHarrisAlive_nil]

@[simp, grind =]
theorem ctBinaryAlive_cons (ω : List ℕ → ℝ × Bool × ℕ) (i : ℕ) (u : List ℕ) :
    ctBinaryAlive ω (i :: u) =
      (decide (i < 2) && (ω []).2.1 && ctBinaryAlive (ctBinaryShift [i] ω) u) := by
  rw [ctBinaryAlive_def, ulamHarrisAlive_cons, ulamHarrisShift_ctBinaryOffspring,
    ← ctBinaryAlive_def, ctBinaryOffspring_apply]
  cases (ω []).2.1 <;> simp

@[simp, grind =]
theorem ctBinaryAlive_append (ω : List ℕ → ℝ × Bool × ℕ) (v u : List ℕ) :
    ctBinaryAlive ω (v ++ u) = (ctBinaryAlive ω v && ctBinaryAlive (ctBinaryShift v ω) u) := by
  simp only [ctBinaryAlive_def, ulamHarrisAlive_append, ulamHarrisShift_ctBinaryOffspring]

/-- Measurability of `ProbabilityTheory.ctBinaryAlive` at each word $u$. -/
@[fun_prop]
theorem measurable_ctBinaryAlive (u : List ℕ) :
    Measurable (fun ω : List ℕ → ℝ × Bool × ℕ ↦ ctBinaryAlive ω u) := by
  have hand : ∀ {f g : (List ℕ → ℝ × Bool × ℕ) → Bool},
      Measurable f → Measurable g → Measurable fun ω ↦ f ω && g ω := fun hf hg ↦
    (measurable_of_countable fun p : Bool × Bool ↦ p.1 && p.2).comp (hf.prodMk hg)
  induction u with
  | nil => simp only [ctBinaryAlive_nil]; exact measurable_const
  | cons i w ih =>
    simp only [ctBinaryAlive_cons]
    exact hand (hand measurable_const
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply []))))
      (ih.comp (measurable_ctBinaryShift [i]))

/-- Every genealogically alive Ulam–Harris word in a binary birth–death tree lies in $\{0, 1\}^*$.
-/
theorem lt_two_of_ctBinaryAlive {ω : List ℕ → ℝ × Bool × ℕ} {u : List ℕ}
    (hu : ctBinaryAlive ω u = true) : ∀ i ∈ u, i < 2 := by
  induction u generalizing ω with
  | nil => intro _ h; cases h
  | cons j w ih =>
    rw [ctBinaryAlive_cons, Bool.and_assoc, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hu
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hw
    · exact hu.1
    · exact ih hu.2.2 i hw

/-- Nonnegative holding time $\bar{\tau}_u(\omega) = \max(0, \tau_u(\omega))$ of vertex $u$. -/
def ctHoldingTime (ω : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) : ℝ :=
  max 0 (ω u).1

/-- Definitional unfolding of `ProbabilityTheory.ctHoldingTime`. -/
theorem ctHoldingTime_def (ω : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) :
    ctHoldingTime ω u = max 0 (ω u).1 := by rfl

@[simp, grind =]
theorem ctHoldingTime_shift (v : List ℕ) (ω : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) :
    ctHoldingTime (ctBinaryShift v ω) u = ctHoldingTime ω (v ++ u) := by rfl

/-- Nonnegativity of `ProbabilityTheory.ctHoldingTime`. -/
theorem ctHoldingTime_nonneg (ω : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) :
    0 ≤ ctHoldingTime ω u :=
  le_max_left 0 (ω u).1

/-- Measurability of `ProbabilityTheory.ctHoldingTime` at each word $u$. -/
@[fun_prop]
theorem measurable_ctHoldingTime (u : List ℕ) :
    Measurable (fun ω : List ℕ → ℝ × Bool × ℕ ↦ ctHoldingTime ω u) :=
  measurable_const.max (measurable_fst.comp (measurable_pi_apply u))

/-- Recursive birth time $B(\omega, u)$ of an Ulam–Harris word $u$. -/
def ctBirthTime (ω : List ℕ → ℝ × Bool × ℕ) : List ℕ → ℝ
  | [] => 0
  | i :: w => ctHoldingTime ω [] + ctBirthTime (ctBinaryShift [i] ω) w

@[simp, grind =]
theorem ctBirthTime_nil (ω : List ℕ → ℝ × Bool × ℕ) :
    ctBirthTime ω [] = 0 := by rfl

@[simp, grind =]
theorem ctBirthTime_cons (ω : List ℕ → ℝ × Bool × ℕ) (i : ℕ) (w : List ℕ) :
    ctBirthTime ω (i :: w) = ctHoldingTime ω [] + ctBirthTime (ctBinaryShift [i] ω) w := by rfl

/-- Additive cocycle identity
$B(\omega, v \mathbin{++} w) = B(\omega, v) + B(\theta_v \omega, w)$. -/
@[simp, grind =]
theorem ctBirthTime_append (ω : List ℕ → ℝ × Bool × ℕ) (v w : List ℕ) :
    ctBirthTime ω (v ++ w) = ctBirthTime ω v + ctBirthTime (ctBinaryShift v ω) w := by
  induction v generalizing ω with
  | nil => simp
  | cons i v' ih =>
    simp only [List.cons_append, ctBirthTime_cons]
    rw [ih (ctBinaryShift [i] ω), ← ctBinaryShift_append, List.singleton_append, add_assoc]

/-- Nonnegativity of `ProbabilityTheory.ctBirthTime`. -/
theorem ctBirthTime_nonneg (ω : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) :
    0 ≤ ctBirthTime ω u := by
  induction u generalizing ω with
  | nil => exact le_rfl
  | cons i w ih => exact add_nonneg (ctHoldingTime_nonneg ω []) (ih (ctBinaryShift [i] ω))

/-- Measurability of `ProbabilityTheory.ctBirthTime` at each word $u$. -/
@[fun_prop]
theorem measurable_ctBirthTime (u : List ℕ) :
    Measurable (fun ω : List ℕ → ℝ × Bool × ℕ ↦ ctBirthTime ω u) := by
  induction u with
  | nil => simp only [ctBirthTime_nil]; exact measurable_const
  | cons i w ih =>
    simp only [ctBirthTime_cons]
    exact (measurable_ctHoldingTime []).add (ih.comp (measurable_ctBinaryShift [i]))

/-- Time-$t$ aliveness predicate: $A(\omega, u) = \mathrm{true}$ and
$B(\omega, u) \le t < B(\omega, u) + \bar{\tau}_u(\omega)$. -/
def ctAliveAt (ω : List ℕ → ℝ × Bool × ℕ) (t : ℝ) (u : List ℕ) : Prop :=
  ctBinaryAlive ω u = true ∧ ctBirthTime ω u ≤ t ∧ t < ctBirthTime ω u + ctHoldingTime ω u

@[simp, grind =]
theorem ctAliveAt_iff {ω : List ℕ → ℝ × Bool × ℕ} {t : ℝ} {u : List ℕ} :
    ctAliveAt ω t u ↔
      ctBinaryAlive ω u = true ∧ ctBirthTime ω u ≤ t ∧
        t < ctBirthTime ω u + ctHoldingTime ω u := by rfl

/-- Time-$t$ aliveness at the root $[]$ holds iff $0 \le t < \bar{\tau}_{[]}(\omega)$. -/
theorem ctAliveAt_nil {ω : List ℕ → ℝ × Bool × ℕ} {t : ℝ} :
    ctAliveAt ω t [] ↔ 0 ≤ t ∧ t < ctHoldingTime ω [] := by
  simp [ctAliveAt_iff]

/-- Concatenation shift characterization of `ProbabilityTheory.ctAliveAt`. -/
theorem ctAliveAt_append {ω : List ℕ → ℝ × Bool × ℕ} {t : ℝ} {v u : List ℕ} :
    ctAliveAt ω t (v ++ u) ↔
      ctBinaryAlive ω v = true ∧ ctAliveAt (ctBinaryShift v ω) (t - ctBirthTime ω v) u := by
  simp only [ctAliveAt_iff, ctBinaryAlive_append, Bool.and_eq_true, ctBirthTime_append,
    ctHoldingTime_shift]
  exact ⟨fun ⟨⟨hv, hu⟩, hle, hlt⟩ ↦ ⟨hv, hu, by linarith, by linarith⟩,
    fun ⟨hv, hu, hle, hlt⟩ ↦ ⟨⟨hv, hu⟩, by linarith, by linarith⟩⟩

/-- Recursive step of `ProbabilityTheory.ctAliveAt` on a nonempty word $i :: w$. -/
theorem ctAliveAt_cons {ω : List ℕ → ℝ × Bool × ℕ} {t : ℝ} {i : ℕ} {w : List ℕ} :
    ctAliveAt ω t (i :: w) ↔
      i < 2 ∧ (ω []).2.1 = true ∧ ctAliveAt (ctBinaryShift [i] ω) (t - ctHoldingTime ω []) w := by
  rw [← List.singleton_append, ctAliveAt_append]
  simp [Bool.and_eq_true, and_assoc]

private lemma measurableSet_ctAliveAt (t : ℝ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℝ × Bool × ℕ | ctAliveAt ω t u} := by
  simp only [ctAliveAt_iff, Set.ofPred_and]
  exact (measurable_ctBinaryAlive u (measurableSet_singleton true)).inter
    ((measurableSet_le (measurable_ctBirthTime u) measurable_const).inter
      (measurableSet_lt measurable_const
        ((measurable_ctBirthTime u).add (measurable_ctHoldingTime u))))

/-- Set of genealogically alive vertices born on or before time $t$. -/
def ctBornSet (ω : List ℕ → ℝ × Bool × ℕ) (t : ℝ) : Set (List ℕ) :=
  {u | ctBinaryAlive ω u = true ∧ ctBirthTime ω u ≤ t}

/-- Definitional unfolding of `ProbabilityTheory.ctBornSet`. -/
theorem ctBornSet_def (ω : List ℕ → ℝ × Bool × ℕ) (t : ℝ) :
    ctBornSet ω t = {u | ctBinaryAlive ω u = true ∧ ctBirthTime ω u ≤ t} := by rfl

@[simp, grind =]
theorem mem_ctBornSet_iff {ω : List ℕ → ℝ × Bool × ℕ} {t : ℝ} {u : List ℕ} :
    u ∈ ctBornSet ω t ↔ ctBinaryAlive ω u = true ∧ ctBirthTime ω u ≤ t := by rfl

private lemma measurableSet_mem_ctBornSet (t : ℝ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℝ × Bool × ℕ | u ∈ ctBornSet ω t} := by
  simp only [mem_ctBornSet_iff, Set.ofPred_and]
  exact (measurable_ctBinaryAlive u (measurableSet_singleton true)).inter
    (measurableSet_le (measurable_ctBirthTime u) measurable_const)

/-- Set of vertices alive at time $t$. -/
def ctAliveSet (ω : List ℕ → ℝ × Bool × ℕ) (t : ℝ) : Set (List ℕ) :=
  {u | ctAliveAt ω t u}

/-- Definitional unfolding of `ProbabilityTheory.ctAliveSet`. -/
theorem ctAliveSet_def (ω : List ℕ → ℝ × Bool × ℕ) (t : ℝ) :
    ctAliveSet ω t = {u | ctAliveAt ω t u} := by rfl

@[simp, grind =]
theorem mem_ctAliveSet_iff {ω : List ℕ → ℝ × Bool × ℕ} {t : ℝ} {u : List ℕ} :
    u ∈ ctAliveSet ω t ↔ ctAliveAt ω t u := by rfl

/-- Every vertex alive at time $t$ belongs to `ProbabilityTheory.ctBornSet` $\omega\;t$. -/
theorem ctAliveSet_subset_ctBornSet (ω : List ℕ → ℝ × Bool × ℕ) (t : ℝ) :
    ctAliveSet ω t ⊆ ctBornSet ω t :=
  fun _ hu ↦ ⟨hu.1, hu.2.1⟩

private lemma tsum_indicator_one_eq_top_of_infinite {S : Set (List ℕ)} (hS : S.Infinite) :
    (∑' u : List ℕ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (r : ℝ)
  obtain ⟨F, hFS, hcard⟩ := hS.exists_subset_card_eq k
  have hsum : (k : ℝ≥0∞) = ∑ u ∈ F, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
    rw [Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem (hFS hu) _, Finset.sum_const,
      hcard, nsmul_one]
  have hrk : (r : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hk.le
  exact hrk.trans (hsum ▸ sum_le_tsum F)

private lemma tsum_indicator_one_of_finite {S : Set (List ℕ)} (hS : S.Finite) :
    (∑' u : List ℕ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u) = (S.ncard : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := hS.toFinset) fun u hu ↦
    Set.indicator_of_notMem (by simpa using hu) _,
    Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem (hS.mem_toFinset.mp hu) _,
    Finset.sum_const, nsmul_one, Set.ncard_eq_toFinset_card S hS]

private lemma indicator_pred_apply {Ω : Type*} (Q : Ω → List ℕ → Prop) (ω : Ω) :
    (fun u : List ℕ ↦ {ω' | Q ω' u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
      {u | Q ω u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
  ext u
  by_cases h : Q ω u
  · have h1 : ω ∈ {ω' | Q ω' u} := h
    have h2 : u ∈ {u' | Q ω u'} := h
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : ω ∉ {ω' | Q ω' u} := h
    have h2 : u ∉ {u' | Q ω u'} := h
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma measurableSet_finite_of_measurablePred {Ω : Type*} [MeasurableSpace Ω]
    {Q : Ω → List ℕ → Prop} (hQ : ∀ u, MeasurableSet {ω | Q ω u}) :
    MeasurableSet {ω | {u : List ℕ | Q ω u}.Finite} := by
  let g : Ω → ℝ≥0∞ := fun ω ↦ ∑' u : List ℕ, {ω' | Q ω' u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
  have hg : Measurable g := Measurable.tsum fun u ↦ measurable_const.indicator (hQ u)
  have heq : {ω | {u : List ℕ | Q ω u}.Finite} = g ⁻¹' Iio ⊤ := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iio, g, indicator_pred_apply]
    by_cases hfin : {u : List ℕ | Q ω u}.Finite
    · simp [hfin, tsum_indicator_one_of_finite hfin, ENNReal.natCast_lt_top]
    · simp [hfin, tsum_indicator_one_eq_top_of_infinite hfin]
  exact heq ▸ hg measurableSet_Iio

private lemma measurable_ncard_of_measurablePred {Ω : Type*} [MeasurableSpace Ω]
    {Q : Ω → List ℕ → Prop} (hQ : ∀ u, MeasurableSet {ω | Q ω u}) :
    Measurable (fun ω ↦ {u : List ℕ | Q ω u}.ncard) := by
  let g : Ω → ℝ≥0∞ := fun ω ↦ ∑' u : List ℕ, {ω' | Q ω' u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
  have hg : Measurable g := Measurable.tsum fun u ↦ measurable_const.indicator (hQ u)
  have heq : (fun ω ↦ {u : List ℕ | Q ω u}.ncard) = fun ω ↦ ⌊(g ω).toReal⌋₊ := by
    ext ω
    simp only [g, indicator_pred_apply]
    by_cases hfin : {u : List ℕ | Q ω u}.Finite
    · simp [tsum_indicator_one_of_finite hfin]
    · have hinf : {u : List ℕ | Q ω u}.Infinite := hfin
      simp [tsum_indicator_one_eq_top_of_infinite hinf, hinf.ncard]
  exact heq ▸ Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp hg)

/-- Total population size $Z(\omega, t) = \lvert\mathrm{ctAliveSet}(\omega, t)\rvert$ at time $t$.
-/
def ctPopSize (ω : List ℕ → ℝ × Bool × ℕ) (t : ℝ) : ℕ :=
  (ctAliveSet ω t).ncard

/-- Definitional unfolding of `ProbabilityTheory.ctPopSize`. -/
theorem ctPopSize_def (ω : List ℕ → ℝ × Bool × ℕ) (t : ℝ) :
    ctPopSize ω t = (ctAliveSet ω t).ncard := by rfl

/-- Measurability of `ProbabilityTheory.ctPopSize` at time $t$. -/
@[fun_prop]
theorem measurable_ctPopSize (t : ℝ) :
    Measurable (fun ω : List ℕ → ℝ × Bool × ℕ ↦ ctPopSize ω t) :=
  measurable_ncard_of_measurablePred (measurableSet_ctAliveAt t)

/-- Alive clade size $Z_u(\omega, t) = \lvert\{v \mid u \preceq v \wedge
\mathrm{ctAliveAt}(\omega, t, v)\}\rvert$ of vertex $u$ at time $t$. -/
def ctSubtreePopSize (ω : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) (t : ℝ) : ℕ :=
  {v | u <+: v ∧ ctAliveAt ω t v}.ncard

/-- Definitional unfolding of `ProbabilityTheory.ctSubtreePopSize`. -/
theorem ctSubtreePopSize_def (ω : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) (t : ℝ) :
    ctSubtreePopSize ω u t = {v | u <+: v ∧ ctAliveAt ω t v}.ncard := by rfl

/-- Measurability of `ProbabilityTheory.ctSubtreePopSize` for each word $u$ and time $t$. -/
@[fun_prop]
theorem measurable_ctSubtreePopSize (u : List ℕ) (t : ℝ) :
    Measurable (fun ω : List ℕ → ℝ × Bool × ℕ ↦ ctSubtreePopSize ω u t) := by
  refine measurable_ncard_of_measurablePred fun v ↦ ?_
  by_cases huv : u <+: v
  · simpa [huv] using measurableSet_ctAliveAt t v
  · simp [huv]

/-- Subtree shift identity: for any genealogically alive vertex $u$,
$Z_u(\omega, t) = Z(\theta_u \omega, t - B(\omega, u))$. -/
theorem ctSubtreePopSize_eq_ctPopSize_shift {ω : List ℕ → ℝ × Bool × ℕ} {u : List ℕ}
    (hu : ctBinaryAlive ω u = true) (t : ℝ) :
    ctSubtreePopSize ω u t = ctPopSize (ctBinaryShift u ω) (t - ctBirthTime ω u) := by
  rw [ctSubtreePopSize_def, ctPopSize_def]
  have himg : (fun w ↦ u ++ w) '' ctAliveSet (ctBinaryShift u ω) (t - ctBirthTime ω u) =
      {v | u <+: v ∧ ctAliveAt ω t v} := by
    ext v
    simp only [mem_image, mem_ctAliveSet_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw, hvw⟩ ↦ hvw ▸ ⟨⟨w, rfl⟩, ctAliveAt_append.mpr ⟨hu, hw⟩⟩,
      fun ⟨⟨w, hvw⟩, hv⟩ ↦ ⟨w, (ctAliveAt_append.mp (hvw ▸ hv)).2, hvw⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ fun _ _ h ↦ List.append_cancel_left h]

/-- Neutral site frequency spectrum $S_i^{(1)}(\omega, t)$ at frequency $i$ and time $t$. -/
def ctNeutralSFS (ω : List ℕ → ℝ × Bool × ℕ) (i : ℕ) (t : ℝ) : ℕ := by
  classical
  exact if h : (ctBornSet ω t).Finite then
    ∑ u ∈ h.toFinset with u ≠ [] ∧ ctSubtreePopSize ω u t = i, (ω u).2.2
  else 0

/-- Finite-sum evaluation of `ProbabilityTheory.ctNeutralSFS` when `ctBornSet ω t` is finite. -/
theorem ctNeutralSFS_of_finite {ω : List ℕ → ℝ × Bool × ℕ} {t : ℝ} (h : (ctBornSet ω t).Finite)
    (i : ℕ) :
    ctNeutralSFS ω i t =
      ∑ u ∈ h.toFinset with u ≠ [] ∧ ctSubtreePopSize ω u t = i, (ω u).2.2 := by
  classical
  simp [ctNeutralSFS, h]

/-- Outside the finite-born-set event, `ProbabilityTheory.ctNeutralSFS` evaluates to $0$. -/
theorem ctNeutralSFS_of_infinite {ω : List ℕ → ℝ × Bool × ℕ} {t : ℝ}
    (h : (ctBornSet ω t).Infinite) (i : ℕ) :
    ctNeutralSFS ω i t = 0 := by
  classical
  have hnfin : ¬ (ctBornSet ω t).Finite := h
  simp [ctNeutralSFS, hnfin]

/-- Measurability of `ProbabilityTheory.ctNeutralSFS` for every frequency $i$ and time $t$. -/
@[fun_prop]
theorem measurable_ctNeutralSFS (i : ℕ) (t : ℝ) :
    Measurable (fun ω : List ℕ → ℝ × Bool × ℕ ↦ ctNeutralSFS ω i t) := by
  let E : Set (List ℕ → ℝ × Bool × ℕ) := {ω | (ctBornSet ω t).Finite}
  have hE : MeasurableSet E :=
    measurableSet_finite_of_measurablePred (measurableSet_mem_ctBornSet t)
  let term : List ℕ → (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞ := fun u ω ↦
    {ω' | u ∈ ctBornSet ω' t ∧ u ≠ [] ∧ ctSubtreePopSize ω' u t = i}.indicator
      (fun ω' ↦ ((ω' u).2.2 : ℝ≥0∞)) ω
  have hterm : ∀ u, Measurable (term u) := fun u ↦ by
    refine ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply u)))).indicator ?_
    by_cases hne : u ≠ []
    · simpa [hne, Set.ofPred_and] using (measurableSet_mem_ctBornSet t u).inter
        (measurableSet_eq_fun (measurable_ctSubtreePopSize u t) measurable_const)
    · simp [hne]
  let H : (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞ := fun ω ↦ ∑' u : List ℕ, term u ω
  have hH : Measurable H := Measurable.tsum hterm
  have heq : (fun ω ↦ ctNeutralSFS ω i t) = E.indicator (fun ω ↦ ⌊(H ω).toReal⌋₊) := by
    ext ω
    by_cases hfin : (ctBornSet ω t).Finite
    · have hmemE : ω ∈ E := hfin
      rw [Set.indicator_of_mem hmemE, ctNeutralSFS_of_finite hfin]
      have hH_eq : H ω = ((∑ u ∈ hfin.toFinset with u ≠ [] ∧ ctSubtreePopSize ω u t = i,
          (ω u).2.2 : ℕ) : ℝ≥0∞) := by
        dsimp [H]
        rw [tsum_eq_sum (s := hfin.toFinset.filter fun u ↦ u ≠ [] ∧ ctSubtreePopSize ω u t = i),
          Nat.cast_sum]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hu
          exact Set.indicator_of_mem (s := {ω' | u ∈ ctBornSet ω' t ∧ u ≠ [] ∧
            ctSubtreePopSize ω' u t = i}) ⟨hu.1, hu.2⟩ _
        · intro u hu
          rw [Finset.mem_filter, Set.Finite.mem_toFinset, not_and_or] at hu
          exact Set.indicator_of_notMem (s := {ω' | u ∈ ctBornSet ω' t ∧ u ≠ [] ∧
            ctSubtreePopSize ω' u t = i})
            (fun hc ↦ hu.elim (fun h1 ↦ h1 hc.1) (fun h2 ↦ h2 hc.2)) _
      rw [hH_eq, ENNReal.toReal_natCast, Nat.floor_natCast]
    · have hnotE : ω ∉ E := hfin
      rw [Set.indicator_of_notMem hnotE, ctNeutralSFS_of_infinite hfin]
  exact heq ▸ (Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp hH)).indicator hE

private def ctFissionProb {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) : unitInterval :=
  ⟨b / (b + d), div_nonneg hb.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private def ctVertexMeasure (b d : ℝ) (ν : Measure ℕ) : Measure (ℝ × Bool × ℕ) :=
  (if 0 < b + d then expMeasure (b + d) else Measure.dirac 1).prod
    ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b / (b + d)))).prod ν)

private lemma isProbabilityMeasure_ctVertexMeasure (b d : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ctVertexMeasure b d ν) := by
  dsimp [ctVertexMeasure]
  have : IsProbabilityMeasure (if 0 < b + d then expMeasure (b + d) else Measure.dirac 1) := by
    split_ifs with h
    · exact isProbabilityMeasure_expMeasure h
    · infer_instance
  infer_instance

private lemma ctVertexMeasure_of_pos {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ) :
    ctVertexMeasure b d ν =
      (expMeasure (b + d)).prod
        ((bernoulliMeasure true false (ctFissionProb hb hd)).prod ν) := by
  have hbd : 0 < b + d := by linarith
  simp [ctVertexMeasure, ctFissionProb, hbd,
    Set.projIcc_of_mem zero_le_one ⟨div_nonneg hb.le hbd.le, (div_le_one hbd).mpr (by linarith)⟩]

/-- Product probability law $\mathbb{Q}_{b, d, \nu}$ on `List ℕ → ℝ × Bool × ℕ` assigning
independent coordinates $(\tau_u, \xi_u, M_u)$ with $\tau_u \sim \mathrm{Exp}(b + d)$ (or
$\delta_1$ when $b + d \le 0$),
$\xi_u \sim \mathrm{Bernoulli}(\mathrm{clamp}_{[0, 1]}(b / (b + d)))$, and $M_u \sim \nu$. -/
def ctBinaryTreeMeasure (b d : ℝ) (ν : Measure ℕ) : Measure (List ℕ → ℝ × Bool × ℕ) :=
  Measure.infinitePi fun _ : List ℕ ↦
    (if 0 < b + d then expMeasure (b + d) else Measure.dirac 1).prod
      ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b / (b + d)))).prod ν)

/-- Definitional unfolding of `ProbabilityTheory.ctBinaryTreeMeasure`. -/
theorem ctBinaryTreeMeasure_def (b d : ℝ) (ν : Measure ℕ) :
    ctBinaryTreeMeasure b d ν =
      Measure.infinitePi fun _ : List ℕ ↦
        (if 0 < b + d then expMeasure (b + d) else Measure.dirac 1).prod
          ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b / (b + d)))).prod ν) := by
  rfl

private lemma ctBinaryTreeMeasure_eq_infinitePi (b d : ℝ) (ν : Measure ℕ) :
    ctBinaryTreeMeasure b d ν = Measure.infinitePi fun _ : List ℕ ↦ ctVertexMeasure b d ν := by
  rfl

/-- Unconditional `IsProbabilityMeasure` instance on
`ProbabilityTheory.ctBinaryTreeMeasure`. -/
instance instIsProbabilityMeasureCtBinaryTreeMeasure (b d : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ctBinaryTreeMeasure b d ν) := by
  have := isProbabilityMeasure_ctVertexMeasure b d ν
  rw [ctBinaryTreeMeasure_eq_infinitePi]; infer_instance

/-- Coordinate evaluation at any vertex $u$ under `ProbabilityTheory.ctBinaryTreeMeasure` when
$0 < b$ and $0 \le d$. -/
theorem measurePreserving_eval_ctBinaryTreeMeasure {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (u : List ℕ) :
    MeasurePreserving (fun ω : List ℕ → ℝ × Bool × ℕ ↦ ω u) (ctBinaryTreeMeasure b d ν)
      ((expMeasure (b + d)).prod
        ((bernoulliMeasure true false
          ⟨b / (b + d), div_nonneg hb.le (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩).prod ν)) := by
  have := isProbabilityMeasure_ctVertexMeasure b d ν
  have hmp := measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ ctVertexMeasure b d ν) u
  rw [← ctBinaryTreeMeasure_eq_infinitePi, ctVertexMeasure_of_pos hb hd ν] at hmp
  convert hmp; rfl

@[simp]
theorem ctBinaryTreeMeasure_map_eval {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (u : List ℕ) :
    (ctBinaryTreeMeasure b d ν).map (fun ω : List ℕ → ℝ × Bool × ℕ ↦ ω u) =
      (expMeasure (b + d)).prod
        ((bernoulliMeasure true false
          ⟨b / (b + d), div_nonneg hb.le (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩).prod ν) :=
  (measurePreserving_eval_ctBinaryTreeMeasure hb hd ν u).map_eq

/-- Mutual independence of vertex coordinates under `ProbabilityTheory.ctBinaryTreeMeasure`. -/
theorem iIndepFun_eval_ctBinaryTreeMeasure (b d : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    iIndepFun (fun u (ω : List ℕ → ℝ × Bool × ℕ) ↦ ω u) (ctBinaryTreeMeasure b d ν) := by
  have := isProbabilityMeasure_ctVertexMeasure b d ν
  rw [ctBinaryTreeMeasure_eq_infinitePi]
  exact iIndepFun_infinitePi (P := fun _ : List ℕ ↦ ctVertexMeasure b d ν) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)

/-- Subtree shift invariance of `ProbabilityTheory.ctBinaryTreeMeasure`. -/
theorem measurePreserving_ctBinaryShift (b d : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (v : List ℕ) :
    MeasurePreserving (ctBinaryShift v) (ctBinaryTreeMeasure b d ν)
      (ctBinaryTreeMeasure b d ν) where
  measurable := measurable_ctBinaryShift v
  map_eq := by
    have := isProbabilityMeasure_ctVertexMeasure b d ν
    rw [show ctBinaryShift v = fun ω u ↦ ω (v ++ u) from rfl, ctBinaryTreeMeasure_eq_infinitePi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ ctVertexMeasure b d ν)
      (f := fun u ↦ v ++ u) (fun _ _ h ↦ List.append_cancel_left h)

@[simp, grind =]
theorem ctBinaryTreeMeasure_map_ctBinaryShift (b d : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (v : List ℕ) :
    (ctBinaryTreeMeasure b d ν).map (ctBinaryShift v) = ctBinaryTreeMeasure b d ν :=
  (measurePreserving_ctBinaryShift b d ν v).map_eq

private def ctRootSubtreeCons
    (p : (ℝ × Bool × ℕ) × (ℕ → List ℕ → ℝ × Bool × ℕ)) : List ℕ → ℝ × Bool × ℕ
  | [] => p.1
  | i :: u => p.2 i u

private lemma measurable_ctRootSubtreeCons : Measurable ctRootSubtreeCons :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma map_ctRootSubtreeCons_prod_infinitePi (b d : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    ((ctVertexMeasure b d ν).prod
      (Measure.infinitePi fun _ : ℕ ↦ ctBinaryTreeMeasure b d ν)).map ctRootSubtreeCons =
      ctBinaryTreeMeasure b d ν := by
  have := isProbabilityMeasure_ctVertexMeasure b d ν
  rw [ctBinaryTreeMeasure_eq_infinitePi]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let sC : Finset (List ℕ) := s.erase []
  let I : Finset ℕ := sC.image (fun w ↦ w.headD 0)
  let J : ℕ → Finset (List ℕ) := fun i ↦ (sC.filter (fun w ↦ w.head? = some i)).image List.tail
  let S₀ : Set (ℝ × Bool × ℕ) := if [] ∈ s then t [] else univ
  have hJ : ∀ {i u}, u ∈ J i ↔ i :: u ∈ sC := fun {i u} ↦ by
    simp only [J, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun h ↦ ⟨i :: u, ⟨h, rfl⟩, rfl⟩⟩
    rintro ⟨w, ⟨hw, hh⟩, rfl⟩
    cases w with
    | nil => simp at hh
    | cons j v => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact hw
  have hpre : ctRootSubtreeCons ⁻¹' pi (s : Set (List ℕ)) t =
      S₀ ×ˢ pi (I : Set ℕ) (fun i ↦ pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) := by
    ext ⟨k, g⟩; simp only [mem_preimage, Set.mem_pi, mem_prod, S₀]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h [] h0, trivial],
      fun i _ u hu ↦ h (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))⟩, fun ⟨hk, hg⟩ w hw ↦ ?_⟩
    cases w with
    | nil => rw [Finset.mem_coe] at hw; simpa [hw, ctRootSubtreeCons] using hk
    | cons i u =>
      have hw' : i :: u ∈ sC := Finset.mem_erase.mpr ⟨List.cons_ne_nil i u, hw⟩
      exact hg i (Finset.mem_image.mpr ⟨i :: u, hw', rfl⟩) u (hJ.mpr hw')
  rw [Measure.map_apply measurable_ctRootSubtreeCons
      (MeasurableSet.pi s.countable_toSet fun u hu ↦ ht u hu),
    hpre, Measure.prod_prod,
    Measure.infinitePi_pi _
      (fun i _ ↦ MeasurableSet.pi (J i).countable_toSet fun u hu ↦
        ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))),
    Finset.prod_congr rfl fun i _ ↦
      Measure.infinitePi_pi (fun _ : List ℕ ↦ ctVertexMeasure b d ν) fun u hu ↦
        ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))]
  have hU : sC = I.biUnion fun i ↦ (J i).image (fun u ↦ i :: u) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_image, hJ]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hu, hw⟩ ↦ hw ▸ hu⟩
    cases w with
    | nil => exact ((Finset.mem_erase.mp hw).1 rfl).elim
    | cons i u => exact ⟨i, Finset.mem_image.mpr ⟨i :: u, hw, rfl⟩, u, hw, rfl⟩
  have hD : PairwiseDisjoint (I : Set ℕ) fun i ↦ (J i).image (fun u ↦ i :: u) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <| by
      rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨v, _, heq⟩; exact (List.cons.inj heq).1.symm
  rw [show (∏ i ∈ I, ∏ u ∈ J i, ctVertexMeasure b d ν (t (i :: u))) =
      ∏ w ∈ sC, ctVertexMeasure b d ν (t w) by
    rw [hU, Finset.prod_biUnion hD]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_image fun _ _ _ _ h ↦ (List.cons.inj h).2]]
  by_cases h0 : ([] : List ℕ) ∈ s
  · simpa [S₀, h0, sC] using Finset.mul_prod_erase s (fun w ↦ ctVertexMeasure b d ν (t w)) h0
  · simp [S₀, h0, sC]

private lemma ctBinaryTreeMeasure_map_root_allChildren (b d : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    (ctBinaryTreeMeasure b d ν).map (fun ω ↦ (ω [], fun i : ℕ ↦ ctBinaryShift [i] ω)) =
      (ctVertexMeasure b d ν).prod
        (Measure.infinitePi fun _ : ℕ ↦ ctBinaryTreeMeasure b d ν) := by
  have hm : Measurable
      (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω [], fun i : ℕ ↦ ctBinaryShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ctBinaryShift [i])
  conv_lhs => rw [← map_ctRootSubtreeCons_prod_infinitePi b d ν]
  rw [Measure.map_map hm measurable_ctRootSubtreeCons,
    show (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω [], fun i : ℕ ↦ ctBinaryShift [i] ω)) ∘
      ctRootSubtreeCons = id from
      funext fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ rfl),
    Measure.map_id]

private lemma ctBinaryTreeMeasure_map_root_singleChild (b d : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (i : ℕ) :
    (ctBinaryTreeMeasure b d ν).map (fun ω ↦ (ω [], ctBinaryShift [i] ω)) =
      (ctVertexMeasure b d ν).prod (ctBinaryTreeMeasure b d ν) := by
  have hm1 : Measurable
      (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω [], fun j : ℕ ↦ ctBinaryShift [j] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_ctBinaryShift [j])
  have := isProbabilityMeasure_ctVertexMeasure b d ν
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ ctBinaryTreeMeasure b d ν) :=
    inferInstance
  rw [show (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω [], ctBinaryShift [i] ω)) =
      Prod.map id (fun g ↦ g i) ∘ fun ω ↦ (ω [], fun j : ℕ ↦ ctBinaryShift [j] ω) from rfl,
    ← Measure.map_map (measurable_id.prodMap (measurable_pi_apply i)) hm1,
    ctBinaryTreeMeasure_map_root_allChildren b d ν,
    ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i), Measure.map_id,
    Measure.infinitePi_map_eval]

/-- Joint root–children disintegration of `ProbabilityTheory.ctBinaryTreeMeasure`: when
$0 < b$ and $0 \le d$, $(\omega([]), \theta_{[0]} \omega, \theta_{[1]} \omega)$ has the product
law of the root coordinate and two independent copies of `ctBinaryTreeMeasure b d ν`. -/
theorem ctBinaryTreeMeasure_map_root_children {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    (ctBinaryTreeMeasure b d ν).map
        (fun ω ↦ (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω)) =
      ((expMeasure (b + d)).prod
        ((bernoulliMeasure true false
          ⟨b / (b + d), div_nonneg hb.le (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩).prod ν)).prod
        ((ctBinaryTreeMeasure b d ν).prod (ctBinaryTreeMeasure b d ν)) := by
  have hm1 : Measurable
      (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω [], fun j : ℕ ↦ ctBinaryShift [j] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_ctBinaryShift [j])
  have hm_pair : Measurable (fun g : ℕ → List ℕ → ℝ × Bool × ℕ ↦ (g 0, g 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have := isProbabilityMeasure_ctVertexMeasure b d ν
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ ctBinaryTreeMeasure b d ν) :=
    inferInstance
  rw [show (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω)) =
      Prod.map id (fun g ↦ (g 0, g 1)) ∘ fun ω ↦ (ω [], fun j : ℕ ↦ ctBinaryShift [j] ω) from rfl,
    ← Measure.map_map (measurable_id.prodMap hm_pair) hm1,
    ctBinaryTreeMeasure_map_root_allChildren b d ν,
    ← Measure.map_prod_map _ _ measurable_id hm_pair, Measure.map_id,
    Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1), ctVertexMeasure_of_pos hb hd ν]
  rfl

end TreeAndSFS

end ProbabilityTheory
