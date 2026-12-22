module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Extended-Real Upper Addition and Trajectorial Superhedging Foundations

This module establishes the extended-real upper-addition arithmetic (`∞ + (-∞) = ∞`) and the
foundational trajectorial setting for discrete-time model-free superhedging: trajectory spaces,
conditional node spaces, up-down/flat/arbitrage node classifications, non-anticipative functions
and portfolios, portfolio value processes and asymptotic lower limits, stopping times and stopped
portfolios, arbitrage step and tail sets, trajectorial completeness and completion, and node-shift
subspaces.

## Main declarations

* `PaperLib.ProbabilityTheory.Superhedging.upperAdd`,
  `PaperLib.ProbabilityTheory.Superhedging.upperSub`,
  `PaperLib.ProbabilityTheory.Superhedging.posPart`,
  `PaperLib.ProbabilityTheory.Superhedging.erealAbs`,
  `PaperLib.ProbabilityTheory.Superhedging.nonnegSeries`: extended-real upper addition (`⊤ + ⊥ =
  ⊤`),
  upper subtraction, positive part, absolute value, and countable nonnegative series.
* `PaperLib.ProbabilityTheory.Superhedging.TrajectorySpace`,
  `PaperLib.ProbabilityTheory.Superhedging.condSpace`,
  `PaperLib.ProbabilityTheory.Superhedging.delta`: trajectory spaces with fixed initial value,
  conditional
  spaces at nodes `(S, j)`, and price increments.
* `PaperLib.ProbabilityTheory.Superhedging.IsUpDownNode`,
  `PaperLib.ProbabilityTheory.Superhedging.IsFlatNode`,
  `PaperLib.ProbabilityTheory.Superhedging.IsArbitrageFreeNode`,
  `PaperLib.ProbabilityTheory.Superhedging.IsArbitrageNode`,
  `PaperLib.ProbabilityTheory.Superhedging.IsTypeIArbitrageNode`,
  `PaperLib.ProbabilityTheory.Superhedging.IsTypeIIArbitrageNode`: four-way classification of nodes.
* `PaperLib.ProbabilityTheory.Superhedging.HasMaturity`,
  `PaperLib.ProbabilityTheory.Superhedging.IsFiniteMaturity`,
  `PaperLib.ProbabilityTheory.Superhedging.IsNonAnticipativeSeq`,
  `PaperLib.ProbabilityTheory.Superhedging.IsCondPortfolio`,
  `PaperLib.ProbabilityTheory.Superhedging.portfolioVal`,
  `PaperLib.ProbabilityTheory.Superhedging.IsNonnegCondPortfolio`,
  `PaperLib.ProbabilityTheory.Superhedging.liminfPortfolio`: non-anticipativity, portfolios,
  portfolio
  wealth processes, and asymptotic lower limits.
* `PaperLib.ProbabilityTheory.Superhedging.IsStoppingTime`,
  `PaperLib.ProbabilityTheory.Superhedging.stPortfolio`,
  `PaperLib.ProbabilityTheory.Superhedging.isNonAnticipativeSeq_stPortfolio`: trajectory-based
  stopping
  times and pasted portfolios.
* `PaperLib.ProbabilityTheory.Superhedging.arbStepSet`,
  `PaperLib.ProbabilityTheory.Superhedging.arbTailSet`,
  `PaperLib.ProbabilityTheory.Superhedging.arbNodeSet`,
  `PaperLib.ProbabilityTheory.Superhedging.typeIArbSet`,
  `PaperLib.ProbabilityTheory.Superhedging.typeIIArbSet`: arbitrage trajectory sets.
* `PaperLib.ProbabilityTheory.Superhedging.IsConsistentSeq`,
  `PaperLib.ProbabilityTheory.Superhedging.diagLimit`,
  `PaperLib.ProbabilityTheory.Superhedging.trajCompletion`,
  `PaperLib.ProbabilityTheory.Superhedging.IsTrajComplete`,
  `PaperLib.ProbabilityTheory.Superhedging.shiftSpace`: trajectorial completion and node-shift
  subspaces.

## References

* C. Bender, S. E. Ferrando, K. Gajewski, A. L. Gonzalez, *Superhedging Supermartingales*,
  arXiv:2312.14445 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal ENNReal BigOperators Topology
open Filter Set

namespace PaperLib.ProbabilityTheory.Superhedging

/-! ### Extended-real upper addition and nonnegative series -/

/-- Upper addition on `EReal`, coinciding with standard addition except that `⊤ + ⊥ = ⊤` and
`⊥ + ⊤ = ⊤` (`∞ + (-∞) = ∞`). -/
noncomputable def upperAdd (x y : EReal) : EReal :=
  match x, y with
  | ⊤, _ => ⊤
  | _, ⊤ => ⊤
  | ⊥, _ => ⊥
  | _, ⊥ => ⊥
  | (a : ℝ), (b : ℝ) => ((a + b : ℝ) : EReal)

lemma upperAdd_def (x y : EReal) :
    upperAdd x y =
      match x, y with
      | ⊤, _ => ⊤
      | _, ⊤ => ⊤
      | ⊥, _ => ⊥
      | _, ⊥ => ⊥
      | (a : ℝ), (b : ℝ) => ((a + b : ℝ) : EReal) := by rfl

/-- Upper subtraction on `EReal`, defined by `upperAdd x (-y)`. -/
noncomputable def upperSub (x y : EReal) : EReal := upperAdd x (-y)

lemma upperSub_def (x y : EReal) : upperSub x y = upperAdd x (-y) := by rfl

/-- Positive part `max x 0` on `EReal`. -/
noncomputable def posPart (x : EReal) : EReal := max x 0

lemma posPart_def (x : EReal) : posPart x = max x 0 := by rfl

/-- Extended-real absolute value `max x (-x)` on `EReal`. -/
noncomputable def erealAbs (x : EReal) : EReal := max x (-x)

lemma erealAbs_def (x : EReal) : erealAbs x = max x (-x) := by rfl

/-- Countable series of nonnegative parts `∑' m, (a m).toENNReal` coerced back to `EReal`. -/
noncomputable def nonnegSeries (a : ℕ → EReal) : EReal :=
  ((∑' m, (a m).toENNReal : ENNReal) : EReal)

lemma nonnegSeries_def (a : ℕ → EReal) :
    nonnegSeries a = ((∑' m, (a m).toENNReal : ENNReal) : EReal) := by rfl

@[simp, grind =]
lemma top_upperAdd (y : EReal) : upperAdd ⊤ y = ⊤ := by cases y <;> rfl

@[simp, grind =]
lemma upperAdd_top (x : EReal) : upperAdd x ⊤ = ⊤ := by cases x <;> rfl

@[simp]
lemma upperAdd_bot_of_ne_top {x : EReal} (hx : x ≠ ⊤) : upperAdd x ⊥ = ⊥ := by
  induction x <;> first | rfl | exact absurd rfl hx

@[simp]
lemma bot_upperAdd_of_ne_top {y : EReal} (hy : y ≠ ⊤) : upperAdd ⊥ y = ⊥ := by
  induction y <;> first | rfl | exact absurd rfl hy

@[simp, grind =]
lemma upperAdd_coe (a b : ℝ) : upperAdd (a : EReal) (b : EReal) = ((a + b : ℝ) : EReal) := by rfl

@[simp, grind =]
lemma upperAdd_zero (x : EReal) : upperAdd x 0 = x := by
  induction x with
  | bot | top => rfl
  | coe a =>
    change upperAdd (a : EReal) ((0 : ℝ) : EReal) = (a : EReal)
    rw [upperAdd_coe, add_zero]

@[simp, grind =]
lemma zero_upperAdd (x : EReal) : upperAdd 0 x = x := by
  induction x with
  | bot | top => rfl
  | coe a =>
    change upperAdd ((0 : ℝ) : EReal) (a : EReal) = (a : EReal)
    rw [upperAdd_coe, zero_add]

lemma upperAdd_comm (x y : EReal) : upperAdd x y = upperAdd y x := by
  induction x <;> induction y <;> simp [add_comm]

lemma upperAdd_assoc (x y z : EReal) :
    upperAdd (upperAdd x y) z = upperAdd x (upperAdd y z) := by
  induction x <;> induction y <;> induction z <;> simp [-EReal.coe_add, add_assoc]

lemma upperAdd_le_upperAdd {x₁ x₂ y₁ y₂ : EReal} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    upperAdd x₁ y₁ ≤ upperAdd x₂ y₂ := by
  induction x₁ <;> induction x₂ <;> induction y₁ <;> induction y₂ <;>
    simp_all [-EReal.coe_add, add_le_add]

lemma upperAdd_eq_add_of_ne_bot {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    upperAdd x y = x + y := by
  induction x with
  | bot => exact absurd rfl hx
  | top => induction y <;> first | exact absurd rfl hy | simp
  | coe a => induction y <;> first | exact absurd rfl hy | simp [EReal.coe_add]

lemma upperAdd_eq_add_of_nonneg {x y : EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    upperAdd x y = x + y :=
  upperAdd_eq_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hx))
    (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hy))

lemma add_le_upperAdd (x y : EReal) : x + y ≤ upperAdd x y := by
  induction x <;> induction y <;> simp [EReal.coe_add]

lemma neg_upperAdd (x y : EReal) : -(upperAdd x y) = (-x) + (-y) := by
  induction x <;> induction y <;> simp [← EReal.coe_neg, ← EReal.coe_add, add_comm]

lemma neg_add_eq_upperAdd_neg (x y : EReal) : -(x + y) = upperAdd (-x) (-y) := by
  induction x <;> induction y <;> simp [← EReal.coe_neg, ← EReal.coe_add, add_comm]

lemma upperAdd_coe_ennreal (x y : ℝ≥0∞) :
    upperAdd (x : EReal) (y : EReal) = ((x + y : ℝ≥0∞) : EReal) := by
  rw [upperAdd_eq_add_of_nonneg (EReal.coe_ennreal_nonneg x) (EReal.coe_ennreal_nonneg y)]
  exact (EReal.coe_ennreal_add x y).symm

@[simp, grind =]
lemma upperSub_zero (x : EReal) : upperSub x 0 = x := by simp [upperSub]

@[simp, grind =]
lemma zero_upperSub (x : EReal) : upperSub 0 x = -x := by simp [upperSub]

@[simp, grind =]
lemma upperSub_coe (a b : ℝ) : upperSub (a : EReal) (b : EReal) = ((a - b : ℝ) : EReal) := by
  change upperAdd (a : EReal) ((-b : ℝ) : EReal) = ((a - b : ℝ) : EReal)
  rw [upperAdd_coe, sub_eq_add_neg]

lemma upperSub_le_upperSub {x₁ x₂ y₁ y₂ : EReal} (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) :
    upperSub x₁ y₁ ≤ upperSub x₂ y₂ :=
  upperAdd_le_upperAdd hx (EReal.neg_le_neg_iff.mpr hy)

@[simp]
lemma upperSub_eq_top_iff {x y : EReal} : upperSub x y = ⊤ ↔ x = ⊤ ∨ y = ⊥ := by
  induction x <;> induction y <;> simp [upperSub, ← EReal.coe_neg]

@[simp]
lemma upperSub_eq_bot_iff {x y : EReal} :
    upperSub x y = ⊥ ↔ (x = ⊥ ∧ y ≠ ⊥) ∨ (y = ⊤ ∧ x ≠ ⊤) := by
  induction x <;> induction y <;> simp [upperSub, ← EReal.coe_neg]

lemma upperSub_eq_zero_iff {x y : EReal} :
    upperSub x y = 0 ↔ x = y ∧ x ≠ ⊤ ∧ x ≠ ⊥ := by
  induction x with
  | bot => induction y <;> simp [upperSub, ← EReal.coe_neg]
  | top => induction y <;> simp [upperSub]
  | coe a =>
    induction y with
    | bot | top => simp [upperSub]
    | coe b => rw [upperSub_coe, EReal.coe_eq_zero, sub_eq_zero]; simp

lemma upperSub_self_of_ne_top_of_ne_bot {x : EReal} (ht : x ≠ ⊤) (hb : x ≠ ⊥) :
    upperSub x x = 0 :=
  upperSub_eq_zero_iff.mpr ⟨rfl, ht, hb⟩

lemma nonneg_iff_of_upperSub {x y : EReal} : 0 ≤ upperSub x y ↔ y ≤ x := by
  induction x with
  | bot => induction y <;> simp [upperSub, ← EReal.coe_neg]
  | top => induction y <;> simp [upperSub]
  | coe a =>
    induction y with
    | bot | top => simp [upperSub]
    | coe b => rw [upperSub_coe, EReal.coe_nonneg, sub_nonneg, EReal.coe_le_coe_iff]

lemma upperSub_nonpos_iff {x y : EReal} :
    upperSub x y ≤ 0 ↔ x ≤ y ∧ (x ≠ ⊤ ∨ y ≠ ⊤) ∧ (x ≠ ⊥ ∨ y ≠ ⊥) := by
  induction x with
  | bot => induction y <;> simp [upperSub, ← EReal.coe_neg]
  | top => induction y <;> simp [upperSub]
  | coe a =>
    induction y with
    | bot | top => simp [upperSub]
    | coe b => rw [upperSub_coe, EReal.coe_nonpos, sub_nonpos, EReal.coe_le_coe_iff]; simp

lemma mul_upperAdd_of_nonneg_of_ne_top {c x y : EReal} (hc0 : 0 ≤ c) (hct : c ≠ ⊤) :
    c * upperAdd x y = upperAdd (c * x) (c * y) := by
  induction c with
  | bot => exact absurd hc0 (not_le_of_gt EReal.bot_lt_zero)
  | top => exact absurd rfl hct
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.mp hc0
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp
    · induction x <;> induction y <;>
        simp [EReal.coe_mul_top_of_pos hr_pos, EReal.coe_mul_bot_of_pos hr_pos,
          -EReal.coe_add, ← EReal.coe_mul, mul_add]

@[simp]
lemma posPart_nonneg (x : EReal) : 0 ≤ posPart x := le_max_right x 0

lemma le_posPart (x : EReal) : x ≤ posPart x := le_max_left x 0

@[simp, grind =]
lemma posPart_zero : posPart 0 = 0 := max_self 0

@[simp, grind =]
lemma posPart_top : posPart ⊤ = ⊤ := max_eq_left le_top

@[simp, grind =]
lemma posPart_bot : posPart ⊥ = 0 := max_eq_right bot_le

lemma posPart_of_nonneg {x : EReal} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

lemma posPart_of_nonpos {x : EReal} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

@[simp]
lemma posPart_eq_zero_iff {x : EReal} : posPart x = 0 ↔ x ≤ 0 := by
  rw [posPart, max_eq_right_iff]

lemma posPart_mono : Monotone posPart := fun _ _ h ↦ max_le_max_right 0 h

lemma posPart_eq_coe_toENNReal (x : EReal) : posPart x = (x.toENNReal : EReal) := by
  rw [posPart, max_comm, EReal.coe_toENNReal_eq_max]

@[simp]
lemma posPart_coe (a : ℝ) : posPart (a : EReal) = ((max a 0 : ℝ) : EReal) := by
  rw [posPart]
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left (EReal.coe_nonneg.mpr ha), max_eq_left ha]
  · rw [max_eq_right (EReal.coe_nonpos.mpr ha), max_eq_right ha, EReal.coe_zero]

lemma le_upperAdd_posPart_sub (f g : EReal) :
    f ≤ upperAdd g (posPart (upperSub f g)) := by
  induction f with
  | bot => exact bot_le
  | top => induction g <;> simp [upperSub]
  | coe a =>
    induction g with
    | bot | top => simp [upperSub]
    | coe b =>
      rw [upperSub_def]
      change (a : EReal) ≤ upperAdd (b : EReal) (posPart (upperAdd (a : EReal) ((-b : ℝ) : EReal)))
      rw [upperAdd_coe, posPart_coe, upperAdd_coe, EReal.coe_le_coe_iff]
      linarith [le_max_left (a + -b) 0]

lemma max_le_upperAdd_posPart_sub (f g : EReal) :
    max f g ≤ upperAdd g (posPart (upperSub f g)) :=
  max_le (le_upperAdd_posPart_sub f g)
    (by simpa using upperAdd_le_upperAdd le_rfl (posPart_nonneg (upperSub f g)))

@[simp]
lemma erealAbs_nonneg (x : EReal) : 0 ≤ erealAbs x := by
  induction x with
  | bot | top => simp [erealAbs]
  | coe a =>
    change (0 : EReal) ≤ max (a : EReal) ((-a : ℝ) : EReal)
    rcases le_total 0 a with ha | ha
    · exact le_trans (EReal.coe_nonneg.mpr ha) (le_max_left _ _)
    · exact le_trans (EReal.coe_nonneg.mpr (neg_nonneg.mpr ha)) (le_max_right _ _)

@[simp, grind =]
lemma erealAbs_zero : erealAbs 0 = 0 := by simp [erealAbs]

@[simp, grind =]
lemma erealAbs_neg (x : EReal) : erealAbs (-x) = erealAbs x := by
  rw [erealAbs, erealAbs, neg_neg, max_comm]

@[simp, grind =]
lemma erealAbs_top : erealAbs ⊤ = ⊤ := by simp [erealAbs]

@[simp, grind =]
lemma erealAbs_bot : erealAbs ⊥ = ⊤ := by simp [erealAbs]

@[simp, grind =]
lemma erealAbs_coe (a : ℝ) : erealAbs (a : EReal) = ((|a| : ℝ) : EReal) := by
  rw [erealAbs, ← EReal.coe_neg]
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, max_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))]
  · rw [abs_of_nonpos ha, max_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))]

lemma le_erealAbs (x : EReal) : x ≤ erealAbs x := le_max_left x (-x)

lemma neg_le_erealAbs (x : EReal) : -x ≤ erealAbs x := le_max_right x (-x)

lemma posPart_le_erealAbs (x : EReal) : posPart x ≤ erealAbs x :=
  max_le (le_erealAbs x) (erealAbs_nonneg x)

lemma erealAbs_of_nonneg {x : EReal} (hx : 0 ≤ x) : erealAbs x = x := by
  refine max_eq_left (le_trans ?_ hx)
  rwa [← EReal.neg_le_neg_iff, neg_neg, neg_zero]

lemma erealAbs_of_nonpos {x : EReal} (hx : x ≤ 0) : erealAbs x = -x := by
  rw [← erealAbs_neg, erealAbs_of_nonneg (EReal.neg_nonneg.mpr hx)]

@[simp]
lemma erealAbs_eq_zero_iff {x : EReal} : erealAbs x = 0 ↔ x = 0 := by
  induction x <;> simp

lemma erealAbs_upperAdd_le (x y : EReal) :
    erealAbs (upperAdd x y) ≤ upperAdd (erealAbs x) (erealAbs y) := by
  induction x with
  | bot | top => simp
  | coe a =>
    induction y with
    | bot | top => simp
    | coe b =>
      rw [upperAdd_coe, erealAbs_coe, erealAbs_coe, erealAbs_coe, upperAdd_coe,
        EReal.coe_le_coe_iff]
      exact abs_add_le a b

lemma erealAbs_mul (c : ℝ) (x : EReal) :
    erealAbs ((c : EReal) * x) = ((|c| : ℝ) : EReal) * erealAbs x := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hpos : 0 < |c| := abs_pos.mpr hc.ne
    induction x with
    | top =>
      rw [EReal.coe_mul_top_of_neg hc, erealAbs_bot, erealAbs_top, EReal.coe_mul_top_of_pos hpos]
    | bot =>
      rw [EReal.coe_mul_bot_of_neg hc, erealAbs_top, erealAbs_bot, EReal.coe_mul_top_of_pos hpos]
    | coe a => rw [← EReal.coe_mul, erealAbs_coe, erealAbs_coe, ← EReal.coe_mul, abs_mul]
  · simp
  · have hpos : 0 < |c| := abs_pos.mpr hc.ne'
    induction x with
    | top =>
      rw [EReal.coe_mul_top_of_pos hc, erealAbs_top, EReal.coe_mul_top_of_pos hpos]
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hc, erealAbs_bot, EReal.coe_mul_top_of_pos hpos]
    | coe a => rw [← EReal.coe_mul, erealAbs_coe, erealAbs_coe, ← EReal.coe_mul, abs_mul]

/-! #### Nonnegative series API -/

@[simp]
lemma nonnegSeries_nonneg (a : ℕ → EReal) : 0 ≤ nonnegSeries a := EReal.coe_ennreal_nonneg _

@[simp, grind =]
lemma nonnegSeries_zero : nonnegSeries (fun _ ↦ 0) = 0 := by simp [nonnegSeries]

lemma nonnegSeries_mono {a b : ℕ → EReal} (h : ∀ m, a m ≤ b m) :
    nonnegSeries a ≤ nonnegSeries b := by
  rw [nonnegSeries, nonnegSeries, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact tsum_le_tsum fun m ↦ EReal.toENNReal_le_toENNReal (h m)

lemma le_nonnegSeries (a : ℕ → EReal) (m : ℕ) : a m ≤ nonnegSeries a := by
  calc
    a m ≤ ((a m).toENNReal : EReal) := by
      rw [← posPart_eq_coe_toENNReal]
      exact le_posPart (a m)
    _ ≤ nonnegSeries a := by
      rw [nonnegSeries, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact le_tsum (fun k ↦ (a k).toENNReal) m

lemma sum_le_nonnegSeries {a : ℕ → EReal} (ha : ∀ m, 0 ≤ a m) (s : Finset ℕ) :
    (∑ m ∈ s, a m) ≤ nonnegSeries a := by
  have hsum : ∑ m ∈ s, a m = ((∑ m ∈ s, (a m).toENNReal : ℝ≥0∞) : EReal) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons m s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih, EReal.coe_ennreal_add, EReal.coe_toENNReal (ha m)]
  rw [hsum, nonnegSeries, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact sum_le_tsum s

lemma nonnegSeries_eq_of_nonpos {a : ℕ → EReal} (h : ∀ m, a m ≤ 0) :
    nonnegSeries a = 0 := by
  have h0 : ∀ m, (a m).toENNReal = 0 := fun m ↦ EReal.toENNReal_of_nonpos (h m)
  simp [nonnegSeries, h0]

lemma nonnegSeries_upperAdd {a b : ℕ → EReal} (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m) :
    nonnegSeries (fun m ↦ upperAdd (a m) (b m)) = upperAdd (nonnegSeries a) (nonnegSeries b) := by
  have hterm : ∀ m, (upperAdd (a m) (b m)).toENNReal = (a m).toENNReal + (b m).toENNReal := by
    intro m
    rw [upperAdd_eq_add_of_nonneg (ha m) (hb m), EReal.toENNReal_add (ha m) (hb m)]
  simp_rw [nonnegSeries, hterm, tsum_add, upperAdd_coe_ennreal]

lemma nonnegSeries_upperAdd_le (a b : ℕ → EReal) :
    nonnegSeries (fun m ↦ upperAdd (a m) (b m)) ≤ upperAdd (nonnegSeries a) (nonnegSeries b) := by
  rw [nonnegSeries, nonnegSeries, nonnegSeries, upperAdd_coe_ennreal,
    EReal.coe_ennreal_le_coe_ennreal_iff, ← tsum_add]
  refine tsum_le_tsum fun m ↦ ?_
  induction h1 : a m with
  | bot => induction h2 : b m <;> simp
  | top => induction h2 : b m <;> simp
  | coe x =>
    induction h2 : b m with
    | bot => simp
    | top => simp
    | coe y =>
      rw [upperAdd_coe, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        EReal.real_coe_toENNReal]
      exact ENNReal.ofReal_add_le

lemma nonnegSeries_mul_const {c : ℝ} (hc : 0 ≤ c) {a : ℕ → EReal} (ha : ∀ m, 0 ≤ a m) :
    nonnegSeries (fun m ↦ (c : EReal) * a m) = (c : EReal) * nonnegSeries a := by
  have hterm : ∀ m, ((c : EReal) * a m).toENNReal = ENNReal.ofReal c * (a m).toENNReal := by
    intro m
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp
    · induction hm : a m with
      | bot => exact absurd (hm ▸ ha m) (not_le_of_gt EReal.bot_lt_zero)
      | top =>
        rw [EReal.coe_mul_top_of_pos hc_pos, EReal.toENNReal_top,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
      | coe x => simp [← EReal.coe_mul, ENNReal.ofReal_mul hc]
  simp_rw [nonnegSeries, hterm, ENNReal.tsum_mul_left]
  rcases hc.eq_or_lt with rfl | _
  · simp
  · rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc]

lemma nonnegSeries_coe_eq_tsum {v : ℕ → ℝ} (hv : ∀ m, 0 ≤ v m) (hs : Summable v) :
    nonnegSeries (fun m ↦ (v m : EReal)) = ((∑' m, v m : ℝ) : EReal) := by
  rw [nonnegSeries]
  have hsum : (∑' m, ENNReal.ofReal (v m)) = ENNReal.ofReal (∑' m, v m) :=
    (ENNReal.ofReal_tsum_of_nonneg hv hs).symm
  simp only [EReal.real_coe_toENNReal, hsum, EReal.coe_ennreal_ofReal]
  exact congr_arg Real.toEReal (max_eq_left (tsum_nonneg hv))

lemma nonnegSeries_coe_eq_top_of_not_summable {v : ℕ → ℝ} (hv : ∀ m, 0 ≤ v m) (hs : ¬ Summable v) :
    nonnegSeries (fun m ↦ (v m : EReal)) = ⊤ := by
  rw [nonnegSeries]
  simp only [EReal.real_coe_toENNReal, EReal.coe_ennreal_eq_top_iff]
  by_contra hne
  apply hs
  have hreal := ENNReal.summable_toReal hne
  simpa [ENNReal.toReal_ofReal (hv _)] using hreal

lemma nonnegSeries_lt_top_iff {v : ℕ → ℝ} (hv : ∀ m, 0 ≤ v m) :
    nonnegSeries (fun m ↦ (v m : EReal)) < ⊤ ↔ Summable v := by
  refine ⟨fun hlt ↦ ?_, fun hs ↦ ?_⟩
  · by_contra hns
    rw [nonnegSeries_coe_eq_top_of_not_summable hv hns] at hlt
    exact lt_irrefl ⊤ hlt
  · rw [nonnegSeries_coe_eq_tsum hv hs]
    exact EReal.coe_lt_top _

lemma nonnegSeries_const_pos {c : EReal} (hc : 0 < c) :
    nonnegSeries (fun _ ↦ c) = ⊤ := by
  rw [nonnegSeries, EReal.coe_ennreal_eq_top_iff]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (EReal.toENNReal_ne_zero_iff.mpr hc)

lemma nonnegSeries_single (k : ℕ) {c : EReal} (hc : 0 ≤ c) :
    nonnegSeries (fun m ↦ if m = k then c else 0) = c := by
  rw [nonnegSeries]
  have hfun : (fun m ↦ (if m = k then c else 0 : EReal).toENNReal) =
      fun m ↦ if m = k then c.toENNReal else 0 := by
    ext m
    split_ifs <;> simp
  rw [hfun, tsum_ite_eq, EReal.coe_toENNReal hc]

lemma nonnegSeries_cons (a0 : EReal) (a : ℕ → EReal) (ha0 : 0 ≤ a0) :
    nonnegSeries (fun m ↦ Nat.casesOn m a0 a) = upperAdd a0 (nonnegSeries a) := by
  rw [nonnegSeries, nonnegSeries, tsum_eq_zero_add' CompleteLattice.summable]
  change (((a0.toENNReal + ∑' m, (a m).toENNReal : ℝ≥0∞) : EReal)) = _
  rw [← upperAdd_coe_ennreal, EReal.coe_toENNReal ha0]

lemma nonnegSeries_pair (f : ℕ → ℕ → EReal) :
    nonnegSeries (fun p ↦ f (Nat.unpair p).1 (Nat.unpair p).2) =
      nonnegSeries (fun k ↦ nonnegSeries (fun m ↦ f k m)) := by
  have hinner : ∀ k, (nonnegSeries (fun m ↦ f k m)).toENNReal =
      ∑' m, (f k m).toENNReal := fun _ ↦ EReal.toENNReal_coe
  rw [nonnegSeries, nonnegSeries]
  simp only [hinner]
  congr 1
  rw [← tsum_prod]
  exact Equiv.tsum_eq Nat.pairEquiv.symm (fun q : ℕ × ℕ ↦ (f q.1 q.2).toENNReal)

/-- Fatou's lemma for countable nonnegative extended-real series: the series of pointwise lower
limits is bounded above by the lower limit of the series. -/
theorem nonnegSeries_liminf_le (g : ℕ → ℕ → EReal) :
    nonnegSeries (fun m ↦ liminf (fun n ↦ g m n) atTop) ≤
      liminf (fun n ↦ nonnegSeries (fun m ↦ g m n)) atTop := by
  have h_ereal_fatou : ∀ u : ℕ → ℕ → ℝ≥0∞,
      ((∑' m, liminf (fun n ↦ u m n) atTop : ℝ≥0∞) : EReal) ≤
        liminf (fun n ↦ ((∑' m, u m n : ℝ≥0∞) : EReal)) atTop := by
    intro u
    have houter : (((liminf (fun n ↦ ∑' m, u m n) atTop : ℝ≥0∞) : EReal)) =
        liminf (fun n ↦ ((∑' m, u m n : ℝ≥0∞) : EReal)) atTop :=
      Monotone.map_liminf_of_continuousAt EReal.coe_ennreal_strictMono.monotone
        (fun n ↦ ∑' m, u m n) continuous_coe_ennreal_ereal.continuousAt
    rw [← houter, EReal.coe_ennreal_le_coe_ennreal_iff, tsum_eq_iSup_sum, iSup_le_iff]
    intro s
    have hfin : ∀ s' : Finset ℕ,
        ((∑ m ∈ s', liminf (fun n ↦ u m n) atTop : ℝ≥0∞) : EReal) ≤
          ((liminf (fun n ↦ ∑ m ∈ s', u m n) atTop : ℝ≥0∞) : EReal) := by
      intro s'
      induction s' using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih =>
        simp_rw [Finset.sum_cons, EReal.coe_ennreal_add]
        have h1 : (((liminf (fun n ↦ u a n) atTop : ℝ≥0∞) : EReal)) =
            liminf (fun n ↦ (u a n : EReal)) atTop :=
          Monotone.map_liminf_of_continuousAt EReal.coe_ennreal_strictMono.monotone
            (fun n ↦ u a n) continuous_coe_ennreal_ereal.continuousAt
        have h2 : (((liminf (fun n ↦ ∑ m ∈ t, u m n) atTop : ℝ≥0∞) : EReal)) =
            liminf (fun n ↦ ((∑ m ∈ t, u m n : ℝ≥0∞) : EReal)) atTop :=
          Monotone.map_liminf_of_continuousAt EReal.coe_ennreal_strictMono.monotone
            (fun n ↦ ∑ m ∈ t, u m n) continuous_coe_ennreal_ereal.continuousAt
        have h3 : (((liminf (fun n ↦ u a n + ∑ m ∈ t, u m n) atTop : ℝ≥0∞) : EReal)) =
            liminf (fun n ↦ (u a n : EReal) + ((∑ m ∈ t, u m n : ℝ≥0∞) : EReal)) atTop := by
          simp_rw [← EReal.coe_ennreal_add]
          exact Monotone.map_liminf_of_continuousAt EReal.coe_ennreal_strictMono.monotone
            (fun n ↦ u a n + ∑ m ∈ t, u m n) continuous_coe_ennreal_ereal.continuousAt
        rw [h3]
        refine (add_le_add le_rfl ih).trans ?_
        rw [h1, h2]
        exact EReal.le_liminf_add
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff]
    exact (hfin s).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (liminf_le_liminf (Eventually.of_forall fun _ ↦ sum_le_tsum s)))
  have hterm : ∀ m, (liminf (fun n ↦ g m n) atTop).toENNReal =
      liminf (fun n ↦ (g m n).toENNReal) atTop := fun m ↦
    Monotone.map_liminf_of_continuousAt (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h)
      (fun n ↦ g m n) EReal.continuous_toENNReal.continuousAt
  rw [nonnegSeries]
  simp_rw [hterm, nonnegSeries]
  exact h_ereal_fatou (fun m n ↦ (g m n).toENNReal)

/-! ### Trajectory spaces, conditional spaces, and node classifications -/

/-- A discrete-time trajectory space with fixed initial asset price `s0` at time `0`. -/
@[ext]
structure TrajectorySpace where
  /-- Common initial coordinate `S 0 = s0` of all trajectories in the space. -/
  s0 : ℝ
  /-- Set of admissible price trajectories `ℕ → ℝ`. -/
  carrier : Set (ℕ → ℝ)
  /-- Every trajectory in `carrier` starts at `s0` at time `0`. -/
  init_eq : ∀ S ∈ carrier, S 0 = s0

/-- Membership of a price trajectory in a `TrajectorySpace`. -/
instance instMembershipTrajectorySpace : Membership (ℕ → ℝ) TrajectorySpace where
  mem 𝒮 S := S ∈ 𝒮.carrier

@[simp, grind =]
lemma mem_carrier_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ} : S ∈ 𝒮.carrier ↔ S ∈ 𝒮 := Iff.rfl

lemma TrajectorySpace.eval_zero {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) :
    S 0 = 𝒮.s0 :=
  𝒮.init_eq S hS

/-- Conditional trajectory space `𝒮_{(S, j)}` consisting of all trajectories in `𝒮` matching `S`
up to time `j`. -/
@[expose] def condSpace (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Set (ℕ → ℝ) :=
  {T ∈ 𝒮 | ∀ i ≤ j, T i = S i}

lemma condSpace_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    condSpace 𝒮 S j = {T ∈ 𝒮 | ∀ i ≤ j, T i = S i} := by rfl

@[grind =]
lemma mem_condSpace_iff {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ} :
    T ∈ condSpace 𝒮 S j ↔ T ∈ 𝒮 ∧ ∀ i ≤ j, T i = S i := Iff.rfl

lemma condSpace_subset {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} :
    condSpace 𝒮 S j ⊆ 𝒮.carrier := fun _ hT ↦ hT.1

lemma self_mem_condSpace {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) (j : ℕ) :
    S ∈ condSpace 𝒮 S j :=
  ⟨hS, fun _ _ ↦ rfl⟩

lemma condSpace_nonempty {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) (j : ℕ) :
    (condSpace 𝒮 S j).Nonempty :=
  ⟨S, self_mem_condSpace hS j⟩

lemma condSpace_zero {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) :
    condSpace 𝒮 S 0 = 𝒮.carrier := by
  ext T
  simp only [mem_condSpace_iff, mem_carrier_iff, Nat.le_zero, forall_eq, and_iff_left_iff_imp]
  intro hT
  rw [𝒮.eval_zero hT, 𝒮.eval_zero hS]

@[simp, grind =]
lemma condSpace_zero_const (𝒮 : TrajectorySpace) :
    condSpace 𝒮 (fun _ ↦ 𝒮.s0) 0 = 𝒮.carrier := by
  ext T
  simp only [mem_condSpace_iff, mem_carrier_iff, Nat.le_zero, forall_eq, and_iff_left_iff_imp]
  exact fun hT ↦ 𝒮.eval_zero hT

lemma condSpace_eq_of_eq_upto {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (h : ∀ i ≤ j, T i = S i) :
    condSpace 𝒮 T j = condSpace 𝒮 S j := by
  ext U
  simp only [mem_condSpace_iff]
  exact ⟨fun ⟨hU, hUT⟩ ↦ ⟨hU, fun i hi ↦ (hUT i hi).trans (h i hi)⟩,
    fun ⟨hU, hUS⟩ ↦ ⟨hU, fun i hi ↦ (hUS i hi).trans (h i hi).symm⟩⟩

lemma condSpace_eq_of_mem {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) :
    condSpace 𝒮 T j = condSpace 𝒮 S j :=
  condSpace_eq_of_eq_upto hT.2

lemma condSpace_mono {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k) :
    condSpace 𝒮 S k ⊆ condSpace 𝒮 S j :=
  fun _ ⟨hT, hTS⟩ ↦ ⟨hT, fun i hi ↦ hTS i (hi.trans hjk)⟩

lemma condSpace_eq_or_disjoint (𝒮 : TrajectorySpace) (S T : ℕ → ℝ) (j : ℕ) :
    condSpace 𝒮 S j = condSpace 𝒮 T j ∨ Disjoint (condSpace 𝒮 S j) (condSpace 𝒮 T j) := by
  by_cases h : (condSpace 𝒮 S j ∩ condSpace 𝒮 T j).Nonempty
  · obtain ⟨U, hUS, hUT⟩ := h
    exact Or.inl ((condSpace_eq_of_mem hUS).symm.trans (condSpace_eq_of_mem hUT))
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp h |> Set.disjoint_iff_inter_eq_empty.mpr)

/-- One-step coordinate increment `Δ_i S = S (i + 1) - S i`. -/
def delta (S : ℕ → ℝ) (i : ℕ) : ℝ := S (i + 1) - S i

lemma delta_def (S : ℕ → ℝ) (i : ℕ) : delta S i = S (i + 1) - S i := by rfl

@[simp]
lemma delta_const (c : ℝ) (i : ℕ) : delta (fun _ ↦ c) i = 0 := sub_self c

lemma delta_eq_of_mem_condSpace {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) :
    delta T j = T (j + 1) - S j := by
  rw [delta, hT.2 j le_rfl]

/-! #### Node classification -/

/-- A node `(S, j)` is an up-down node if `S ∈ 𝒮` and `condSpace 𝒮 S j` contains both a strictly
upward increment and a strictly downward increment at step `j`. -/
@[expose] def IsUpDownNode (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Prop :=
  S ∈ 𝒮 ∧ (∃ T ∈ condSpace 𝒮 S j, 0 < delta T j) ∧ (∃ T ∈ condSpace 𝒮 S j, delta T j < 0)

lemma isUpDownNode_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsUpDownNode 𝒮 S j ↔
      S ∈ 𝒮 ∧ (∃ T ∈ condSpace 𝒮 S j, 0 < delta T j) ∧ (∃ T ∈ condSpace 𝒮 S j, delta T j < 0) :=
  Iff.rfl

/-- A node `(S, j)` is a flat node if `S ∈ 𝒮` and every trajectory in `condSpace 𝒮 S j` has zero
increment at step `j`. -/
@[expose] def IsFlatNode (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Prop :=
  S ∈ 𝒮 ∧ ∀ T ∈ condSpace 𝒮 S j, delta T j = 0

lemma isFlatNode_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsFlatNode 𝒮 S j ↔ S ∈ 𝒮 ∧ ∀ T ∈ condSpace 𝒮 S j, delta T j = 0 := Iff.rfl

/-- A node `(S, j)` is arbitrage-free if it is either an up-down node or a flat node. -/
@[expose] def IsArbitrageFreeNode (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Prop :=
  IsUpDownNode 𝒮 S j ∨ IsFlatNode 𝒮 S j

lemma isArbitrageFreeNode_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsArbitrageFreeNode 𝒮 S j ↔ IsUpDownNode 𝒮 S j ∨ IsFlatNode 𝒮 S j := Iff.rfl

/-- A node `(S, j)` is an arbitrage node if `S ∈ 𝒮` and `(S, j)` is not arbitrage-free. -/
@[expose] def IsArbitrageNode (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Prop :=
  S ∈ 𝒮 ∧ ¬ IsArbitrageFreeNode 𝒮 S j

lemma isArbitrageNode_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsArbitrageNode 𝒮 S j ↔ S ∈ 𝒮 ∧ ¬ IsArbitrageFreeNode 𝒮 S j := Iff.rfl

/-- An arbitrage node `(S, j)` is of type I if some trajectory in `condSpace 𝒮 S j` has zero
increment at step `j`. -/
@[expose] def IsTypeIArbitrageNode (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Prop :=
  IsArbitrageNode 𝒮 S j ∧ ∃ T ∈ condSpace 𝒮 S j, delta T j = 0

lemma isTypeIArbitrageNode_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsTypeIArbitrageNode 𝒮 S j ↔
      IsArbitrageNode 𝒮 S j ∧ ∃ T ∈ condSpace 𝒮 S j, delta T j = 0 := Iff.rfl

/-- An arbitrage node `(S, j)` is of type II if every trajectory in `condSpace 𝒮 S j` has nonzero
increment at step `j`. -/
@[expose] def IsTypeIIArbitrageNode (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Prop :=
  IsArbitrageNode 𝒮 S j ∧ ∀ T ∈ condSpace 𝒮 S j, delta T j ≠ 0

lemma isTypeIIArbitrageNode_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsTypeIIArbitrageNode 𝒮 S j ↔
      IsArbitrageNode 𝒮 S j ∧ ∀ T ∈ condSpace 𝒮 S j, delta T j ≠ 0 := Iff.rfl

lemma isUpDownNode_iff_iSup_pos_and_iInf_neg {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮)
    (j : ℕ) :
    IsUpDownNode 𝒮 S j ↔
      (0 : EReal) < (⨆ T ∈ condSpace 𝒮 S j, (delta T j : EReal)) ∧
        (⨅ T ∈ condSpace 𝒮 S j, (delta T j : EReal)) < 0 := by
  simp only [IsUpDownNode, hS, true_and, lt_iSup_iff, iInf_lt_iff, exists_prop, EReal.coe_pos,
    EReal.coe_neg']

lemma isFlatNode_iff_iSup_eq_zero_and_iInf_eq_zero {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮)
    (j : ℕ) :
    IsFlatNode 𝒮 S j ↔
      (⨆ T ∈ condSpace 𝒮 S j, (delta T j : EReal)) = 0 ∧
        (⨅ T ∈ condSpace 𝒮 S j, (delta T j : EReal)) = 0 := by
  have hmem : S ∈ condSpace 𝒮 S j := self_mem_condSpace hS j
  constructor
  · rintro ⟨_, hflat⟩
    constructor
    · refine le_antisymm (iSup₂_le fun T hT ↦ by simp [hflat T hT]) ?_
      exact le_iSup₂_of_le S hmem (by simp [hflat S hmem])
    · refine le_antisymm ?_ (le_iInf₂ fun T hT ↦ by simp [hflat T hT])
      exact iInf₂_le_of_le S hmem (by simp [hflat S hmem])
  · rintro ⟨hsup, hinf⟩
    refine ⟨hS, fun T hT ↦ ?_⟩
    have hle : (delta T j : EReal) ≤ 0 := hsup ▸ le_iSup₂ (f := fun U _ ↦ (delta U j : EReal)) T hT
    have hge : (0 : EReal) ≤ (delta T j : EReal) :=
      hinf ▸ iInf₂_le (f := fun U _ ↦ (delta U j : EReal)) T hT
    exact EReal.coe_eq_zero.mp (le_antisymm hle hge)

lemma not_isUpDownNode_and_isFlatNode {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} :
    ¬ (IsUpDownNode 𝒮 S j ∧ IsFlatNode 𝒮 S j) := by
  rintro ⟨⟨_, ⟨T, hT, hpos⟩, _⟩, ⟨_, hflat⟩⟩
  linarith [hflat T hT]

lemma isArbitrageNode_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} :
    IsArbitrageNode 𝒮 S j ↔
      S ∈ 𝒮 ∧
        (((∀ T ∈ condSpace 𝒮 S j, 0 ≤ delta T j) ∧ ∃ T ∈ condSpace 𝒮 S j, 0 < delta T j) ∨
          ((∀ T ∈ condSpace 𝒮 S j, delta T j ≤ 0) ∧ ∃ T ∈ condSpace 𝒮 S j, delta T j < 0)) := by
  constructor
  · rintro ⟨hS, hna⟩
    refine ⟨hS, ?_⟩
    have hnot_ud : ¬ ((∃ T ∈ condSpace 𝒮 S j, 0 < delta T j) ∧
        (∃ T ∈ condSpace 𝒮 S j, delta T j < 0)) := fun hud ↦ hna (Or.inl ⟨hS, hud⟩)
    have hnot_fl : ¬ ∀ T ∈ condSpace 𝒮 S j, delta T j = 0 := fun hfl ↦ hna (Or.inr ⟨hS, hfl⟩)
    push Not at hnot_ud hnot_fl
    obtain ⟨T₀, hT₀, hne⟩ := hnot_fl
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine Or.inr ⟨fun T hT ↦ ?_, T₀, hT₀, hneg⟩
      by_contra hgt
      exact not_lt.mpr (hnot_ud ⟨T, hT, lt_of_not_ge hgt⟩ T₀ hT₀) hneg
    · exact Or.inl ⟨fun T hT ↦ hnot_ud ⟨T₀, hT₀, hpos⟩ T hT, T₀, hT₀, hpos⟩
  · rintro ⟨hS, ⟨hge, T, hT, hpos⟩ | ⟨hle, T, hT, hneg⟩⟩
    · refine ⟨hS, ?_⟩
      rintro (⟨_, _, ⟨U, hU, hUneg⟩⟩ | ⟨_, hfl⟩)
      · linarith [hge U hU]
      · linarith [hfl T hT]
    · refine ⟨hS, ?_⟩
      rintro (⟨_, ⟨U, hU, hUpos⟩, _⟩ | ⟨_, hfl⟩)
      · linarith [hle U hU]
      · linarith [hfl T hT]

lemma isTypeIArbitrageNode_or_isTypeIIArbitrageNode {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (harb : IsArbitrageNode 𝒮 S j) :
    IsTypeIArbitrageNode 𝒮 S j ∨ IsTypeIIArbitrageNode 𝒮 S j := by
  by_cases h : ∃ T ∈ condSpace 𝒮 S j, delta T j = 0
  · exact Or.inl ⟨harb, h⟩
  · push Not at h
    exact Or.inr ⟨harb, h⟩

lemma not_isTypeIArbitrageNode_and_isTypeIIArbitrageNode {𝒮 : TrajectorySpace} {S : ℕ → ℝ}
    {j : ℕ} :
    ¬ (IsTypeIArbitrageNode 𝒮 S j ∧ IsTypeIIArbitrageNode 𝒮 S j) := by
  rintro ⟨⟨_, T, hT, h0⟩, ⟨_, hne⟩⟩
  exact hne T hT h0

lemma isTypeIIArbitrageNode_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} :
    IsTypeIIArbitrageNode 𝒮 S j ↔
      S ∈ 𝒮 ∧
        ((∀ T ∈ condSpace 𝒮 S j, 0 < delta T j) ∨
          (∀ T ∈ condSpace 𝒮 S j, delta T j < 0)) := by
  constructor
  · rintro ⟨harb, hne⟩
    rw [isArbitrageNode_iff] at harb
    rcases harb with ⟨hS, ⟨hge, _⟩ | ⟨hle, _⟩⟩
    · exact ⟨hS, Or.inl fun T hT ↦ lt_of_le_of_ne (hge T hT) (hne T hT).symm⟩
    · exact ⟨hS, Or.inr fun T hT ↦ lt_of_le_of_ne (hle T hT) (hne T hT)⟩
  · rintro ⟨hS, hpos | hneg⟩
    · refine ⟨isArbitrageNode_iff.mpr ⟨hS, Or.inl ⟨fun T hT ↦ (hpos T hT).le,
        S, self_mem_condSpace hS j, hpos S (self_mem_condSpace hS j)⟩⟩,
        fun T hT ↦ (hpos T hT).ne'⟩
    · refine ⟨isArbitrageNode_iff.mpr ⟨hS, Or.inr ⟨fun T hT ↦ (hneg T hT).le,
        S, self_mem_condSpace hS j, hneg S (self_mem_condSpace hS j)⟩⟩,
        fun T hT ↦ (hneg T hT).ne⟩

lemma node_four_way_classification {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) (j : ℕ) :
    IsUpDownNode 𝒮 S j ∨ IsFlatNode 𝒮 S j ∨
      IsTypeIArbitrageNode 𝒮 S j ∨ IsTypeIIArbitrageNode 𝒮 S j := by
  by_cases haf : IsArbitrageFreeNode 𝒮 S j
  · rcases haf with hud | hfl
    · exact Or.inl hud
    · exact Or.inr (Or.inl hfl)
  · exact Or.inr (Or.inr (isTypeIArbitrageNode_or_isTypeIIArbitrageNode ⟨hS, haf⟩))

lemma isUpDownNode_congr {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) (hS : S ∈ 𝒮) :
    IsUpDownNode 𝒮 T j ↔ IsUpDownNode 𝒮 S j := by
  simp only [IsUpDownNode, condSpace_eq_of_mem hT, hT.1, hS]

lemma isFlatNode_congr {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) (hS : S ∈ 𝒮) :
    IsFlatNode 𝒮 T j ↔ IsFlatNode 𝒮 S j := by
  simp only [IsFlatNode, condSpace_eq_of_mem hT, hT.1, hS]

lemma isArbitrageFreeNode_congr {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) (hS : S ∈ 𝒮) :
    IsArbitrageFreeNode 𝒮 T j ↔ IsArbitrageFreeNode 𝒮 S j := by
  simp only [IsArbitrageFreeNode, isUpDownNode_congr hT hS, isFlatNode_congr hT hS]

lemma isArbitrageNode_congr {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) (hS : S ∈ 𝒮) :
    IsArbitrageNode 𝒮 T j ↔ IsArbitrageNode 𝒮 S j := by
  simp only [IsArbitrageNode, isArbitrageFreeNode_congr hT hS, hT.1, hS]

lemma isTypeIArbitrageNode_congr {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) (hS : S ∈ 𝒮) :
    IsTypeIArbitrageNode 𝒮 T j ↔ IsTypeIArbitrageNode 𝒮 S j := by
  simp only [IsTypeIArbitrageNode, isArbitrageNode_congr hT hS, condSpace_eq_of_mem hT]

lemma isTypeIIArbitrageNode_congr {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) (hS : S ∈ 𝒮) :
    IsTypeIIArbitrageNode 𝒮 T j ↔ IsTypeIIArbitrageNode 𝒮 S j := by
  simp only [IsTypeIIArbitrageNode, isArbitrageNode_congr hT hS, condSpace_eq_of_mem hT]

/-! ### Maturity, non-anticipativity, portfolios, and stopping times -/

/-- A function `f` on trajectories has maturity `n` on `𝒮` if it is constant on every conditional
space `condSpace 𝒮 S n` (`S ∈ 𝒮`). -/
@[expose] def HasMaturity (𝒮 : TrajectorySpace) (n : ℕ) {α : Type*} (f : (ℕ → ℝ) → α) : Prop :=
  ∀ S ∈ 𝒮, ∀ T ∈ condSpace 𝒮 S n, f T = f S

lemma hasMaturity_def (𝒮 : TrajectorySpace) (n : ℕ) {α : Type*} (f : (ℕ → ℝ) → α) :
    HasMaturity 𝒮 n f ↔ ∀ S ∈ 𝒮, ∀ T ∈ condSpace 𝒮 S n, f T = f S := Iff.rfl

/-- A function `f` has finite maturity on `𝒮` if it has maturity `n` for some `n : ℕ`. -/
@[expose] def IsFiniteMaturity (𝒮 : TrajectorySpace) {α : Type*} (f : (ℕ → ℝ) → α) : Prop :=
  ∃ n, HasMaturity 𝒮 n f

lemma isFiniteMaturity_def (𝒮 : TrajectorySpace) {α : Type*} (f : (ℕ → ℝ) → α) :
    IsFiniteMaturity 𝒮 f ↔ ∃ n, HasMaturity 𝒮 n f := Iff.rfl

/-- A sequence `(f_i)_{i ≥ 0}` of functions on trajectories is non-anticipative on `𝒮` if each `f i`
has maturity `i`. -/
@[expose] def IsNonAnticipativeSeq (𝒮 : TrajectorySpace) {α : Type*} (f : ℕ → (ℕ → ℝ) → α) : Prop :=
  ∀ i, HasMaturity 𝒮 i (f i)

lemma isNonAnticipativeSeq_def (𝒮 : TrajectorySpace) {α : Type*} (f : ℕ → (ℕ → ℝ) → α) :
    IsNonAnticipativeSeq 𝒮 f ↔ ∀ i, HasMaturity 𝒮 i (f i) := Iff.rfl

lemma HasMaturity.mono {𝒮 : TrajectorySpace} {m n : ℕ} (hmn : m ≤ n) {α : Type*}
    {f : (ℕ → ℝ) → α} (hf : HasMaturity 𝒮 m f) :
    HasMaturity 𝒮 n f :=
  fun S hS T hT ↦ hf S hS T (condSpace_mono hmn hT)

lemma hasMaturity_const (𝒮 : TrajectorySpace) (n : ℕ) {α : Type*} (c : α) :
    HasMaturity 𝒮 n (fun _ ↦ c) := fun _ _ _ _ ↦ rfl

lemma hasMaturity_coord (𝒮 : TrajectorySpace) (i : ℕ) :
    HasMaturity 𝒮 i (fun S ↦ S i) := fun _ _ _ hT ↦ hT.2 i le_rfl

/-- `H` is a conditional portfolio on `condSpace 𝒮 S j` (`H ∈ ℋ_{(S, j)}`) if for every `i ≥ j`,
`H i` depends on trajectories in `condSpace 𝒮 S j` only through coordinates up to `i`. -/
@[expose]
def IsCondPortfolio (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (H : ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ i ≥ j, ∀ T ∈ condSpace 𝒮 S j, ∀ U ∈ condSpace 𝒮 S j, (∀ k ≤ i, T k = U k) → H i T = H i U

lemma isCondPortfolio_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (H : ℕ → (ℕ → ℝ) → ℝ) :
    IsCondPortfolio 𝒮 S j H ↔
      ∀ i ≥ j, ∀ T ∈ condSpace 𝒮 S j, ∀ U ∈ condSpace 𝒮 S j,
        (∀ k ≤ i, T k = U k) → H i T = H i U := Iff.rfl

lemma isCondPortfolio_const (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (c : ℕ → ℝ) :
    IsCondPortfolio 𝒮 S j (fun i _ ↦ c i) := fun _ _ _ _ _ _ _ ↦ rfl

lemma isCondPortfolio_zero (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsCondPortfolio 𝒮 S j (fun _ _ ↦ 0) :=
  isCondPortfolio_const 𝒮 S j (fun _ ↦ 0)

lemma IsNonAnticipativeSeq.isCondPortfolio {𝒮 : TrajectorySpace} {H : ℕ → (ℕ → ℝ) → ℝ}
    (hH : IsNonAnticipativeSeq 𝒮 H) (S : ℕ → ℝ) (j : ℕ) :
    IsCondPortfolio 𝒮 S j H :=
  fun i _ T hT U hU hTU ↦ hH i U hU.1 T ⟨hT.1, hTU⟩

lemma isCondPortfolio_zero_iff_isNonAnticipativeSeq (𝒮 : TrajectorySpace) (H : ℕ → (ℕ → ℝ) → ℝ) :
    IsCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 H ↔ IsNonAnticipativeSeq 𝒮 H := by
  refine ⟨fun hH i S hS T hT ↦ ?_, fun hH ↦ hH.isCondPortfolio _ 0⟩
  exact hH i (Nat.zero_le i) T (by simpa using hT.1) S (by simpa using hS) hT.2

lemma IsCondPortfolio.mono {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ} {H : ℕ → (ℕ → ℝ) → ℝ}
    (hH : IsCondPortfolio 𝒮 S j H) (hjk : j ≤ k) (hT : T ∈ condSpace 𝒮 S j) :
    IsCondPortfolio 𝒮 T k H := by
  intro i hi U hU W hW hUW
  have hsub : condSpace 𝒮 T k ⊆ condSpace 𝒮 S j :=
    (condSpace_mono hjk).trans_eq (condSpace_eq_of_mem hT)
  exact hH i (hjk.trans hi) U (hsub hU) W (hsub hW) hUW

lemma IsCondPortfolio.congr_condSpace {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    {H : ℕ → (ℕ → ℝ) → ℝ} (hT : T ∈ condSpace 𝒮 S j) :
    IsCondPortfolio 𝒮 T j H ↔ IsCondPortfolio 𝒮 S j H := by
  simp only [IsCondPortfolio, condSpace_eq_of_mem hT]

lemma IsCondPortfolio.add {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {H₁ H₂ : ℕ → (ℕ → ℝ) → ℝ}
    (h₁ : IsCondPortfolio 𝒮 S j H₁) (h₂ : IsCondPortfolio 𝒮 S j H₂) :
    IsCondPortfolio 𝒮 S j (fun i T ↦ H₁ i T + H₂ i T) :=
  fun i hi T hT U hU hTU ↦ congr_arg₂ (· + ·) (h₁ i hi T hT U hU hTU) (h₂ i hi T hT U hU hTU)

lemma IsCondPortfolio.neg {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {H : ℕ → (ℕ → ℝ) → ℝ}
    (h : IsCondPortfolio 𝒮 S j H) :
    IsCondPortfolio 𝒮 S j (fun i T ↦ -H i T) :=
  fun i hi T hT U hU hTU ↦ congr_arg Neg.neg (h i hi T hT U hU hTU)

lemma IsCondPortfolio.sub {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {H₁ H₂ : ℕ → (ℕ → ℝ) → ℝ}
    (h₁ : IsCondPortfolio 𝒮 S j H₁) (h₂ : IsCondPortfolio 𝒮 S j H₂) :
    IsCondPortfolio 𝒮 S j (fun i T ↦ H₁ i T - H₂ i T) :=
  fun i hi T hT U hU hTU ↦ congr_arg₂ (· - ·) (h₁ i hi T hT U hU hTU) (h₂ i hi T hT U hU hTU)

lemma IsCondPortfolio.smul {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} (c : ℝ)
    {H : ℕ → (ℕ → ℝ) → ℝ} (h : IsCondPortfolio 𝒮 S j H) :
    IsCondPortfolio 𝒮 S j (fun i T ↦ c * H i T) :=
  fun i hi T hT U hU hTU ↦ congr_arg (c * ·) (h i hi T hT U hU hTU)

lemma IsCondPortfolio.truncate {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} (n₀ : ℕ)
    {H : ℕ → (ℕ → ℝ) → ℝ} (h : IsCondPortfolio 𝒮 S j H) :
    IsCondPortfolio 𝒮 S j (fun i T ↦ if i < n₀ then H i T else 0) := by
  intro i hi T hT U hU hTU
  dsimp only
  split_ifs
  · exact h i hi T hT U hU hTU
  · rfl

/-- Value process `Π_{j, n}^{V, H}(T) = V + ∑_{i = j}^{n - 1} H_i(T) Δ_i T` of a portfolio `(V, H)`
starting at time `j` and evaluated at time `n`. -/
def portfolioVal (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j n : ℕ) (T : ℕ → ℝ) : ℝ :=
  V + ∑ i ∈ Finset.Ico j n, H i T * delta T i

lemma portfolioVal_def (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j n : ℕ) (T : ℕ → ℝ) :
    portfolioVal V H j n T = V + ∑ i ∈ Finset.Ico j n, H i T * delta T i := by rfl

@[simp, grind =]
lemma portfolioVal_self (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ) (T : ℕ → ℝ) :
    portfolioVal V H j j T = V := by simp [portfolioVal]

lemma portfolioVal_of_le (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) {j n : ℕ} (hn : n ≤ j) (T : ℕ → ℝ) :
    portfolioVal V H j n T = V := by
  simp [portfolioVal, Finset.Ico_eq_empty (not_lt.mpr hn)]

@[simp, grind =]
lemma portfolioVal_zero_portfolio (V : ℝ) (j n : ℕ) (T : ℕ → ℝ) :
    portfolioVal V (fun _ _ ↦ 0) j n T = V := by simp [portfolioVal]

lemma portfolioVal_succ (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) {j n : ℕ} (hjn : j ≤ n) (T : ℕ → ℝ) :
    portfolioVal V H j (n + 1) T = portfolioVal V H j n T + H n T * delta T n := by
  rw [portfolioVal, portfolioVal, Finset.sum_Ico_succ_top hjn, add_assoc]

lemma portfolioVal_split (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) {j k n : ℕ} (hjk : j ≤ k) (hkn : k ≤ n)
    (T : ℕ → ℝ) :
    portfolioVal V H j n T = portfolioVal (portfolioVal V H j k T) H k n T := by
  rw [portfolioVal, portfolioVal, portfolioVal, add_assoc, Finset.sum_Ico_consecutive _ hjk hkn]

lemma portfolioVal_add (V₁ V₂ : ℝ) (H₁ H₂ : ℕ → (ℕ → ℝ) → ℝ) (j n : ℕ) (T : ℕ → ℝ) :
    portfolioVal (V₁ + V₂) (fun i U ↦ H₁ i U + H₂ i U) j n T =
      portfolioVal V₁ H₁ j n T + portfolioVal V₂ H₂ j n T := by
  simp only [portfolioVal, add_mul, Finset.sum_add_distrib]; ring

lemma portfolioVal_neg (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j n : ℕ) (T : ℕ → ℝ) :
    portfolioVal (-V) (fun i U ↦ -H i U) j n T = -portfolioVal V H j n T := by
  simp only [portfolioVal, neg_mul, Finset.sum_neg_distrib]; ring

lemma portfolioVal_sub (V₁ V₂ : ℝ) (H₁ H₂ : ℕ → (ℕ → ℝ) → ℝ) (j n : ℕ) (T : ℕ → ℝ) :
    portfolioVal (V₁ - V₂) (fun i U ↦ H₁ i U - H₂ i U) j n T =
      portfolioVal V₁ H₁ j n T - portfolioVal V₂ H₂ j n T := by
  simp only [portfolioVal, sub_mul, Finset.sum_sub_distrib]; ring

lemma portfolioVal_smul (c V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j n : ℕ) (T : ℕ → ℝ) :
    portfolioVal (c * V) (fun i U ↦ c * H i U) j n T = c * portfolioVal V H j n T := by
  simp only [portfolioVal, mul_assoc, ← Finset.mul_sum, mul_add]

lemma portfolioVal_const_one {j n : ℕ} (hjn : j ≤ n) (T : ℕ → ℝ) :
    portfolioVal (T j) (fun _ _ ↦ 1) j n T = T n := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ k hjk ih => rw [portfolioVal_succ _ _ hjk, ih, one_mul, delta, add_sub_cancel]

lemma portfolioVal_congr_on_condSpace {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j n : ℕ}
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsCondPortfolio 𝒮 S j H) (V : ℝ)
    {T U : ℕ → ℝ} (hT : T ∈ condSpace 𝒮 S j) (hU : U ∈ condSpace 𝒮 S j)
    (hTU : ∀ k ≤ n, T k = U k) :
    portfolioVal V H j n T = portfolioVal V H j n U := by
  simp only [portfolioVal]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  rw [hH i hi.1 T hT U hU fun k hk ↦ hTU k (hk.trans (Nat.le_of_lt hi.2)),
    delta, delta, hTU (i + 1) (Nat.succ_le_of_lt hi.2), hTU i (Nat.le_of_lt hi.2)]

lemma hasMaturity_portfolioVal {𝒮 : TrajectorySpace} (V : ℝ) {H : ℕ → (ℕ → ℝ) → ℝ}
    (hH : IsNonAnticipativeSeq 𝒮 H) (n : ℕ) :
    HasMaturity 𝒮 n (portfolioVal V H 0 n) :=
  fun S hS T hT ↦ portfolioVal_congr_on_condSpace (hH.isCondPortfolio (fun _ ↦ 𝒮.s0) 0) V
    (by simpa using hT.1) (by simpa using hS) hT.2

/-- A conditional portfolio `(V, H)` at node `(S, j)` holds nonnegative wealth on
`condSpace 𝒮 S j` at all times `n ≥ j`, with `0 ≤ V`. -/
@[expose] def IsNonnegCondPortfolio (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (V : ℝ)
    (H : ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  IsCondPortfolio 𝒮 S j H ∧ 0 ≤ V ∧ ∀ n ≥ j, ∀ T ∈ condSpace 𝒮 S j, 0 ≤ portfolioVal V H j n T

lemma isNonnegCondPortfolio_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (V : ℝ)
    (H : ℕ → (ℕ → ℝ) → ℝ) :
    IsNonnegCondPortfolio 𝒮 S j V H ↔
      IsCondPortfolio 𝒮 S j H ∧ 0 ≤ V ∧
        ∀ n ≥ j, ∀ T ∈ condSpace 𝒮 S j, 0 ≤ portfolioVal V H j n T := Iff.rfl

lemma isNonnegCondPortfolio_const {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {V : ℝ}
    (hV : 0 ≤ V) :
    IsNonnegCondPortfolio 𝒮 S j V (fun _ _ ↦ 0) :=
  ⟨isCondPortfolio_zero 𝒮 S j, hV, fun _ _ _ _ ↦ by simpa using hV⟩

lemma IsNonnegCondPortfolio.add {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {V₁ V₂ : ℝ}
    {H₁ H₂ : ℕ → (ℕ → ℝ) → ℝ} (h₁ : IsNonnegCondPortfolio 𝒮 S j V₁ H₁)
    (h₂ : IsNonnegCondPortfolio 𝒮 S j V₂ H₂) :
    IsNonnegCondPortfolio 𝒮 S j (V₁ + V₂) (fun i T ↦ H₁ i T + H₂ i T) :=
  ⟨h₁.1.add h₂.1, add_nonneg h₁.2.1 h₂.2.1, fun n hn T hT ↦ by
    rw [portfolioVal_add]
    exact add_nonneg (h₁.2.2 n hn T hT) (h₂.2.2 n hn T hT)⟩

lemma IsNonnegCondPortfolio.smul {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {c V : ℝ}
    (hc : 0 ≤ c) {H : ℕ → (ℕ → ℝ) → ℝ} (h : IsNonnegCondPortfolio 𝒮 S j V H) :
    IsNonnegCondPortfolio 𝒮 S j (c * V) (fun i T ↦ c * H i T) :=
  ⟨h.1.smul c, mul_nonneg hc h.2.1, fun n hn T hT ↦ by
    rw [portfolioVal_smul]
    exact mul_nonneg hc (h.2.2 n hn T hT)⟩

lemma IsNonnegCondPortfolio.truncate {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {V : ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} (h : IsNonnegCondPortfolio 𝒮 S j V H) {k : ℕ} (hjk : j ≤ k) :
    IsNonnegCondPortfolio 𝒮 S j V (fun i U ↦ if i < k then H i U else 0) := by
  refine ⟨h.1.truncate k, h.2.1, fun n hn T hT ↦ ?_⟩
  by_cases hnk : n ≤ k
  · have heq : portfolioVal V (fun i U ↦ if i < k then H i U else 0) j n T =
        portfolioVal V H j n T := by
      rw [portfolioVal_def, portfolioVal_def]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left ((Finset.mem_Ico.mp hi).2.trans_le hnk)]
    rw [heq]; exact h.2.2 n hn T hT
  · rw [portfolioVal_split V _ hjk (le_of_not_ge hnk) T]
    have heq : portfolioVal V (fun i U ↦ if i < k then H i U else 0) j k T =
        portfolioVal V H j k T := by
      rw [portfolioVal_def, portfolioVal_def]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left (Finset.mem_Ico.mp hi).2]
    have htail : ∑ i ∈ Finset.Ico k n, (if i < k then H i T else 0) * delta T i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), zero_mul]
    rw [heq, portfolioVal_def, htail, add_zero]; exact h.2.2 k hjk T hT

lemma IsNonnegCondPortfolio.shift {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ} {V : ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} (h : IsNonnegCondPortfolio 𝒮 S j V H) (hjk : j ≤ k)
    (hT : T ∈ condSpace 𝒮 S j) :
    IsNonnegCondPortfolio 𝒮 T k (portfolioVal V H j k T) H := by
  refine ⟨h.1.mono hjk hT, h.2.2 k hjk T hT, fun n hn U hU ↦ ?_⟩
  have hU_S : U ∈ condSpace 𝒮 S j := (condSpace_mono hjk).trans_eq (condSpace_eq_of_mem hT) hU
  rw [portfolioVal_congr_on_condSpace h.1 V hT hU_S (fun i hi ↦ (hU.2 i hi).symm),
    ← portfolioVal_split V H hjk hn U]
  exact h.2.2 n (hjk.trans hn) U hU_S

/-- Asymptotic lower limit `liminf_{n → ∞} Π_{j, n}^{V, H}(T)` in `EReal`. -/
noncomputable def liminfPortfolio (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ) (T : ℕ → ℝ) : EReal :=
  liminf (fun n ↦ (portfolioVal V H j n T : EReal)) atTop

lemma liminfPortfolio_def (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ) (T : ℕ → ℝ) :
    liminfPortfolio V H j T = liminf (fun n ↦ (portfolioVal V H j n T : EReal)) atTop := by rfl

@[simp]
lemma liminfPortfolio_zero_portfolio (V : ℝ) (j : ℕ) (T : ℕ → ℝ) :
    liminfPortfolio V (fun _ _ ↦ 0) j T = (V : EReal) := by simp [liminfPortfolio]

lemma liminfPortfolio_nonneg {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {V : ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} (h : IsNonnegCondPortfolio 𝒮 S j V H)
    {T : ℕ → ℝ} (hT : T ∈ condSpace 𝒮 S j) :
    0 ≤ liminfPortfolio V H j T := by
  rw [liminfPortfolio]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  exact EReal.coe_nonneg.mpr (h.2.2 n hn T hT)

lemma liminfPortfolio_eq_of_truncate (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) {j n₀ : ℕ} (hjn : j ≤ n₀)
    (T : ℕ → ℝ) :
    liminfPortfolio V (fun i U ↦ if i < n₀ then H i U else 0) j T =
      (portfolioVal V H j n₀ T : EReal) := by
  rw [liminfPortfolio]
  have hev :
      (fun n ↦ (portfolioVal V (fun i U ↦ if i < n₀ then H i U else 0) j n T : EReal)) =ᶠ[atTop]
        fun _ ↦ (portfolioVal V H j n₀ T : EReal) := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    congr 1
    rw [portfolioVal_split V _ hjn hn T]
    have hfirst : portfolioVal V (fun i U ↦ if i < n₀ then H i U else 0) j n₀ T =
        portfolioVal V H j n₀ T := by
      simp only [portfolioVal]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left (Finset.mem_Ico.mp hi).2]
    rw [hfirst, portfolioVal]
    have htail : ∑ i ∈ Finset.Ico n₀ n, (if i < n₀ then H i T else 0) * delta T i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), zero_mul]
    rw [htail, add_zero]
  rw [liminf_congr hev, liminf_const]

lemma liminfPortfolio_shift (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) {j k : ℕ} (hjk : j ≤ k) (T : ℕ → ℝ) :
    liminfPortfolio V H j T = liminfPortfolio (portfolioVal V H j k T) H k T := by
  rw [liminfPortfolio, liminfPortfolio]
  refine liminf_congr ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [portfolioVal_split V H hjk hn T]

lemma liminfPortfolio_smul {c : ℝ} (hc : 0 ≤ c) (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ)
    (T : ℕ → ℝ) :
    liminfPortfolio (c * V) (fun i U ↦ c * H i U) j T =
      (c : EReal) * liminfPortfolio V H j T := by
  simp_rw [liminfPortfolio, portfolioVal_smul, EReal.coe_mul]
  exact EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c)

lemma le_liminfPortfolio_add (V₁ V₂ : ℝ) (H₁ H₂ : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ) (T : ℕ → ℝ) :
    liminfPortfolio V₁ H₁ j T + liminfPortfolio V₂ H₂ j T ≤
      liminfPortfolio (V₁ + V₂) (fun i U ↦ H₁ i U + H₂ i U) j T := by
  simp_rw [liminfPortfolio, portfolioVal_add, EReal.coe_add]
  exact EReal.le_liminf_add

/-! #### Stopping times and stopped portfolios -/

/-- A function `τ : (ℕ → ℝ) → ℕ∞` is a trajectory-based stopping time on `𝒮` if agreeing with a
trajectory `S ∈ 𝒮` up to time `τ S` forces the same stopping value. -/
@[expose] def IsStoppingTime (𝒮 : TrajectorySpace) (τ : (ℕ → ℝ) → ℕ∞) : Prop :=
  ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, (∀ k : ℕ, (k : ℕ∞) ≤ τ S → S k = S' k) → τ S = τ S'

lemma isStoppingTime_def (𝒮 : TrajectorySpace) (τ : (ℕ → ℝ) → ℕ∞) :
    IsStoppingTime 𝒮 τ ↔
      ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, (∀ k : ℕ, (k : ℕ∞) ≤ τ S → S k = S' k) → τ S = τ S' := Iff.rfl

lemma isStoppingTime_const (𝒮 : TrajectorySpace) (c : ℕ∞) :
    IsStoppingTime 𝒮 (fun _ ↦ c) := fun _ _ _ _ _ ↦ rfl

lemma IsStoppingTime.eq_of_eq_upto {𝒮 : TrajectorySpace} {τ : (ℕ → ℝ) → ℕ∞}
    (hτ : IsStoppingTime 𝒮 τ) {S T : ℕ → ℝ} (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) {i : ℕ}
    (hST : ∀ k ≤ i, S k = T k) (hi : τ S ≤ (i : ℕ∞)) :
    τ S = τ T :=
  hτ S hS T hT fun k hk ↦ hST k (ENat.natCast_le_natCast.mp (hk.trans hi))

lemma IsStoppingTime.lt_iff_lt_of_eq_upto {𝒮 : TrajectorySpace} {τ : (ℕ → ℝ) → ℕ∞}
    (hτ : IsStoppingTime 𝒮 τ) {S T : ℕ → ℝ} (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) {i : ℕ}
    (hST : ∀ k ≤ i, S k = T k) :
    (i : ℕ∞) < τ S ↔ (i : ℕ∞) < τ T := by
  constructor
  · intro hlt
    by_contra hge
    have hle : τ T ≤ (i : ℕ∞) := le_of_not_gt hge
    have heq : τ T = τ S := hτ.eq_of_eq_upto hT hS (fun k hk ↦ (hST k hk).symm) hle
    exact not_lt_of_ge (heq ▸ hle) hlt
  · intro hlt
    by_contra hge
    have hle : τ S ≤ (i : ℕ∞) := le_of_not_gt hge
    have heq : τ S = τ T := hτ.eq_of_eq_upto hS hT hST hle
    exact not_lt_of_ge (heq ▸ hle) hlt

/-- Pasted sequence switching from `H1` before stopping time `τ` to `H2` from `τ` onwards. -/
noncomputable def stPortfolio {α : Type*} (τ : (ℕ → ℝ) → ℕ∞) (H1 H2 : ℕ → (ℕ → ℝ) → α)
    (i : ℕ) (S : ℕ → ℝ) : α :=
  by classical exact if (i : ℕ∞) < τ S then H1 i S else H2 i S

lemma stPortfolio_def {α : Type*} (τ : (ℕ → ℝ) → ℕ∞) (H1 H2 : ℕ → (ℕ → ℝ) → α)
    (i : ℕ) (S : ℕ → ℝ) :
    stPortfolio τ H1 H2 i S = by classical exact if (i : ℕ∞) < τ S then H1 i S else H2 i S := by rfl

@[simp]
lemma stPortfolio_of_lt {α : Type*} {τ : (ℕ → ℝ) → ℕ∞} {H1 H2 : ℕ → (ℕ → ℝ) → α} {i : ℕ}
    {S : ℕ → ℝ} (h : (i : ℕ∞) < τ S) :
    stPortfolio τ H1 H2 i S = H1 i S := by
  rw [stPortfolio_def]
  exact ite_eq_left h

@[simp]
lemma stPortfolio_of_le {α : Type*} {τ : (ℕ → ℝ) → ℕ∞} {H1 H2 : ℕ → (ℕ → ℝ) → α} {i : ℕ}
    {S : ℕ → ℝ} (h : τ S ≤ (i : ℕ∞)) :
    stPortfolio τ H1 H2 i S = H2 i S := by
  rw [stPortfolio_def]
  exact ite_eq_right (not_lt_of_ge h)

/-- Switching between two non-anticipative sequences along a trajectory-based stopping time
preserves non-anticipativity. -/
theorem isNonAnticipativeSeq_stPortfolio {𝒮 : TrajectorySpace} {τ : (ℕ → ℝ) → ℕ∞}
    (hτ : IsStoppingTime 𝒮 τ) {α : Type*} {H1 H2 : ℕ → (ℕ → ℝ) → α}
    (h1 : IsNonAnticipativeSeq 𝒮 H1) (h2 : IsNonAnticipativeSeq 𝒮 H2) :
    IsNonAnticipativeSeq 𝒮 (stPortfolio τ H1 H2) := by
  rw [isNonAnticipativeSeq_def]
  intro i S hS T hT
  have hiff : (i : ℕ∞) < τ T ↔ (i : ℕ∞) < τ S := hτ.lt_iff_lt_of_eq_upto hT.1 hS hT.2
  by_cases hlt : (i : ℕ∞) < τ S
  · rw [stPortfolio_of_lt (hiff.mpr hlt), stPortfolio_of_lt hlt]
    exact h1 i S hS T hT
  · rw [stPortfolio_of_le (le_of_not_gt (mt hiff.mp hlt)), stPortfolio_of_le (le_of_not_gt hlt)]
    exact h2 i S hS T hT

lemma IsCondPortfolio.stPortfolio {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {τ : (ℕ → ℝ) → ℕ∞}
    (hτ : IsStoppingTime 𝒮 τ) {H1 H2 : ℕ → (ℕ → ℝ) → ℝ}
    (h1 : IsCondPortfolio 𝒮 S j H1) (h2 : IsCondPortfolio 𝒮 S j H2) :
    IsCondPortfolio 𝒮 S j (Superhedging.stPortfolio τ H1 H2) := by
  rw [isCondPortfolio_def]
  intro i hi T hT U hU hTU
  have hiff : (i : ℕ∞) < τ T ↔ (i : ℕ∞) < τ U := hτ.lt_iff_lt_of_eq_upto hT.1 hU.1 hTU
  by_cases hlt : (i : ℕ∞) < τ T
  · rw [stPortfolio_of_lt hlt, stPortfolio_of_lt (hiff.mp hlt)]
    exact h1 i hi T hT U hU hTU
  · rw [stPortfolio_of_le (le_of_not_gt hlt), stPortfolio_of_le (le_of_not_gt (mt hiff.mpr hlt))]
    exact h2 i hi T hT U hU hTU

/-! ### Arbitrage step and tail trajectory sets -/

/-- Set `N_j^∘` of trajectories in `𝒮` at which `(S, j)` is an arbitrage node and `Δ_j S ≠ 0`. -/
@[expose] def arbStepSet (𝒮 : TrajectorySpace) (j : ℕ) : Set (ℕ → ℝ) :=
  {S ∈ 𝒮 | IsArbitrageNode 𝒮 S j ∧ delta S j ≠ 0}

lemma arbStepSet_def (𝒮 : TrajectorySpace) (j : ℕ) :
    arbStepSet 𝒮 j = {S ∈ 𝒮 | IsArbitrageNode 𝒮 S j ∧ delta S j ≠ 0} := by rfl

/-- Set `N_k = ⋃_{j ≥ k} N_j^∘` of trajectories encountering a nonzero-step arbitrage node at or
after time `k`. -/
@[expose] def arbTailSet (𝒮 : TrajectorySpace) (k : ℕ) : Set (ℕ → ℝ) :=
  ⋃ j ≥ k, arbStepSet 𝒮 j

lemma arbTailSet_def (𝒮 : TrajectorySpace) (k : ℕ) :
    arbTailSet 𝒮 k = ⋃ j ≥ k, arbStepSet 𝒮 j := by rfl

/-- Set `N(S, j) = N_j ∩ 𝒮_{(S, j)}` of trajectories in `condSpace 𝒮 S j` encountering a
nonzero-step arbitrage node at or after time `j`. -/
@[expose] def arbNodeSet (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Set (ℕ → ℝ) :=
  arbTailSet 𝒮 j ∩ condSpace 𝒮 S j

lemma arbNodeSet_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    arbNodeSet 𝒮 S j = arbTailSet 𝒮 j ∩ condSpace 𝒮 S j := by rfl

/-- Set `𝒩^{(I)}` of trajectories in `𝒮` passing through a type I arbitrage node with nonzero
increment. -/
@[expose] def typeIArbSet (𝒮 : TrajectorySpace) : Set (ℕ → ℝ) :=
  {S ∈ 𝒮 | ∃ j, IsTypeIArbitrageNode 𝒮 S j ∧ delta S j ≠ 0}

lemma typeIArbSet_def (𝒮 : TrajectorySpace) :
    typeIArbSet 𝒮 = {S ∈ 𝒮 | ∃ j, IsTypeIArbitrageNode 𝒮 S j ∧ delta S j ≠ 0} := by rfl

/-- Set `𝒩^{(II)}` of trajectories in `𝒮` passing through a type II arbitrage node. -/
@[expose] def typeIIArbSet (𝒮 : TrajectorySpace) : Set (ℕ → ℝ) :=
  {S ∈ 𝒮 | ∃ j, IsTypeIIArbitrageNode 𝒮 S j}

lemma typeIIArbSet_def (𝒮 : TrajectorySpace) :
    typeIIArbSet 𝒮 = {S ∈ 𝒮 | ∃ j, IsTypeIIArbitrageNode 𝒮 S j} := by rfl

lemma arbStepSet_subset (𝒮 : TrajectorySpace) (j : ℕ) : arbStepSet 𝒮 j ⊆ 𝒮.carrier :=
  fun _ h ↦ h.1

lemma arbTailSet_subset (𝒮 : TrajectorySpace) (k : ℕ) : arbTailSet 𝒮 k ⊆ 𝒮.carrier :=
  iUnion₂_subset fun j _ ↦ arbStepSet_subset 𝒮 j

lemma condSpace_subset_arbStepSet_of_typeII {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (h : IsTypeIIArbitrageNode 𝒮 S j) :
    condSpace 𝒮 S j ⊆ arbStepSet 𝒮 j :=
  fun T hT ↦ ⟨hT.1, (isArbitrageNode_congr hT h.1.1).mpr h.1, h.2 T hT⟩

/-- Decomposition `N_0 = 𝒩^{(I)} ∪ 𝒩^{(II)}` of the global arbitrage trajectory set into type I
nonzero-step arbitrage trajectories and type II arbitrage trajectories. -/
theorem arbTailSet_zero_eq_union (𝒮 : TrajectorySpace) :
    arbTailSet 𝒮 0 = typeIArbSet 𝒮 ∪ typeIIArbSet 𝒮 := by
  ext S
  simp only [arbTailSet, zero_le, iUnion_true, mem_iUnion, arbStepSet, Set.mem_ofPred_eq,
    mem_union, typeIArbSet, typeIIArbSet]
  constructor
  · rintro ⟨j, hS, harb, hne⟩
    rcases isTypeIArbitrageNode_or_isTypeIIArbitrageNode harb with hI | hII
    · exact Or.inl ⟨hS, j, hI, hne⟩
    · exact Or.inr ⟨hS, j, hII⟩
  · rintro (⟨hS, j, hI, hne⟩ | ⟨hS, j, hII⟩)
    · exact ⟨j, hS, hI.1, hne⟩
    · exact ⟨j, hS, hII.1, hII.2 S (self_mem_condSpace hS j)⟩

/-! ### Trajectorial completeness and completion -/

/-- A sequence `(S^n)_{n ≥ 0}` of trajectories in `𝒮` is consistent (splitting) if `S^n` and
`S^{n+1}` agree on `{0, …, n}` for every `n`. -/
@[expose] def IsConsistentSeq (𝒮 : TrajectorySpace) (seq : ℕ → ℕ → ℝ) : Prop :=
  (∀ n, seq n ∈ 𝒮) ∧ ∀ n i, i ≤ n → seq n i = seq (n + 1) i

lemma isConsistentSeq_def (𝒮 : TrajectorySpace) (seq : ℕ → ℕ → ℝ) :
    IsConsistentSeq 𝒮 seq ↔
      (∀ n, seq n ∈ 𝒮) ∧ ∀ n i, i ≤ n → seq n i = seq (n + 1) i := Iff.rfl

/-- Diagonal limit trajectory `(S^i_i)_{i ≥ 0}` of a sequence of trajectories. -/
def diagLimit (seq : ℕ → ℕ → ℝ) : ℕ → ℝ := fun i ↦ seq i i

lemma diagLimit_def (seq : ℕ → ℕ → ℝ) : diagLimit seq = fun i ↦ seq i i := by rfl

@[simp, grind =]
lemma diagLimit_apply (seq : ℕ → ℕ → ℝ) (i : ℕ) : diagLimit seq i = seq i i := by rfl

lemma diagLimit_eq_of_le {𝒮 : TrajectorySpace} {seq : ℕ → ℕ → ℝ} (h : IsConsistentSeq 𝒮 seq)
    {i n : ℕ} (hin : i ≤ n) :
    diagLimit seq i = seq n i := by
  induction n, hin using Nat.le_induction with
  | base => rfl
  | succ k hik ih => rw [ih, h.2 k i hik]

/-- Trajectorial completion `𝒮̄` consisting of diagonal limits of consistent sequences in `𝒮`. -/
def trajCompletion (𝒮 : TrajectorySpace) : TrajectorySpace where
  s0 := 𝒮.s0
  carrier := {T | ∃ seq, IsConsistentSeq 𝒮 seq ∧ T = diagLimit seq}
  init_eq := by
    rintro T ⟨seq, hseq, rfl⟩
    exact 𝒮.init_eq (seq 0) (hseq.1 0)

lemma mem_trajCompletion_iff {𝒮 : TrajectorySpace} {T : ℕ → ℝ} :
    T ∈ trajCompletion 𝒮 ↔ ∃ seq, IsConsistentSeq 𝒮 seq ∧ T = diagLimit seq := Iff.rfl

lemma subset_trajCompletion (𝒮 : TrajectorySpace) :
    𝒮.carrier ⊆ (trajCompletion 𝒮).carrier :=
  fun S hS ↦ ⟨fun _ ↦ S, ⟨fun _ ↦ hS, fun _ _ _ ↦ rfl⟩, rfl⟩

/-- A trajectory space `𝒮` is trajectorially complete (`𝒮 = 𝒮̄`) if it is closed under diagonal
limits of consistent sequences. -/
@[expose] def IsTrajComplete (𝒮 : TrajectorySpace) : Prop :=
  ∀ seq, IsConsistentSeq 𝒮 seq → diagLimit seq ∈ 𝒮

lemma isTrajComplete_def (𝒮 : TrajectorySpace) :
    IsTrajComplete 𝒮 ↔ ∀ seq, IsConsistentSeq 𝒮 seq → diagLimit seq ∈ 𝒮 := Iff.rfl

lemma isTrajComplete_iff_trajCompletion_eq (𝒮 : TrajectorySpace) :
    IsTrajComplete 𝒮 ↔ trajCompletion 𝒮 = 𝒮 := by
  constructor
  · intro hcomp
    ext S
    · rfl
    · refine ⟨?_, fun hS ↦ subset_trajCompletion 𝒮 hS⟩
      rintro ⟨seq, hseq, rfl⟩
      exact hcomp seq hseq
  · intro heq seq hseq
    have hmem : diagLimit seq ∈ trajCompletion 𝒮 := ⟨seq, hseq, rfl⟩
    rwa [heq] at hmem

/-- The trajectorial completion `trajCompletion 𝒮` of any trajectory space `𝒮` is trajectorially
complete. -/
theorem isTrajComplete_trajCompletion (𝒮 : TrajectorySpace) :
    IsTrajComplete (trajCompletion 𝒮) := by
  intro seq hseq
  choose f hf using hseq.1
  refine ⟨fun n ↦ f n n, ⟨fun n ↦ (hf n).1.1 n, fun n i hin ↦ ?_⟩, ?_⟩
  · have h1 : f n n i = seq n i := by
      rw [congr_fun (hf n).2 i]
      exact (diagLimit_eq_of_le (hf n).1 hin).symm
    have h2 : f (n + 1) (n + 1) i = seq (n + 1) i := by
      rw [congr_fun (hf (n + 1)).2 i]
      exact (diagLimit_eq_of_le (hf (n + 1)).1 (hin.trans (Nat.le_succ n))).symm
    dsimp only
    rw [h1, h2, hseq.2 n i hin]
  · ext i
    exact (congr_fun (hf i).2 i).trans rfl

/-! ### Node-shift subspace -/

/-- Auxiliary shifted trajectory space `𝒮̃ = {(T_{j + i})_{i ≥ 0} | T ∈ 𝒮_{(S, j)}}` starting at
price `S j`. -/
def shiftSpace (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : TrajectorySpace where
  s0 := S j
  carrier := {U | ∃ T ∈ condSpace 𝒮 S j, U = fun i ↦ T (j + i)}
  init_eq := by
    rintro U ⟨T, hT, rfl⟩
    simpa using hT.2 j le_rfl

lemma mem_shiftSpace_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {U : ℕ → ℝ} :
    U ∈ shiftSpace 𝒮 S j ↔ ∃ T ∈ condSpace 𝒮 S j, U = fun i ↦ T (j + i) := Iff.rfl

/-- Splicing a prefix of `S` before time `j` with a shifted trajectory `U` from time `j` onwards. -/
def unshiftTraj (S : ℕ → ℝ) (j : ℕ) (U : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ if k < j then S k else U (k - j)

lemma unshiftTraj_def (S : ℕ → ℝ) (j : ℕ) (U : ℕ → ℝ) :
    unshiftTraj S j U = fun k ↦ if k < j then S k else U (k - j) := by rfl

@[simp]
lemma unshiftTraj_of_lt (S : ℕ → ℝ) {j k : ℕ} (hk : k < j) (U : ℕ → ℝ) :
    unshiftTraj S j U k = S k :=
  ite_eq_left hk

@[simp]
lemma unshiftTraj_add (S : ℕ → ℝ) (j i : ℕ) (U : ℕ → ℝ) :
    unshiftTraj S j U (j + i) = U i := by
  rw [unshiftTraj, ite_eq_right (not_lt.mpr (Nat.le_add_right j i)), Nat.add_sub_cancel_left]

lemma shift_unshiftTraj (S : ℕ → ℝ) (j : ℕ) (U : ℕ → ℝ) :
    (fun i ↦ unshiftTraj S j U (j + i)) = U := by
  ext i
  exact unshiftTraj_add S j i U

lemma unshiftTraj_shift {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) :
    unshiftTraj S j (fun i ↦ T (j + i)) = T := by
  ext k
  by_cases hk : k < j
  · rw [unshiftTraj_of_lt S hk, hT.2 k (Nat.le_of_lt hk)]
  · rw [unshiftTraj, ite_eq_right hk, Nat.add_sub_of_le (le_of_not_gt hk)]

lemma unshiftTraj_mem_condSpace {𝒮 : TrajectorySpace} {S U : ℕ → ℝ} {j : ℕ}
    (hU : U ∈ shiftSpace 𝒮 S j) :
    unshiftTraj S j U ∈ condSpace 𝒮 S j := by
  rcases mem_shiftSpace_iff.mp hU with ⟨T, hT, rfl⟩
  rwa [unshiftTraj_shift hT]

lemma mem_condSpace_shiftSpace_iff {𝒮 : TrajectorySpace} {S U W : ℕ → ℝ} {j k : ℕ}
    (hU : U ∈ shiftSpace 𝒮 S j) :
    W ∈ condSpace (shiftSpace 𝒮 S j) U k ↔
      ∃ T ∈ condSpace 𝒮 (unshiftTraj S j U) (j + k), W = fun i ↦ T (j + i) := by
  constructor
  · rintro ⟨hW, hWU⟩
    rcases mem_shiftSpace_iff.mp hW with ⟨T, hT, rfl⟩
    refine ⟨T, ⟨hT.1, fun m hm ↦ ?_⟩, rfl⟩
    by_cases hmj : m < j
    · rw [unshiftTraj_of_lt S hmj, hT.2 m (Nat.le_of_lt hmj)]
    · have hge : j ≤ m := le_of_not_gt hmj
      have heq := hWU (m - j) (Nat.sub_le_iff_le_add'.mpr hm)
      dsimp only at heq
      rw [Nat.add_sub_of_le hge] at heq
      rw [unshiftTraj, ite_eq_right hmj, heq]
  · rintro ⟨T, hT, rfl⟩
    have hT_S : T ∈ condSpace 𝒮 S j := by
      refine ⟨hT.1, fun m hm ↦ ?_⟩
      rw [hT.2 m (hm.trans (Nat.le_add_right j k))]
      by_cases hmj : m < j
      · exact unshiftTraj_of_lt S hmj U
      · obtain rfl : m = j := le_antisymm hm (le_of_not_gt hmj)
        rw [unshiftTraj, ite_eq_right hmj, Nat.sub_self]
        exact (shiftSpace 𝒮 S m).eval_zero hU
    refine ⟨⟨T, hT_S, rfl⟩, fun i hi ↦ ?_⟩
    have heq := hT.2 (j + i) (Nat.add_le_add_left hi j)
    rwa [unshiftTraj_add] at heq

lemma delta_shift {T : ℕ → ℝ} (j i : ℕ) :
    delta (fun m ↦ T (j + m)) i = delta T (j + i) := by
  simp [delta, Nat.add_assoc]

lemma portfolioVal_shift (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j n : ℕ) (T : ℕ → ℝ) :
    portfolioVal V (fun i U ↦ H (j + i) (unshiftTraj T j U)) 0 n (fun i ↦ T (j + i)) =
      portfolioVal V H j (j + n) T := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [portfolioVal_succ _ _ (Nat.zero_le k), ih, Nat.add_succ,
      portfolioVal_succ _ _ (Nat.le_add_right j k)]
    have hun : unshiftTraj T j (fun i ↦ T (j + i)) = T := by
      ext m; by_cases hm : m < j
      · exact unshiftTraj_of_lt T hm _
      · rw [unshiftTraj, ite_eq_right hm, Nat.add_sub_of_le (le_of_not_gt hm)]
    rw [hun, delta_shift]

end PaperLib.ProbabilityTheory.Superhedging
