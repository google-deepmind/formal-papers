module

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# Maslov Logarithmic Transforms and Tropical Semifield Isomorphisms

This module formalizes the scalar logarithmic and exponential transforms connecting nonnegative
possibilities with Maslov action/rate costs and the max-tropical and min-tropical semifields:

1. **One-sided Maslov negative-logarithm and positive-logarithm transforms**
   (`ProbabilityTheory.maslovCostVal`, `ProbabilityTheory.maslovExpVal`,
   `ProbabilityTheory.maslovLogVal`, `ProbabilityTheory.maslovLogExpVal`): mutually inverse maps
   between `[0, ∞)` and `WithTop ℝ` (`(-∞, +∞]`) or `WithBot ℝ` (`[-∞, +∞)`), converting
   multiplication into addition and `max` into `min` or `max`, packaged as order isomorphisms
   `ProbabilityTheory.nnrealMaslovOrderIso` and `ProbabilityTheory.nnrealLogOrderIso`.
2. **Two-sided complete-lattice Maslov duality** (`ProbabilityTheory.ennrealMaslovCost`,
   `ProbabilityTheory.erealMaslovExp`, `ProbabilityTheory.ennrealMaslovOrderIso`): complete-lattice
   anti-isomorphism `ℝ≥0∞ ≃o ERealᵒᵈ` (`[0, +∞] ↔ [-∞, +∞]`) mapping arbitrary suprema to arbitrary
   infima (`ProbabilityTheory.ennrealMaslovCost_sSup`).
3. **Max-times, min-tropical, and max-tropical semifield equivalences**
   (`ProbabilityTheory.nnrealMulEquivMinTropical`, `ProbabilityTheory.nnrealMulEquivMaxTropical`,
   `ProbabilityTheory.negRingEquivMinTropical_nnrealToMaxTropical`): multiplicative/semifield
   isomorphisms intertwining `(ℝ≥0, max, *, ⁻¹)` with `MinTropical (WithTop ℝ)` and
   `MaxTropical (WithBot ℝ)` compatibly with `MaxTropical.negRingEquivMinTropical`.

## Main declarations

* `ProbabilityTheory.maslovCostVal`, `ProbabilityTheory.maslovExpVal`,
  `ProbabilityTheory.nnrealMaslovOrderIso`: Maslov negative-logarithm transform and order
  anti-isomorphism `ℝ≥0 ≃o (WithTop ℝ)ᵒᵈ`.
* `ProbabilityTheory.maslovLogVal`, `ProbabilityTheory.maslovLogExpVal`,
  `ProbabilityTheory.nnrealLogOrderIso`: extended positive-logarithm transform and order
  isomorphism `ℝ≥0 ≃o WithBot ℝ`.
* `ProbabilityTheory.ennrealMaslovCost`, `ProbabilityTheory.erealMaslovExp`,
  `ProbabilityTheory.ennrealMaslovOrderIso`, `ProbabilityTheory.ennrealMaslovCost_sSup`:
  two-sided complete-lattice anti-isomorphism `ℝ≥0∞ ≃o ERealᵒᵈ`.
* `ProbabilityTheory.nnrealMulEquivMinTropical`, `ProbabilityTheory.nnrealMulEquivMaxTropical`,
  `ProbabilityTheory.negRingEquivMinTropical_nnrealToMaxTropical`: tropical semifield equivalences.

## References

* Oliver J. Maclaren, *Is profile likelihood a true likelihood? An argument in favor*,
  arXiv:1801.04369 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. One-sided Maslov negative-logarithm and positive-logarithm transforms -/

/-- Maslov negative-logarithm cost transform `r ↦ -log r` for `0 < r` and `⊤` for `r ≤ 0`. -/
noncomputable def maslovCostVal (r : ℝ) : WithTop ℝ :=
  if 0 < r then ↑(-Real.log r) else ⊤

/-- Definitional unfolding of `maslovCostVal` with explicit positivity guard `0 < r`. -/
theorem maslovCostVal_def (r : ℝ) :
    maslovCostVal r = if 0 < r then ↑(-log r) else ⊤ := rfl

/-- On `(0, ∞)`, `maslovCostVal r` equals `↑(-log r)`. -/
theorem maslovCostVal_of_pos {r : ℝ} (hr : 0 < r) : maslovCostVal r = ↑(-log r) := by
  simp [maslovCostVal_def, hr]

/-- On `(-∞, 0]`, `maslovCostVal r` equals `⊤`. -/
theorem maslovCostVal_of_nonpos {r : ℝ} (hr : r ≤ 0) : maslovCostVal r = ⊤ := by
  simp [maslovCostVal_def, not_lt.mpr hr]

/-- `maslovCostVal 0 = ⊤`. -/
@[simp, grind =] theorem maslovCostVal_zero : maslovCostVal 0 = ⊤ :=
  maslovCostVal_of_nonpos le_rfl

/-- `maslovCostVal 1 = 0`. -/
@[simp, grind =] theorem maslovCostVal_one : maslovCostVal 1 = 0 := by
  rw [maslovCostVal_of_pos zero_lt_one, log_one, neg_zero, WithTop.coe_zero]

/-- Inverse Maslov exponential transform sending `⊤ ↦ 0` and `(r : ℝ) ↦ exp (-r)`. -/
noncomputable def maslovExpVal (c : WithTop ℝ) : ℝ :=
  match c with
  | ⊤ => 0
  | (r : ℝ) => Real.exp (-r)

/-- Definitional unfolding of `maslovExpVal`. -/
theorem maslovExpVal_def (c : WithTop ℝ) :
    maslovExpVal c = match c with | ⊤ => 0 | (r : ℝ) => exp (-r) := rfl

/-- `maslovExpVal ⊤ = 0`. -/
@[simp, grind =] theorem maslovExpVal_top : maslovExpVal ⊤ = 0 := rfl

/-- `maslovExpVal (r : WithTop ℝ) = exp (-r)`. -/
@[simp, grind =] theorem maslovExpVal_coe (r : ℝ) : maslovExpVal (r : WithTop ℝ) = exp (-r) := rfl

/-- `maslovExpVal 0 = 1`. -/
@[simp] theorem maslovExpVal_zero : maslovExpVal 0 = 1 := by
  rw [← WithTop.coe_zero, maslovExpVal_coe, neg_zero, exp_zero]

/-- `maslovExpVal c` is always nonnegative. -/
theorem maslovExpVal_nonneg (c : WithTop ℝ) : 0 ≤ maslovExpVal c := by
  cases c with
  | top => exact le_rfl
  | coe r => exact (exp_pos (-r)).le

/-- Left-inverse identity `maslovExpVal (maslovCostVal r) = r` for `0 ≤ r`. -/
theorem maslovExpVal_maslovCostVal {r : ℝ} (hr : 0 ≤ r) :
    maslovExpVal (maslovCostVal r) = r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · rw [maslovCostVal_of_pos hpos, maslovExpVal_coe, neg_neg, exp_log hpos]

/-- Right-inverse identity `maslovCostVal (maslovExpVal c) = c` on all of `WithTop ℝ`. -/
@[simp, grind =] theorem maslovCostVal_maslovExpVal (c : WithTop ℝ) :
    maslovCostVal (maslovExpVal c) = c := by
  cases c with
  | top => simp
  | coe r => rw [maslovExpVal_coe, maslovCostVal_of_pos (exp_pos (-r)), log_exp, neg_neg]

/-- `maslovCostVal` converts nonnegative multiplication into addition in `WithTop ℝ`. -/
theorem maslovCostVal_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    maslovCostVal (a * b) = maslovCostVal a + maslovCostVal b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · rcases hb.eq_or_lt with rfl | hb'
    · simp
    · rw [maslovCostVal_of_pos (mul_pos ha' hb'), maslovCostVal_of_pos ha',
        maslovCostVal_of_pos hb', log_mul ha'.ne' hb'.ne', neg_add_rev, add_comm, WithTop.coe_add]

/-- `maslovCostVal` is antitone on `[0, ∞)`. -/
theorem maslovCostVal_antitoneOn : AntitoneOn maslovCostVal (Set.Ici 0) := by
  intro a ha b _ hab
  rcases (Set.mem_Ici.mp ha).eq_or_lt with rfl | ha'
  · simp
  · have hb' : 0 < b := ha'.trans_le hab
    rw [maslovCostVal_of_pos ha', maslovCostVal_of_pos hb', WithTop.coe_le_coe]
    exact neg_le_neg (log_le_log ha' hab)

/-- `maslovExpVal` is globally antitone on `WithTop ℝ`. -/
theorem maslovExpVal_antitone : Antitone maslovExpVal := by
  intro x y hxy
  cases x with
  | top =>
    cases y with
    | top => exact le_rfl
    | coe s => exact absurd hxy (not_le_of_gt (WithTop.coe_lt_top s))
  | coe r =>
    cases y with
    | top => exact (exp_pos (-r)).le
    | coe s => exact exp_le_exp.mpr (neg_le_neg (WithTop.coe_le_coe.mp hxy))

/-- Exact order-reversing characterization `maslovCostVal b ≤ maslovCostVal a ↔ a ≤ b`
for `0 ≤ a, b`. -/
theorem maslovCostVal_le_maslovCostVal_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    maslovCostVal b ≤ maslovCostVal a ↔ a ≤ b :=
  ⟨fun h ↦ by simpa [maslovExpVal_maslovCostVal ha, maslovExpVal_maslovCostVal hb] using
    maslovExpVal_antitone h,
    fun h ↦ maslovCostVal_antitoneOn ha hb h⟩

/-- `maslovCostVal` converts binary `max` on `[0, ∞)` into binary `min` on `WithTop ℝ`. -/
theorem maslovCostVal_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    maslovCostVal (max a b) = min (maslovCostVal a) (maslovCostVal b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (maslovCostVal_antitoneOn ha hb h)]
  · rw [max_eq_left h, min_eq_left (maslovCostVal_antitoneOn hb ha h)]

/-- On `(0, ∞)`, `maslovCostVal (w⁻¹) = ↑(log w)`. -/
theorem maslovCostVal_inv {w : ℝ} (hw : 0 < w) : maslovCostVal w⁻¹ = ↑(log w) := by
  rw [maslovCostVal_of_pos (inv_pos.mpr hw), log_inv, neg_neg]

/-- Extended positive logarithm `r ↦ log r` (`0 < r`) and `⊥` (`r ≤ 0`) into `WithBot ℝ`. -/
noncomputable def maslovLogVal (r : ℝ) : WithBot ℝ :=
  if 0 < r then ↑(Real.log r) else ⊥

/-- Definitional unfolding of `maslovLogVal` with explicit positivity guard `0 < r`. -/
theorem maslovLogVal_def (r : ℝ) :
    maslovLogVal r = if 0 < r then ↑(log r) else ⊥ := rfl

/-- On `(0, ∞)`, `maslovLogVal r` equals `↑(log r)`. -/
theorem maslovLogVal_of_pos {r : ℝ} (hr : 0 < r) : maslovLogVal r = ↑(log r) := by
  simp [maslovLogVal_def, hr]

/-- On `(-∞, 0]`, `maslovLogVal r` equals `⊥`. -/
theorem maslovLogVal_of_nonpos {r : ℝ} (hr : r ≤ 0) : maslovLogVal r = ⊥ := by
  simp [maslovLogVal_def, not_lt.mpr hr]

/-- `maslovLogVal 0 = ⊥`. -/
@[simp, grind =] theorem maslovLogVal_zero : maslovLogVal 0 = ⊥ :=
  maslovLogVal_of_nonpos le_rfl

/-- `maslovLogVal 1 = 0`. -/
@[simp, grind =] theorem maslovLogVal_one : maslovLogVal 1 = 0 := by
  rw [maslovLogVal_of_pos zero_lt_one, log_one, WithBot.coe_zero]

/-- Inverse positive exponential transform from `WithBot ℝ` to `ℝ`. -/
noncomputable def maslovLogExpVal (c : WithBot ℝ) : ℝ :=
  match c with
  | ⊥ => 0
  | (r : ℝ) => Real.exp r

/-- Definitional unfolding of `maslovLogExpVal`. -/
theorem maslovLogExpVal_def (c : WithBot ℝ) :
    maslovLogExpVal c = match c with | ⊥ => 0 | (r : ℝ) => exp r := rfl

/-- `maslovLogExpVal c` is always nonnegative. -/
theorem maslovLogExpVal_nonneg (c : WithBot ℝ) : 0 ≤ maslovLogExpVal c := by
  cases c with
  | bot => exact le_rfl
  | coe r => exact (exp_pos r).le

/-- Left-inverse identity `maslovLogExpVal (maslovLogVal r) = r` for `0 ≤ r`. -/
theorem maslovLogExpVal_maslovLogVal {r : ℝ} (hr : 0 ≤ r) :
    maslovLogExpVal (maslovLogVal r) = r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [maslovLogExpVal_def]
  · rw [maslovLogVal_of_pos hpos]; exact exp_log hpos

/-- Right-inverse identity `maslovLogVal (maslovLogExpVal c) = c` on `WithBot ℝ`. -/
@[simp, grind =] theorem maslovLogVal_maslovLogExpVal (c : WithBot ℝ) :
    maslovLogVal (maslovLogExpVal c) = c := by
  cases c with
  | bot => simp [maslovLogExpVal_def]
  | coe r => change maslovLogVal (exp r) = ↑r; rw [maslovLogVal_of_pos (exp_pos r), log_exp]

/-- `maslovLogVal` converts nonnegative multiplication into addition in `WithBot ℝ`. -/
theorem maslovLogVal_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    maslovLogVal (a * b) = maslovLogVal a + maslovLogVal b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [WithBot.bot_add]
  · rcases hb.eq_or_lt with rfl | hb'
    · simp [WithBot.add_bot]
    · rw [maslovLogVal_of_pos (mul_pos ha' hb'), maslovLogVal_of_pos ha',
        maslovLogVal_of_pos hb', log_mul ha'.ne' hb'.ne', WithBot.coe_add]

/-- `maslovLogVal` is monotone on `[0, ∞)`. -/
theorem maslovLogVal_monotoneOn : MonotoneOn maslovLogVal (Set.Ici 0) := by
  intro a ha b _ hab
  rcases (Set.mem_Ici.mp ha).eq_or_lt with rfl | ha'
  · simp
  · have hb' : 0 < b := ha'.trans_le hab
    rw [maslovLogVal_of_pos ha', maslovLogVal_of_pos hb', WithBot.coe_le_coe]
    exact log_le_log ha' hab

/-- `maslovLogExpVal` is globally monotone on `WithBot ℝ`. -/
theorem maslovLogExpVal_monotone : Monotone maslovLogExpVal := by
  intro x y hxy
  cases x with
  | bot => exact maslovLogExpVal_nonneg y
  | coe r =>
    cases y with
    | bot => exact absurd hxy (not_le_of_gt (WithBot.bot_lt_coe r))
    | coe s => exact exp_le_exp.mpr (WithBot.coe_le_coe.mp hxy)

/-- Order-preserving characterization `maslovLogVal a ≤ maslovLogVal b ↔ a ≤ b` for `0 ≤ a, b`. -/
theorem maslovLogVal_le_maslovLogVal_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    maslovLogVal a ≤ maslovLogVal b ↔ a ≤ b :=
  ⟨fun h ↦ by simpa [maslovLogExpVal_maslovLogVal ha, maslovLogExpVal_maslovLogVal hb] using
    maslovLogExpVal_monotone h,
    fun h ↦ maslovLogVal_monotoneOn ha hb h⟩

/-- `maslovLogVal` preserves binary `max` on `[0, ∞)`. -/
theorem maslovLogVal_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    maslovLogVal (max a b) = max (maslovLogVal a) (maslovLogVal b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (maslovLogVal_monotoneOn ha hb h)]
  · rw [max_eq_left h, max_eq_left (maslovLogVal_monotoneOn hb ha h)]

/-- On `(0, ∞)`, `maslovLogVal (w⁻¹) = ↑(-log w)`. -/
theorem maslovLogVal_inv {w : ℝ} (hw : 0 < w) : maslovLogVal w⁻¹ = ↑(-log w) := by
  rw [maslovLogVal_of_pos (inv_pos.mpr hw), log_inv]

/-! ### 2. Two-sided complete-lattice Maslov transform (`ℝ≥0∞ ↔ EReal`) -/

/-- Two-sided complete-lattice Maslov negative logarithm from `ℝ≥0∞` (`[0, +∞]`) to `EReal`
(`[-∞, +∞]`), sending `0 ↦ ⊤`, `⊤ ↦ ⊥`, and finite positive `u ↦ ↑(-log u.toReal)`. -/
noncomputable def ennrealMaslovCost (u : ℝ≥0∞) : EReal :=
  if u = 0 then ⊤ else if u = ⊤ then ⊥ else ↑(-Real.log u.toReal)

/-- Definitional unfolding of `ennrealMaslovCost`. -/
theorem ennrealMaslovCost_def (u : ℝ≥0∞) :
    ennrealMaslovCost u = if u = 0 then ⊤ else if u = ⊤ then ⊥ else ↑(-log u.toReal) := rfl

/-- `ennrealMaslovCost 0 = ⊤`. -/
@[simp, grind =] theorem ennrealMaslovCost_zero : ennrealMaslovCost 0 = ⊤ := by
  simp [ennrealMaslovCost_def]

/-- `ennrealMaslovCost ⊤ = ⊥`. -/
@[simp, grind =] theorem ennrealMaslovCost_top : ennrealMaslovCost ⊤ = ⊥ := by
  simp [ennrealMaslovCost_def]

/-- On positive real coercions `ENNReal.ofReal r` (`0 < r`), `ennrealMaslovCost` evaluates to
`↑(-log r)`. -/
theorem ennrealMaslovCost_ofReal_pos {r : ℝ} (hr : 0 < r) :
    ennrealMaslovCost (ENNReal.ofReal r) = ↑(-log r) := by
  have hne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hnet : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  simp only [ennrealMaslovCost_def, hne0, hnet, ↓reduceIte, ENNReal.toReal_ofReal hr.le]

/-- Inverse two-sided Maslov exponential `c ↦ EReal.exp (-c)` from `EReal` to `ℝ≥0∞`. -/
noncomputable def erealMaslovExp (c : EReal) : ℝ≥0∞ :=
  EReal.exp (-c)

/-- Definitional unfolding of `erealMaslovExp`. -/
theorem erealMaslovExp_def (c : EReal) : erealMaslovExp c = EReal.exp (-c) := rfl

/-- `erealMaslovExp ⊤ = 0`. -/
@[simp, grind =] theorem erealMaslovExp_top : erealMaslovExp ⊤ = 0 := by simp [erealMaslovExp]

/-- `erealMaslovExp ⊥ = ⊤`. -/
@[simp, grind =] theorem erealMaslovExp_bot : erealMaslovExp ⊥ = ⊤ := by simp [erealMaslovExp]

/-- `erealMaslovExp (r : EReal) = ENNReal.ofReal (exp (-r))`. -/
@[simp, grind =] theorem erealMaslovExp_coe (r : ℝ) :
    erealMaslovExp (r : EReal) = ENNReal.ofReal (exp (-r)) := by
  rw [erealMaslovExp, ← EReal.coe_neg, EReal.exp_coe]

/-- Left-inverse identity `erealMaslovExp (ennrealMaslovCost u) = u` on all of `ℝ≥0∞`. -/
@[simp, grind =] theorem erealMaslovExp_ennrealMaslovCost (u : ℝ≥0∞) :
    erealMaslovExp (ennrealMaslovCost u) = u := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · by_cases hut : u = ⊤
    · subst hut; simp
    · have hpos : 0 < u.toReal := ENNReal.toReal_pos hu0 hut
      simp only [ennrealMaslovCost_def, hu0, hut, ↓reduceIte]
      rw [erealMaslovExp_coe, neg_neg, exp_log hpos, ENNReal.ofReal_toReal hut]

/-- Right-inverse identity `ennrealMaslovCost (erealMaslovExp c) = c` on all of `EReal`. -/
@[simp, grind =] theorem ennrealMaslovCost_erealMaslovExp (c : EReal) :
    ennrealMaslovCost (erealMaslovExp c) = c := by
  induction c with
  | bot => simp
  | coe r =>
    rw [erealMaslovExp_coe, ennrealMaslovCost_ofReal_pos (exp_pos (-r)), log_exp, neg_neg]
  | top => simp

/-- Strict antitonicity of `erealMaslovExp : EReal → ℝ≥0∞`. -/
theorem erealMaslovExp_strictAnti : StrictAnti erealMaslovExp :=
  fun _ _ h ↦ EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr h)

/-- Order-reversing characterization `ennrealMaslovCost v ≤ ennrealMaslovCost u ↔ u ≤ v`. -/
theorem ennrealMaslovCost_le_iff {u v : ℝ≥0∞} :
    ennrealMaslovCost v ≤ ennrealMaslovCost u ↔ u ≤ v := by
  rw [← erealMaslovExp_strictAnti.le_iff_ge, erealMaslovExp_ennrealMaslovCost,
    erealMaslovExp_ennrealMaslovCost]

/-- Complete-lattice order anti-isomorphism `ℝ≥0∞ ≃o ERealᵒᵈ` induced by `ennrealMaslovCost` and
`erealMaslovExp`. -/
noncomputable def ennrealMaslovOrderIso : ℝ≥0∞ ≃o ERealᵒᵈ where
  toFun u := OrderDual.toDual (ennrealMaslovCost u)
  invFun c := erealMaslovExp (OrderDual.ofDual c)
  left_inv := erealMaslovExp_ennrealMaslovCost
  right_inv c := OrderDual.toDual_inj.mpr (ennrealMaslovCost_erealMaslovExp (OrderDual.ofDual c))
  map_rel_iff' := ennrealMaslovCost_le_iff

/-- Forward evaluation of `ennrealMaslovOrderIso`. -/
@[simp, grind =] theorem ennrealMaslovOrderIso_apply (u : ℝ≥0∞) :
    ennrealMaslovOrderIso u = OrderDual.toDual (ennrealMaslovCost u) := rfl

/-- Inverse evaluation of `ennrealMaslovOrderIso`. -/
@[simp, grind =] theorem ennrealMaslovOrderIso_symm_apply (c : ERealᵒᵈ) :
    ennrealMaslovOrderIso.symm c = erealMaslovExp (OrderDual.ofDual c) := rfl

/-- `ennrealMaslovCost` sends arbitrary suprema in `ℝ≥0∞` to arbitrary infima in `EReal`. -/
theorem ennrealMaslovCost_sSup (S : Set ℝ≥0∞) :
    ennrealMaslovCost (sSup S) = sInf (ennrealMaslovCost '' S) := by
  apply le_antisymm
  · rw [le_sInf_iff]
    rintro _ ⟨u, hu, rfl⟩
    exact ennrealMaslovCost_le_iff.mpr (le_sSup hu)
  · rw [← ennrealMaslovCost_erealMaslovExp (sInf (ennrealMaslovCost '' S)),
      ennrealMaslovCost_le_iff, sSup_le_iff]
    intro u hu
    rw [← erealMaslovExp_ennrealMaslovCost u]
    exact erealMaslovExp_strictAnti.antitone (sInf_le ⟨u, hu, rfl⟩)

/-! ### 3. Order and tropical semifield equivalences on `ℝ≥0` -/

/-- Order isomorphism `ℝ≥0 ≃o (WithTop ℝ)ᵒᵈ` induced by `maslovCostVal` and `maslovExpVal`. -/
noncomputable def nnrealMaslovOrderIso : ℝ≥0 ≃o (WithTop ℝ)ᵒᵈ where
  toFun u := OrderDual.toDual (maslovCostVal (u : ℝ))
  invFun c := ⟨maslovExpVal (OrderDual.ofDual c), maslovExpVal_nonneg _⟩
  left_inv u := NNReal.eq (maslovExpVal_maslovCostVal u.val_nonneg)
  right_inv c := OrderDual.toDual_inj.mpr (maslovCostVal_maslovExpVal (OrderDual.ofDual c))
  map_rel_iff' {u v} := maslovCostVal_le_maslovCostVal_iff u.val_nonneg v.val_nonneg

/-- Forward evaluation of `nnrealMaslovOrderIso`. -/
@[simp, grind =] theorem nnrealMaslovOrderIso_apply (u : ℝ≥0) :
    nnrealMaslovOrderIso u = OrderDual.toDual (maslovCostVal (u : ℝ)) := rfl

/-- Inverse evaluation of `nnrealMaslovOrderIso`. -/
@[simp, grind =] theorem nnrealMaslovOrderIso_symm_apply (c : (WithTop ℝ)ᵒᵈ) :
    (nnrealMaslovOrderIso.symm c : ℝ) = maslovExpVal (OrderDual.ofDual c) := rfl

/-- Order isomorphism `ℝ≥0 ≃o WithBot ℝ` induced by `maslovLogVal` and `maslovLogExpVal`. -/
noncomputable def nnrealLogOrderIso : ℝ≥0 ≃o WithBot ℝ where
  toFun u := maslovLogVal (u : ℝ)
  invFun c := ⟨maslovLogExpVal c, maslovLogExpVal_nonneg c⟩
  left_inv u := NNReal.eq (maslovLogExpVal_maslovLogVal u.val_nonneg)
  right_inv := maslovLogVal_maslovLogExpVal
  map_rel_iff' {u v} := maslovLogVal_le_maslovLogVal_iff u.val_nonneg v.val_nonneg

/-- Forward evaluation of `nnrealLogOrderIso`. -/
@[simp, grind =] theorem nnrealLogOrderIso_apply (u : ℝ≥0) :
    nnrealLogOrderIso u = maslovLogVal (u : ℝ) := rfl

/-- Inverse evaluation of `nnrealLogOrderIso`. -/
@[simp, grind =] theorem nnrealLogOrderIso_symm_apply (c : WithBot ℝ) :
    (nnrealLogOrderIso.symm c : ℝ) = maslovLogExpVal c := rfl

/-- Maslov negative-logarithm map from `ℝ≥0` to the min-tropical semifield
`MinTropical (WithTop ℝ)`. -/
noncomputable def nnrealToMinTropical (u : ℝ≥0) : MinTropical (WithTop ℝ) :=
  MinTropical.trop (maslovCostVal (u : ℝ))

/-- Inverse exponential map from `MinTropical (WithTop ℝ)` to `ℝ≥0`. -/
noncomputable def minTropicalToNNReal (x : MinTropical (WithTop ℝ)) : ℝ≥0 :=
  ⟨maslovExpVal (MinTropical.untrop x), maslovExpVal_nonneg _⟩

/-- Multiplicative equivalence `ℝ≥0 ≃* MinTropical (WithTop ℝ)` intertwining `(0, 1, max, *, ⁻¹)`
with `(0, 1, +, *, ⁻¹)`. -/
noncomputable def nnrealMulEquivMinTropical : ℝ≥0 ≃* MinTropical (WithTop ℝ) where
  toFun := nnrealToMinTropical
  invFun := minTropicalToNNReal
  left_inv u := NNReal.eq (maslovExpVal_maslovCostVal u.val_nonneg)
  right_inv x := MinTropical.untrop_injective (maslovCostVal_maslovExpVal (MinTropical.untrop x))
  map_mul' u v := MinTropical.untrop_injective (maslovCostVal_mul u.val_nonneg v.val_nonneg)

/-- Forward evaluation of `nnrealMulEquivMinTropical`. -/
@[simp, grind =] theorem nnrealMulEquivMinTropical_apply (u : ℝ≥0) :
    nnrealMulEquivMinTropical u = nnrealToMinTropical u := rfl

/-- Inverse evaluation of `nnrealMulEquivMinTropical`. -/
@[simp, grind =] theorem nnrealMulEquivMinTropical_symm_apply (x : MinTropical (WithTop ℝ)) :
    nnrealMulEquivMinTropical.symm x = minTropicalToNNReal x := rfl

/-- `nnrealToMinTropical` intertwines `max` on `ℝ≥0` with tropical addition `+` on
`MinTropical (WithTop ℝ)`. -/
@[simp] theorem nnrealToMinTropical_max (u v : ℝ≥0) :
    nnrealToMinTropical (max u v) = nnrealToMinTropical u + nnrealToMinTropical v :=
  MinTropical.untrop_injective (maslovCostVal_max u.val_nonneg v.val_nonneg)

/-- `nnrealToMinTropical` intertwines `⁻¹` on `ℝ≥0` with semifield inversion on
`MinTropical (WithTop ℝ)`. -/
@[simp] theorem nnrealToMinTropical_inv (u : ℝ≥0) :
    nnrealToMinTropical u⁻¹ = (nnrealToMinTropical u)⁻¹ := by
  rcases (NNReal.coe_nonneg u).eq_or_lt with hu0 | hu'
  · have h0 : u = 0 := NNReal.eq hu0.symm
    subst h0; exact MinTropical.untrop_injective (by simp [nnrealToMinTropical])
  · apply MinTropical.untrop_injective
    rw [nnrealToMinTropical, NNReal.coe_inv, maslovCostVal_inv hu', nnrealToMinTropical,
      maslovCostVal_of_pos hu', MinTropical.inv_trop_coe, MinTropical.untrop_trop,
      MinTropical.untrop_trop, neg_neg]

/-- Extended positive-logarithm map from `ℝ≥0` to the max-tropical semifield
`MaxTropical (WithBot ℝ)`. -/
noncomputable def nnrealToMaxTropical (u : ℝ≥0) : MaxTropical (WithBot ℝ) :=
  MaxTropical.trop (maslovLogVal (u : ℝ))

/-- Inverse exponential map from `MaxTropical (WithBot ℝ)` to `ℝ≥0`. -/
noncomputable def maxTropicalToNNReal (x : MaxTropical (WithBot ℝ)) : ℝ≥0 :=
  ⟨maslovLogExpVal (MaxTropical.untrop x), maslovLogExpVal_nonneg _⟩

/-- Multiplicative equivalence `ℝ≥0 ≃* MaxTropical (WithBot ℝ)` intertwining `(0, 1, max, *, ⁻¹)`
with `(0, 1, +, *, ⁻¹)`. -/
noncomputable def nnrealMulEquivMaxTropical : ℝ≥0 ≃* MaxTropical (WithBot ℝ) where
  toFun := nnrealToMaxTropical
  invFun := maxTropicalToNNReal
  left_inv u := NNReal.eq (maslovLogExpVal_maslovLogVal u.val_nonneg)
  right_inv x := MaxTropical.untrop_injective (maslovLogVal_maslovLogExpVal (MaxTropical.untrop x))
  map_mul' u v := MaxTropical.untrop_injective (maslovLogVal_mul u.val_nonneg v.val_nonneg)

/-- Forward evaluation of `nnrealMulEquivMaxTropical`. -/
@[simp, grind =] theorem nnrealMulEquivMaxTropical_apply (u : ℝ≥0) :
    nnrealMulEquivMaxTropical u = nnrealToMaxTropical u := rfl

/-- Inverse evaluation of `nnrealMulEquivMaxTropical`. -/
@[simp, grind =] theorem nnrealMulEquivMaxTropical_symm_apply (x : MaxTropical (WithBot ℝ)) :
    nnrealMulEquivMaxTropical.symm x = maxTropicalToNNReal x := rfl

/-- `nnrealToMaxTropical` intertwines `max` on `ℝ≥0` with tropical addition `+` on
`MaxTropical (WithBot ℝ)`. -/
@[simp] theorem nnrealToMaxTropical_max (u v : ℝ≥0) :
    nnrealToMaxTropical (max u v) = nnrealToMaxTropical u + nnrealToMaxTropical v :=
  MaxTropical.untrop_injective (maslovLogVal_max u.val_nonneg v.val_nonneg)

/-- `nnrealToMaxTropical` intertwines `⁻¹` on `ℝ≥0` with semifield inversion on
`MaxTropical (WithBot ℝ)`. -/
@[simp] theorem nnrealToMaxTropical_inv (u : ℝ≥0) :
    nnrealToMaxTropical u⁻¹ = (nnrealToMaxTropical u)⁻¹ := by
  rcases (NNReal.coe_nonneg u).eq_or_lt with hu0 | hu'
  · have h0 : u = 0 := NNReal.eq hu0.symm
    subst h0; exact MaxTropical.untrop_injective (by simp [nnrealToMaxTropical])
  · apply MaxTropical.untrop_injective
    rw [nnrealToMaxTropical, NNReal.coe_inv, maslovLogVal_inv hu', nnrealToMaxTropical,
      maslovLogVal_of_pos hu', MaxTropical.inv_trop_coe, MaxTropical.untrop_trop]

/-- Compatibility triangle `MaxTropical.negRingEquivMinTropical (nnrealToMaxTropical u) =
nnrealToMinTropical u` connecting max-tropical and min-tropical logarithms via tropical negation. -/
theorem negRingEquivMinTropical_nnrealToMaxTropical (u : ℝ≥0) :
    MaxTropical.negRingEquivMinTropical (nnrealToMaxTropical u) = nnrealToMinTropical u := by
  rcases (NNReal.coe_nonneg u).eq_or_lt with hu0 | hu'
  · have h0 : u = 0 := NNReal.eq hu0.symm
    subst h0
    rw [nnrealToMaxTropical, nnrealToMinTropical, NNReal.coe_zero, maslovLogVal_zero,
      maslovCostVal_zero, MaxTropical.negRingEquivMinTropical_apply_bot]
  · rw [nnrealToMaxTropical, nnrealToMinTropical, maslovLogVal_of_pos hu',
      maslovCostVal_of_pos hu', MaxTropical.negRingEquivMinTropical_apply_coe]

end ProbabilityTheory
