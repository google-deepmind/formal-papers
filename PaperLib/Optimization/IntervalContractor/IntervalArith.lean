module

public import PaperLib.Optimization.IntervalContractor.Basic
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Algebra.Order.Interval.Basic

/-!
# Real Interval Arithmetic and Elementary Projections

Closed real interval endpoint constructors, endpoint/inclusion/monotonicity bridges for Mathlib's
interval addition, negation, and subtraction, forward real interval multiplication, squaring, and
cubing (`realMul`, `realSq`, `realCube`), Galois order equivalences for `Real.signedCbrt`, and
elementary backward projection operators (`projAddLeft`, `projAddRight`, `projNeg`, `projSubLeft`,
`projSubRight`, `projMulRight`, `projMulLeft`, `projSq`, `projCube`, `projLe`, `projIcc`) with
enclosure, monotonicity, contractance, soundness, and closed-form endpoint rules.

## Main declarations

- `Interval.ofEndpoints`, `Interval.inf_ofEndpoints_of_le`, `Interval.inf_ofEndpoints_eq_bot_of_lt`,
  `Interval.sup_ofEndpoints`, `Interval.add_ofEndpoints`, `Interval.neg_ofEndpoints`,
  `Interval.sub_ofEndpoints`, `Interval.add_mem_add`, `Interval.add_mono`,
  `Interval.neg_mem_neg`, `Interval.neg_mono`, `Interval.sub_mem_sub`, `Interval.sub_mono`,
  `Interval.realMul`, `Interval.realMul_pure_pos_left`, `Interval.realSq`, `Interval.realCube`.
- `Real.signedCbrt_le_iff`, `Real.le_signedCbrt_iff`, `Optimization.projAddLeft`,
  `Optimization.projAddRight`, `Optimization.projNeg`, `Optimization.projSubLeft`,
  `Optimization.projSubRight`, `Optimization.projMulRight`, `Optimization.projMulLeft`,
  `Optimization.projMulRight_pure_pos`, `Optimization.projSq`, `Optimization.projCube`,
  `Optimization.projLe`, `Optimization.projIcc`.

## References

* Charlie Vanaret, *Interval constraint programming for globally solving catalog-based
  categorical optimization*, arXiv:2104.03652 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set

/-! ### Closed real intervals and forward real interval arithmetic -/

namespace Interval

/-- Closed real interval `[a, b]` viewed inside `Interval ℝ` from endpoints satisfying `a ≤ b`. -/
def ofEndpoints (a b : ℝ) (h : a ≤ b) : Interval ℝ :=
  ((⟨⟨a, b⟩, h⟩ : NonemptyInterval ℝ) : Interval ℝ)

theorem ofEndpoints_def (a b : ℝ) (h : a ≤ b) :
    ofEndpoints a b h = ((⟨⟨a, b⟩, h⟩ : NonemptyInterval ℝ) : Interval ℝ) := rfl

@[simp] theorem ofEndpoints_ne_bot (a b : ℝ) (h : a ≤ b) : ofEndpoints a b h ≠ ⊥ :=
  WithBot.coe_ne_bot

@[simp] theorem bot_ne_ofEndpoints (a b : ℝ) (h : a ≤ b) : ⊥ ≠ ofEndpoints a b h :=
  WithBot.bot_ne_coe

@[simp, norm_cast] theorem coe_ofEndpoints (a b : ℝ) (h : a ≤ b) :
    (ofEndpoints a b h : Set ℝ) = Set.Icc a b := rfl

@[simp, grind =] theorem mem_ofEndpoints_iff {a b x : ℝ} {h : a ≤ b} :
    x ∈ ofEndpoints a b h ↔ a ≤ x ∧ x ≤ b := Iff.rfl

@[simp] theorem ofEndpoints_le_ofEndpoints_iff {a₁ b₁ a₂ b₂ : ℝ} {h₁ : a₁ ≤ b₁} {h₂ : a₂ ≤ b₂} :
    ofEndpoints a₁ b₁ h₁ ≤ ofEndpoints a₂ b₂ h₂ ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂ := WithBot.coe_le_coe

@[simp] theorem ofEndpoints_eq_ofEndpoints_iff {a₁ b₁ a₂ b₂ : ℝ} {h₁ : a₁ ≤ b₁} {h₂ : a₂ ≤ b₂} :
    ofEndpoints a₁ b₁ h₁ = ofEndpoints a₂ b₂ h₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [ofEndpoints_def, ofEndpoints_def, coe_inj, ← NonemptyInterval.toProd_injective.eq_iff,
    Prod.mk.injEq]

/-- Degenerate closed interval `[a, a]` equals `Interval.pure a`. -/
theorem ofEndpoints_eq_pure (a : ℝ) : ofEndpoints a a le_rfl = Interval.pure a := rfl

/-- `ofEndpoints a b h` equals `Interval.pure c` if and only if both endpoints equal `c`. -/
theorem ofEndpoints_eq_pure_iff {a b c : ℝ} {h : a ≤ b} :
    ofEndpoints a b h = Interval.pure c ↔ a = c ∧ b = c := ofEndpoints_eq_ofEndpoints_iff

/-- Meet of two overlapping closed real intervals `[a₁, b₁]` and `[a₂, b₂]`. -/
theorem inf_ofEndpoints_of_le {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hle : max a₁ a₂ ≤ min b₁ b₂) :
    ofEndpoints a₁ b₁ h₁ ⊓ ofEndpoints a₂ b₂ h₂ = ofEndpoints (max a₁ a₂) (min b₁ b₂) hle := by
  apply SetLike.coe_injective
  rw [coe_inf, coe_ofEndpoints, coe_ofEndpoints, coe_ofEndpoints, Set.Icc_inter_Icc]

/-- Meet of two disjoint closed real intervals `[a₁, b₁]` and `[a₂, b₂]` is `⊥`. -/
theorem inf_ofEndpoints_eq_bot_of_lt {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hlt : min b₁ b₂ < max a₁ a₂) :
    ofEndpoints a₁ b₁ h₁ ⊓ ofEndpoints a₂ b₂ h₂ = ⊥ := by
  apply SetLike.coe_injective
  rw [coe_inf, coe_ofEndpoints, coe_ofEndpoints, coe_bot, Set.Icc_inter_Icc]
  exact Set.Icc_eq_empty (not_le.2 hlt)

/-- Join of two closed real intervals `[a₁, b₁]` and `[a₂, b₂]` is `[min a₁ a₂, max b₁ b₂]`. -/
@[simp] theorem sup_ofEndpoints {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    ofEndpoints a₁ b₁ h₁ ⊔ ofEndpoints a₂ b₂ h₂ =
      ofEndpoints (min a₁ a₂) (max b₁ b₂)
        ((min_le_left a₁ a₂).trans (h₁.trans (le_max_left b₁ b₂))) := rfl

lemma ne_bot_of_mem_interval {α : Type*} [PartialOrder α] {X : Interval α} {x : α}
    (hx : x ∈ X) : X ≠ ⊥ := fun h ↦ by rw [h] at hx; exact hx

private lemma exists_ofEndpoints_of_ne_bot {X : Interval ℝ} (hX : X ≠ ⊥) :
    ∃ (a b : ℝ) (h : a ≤ b), X = ofEndpoints a b h := by
  cases X with | bot => exact absurd rfl hX | coe s => exact ⟨s.fst, s.snd, s.fst_le_snd, rfl⟩

private lemma lift_mono₁ {F : Interval ℝ → Interval ℝ} (hbot : F ⊥ = ⊥)
    (hco : ∀ {s₁ s₂ : NonemptyInterval ℝ}, s₁ ≤ s₂ → F s₁ ≤ F s₂)
    {X₁ X₂ : Interval ℝ} (hX : X₁ ≤ X₂) : F X₁ ≤ F X₂ := by
  cases X₁ with | bot => rw [hbot]; exact bot_le | coe s₁ => cases X₂ with
  | bot => exact (WithBot.not_coe_le_bot s₁ hX).elim | coe _ => exact hco (coe_le_coe.1 hX)

/-- Closed-form endpoint addition for `Interval.ofEndpoints`. -/
@[simp] theorem add_ofEndpoints (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    ofEndpoints a b hab + ofEndpoints c d hcd =
      ofEndpoints (a + c) (b + d) (_root_.add_le_add hab hcd) := rfl

/-- Closed-form endpoint negation for `Interval.ofEndpoints`. -/
@[simp] theorem neg_ofEndpoints (a b : ℝ) (hab : a ≤ b) :
    -ofEndpoints a b hab = ofEndpoints (-b) (-a) (_root_.neg_le_neg hab) := rfl

/-- Closed-form endpoint subtraction for `Interval.ofEndpoints`. -/
@[simp] theorem sub_ofEndpoints (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    ofEndpoints a b hab - ofEndpoints c d hcd =
      ofEndpoints (a - d) (b - c) (_root_.sub_le_sub hab hcd) := rfl

/-- Forward range enclosure for Mathlib interval addition `+`. -/
theorem add_mem_add {α : Type*} [PartialOrder α] [Add α] [AddLeftMono α] [AddRightMono α]
    {X Y : Interval α} {x y : α} (hx : x ∈ X) (hy : y ∈ Y) : x + y ∈ X + Y := by
  cases X with | bot => cases hx | coe _ => cases Y with | bot => cases hy | coe _ =>
    exact ⟨_root_.add_le_add hx.1 hy.1, _root_.add_le_add hx.2 hy.2⟩

/-- Inclusion monotonicity of Mathlib interval addition `+`. -/
theorem add_mono {α : Type*} [Preorder α] [Add α] [AddLeftMono α] [AddRightMono α]
    {X₁ X₂ Y₁ Y₂ : Interval α} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) : X₁ + Y₁ ≤ X₂ + Y₂ := by
  cases X₁ with
  | bot => rw [bot_add]; exact bot_le
  | coe s₁ => cases Y₁ with
    | bot => rw [add_bot]; exact bot_le
    | coe t₁ => cases X₂ with
      | bot => exact (WithBot.not_coe_le_bot s₁ hX).elim
      | coe _ => cases Y₂ with
        | bot => exact (WithBot.not_coe_le_bot t₁ hY).elim
        | coe _ =>
          rw [coe_le_coe] at hX hY
          exact coe_le_coe.2 ⟨_root_.add_le_add hX.1 hY.1, _root_.add_le_add hX.2 hY.2⟩

/-- Forward range enclosure for Mathlib interval negation `-`. -/
theorem neg_mem_neg {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {X : Interval α} {x : α} (hx : x ∈ X) : -x ∈ -X := by
  cases X with | bot => cases hx | coe s => exact NonemptyInterval.neg_mem_neg s x hx

/-- Inclusion monotonicity of Mathlib interval negation `-`. -/
theorem neg_mono {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {X₁ X₂ : Interval α} (hX : X₁ ≤ X₂) : -X₁ ≤ -X₂ := by
  cases X₁ with
  | bot => rw [neg_bot]; exact bot_le
  | coe s₁ => cases X₂ with
    | bot => exact (WithBot.not_coe_le_bot s₁ hX).elim
    | coe _ =>
      rw [coe_le_coe] at hX
      exact coe_le_coe.2 ⟨_root_.neg_le_neg hX.2, _root_.neg_le_neg hX.1⟩

/-- Forward range enclosure for Mathlib interval subtraction `-`. -/
theorem sub_mem_sub {α : Type*} [PartialOrder α] [AddCommSemigroup α] [Sub α] [OrderedSub α]
    [AddLeftMono α] {X Y : Interval α} {x y : α} (hx : x ∈ X) (hy : y ∈ Y) :
    x - y ∈ X - Y := by
  cases X with | bot => cases hx | coe s => cases Y with
    | bot => cases hy | coe t => exact NonemptyInterval.sub_mem_sub s t hx hy

/-- Inclusion monotonicity of Mathlib interval subtraction `-`. -/
theorem sub_mono {α : Type*} [Preorder α] [AddCommSemigroup α] [Sub α] [OrderedSub α]
    [AddLeftMono α] {X₁ X₂ Y₁ Y₂ : Interval α} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    X₁ - Y₁ ≤ X₂ - Y₂ := by
  cases X₁ with
  | bot => rw [bot_sub]; exact bot_le
  | coe s₁ => cases Y₁ with
    | bot => rw [sub_bot]; exact bot_le
    | coe t₁ => cases X₂ with
      | bot => exact (WithBot.not_coe_le_bot s₁ hX).elim
      | coe _ => cases Y₂ with
        | bot => exact (WithBot.not_coe_le_bot t₁ hY).elim
        | coe _ =>
          rw [coe_le_coe] at hX hY
          exact coe_le_coe.2 ⟨tsub_le_tsub hX.1 hY.2, tsub_le_tsub hX.2 hY.1⟩

/-- Forward real interval multiplication via 4-corner endpoint extrema (`⊥` if either is `⊥`). -/
noncomputable def realMul : Interval ℝ → Interval ℝ → Interval ℝ
  | some s, some t =>
    ofEndpoints
      (min (min (s.fst * t.fst) (s.fst * t.snd)) (min (s.snd * t.fst) (s.snd * t.snd)))
      (max (max (s.fst * t.fst) (s.fst * t.snd)) (max (s.snd * t.fst) (s.snd * t.snd)))
      ((min_le_left _ _).trans ((min_le_left _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _))))
  | _, _ => ⊥

theorem realMul_def (s t : NonemptyInterval ℝ) :
    realMul s t =
      ofEndpoints
        (min (min (s.fst * t.fst) (s.fst * t.snd)) (min (s.snd * t.fst) (s.snd * t.snd)))
        (max (max (s.fst * t.fst) (s.fst * t.snd)) (max (s.snd * t.fst) (s.snd * t.snd)))
        ((min_le_left _ _).trans ((min_le_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _)))) := rfl

@[simp] theorem bot_realMul (Y : Interval ℝ) : realMul ⊥ Y = ⊥ := rfl

@[simp] theorem realMul_bot (X : Interval ℝ) : realMul X ⊥ = ⊥ := by cases X <;> rfl

/-- Closed-form 4-corner endpoint formula for `Interval.realMul` on `ofEndpoints`. -/
theorem realMul_ofEndpoints (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    realMul (ofEndpoints a b hab) (ofEndpoints c d hcd) =
      ofEndpoints (min (min (a * c) (a * d)) (min (b * c) (b * d)))
        (max (max (a * c) (a * d)) (max (b * c) (b * d)))
        ((min_le_left _ _).trans ((min_le_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _)))) := rfl

@[simp] theorem realMul_pure (a b : ℝ) :
    realMul (Interval.pure a) (Interval.pure b) = Interval.pure (a * b) := by
  apply ofEndpoints_eq_pure_iff.2; simp

/-- Multiplying `[a, b]` on the left by `Interval.pure c` with `0 ≤ c` yields `[c * a, c * b]`. -/
theorem realMul_pure_pos_left {c a b : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    realMul (Interval.pure c) (ofEndpoints a b hab) =
      ofEndpoints (c * a) (c * b) (mul_le_mul_of_nonneg_left hab hc) := by
  have hcb : c * a ≤ c * b := mul_le_mul_of_nonneg_left hab hc
  exact ofEndpoints_eq_ofEndpoints_iff.2 ⟨by simp [min_eq_left hcb], by simp [max_eq_right hcb]⟩

private lemma mul_mem_corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hay : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with ha | ha
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ha),
        (mul_le_mul_of_nonneg_left hy.2 ha).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ha),
        (mul_le_mul_of_nonpos_left hy.1 ha).trans (le_max_left _ _)⟩
  have hby : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with hb | hb
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 hb),
        (mul_le_mul_of_nonneg_left hy.2 hb).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 hb),
        (mul_le_mul_of_nonpos_left hy.1 hb).trans (le_max_left _ _)⟩
  rcases le_total 0 y with hy0 | hy0
  · exact ⟨(min_le_left _ _).trans (hay.1.trans (mul_le_mul_of_nonneg_right hx.1 hy0)),
      (mul_le_mul_of_nonneg_right hx.2 hy0).trans (hby.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hby.1.trans (mul_le_mul_of_nonpos_right hx.2 hy0)),
      (mul_le_mul_of_nonpos_right hx.1 hy0).trans (hay.2.trans (le_max_left _ _))⟩

/-- Forward range enclosure for `Interval.realMul`. -/
theorem mem_realMul {X Y : Interval ℝ} {x y : ℝ} (hx : x ∈ X) (hy : y ∈ Y) :
    x * y ∈ realMul X Y := by
  cases X with | bot => cases hx | coe _ => cases Y with | bot => cases hy | coe _ =>
    exact mul_mem_corners hx hy

/-- `Interval.realMul` is monotone in both interval arguments. -/
theorem realMul_mono {X₁ X₂ Y₁ Y₂ : Interval ℝ} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    realMul X₁ Y₁ ≤ realMul X₂ Y₂ := by
  cases X₁ with | bot => exact bot_le | coe s₁ => cases Y₁ with
  | bot => rw [realMul_bot]; exact bot_le
  | coe t₁ =>
    have ha : s₁.fst ∈ X₂ := coe_subset_coe.2 hX ⟨le_rfl, s₁.fst_le_snd⟩
    have hb : s₁.snd ∈ X₂ := coe_subset_coe.2 hX ⟨s₁.fst_le_snd, le_rfl⟩
    have hc : t₁.fst ∈ Y₂ := coe_subset_coe.2 hY ⟨le_rfl, t₁.fst_le_snd⟩
    have hd : t₁.snd ∈ Y₂ := coe_subset_coe.2 hY ⟨t₁.fst_le_snd, le_rfl⟩
    obtain ⟨u, v, huv, hXY₂⟩ :=
      exists_ofEndpoints_of_ne_bot (ne_bot_of_mem_interval (mem_realMul ha hc))
    have h₁₁ : s₁.fst * t₁.fst ∈ ofEndpoints u v huv := hXY₂ ▸ mem_realMul ha hc
    have h₁₂ : s₁.fst * t₁.snd ∈ ofEndpoints u v huv := hXY₂ ▸ mem_realMul ha hd
    have h₂₁ : s₁.snd * t₁.fst ∈ ofEndpoints u v huv := hXY₂ ▸ mem_realMul hb hc
    have h₂₂ : s₁.snd * t₁.snd ∈ ofEndpoints u v huv := hXY₂ ▸ mem_realMul hb hd
    rw [hXY₂]
    exact ofEndpoints_le_ofEndpoints_iff.2
      ⟨le_min (le_min h₁₁.1 h₁₂.1) (le_min h₂₁.1 h₂₂.1),
       max_le (max_le h₁₁.2 h₁₂.2) (max_le h₂₁.2 h₂₂.2)⟩

/-- Exact forward real interval squaring: `[a^2, b^2]` when `0 ≤ a`, `[b^2, a^2]` when `b ≤ 0`,
and `[0, max (a^2) (b^2)]` when `a < 0 < b` (`⊥` on `⊥`). -/
noncomputable def realSq : Interval ℝ → Interval ℝ
  | ⊥ => ⊥
  | some s =>
    if ha : 0 ≤ s.fst then ofEndpoints (s.fst ^ 2) (s.snd ^ 2) (pow_le_pow_left₀ ha s.fst_le_snd 2)
    else if hb : s.snd ≤ 0 then ofEndpoints (s.snd ^ 2) (s.fst ^ 2)
      (by simpa using pow_le_pow_left₀ (neg_nonneg.2 hb) (neg_le_neg s.fst_le_snd) 2)
    else ofEndpoints 0 (max (s.fst ^ 2) (s.snd ^ 2)) (le_max_of_le_left (sq_nonneg s.fst))

theorem realSq_def (s : NonemptyInterval ℝ) :
    realSq s =
      if ha : 0 ≤ s.fst then
        ofEndpoints (s.fst ^ 2) (s.snd ^ 2) (pow_le_pow_left₀ ha s.fst_le_snd 2)
      else if hb : s.snd ≤ 0 then ofEndpoints (s.snd ^ 2) (s.fst ^ 2)
        (by simpa using pow_le_pow_left₀ (neg_nonneg.2 hb) (neg_le_neg s.fst_le_snd) 2)
      else ofEndpoints 0 (max (s.fst ^ 2) (s.snd ^ 2)) (le_max_of_le_left (sq_nonneg s.fst)) := rfl

@[simp] theorem realSq_bot : realSq ⊥ = ⊥ := rfl

/-- Closed-form squaring of `[a, b]` when `0 ≤ a`. -/
theorem realSq_ofEndpoints_of_nonneg {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    realSq (ofEndpoints a b hab) = ofEndpoints (a ^ 2) (b ^ 2) (pow_le_pow_left₀ ha hab 2) := by
  rw [ofEndpoints_def, realSq_def]; exact dite_eq_left ha

/-- Closed-form squaring of `[a, b]` when `b ≤ 0`. -/
theorem realSq_ofEndpoints_of_nonpos {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    realSq (ofEndpoints a b hab) = ofEndpoints (b ^ 2) (a ^ 2) (by nlinarith) := by
  rw [ofEndpoints_def, realSq_def]; split_ifs with ha
  · have hab0 : a = 0 ∧ b = 0 := ⟨le_antisymm (hab.trans hb) ha, le_antisymm hb (ha.trans hab)⟩
    exact ofEndpoints_eq_ofEndpoints_iff.2 ⟨by simp [hab0], by simp [hab0]⟩
  · rfl

/-- Closed-form squaring of `[a, b]` straddling `0` (`a ≤ 0` and `0 ≤ b`). -/
theorem realSq_ofEndpoints_of_le_zero_of_zero_le {a b : ℝ} (hab : a ≤ b) (ha : a ≤ 0)
    (hb : 0 ≤ b) :
    realSq (ofEndpoints a b hab) =
      ofEndpoints 0 (max (a ^ 2) (b ^ 2)) (le_max_of_le_left (sq_nonneg a)) := by
  rw [ofEndpoints_def, realSq_def]; split_ifs with ha' hb'
  · have ha0 : a = 0 := le_antisymm ha ha'
    exact ofEndpoints_eq_ofEndpoints_iff.2 ⟨by simp [ha0], by simp [ha0, sq_nonneg b]⟩
  · have hb0 : b = 0 := le_antisymm hb' hb
    exact ofEndpoints_eq_ofEndpoints_iff.2 ⟨by simp [hb0], by simp [hb0, sq_nonneg a]⟩
  · rfl

@[simp] theorem realSq_pure (a : ℝ) : realSq (Interval.pure a) = Interval.pure (a ^ 2) := by
  rcases le_total 0 a with ha | ha
  · exact (realSq_ofEndpoints_of_nonneg le_rfl ha).trans (ofEndpoints_eq_pure_iff.2 ⟨rfl, rfl⟩)
  · exact (realSq_ofEndpoints_of_nonpos le_rfl ha).trans (ofEndpoints_eq_pure_iff.2 ⟨rfl, rfl⟩)

/-- Forward range enclosure for `Interval.realSq`. -/
theorem mem_realSq {X : Interval ℝ} {x : ℝ} (hx : x ∈ X) : x ^ 2 ∈ realSq X := by
  cases X with | bot => cases hx | coe s =>
    change x ^ 2 ∈ realSq (ofEndpoints s.fst s.snd s.fst_le_snd)
    rcases le_total 0 s.fst with ha | ha
    · rw [realSq_ofEndpoints_of_nonneg s.fst_le_snd ha]
      exact ⟨pow_le_pow_left₀ ha hx.1 2, pow_le_pow_left₀ (ha.trans hx.1) hx.2 2⟩
    · rcases le_total s.snd 0 with hb | hb
      · rw [realSq_ofEndpoints_of_nonpos s.fst_le_snd hb]
        exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
      · rw [realSq_ofEndpoints_of_le_zero_of_zero_le s.fst_le_snd ha hb]
        refine ⟨sq_nonneg x, ?_⟩
        rcases le_total 0 x with hx0 | hx0
        · exact le_max_of_le_right (pow_le_pow_left₀ hx0 hx.2 2)
        · exact le_max_of_le_left (by nlinarith [hx.1])

/-- `Interval.realSq` is monotone with respect to interval inclusion. -/
theorem realSq_mono {X₁ X₂ : Interval ℝ} (hX : X₁ ≤ X₂) : realSq X₁ ≤ realSq X₂ := by
  cases X₁ with | bot => exact bot_le | coe s₁ =>
    have ha : s₁.fst ∈ X₂ := coe_subset_coe.2 hX ⟨le_rfl, s₁.fst_le_snd⟩
    have hb : s₁.snd ∈ X₂ := coe_subset_coe.2 hX ⟨s₁.fst_le_snd, le_rfl⟩
    obtain ⟨u, v, huv, hX₂⟩ :=
      exists_ofEndpoints_of_ne_bot (ne_bot_of_mem_interval (mem_realSq ha))
    have ha2 : s₁.fst ^ 2 ∈ ofEndpoints u v huv := hX₂ ▸ mem_realSq ha
    have hb2 : s₁.snd ^ 2 ∈ ofEndpoints u v huv := hX₂ ▸ mem_realSq hb
    rw [hX₂]; change realSq (ofEndpoints s₁.fst s₁.snd s₁.fst_le_snd) ≤ ofEndpoints u v huv
    rcases le_total 0 s₁.fst with h₀ | h₀
    · rw [realSq_ofEndpoints_of_nonneg s₁.fst_le_snd h₀]
      exact ofEndpoints_le_ofEndpoints_iff.2 ⟨ha2.1, hb2.2⟩
    · rcases le_total s₁.snd 0 with h₁ | h₁
      · rw [realSq_ofEndpoints_of_nonpos s₁.fst_le_snd h₁]
        exact ofEndpoints_le_ofEndpoints_iff.2 ⟨hb2.1, ha2.2⟩
      · rw [realSq_ofEndpoints_of_le_zero_of_zero_le s₁.fst_le_snd h₀ h₁]
        have h0sq : (0 : ℝ) ^ 2 ∈ ofEndpoints u v huv :=
          hX₂ ▸ mem_realSq (coe_subset_coe.2 hX ⟨h₀, h₁⟩)
        exact ofEndpoints_le_ofEndpoints_iff.2 ⟨by simpa using h0sq.1, max_le ha2.2 hb2.2⟩

/-- Forward real interval cubing `cb([a, b]) = [a^3, b^3]` (`⊥` on `⊥`). -/
noncomputable def realCube : Interval ℝ → Interval ℝ
  | ⊥ => ⊥
  | some s =>
    ofEndpoints (s.fst ^ 3) (s.snd ^ 3)
      ((Odd.strictMono_pow (by decide : Odd 3)).monotone s.fst_le_snd)

theorem realCube_def (s : NonemptyInterval ℝ) :
    realCube s =
      ofEndpoints (s.fst ^ 3) (s.snd ^ 3)
        ((Odd.strictMono_pow (by decide : Odd 3)).monotone s.fst_le_snd) := rfl

@[simp] theorem realCube_bot : realCube ⊥ = ⊥ := rfl

@[simp] theorem realCube_ofEndpoints (a b : ℝ) (hab : a ≤ b) :
    realCube (ofEndpoints a b hab) =
      ofEndpoints (a ^ 3) (b ^ 3)
        ((Odd.strictMono_pow (by decide : Odd 3)).monotone hab) := rfl

@[simp] theorem realCube_pure (a : ℝ) : realCube (Interval.pure a) = Interval.pure (a ^ 3) :=
  ofEndpoints_eq_pure_iff.2 ⟨rfl, rfl⟩

/-- Forward range enclosure for `Interval.realCube`. -/
theorem mem_realCube {X : Interval ℝ} {x : ℝ} (hx : x ∈ X) : x ^ 3 ∈ realCube X := by
  cases X with | bot => cases hx | coe _ =>
    exact ⟨(Odd.strictMono_pow (by decide : Odd 3)).monotone hx.1,
      (Odd.strictMono_pow (by decide : Odd 3)).monotone hx.2⟩

/-- `Interval.realCube` is monotone with respect to interval inclusion. -/
theorem realCube_mono {X₁ X₂ : Interval ℝ} (hX : X₁ ≤ X₂) : realCube X₁ ≤ realCube X₂ :=
  lift_mono₁ realCube_bot
    (fun hs ↦ ofEndpoints_le_ofEndpoints_iff.2
      ⟨(Odd.strictMono_pow (by decide : Odd 3)).monotone hs.1,
       (Odd.strictMono_pow (by decide : Odd 3)).monotone hs.2⟩) hX

end Interval

namespace Real

/-- Galois order equivalence `Real.signedCbrt t ≤ u ↔ t ≤ u ^ 3`. -/
theorem signedCbrt_le_iff {t u : ℝ} : signedCbrt t ≤ u ↔ t ≤ u ^ 3 := by
  rw [← (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le, signedCbrt_pow_three]

/-- Galois order equivalence `u ≤ Real.signedCbrt t ↔ u ^ 3 ≤ t`. -/
theorem le_signedCbrt_iff {u t : ℝ} : u ≤ signedCbrt t ↔ u ^ 3 ≤ t := by
  rw [← (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le, signedCbrt_pow_three]

end Real

namespace Optimization

/-! ### Elementary backward projections -/

/-- Backward left-operand projection for addition `u₁ + u₂ ∈ T`: `I₁ ⊓ (T - I₂)`. -/
noncomputable def projAddLeft (T I₁ I₂ : Interval ℝ) : Interval ℝ := I₁ ⊓ (T - I₂)

theorem projAddLeft_def (T I₁ I₂ : Interval ℝ) :
    projAddLeft T I₁ I₂ = I₁ ⊓ (T - I₂) := rfl

@[simp] theorem projAddLeft_bot_left (I₁ I₂ : Interval ℝ) : projAddLeft ⊥ I₁ I₂ = ⊥ := by
  simp [projAddLeft_def]

@[simp] theorem projAddLeft_bot_mid (T I₂ : Interval ℝ) : projAddLeft T ⊥ I₂ = ⊥ := by
  simp [projAddLeft_def]

@[simp] theorem projAddLeft_bot_right (T I₁ : Interval ℝ) : projAddLeft T I₁ ⊥ = ⊥ := by
  simp [projAddLeft_def]

/-- Contractance of `projAddLeft`. -/
theorem projAddLeft_le (T I₁ I₂ : Interval ℝ) : projAddLeft T I₁ I₂ ≤ I₁ := inf_le_left

/-- Soundness of `projAddLeft`: `u₁ ∈ I₁`, `u₂ ∈ I₂`, and `u₁ + u₂ ∈ T` imply
`u₁ ∈ projAddLeft T I₁ I₂`. -/
theorem mem_projAddLeft {T I₁ I₂ : Interval ℝ} {u₁ u₂ : ℝ} (h₁ : u₁ ∈ I₁) (h₂ : u₂ ∈ I₂)
    (ht : u₁ + u₂ ∈ T) : u₁ ∈ projAddLeft T I₁ I₂ := by
  rw [projAddLeft_def, ← SetLike.mem_coe, Interval.coe_inf]
  exact ⟨h₁, by simpa using Interval.sub_mem_sub (α := ℝ) ht h₂⟩

/-- Backward right-operand projection for addition `u₁ + u₂ ∈ T`: `I₂ ⊓ (T - I₁)`. -/
noncomputable def projAddRight (T I₁ I₂ : Interval ℝ) : Interval ℝ := I₂ ⊓ (T - I₁)

theorem projAddRight_def (T I₁ I₂ : Interval ℝ) :
    projAddRight T I₁ I₂ = I₂ ⊓ (T - I₁) := rfl

@[simp] theorem projAddRight_bot_left (I₁ I₂ : Interval ℝ) : projAddRight ⊥ I₁ I₂ = ⊥ := by
  simp [projAddRight_def]

@[simp] theorem projAddRight_bot_mid (T I₂ : Interval ℝ) : projAddRight T ⊥ I₂ = ⊥ := by
  simp [projAddRight_def]

@[simp] theorem projAddRight_bot_right (T I₁ : Interval ℝ) : projAddRight T I₁ ⊥ = ⊥ := by
  simp [projAddRight_def]

/-- Contractance of `projAddRight`. -/
theorem projAddRight_le (T I₁ I₂ : Interval ℝ) : projAddRight T I₁ I₂ ≤ I₂ := inf_le_left

/-- Soundness of `projAddRight`: `u₁ ∈ I₁`, `u₂ ∈ I₂`, and `u₁ + u₂ ∈ T` imply
`u₂ ∈ projAddRight T I₁ I₂`. -/
theorem mem_projAddRight {T I₁ I₂ : Interval ℝ} {u₁ u₂ : ℝ} (h₁ : u₁ ∈ I₁) (h₂ : u₂ ∈ I₂)
    (ht : u₁ + u₂ ∈ T) : u₂ ∈ projAddRight T I₁ I₂ := by
  rw [projAddRight_def, ← SetLike.mem_coe, Interval.coe_inf]
  exact ⟨h₂, by simpa using Interval.sub_mem_sub (α := ℝ) ht h₁⟩

/-- Backward projection for unary negation `-u ∈ T`: `I ⊓ (-T)`. -/
noncomputable def projNeg (T I : Interval ℝ) : Interval ℝ := I ⊓ (-T)

theorem projNeg_def (T I : Interval ℝ) : projNeg T I = I ⊓ (-T) := rfl

@[simp] theorem projNeg_bot_left (I : Interval ℝ) : projNeg ⊥ I = ⊥ := by simp [projNeg_def]

@[simp] theorem projNeg_bot_right (T : Interval ℝ) : projNeg T ⊥ = ⊥ := by simp [projNeg_def]

/-- Contractance of `projNeg`. -/
theorem projNeg_le (T I : Interval ℝ) : projNeg T I ≤ I := inf_le_left

/-- Soundness of `projNeg`: if `u ∈ I` and `-u ∈ T`, then `u ∈ projNeg T I`. -/
theorem mem_projNeg {T I : Interval ℝ} {u : ℝ} (hu : u ∈ I) (ht : -u ∈ T) : u ∈ projNeg T I := by
  rw [projNeg_def, ← SetLike.mem_coe, Interval.coe_inf]
  exact ⟨hu, by simpa using Interval.neg_mem_neg (α := ℝ) ht⟩

/-- Backward left-operand projection for subtraction `u₁ - u₂ ∈ T`: `I₁ ⊓ (T + I₂)`. -/
noncomputable def projSubLeft (T I₁ I₂ : Interval ℝ) : Interval ℝ := I₁ ⊓ (T + I₂)

theorem projSubLeft_def (T I₁ I₂ : Interval ℝ) :
    projSubLeft T I₁ I₂ = I₁ ⊓ (T + I₂) := rfl

@[simp] theorem projSubLeft_bot_left (I₁ I₂ : Interval ℝ) : projSubLeft ⊥ I₁ I₂ = ⊥ := by
  simp [projSubLeft_def]

@[simp] theorem projSubLeft_bot_mid (T I₂ : Interval ℝ) : projSubLeft T ⊥ I₂ = ⊥ := by
  simp [projSubLeft_def]

@[simp] theorem projSubLeft_bot_right (T I₁ : Interval ℝ) : projSubLeft T I₁ ⊥ = ⊥ := by
  simp [projSubLeft_def]

/-- Contractance of `projSubLeft`. -/
theorem projSubLeft_le (T I₁ I₂ : Interval ℝ) : projSubLeft T I₁ I₂ ≤ I₁ := inf_le_left

/-- Soundness of `projSubLeft`: `u₁ ∈ I₁`, `u₂ ∈ I₂`, and `u₁ - u₂ ∈ T` imply
`u₁ ∈ projSubLeft T I₁ I₂`. -/
theorem mem_projSubLeft {T I₁ I₂ : Interval ℝ} {u₁ u₂ : ℝ} (h₁ : u₁ ∈ I₁) (h₂ : u₂ ∈ I₂)
    (ht : u₁ - u₂ ∈ T) : u₁ ∈ projSubLeft T I₁ I₂ := by
  rw [projSubLeft_def, ← SetLike.mem_coe, Interval.coe_inf]
  exact ⟨h₁, by simpa using Interval.add_mem_add (α := ℝ) ht h₂⟩

/-- Backward right-operand projection for subtraction `u₁ - u₂ ∈ T`: `I₂ ⊓ (I₁ - T)`. -/
noncomputable def projSubRight (T I₁ I₂ : Interval ℝ) : Interval ℝ := I₂ ⊓ (I₁ - T)

theorem projSubRight_def (T I₁ I₂ : Interval ℝ) :
    projSubRight T I₁ I₂ = I₂ ⊓ (I₁ - T) := rfl

@[simp] theorem projSubRight_bot_left (I₁ I₂ : Interval ℝ) : projSubRight ⊥ I₁ I₂ = ⊥ := by
  simp [projSubRight_def]

@[simp] theorem projSubRight_bot_mid (T I₂ : Interval ℝ) : projSubRight T ⊥ I₂ = ⊥ := by
  simp [projSubRight_def]

@[simp] theorem projSubRight_bot_right (T I₁ : Interval ℝ) : projSubRight T I₁ ⊥ = ⊥ := by
  simp [projSubRight_def]

/-- Contractance of `projSubRight`. -/
theorem projSubRight_le (T I₁ I₂ : Interval ℝ) : projSubRight T I₁ I₂ ≤ I₂ := inf_le_left

/-- Soundness of `projSubRight`: `u₁ ∈ I₁`, `u₂ ∈ I₂`, and `u₁ - u₂ ∈ T` imply
`u₂ ∈ projSubRight T I₁ I₂`. -/
theorem mem_projSubRight {T I₁ I₂ : Interval ℝ} {u₁ u₂ : ℝ} (h₁ : u₁ ∈ I₁) (h₂ : u₂ ∈ I₂)
    (ht : u₁ - u₂ ∈ T) : u₂ ∈ projSubRight T I₁ I₂ := by
  rw [projSubRight_def, ← SetLike.mem_coe, Interval.coe_inf]
  exact ⟨h₂, by simpa using Interval.sub_mem_sub (α := ℝ) h₁ ht⟩

/-- Backward right-operand projection for multiplication `u₁ * u₂ ∈ T`: returns `⊥` if any operand
is `⊥`, intersects `I₂` with the 4-corner quotient interval of `T / I₁` when `0 ∉ I₁`
(`0 < a₁ ∨ b₁ < 0`), and keeps `I₂` when `0 ∈ I₁`. -/
noncomputable def projMulRight : Interval ℝ → Interval ℝ → Interval ℝ → Interval ℝ
  | some st, some s₁, some s₂ =>
    if 0 < s₁.fst ∨ s₁.snd < 0 then
      let q₁ := st.fst / s₁.fst; let q₂ := st.fst / s₁.snd
      let q₃ := st.snd / s₁.fst; let q₄ := st.snd / s₁.snd
      (s₂ : Interval ℝ) ⊓ Interval.ofEndpoints
        (min (min q₁ q₂) (min q₃ q₄)) (max (max q₁ q₂) (max q₃ q₄))
        ((min_le_left _ _).trans ((min_le_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _))))
    else s₂
  | _, _, _ => ⊥

theorem projMulRight_def (st s₁ s₂ : NonemptyInterval ℝ) :
    projMulRight st s₁ s₂ =
      if 0 < s₁.fst ∨ s₁.snd < 0 then
        let q₁ := st.fst / s₁.fst; let q₂ := st.fst / s₁.snd
        let q₃ := st.snd / s₁.fst; let q₄ := st.snd / s₁.snd
        (s₂ : Interval ℝ) ⊓ Interval.ofEndpoints
          (min (min q₁ q₂) (min q₃ q₄)) (max (max q₁ q₂) (max q₃ q₄))
          ((min_le_left _ _).trans ((min_le_left _ _).trans
            ((le_max_left _ _).trans (le_max_left _ _))))
      else s₂ := rfl

@[simp] theorem projMulRight_bot_left (I₁ I₂ : Interval ℝ) : projMulRight ⊥ I₁ I₂ = ⊥ := rfl

@[simp] theorem projMulRight_bot_mid (T I₂ : Interval ℝ) : projMulRight T ⊥ I₂ = ⊥ := by
  cases T <;> rfl

@[simp] theorem projMulRight_bot_right (T I₁ : Interval ℝ) : projMulRight T I₁ ⊥ = ⊥ := by
  cases T <;> cases I₁ <;> rfl

/-- Closed-form division projection when `I₁ = Interval.pure c` with `0 < c`. -/
theorem projMulRight_pure_pos {c t₁ t₂ : ℝ} (hc : 0 < c) (ht : t₁ ≤ t₂) (I₂ : Interval ℝ) :
    projMulRight (Interval.ofEndpoints t₁ t₂ ht) (Interval.pure c) I₂ =
      I₂ ⊓ Interval.ofEndpoints (t₁ / c) (t₂ / c) (div_le_div_of_nonneg_right ht hc.le) := by
  cases I₂ with | bot => simp | coe s₂ =>
    change projMulRight (⟨⟨t₁, t₂⟩, ht⟩ : NonemptyInterval ℝ) (NonemptyInterval.pure c) s₂ = _
    rw [projMulRight_def, ite_eq_left (Or.inl hc : 0 < (NonemptyInterval.pure c).fst ∨ _)]
    have hdiv : t₁ / c ≤ t₂ / c := div_le_div_of_nonneg_right ht hc.le
    refine congr_arg ((s₂ : Interval ℝ) ⊓ ·) (Interval.ofEndpoints_eq_ofEndpoints_iff.2
      ⟨by simp [NonemptyInterval.pure, min_eq_left hdiv],
       by simp [NonemptyInterval.pure, max_eq_right hdiv]⟩)

/-- Contractance of `projMulRight`. -/
theorem projMulRight_le (T I₁ I₂ : Interval ℝ) : projMulRight T I₁ I₂ ≤ I₂ := by
  cases T with | bot => exact bot_le | coe st => cases I₁ with
  | bot => exact bot_le | coe s₁ => cases I₂ with | bot => exact bot_le | coe s₂ =>
    rw [projMulRight_def]; split_ifs
    · exact inf_le_left
    · exact le_rfl

/-- Soundness of `projMulRight`: `u₁ ∈ I₁`, `u₂ ∈ I₂`, and `u₁ * u₂ ∈ T` imply
`u₂ ∈ projMulRight T I₁ I₂`. -/
theorem mem_projMulRight {T I₁ I₂ : Interval ℝ} {u₁ u₂ : ℝ} (h₁ : u₁ ∈ I₁) (h₂ : u₂ ∈ I₂)
    (ht : u₁ * u₂ ∈ T) : u₂ ∈ projMulRight T I₁ I₂ := by
  cases T with | bot => cases ht | coe st => cases I₁ with
  | bot => cases h₁ | coe s₁ => cases I₂ with | bot => cases h₂ | coe s₂ =>
    rw [projMulRight_def]; split_ifs with h0
    · have hu₁_ne : u₁ ≠ 0 ∧ s₁.snd⁻¹ ≤ u₁⁻¹ ∧ u₁⁻¹ ≤ s₁.fst⁻¹ := by
        rcases h0 with ha | hb
        · have hupos : 0 < u₁ := ha.trans_le h₁.1
          exact ⟨hupos.ne', inv_anti₀ hupos h₁.2, inv_anti₀ ha h₁.1⟩
        · have huneg : u₁ < 0 := h₁.2.trans_lt hb
          have hinv1 : (-u₁)⁻¹ ≤ (-s₁.snd)⁻¹ := inv_anti₀ (neg_pos.2 hb) (neg_le_neg h₁.2)
          have hinv2 : (-s₁.fst)⁻¹ ≤ (-u₁)⁻¹ := inv_anti₀ (neg_pos.2 huneg) (neg_le_neg h₁.1)
          rw [inv_neg, inv_neg, neg_le_neg_iff] at hinv1 hinv2
          exact ⟨huneg.ne, hinv1, hinv2⟩
      have hprod := Interval.mem_realMul
        (show u₁ * u₂ ∈ Interval.ofEndpoints st.fst st.snd st.fst_le_snd from ht)
        (show u₁⁻¹ ∈ Interval.ofEndpoints s₁.snd⁻¹ s₁.fst⁻¹
          (hu₁_ne.2.1.trans hu₁_ne.2.2) from hu₁_ne.2)
      have hq : u₂ = (u₁ * u₂) * u₁⁻¹ := by field_simp [hu₁_ne.1]
      rw [← SetLike.mem_coe, Interval.coe_inf]; refine ⟨h₂, ?_⟩
      rw [hq, Interval.coe_ofEndpoints, Set.mem_Icc]
      rw [Interval.realMul_ofEndpoints, Interval.mem_ofEndpoints_iff] at hprod
      simpa only [div_eq_mul_inv, min_comm (st.fst * s₁.fst⁻¹), min_comm (st.snd * s₁.fst⁻¹),
        max_comm (st.fst * s₁.fst⁻¹), max_comm (st.snd * s₁.fst⁻¹)] using hprod
    · exact h₂

/-- Backward left-operand projection for multiplication `u₁ * u₂ ∈ T`. -/
noncomputable def projMulLeft (T I₁ I₂ : Interval ℝ) : Interval ℝ := projMulRight T I₂ I₁

theorem projMulLeft_def (T I₁ I₂ : Interval ℝ) : projMulLeft T I₁ I₂ = projMulRight T I₂ I₁ := rfl

@[simp] theorem projMulLeft_bot_left (I₁ I₂ : Interval ℝ) : projMulLeft ⊥ I₁ I₂ = ⊥ := rfl

@[simp] theorem projMulLeft_bot_mid (T I₂ : Interval ℝ) : projMulLeft T ⊥ I₂ = ⊥ := by
  simp [projMulLeft_def]

@[simp] theorem projMulLeft_bot_right (T I₁ : Interval ℝ) : projMulLeft T I₁ ⊥ = ⊥ := by
  simp [projMulLeft_def]

/-- Contractance of `projMulLeft`. -/
theorem projMulLeft_le (T I₁ I₂ : Interval ℝ) : projMulLeft T I₁ I₂ ≤ I₁ :=
  projMulRight_le T I₂ I₁

/-- Soundness of `projMulLeft`: `u₁ ∈ I₁`, `u₂ ∈ I₂`, and `u₁ * u₂ ∈ T` imply
`u₁ ∈ projMulLeft T I₁ I₂`. -/
theorem mem_projMulLeft {T I₁ I₂ : Interval ℝ} {u₁ u₂ : ℝ} (h₁ : u₁ ∈ I₁) (h₂ : u₂ ∈ I₂)
    (ht : u₁ * u₂ ∈ T) : u₁ ∈ projMulLeft T I₁ I₂ :=
  mem_projMulRight h₂ h₁ (mul_comm u₁ u₂ ▸ ht)

/-- Dual-sign backward projection for squaring `u ^ 2 ∈ T`: returns `⊥` when `T = ⊥` or `t₂ < 0`,
and otherwise joins the negative and positive square-root branches intersected with `I`. -/
noncomputable def projSq : Interval ℝ → Interval ℝ → Interval ℝ
  | ⊥, _ => ⊥
  | some st, I =>
    if hneg : st.snd < 0 then ⊥
    else
      have hle : Real.sqrt (max 0 st.fst) ≤ Real.sqrt st.snd :=
        Real.sqrt_le_sqrt (max_le (not_lt.1 hneg) st.fst_le_snd)
      (I ⊓ Interval.ofEndpoints (-Real.sqrt st.snd) (-Real.sqrt (max 0 st.fst)) (neg_le_neg hle)) ⊔
        (I ⊓ Interval.ofEndpoints (Real.sqrt (max 0 st.fst)) (Real.sqrt st.snd) hle)

theorem projSq_def (st : NonemptyInterval ℝ) (I : Interval ℝ) :
    projSq st I =
      if hneg : st.snd < 0 then ⊥
      else
        have hle : Real.sqrt (max 0 st.fst) ≤ Real.sqrt st.snd :=
          Real.sqrt_le_sqrt (max_le (not_lt.1 hneg) st.fst_le_snd)
        (I ⊓ Interval.ofEndpoints (-Real.sqrt st.snd) (-Real.sqrt (max 0 st.fst))
            (neg_le_neg hle)) ⊔
          (I ⊓ Interval.ofEndpoints (Real.sqrt (max 0 st.fst)) (Real.sqrt st.snd) hle) := rfl

@[simp] theorem projSq_bot_left (I : Interval ℝ) : projSq ⊥ I = ⊥ := rfl

@[simp] theorem projSq_bot_right (T : Interval ℝ) : projSq T ⊥ = ⊥ := by
  cases T with | bot => rfl | coe st => rw [projSq_def]; split_ifs <;> simp

/-- Closed-form dual-sign formula for `projSq` on `[t₁, t₂]` with `0 ≤ t₂`. -/
theorem projSq_ofEndpoints_of_nonneg {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (ht₂ : 0 ≤ t₂) (I : Interval ℝ) :
    projSq (Interval.ofEndpoints t₁ t₂ ht) I =
      (I ⊓ Interval.ofEndpoints (-Real.sqrt t₂) (-Real.sqrt (max 0 t₁))
          (neg_le_neg (Real.sqrt_le_sqrt (max_le ht₂ ht)))) ⊔
        (I ⊓ Interval.ofEndpoints (Real.sqrt (max 0 t₁)) (Real.sqrt t₂)
          (Real.sqrt_le_sqrt (max_le ht₂ ht))) := by
  rw [Interval.ofEndpoints_def, projSq_def]; exact dite_eq_right (not_lt_of_ge ht₂)

/-- `projSq` prunes to `⊥` whenever the target upper bound `t₂` is negative. -/
theorem projSq_ofEndpoints_of_neg {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (ht₂ : t₂ < 0) (I : Interval ℝ) :
    projSq (Interval.ofEndpoints t₁ t₂ ht) I = ⊥ := by
  rw [Interval.ofEndpoints_def, projSq_def]; exact dite_eq_left ht₂

/-- Contractance of `projSq`. -/
theorem projSq_le (T I : Interval ℝ) : projSq T I ≤ I := by
  cases T with | bot => exact bot_le | coe st =>
    rw [projSq_def]; split_ifs
    · exact bot_le
    · exact sup_le inf_le_left inf_le_left

/-- Soundness of `projSq`: if `u ∈ I` and `u ^ 2 ∈ T`, then `u ∈ projSq T I`. -/
theorem mem_projSq {T I : Interval ℝ} {u : ℝ} (hu : u ∈ I) (ht : u ^ 2 ∈ T) :
    u ∈ projSq T I := by
  cases T with | bot => cases ht | coe st =>
    have ht₂ : 0 ≤ st.snd := (sq_nonneg u).trans ht.2
    change u ∈ projSq (Interval.ofEndpoints st.fst st.snd st.fst_le_snd) I
    rw [projSq_ofEndpoints_of_nonneg st.fst_le_snd ht₂]
    have hlo : Real.sqrt (max 0 st.fst) ≤ |u| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (max_le (sq_nonneg u) ht.1)
    have hhi : |u| ≤ Real.sqrt st.snd := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ht.2
    rcases le_total 0 u with hu0 | hu0
    · apply Interval.coe_subset_coe.2 le_sup_right
      rw [Interval.coe_inf]; rw [abs_of_nonneg hu0] at hlo hhi; exact ⟨hu, hlo, hhi⟩
    · apply Interval.coe_subset_coe.2 le_sup_left
      rw [Interval.coe_inf]; rw [abs_of_nonpos hu0] at hlo hhi
      exact ⟨hu, neg_le.2 hhi, le_neg.2 hlo⟩

/-- Backward projection for cubing `u ^ 3 ∈ T` via `Real.signedCbrt`. -/
noncomputable def projCube : Interval ℝ → Interval ℝ → Interval ℝ
  | ⊥, _ => ⊥
  | some st, I =>
    I ⊓ Interval.ofEndpoints (Real.signedCbrt st.fst) (Real.signedCbrt st.snd)
      (Real.strictMono_signedCbrt.monotone st.fst_le_snd)

theorem projCube_def (st : NonemptyInterval ℝ) (I : Interval ℝ) :
    projCube st I =
      I ⊓ Interval.ofEndpoints (Real.signedCbrt st.fst) (Real.signedCbrt st.snd)
        (Real.strictMono_signedCbrt.monotone st.fst_le_snd) := rfl

@[simp] theorem projCube_bot_left (I : Interval ℝ) : projCube ⊥ I = ⊥ := rfl

@[simp] theorem projCube_ofEndpoints (t₁ t₂ : ℝ) (ht : t₁ ≤ t₂) (I : Interval ℝ) :
    projCube (Interval.ofEndpoints t₁ t₂ ht) I =
      I ⊓ Interval.ofEndpoints (Real.signedCbrt t₁) (Real.signedCbrt t₂)
        (Real.strictMono_signedCbrt.monotone ht) := rfl

@[simp] theorem projCube_bot_right (T : Interval ℝ) : projCube T ⊥ = ⊥ := by
  cases T with | bot => rfl | coe _ => exact bot_inf_eq _

/-- Contractance of `projCube`. -/
theorem projCube_le (T I : Interval ℝ) : projCube T I ≤ I := by
  cases T with | bot => exact bot_le | coe _ => exact inf_le_left

/-- Soundness of `projCube`: if `u ∈ I` and `u ^ 3 ∈ T`, then `u ∈ projCube T I`. -/
theorem mem_projCube {T I : Interval ℝ} {u : ℝ} (hu : u ∈ I) (ht : u ^ 3 ∈ T) :
    u ∈ projCube T I := by
  cases T with | bot => cases ht | coe st =>
    change u ∈ projCube (Interval.ofEndpoints st.fst st.snd st.fst_le_snd) I
    rw [projCube_ofEndpoints, ← SetLike.mem_coe, Interval.coe_inf]
    exact ⟨hu, Real.signedCbrt_le_iff.2 ht.1, Real.le_signedCbrt_iff.2 ht.2⟩

/-- Upper-bound projection tightening `[a, b]` to `[a, min b ub]` when `a ≤ ub`, else `⊥`. -/
noncomputable def projLe (ub : ℝ) : Interval ℝ → Interval ℝ
  | ⊥ => ⊥
  | some s =>
    if h : s.fst ≤ ub then Interval.ofEndpoints s.fst (min s.snd ub) (le_min s.fst_le_snd h) else ⊥

theorem projLe_def (ub : ℝ) (s : NonemptyInterval ℝ) :
    projLe ub s =
      if h : s.fst ≤ ub then Interval.ofEndpoints s.fst (min s.snd ub) (le_min s.fst_le_snd h)
      else ⊥ := rfl

@[simp] theorem projLe_bot (ub : ℝ) : projLe ub ⊥ = ⊥ := rfl

/-- Closed-form upper-bound tightening of `[a, b]` when `a ≤ ub`. -/
theorem projLe_ofEndpoints_of_le {a b ub : ℝ} (hab : a ≤ b) (hub : a ≤ ub) :
    projLe ub (Interval.ofEndpoints a b hab) =
      Interval.ofEndpoints a (min b ub) (le_min hab hub) := by
  rw [Interval.ofEndpoints_def, projLe_def]; exact dite_eq_left hub

/-- `projLe` prunes `[a, b]` to `⊥` when `ub < a`. -/
theorem projLe_ofEndpoints_of_lt {a b ub : ℝ} (hab : a ≤ b) (hub : ub < a) :
    projLe ub (Interval.ofEndpoints a b hab) = ⊥ := by
  rw [Interval.ofEndpoints_def, projLe_def]; exact dite_eq_right hub.not_ge

/-- Contractance of `projLe`. -/
theorem projLe_le (ub : ℝ) (I : Interval ℝ) : projLe ub I ≤ I := by
  cases I with | bot => exact bot_le | coe s =>
    rw [projLe_def]; split_ifs
    · exact Interval.ofEndpoints_le_ofEndpoints_iff.2 ⟨le_rfl, min_le_left _ _⟩
    · exact bot_le

/-- Soundness of `projLe`: if `u ∈ I` and `u ≤ ub`, then `u ∈ projLe ub I`. -/
theorem mem_projLe {ub u : ℝ} {I : Interval ℝ} (hu : u ∈ I) (hle : u ≤ ub) :
    u ∈ projLe ub I := by
  cases I with | bot => cases hu | coe s =>
    change u ∈ projLe ub (Interval.ofEndpoints s.fst s.snd s.fst_le_snd)
    rw [projLe_ofEndpoints_of_le s.fst_le_snd (hu.1.trans hle)]
    exact ⟨hu.1, le_min hu.2 hle⟩

/-- Two-sided bound projection intersecting `I` with `[lo, hi]` when `lo ≤ hi`, else `⊥`. -/
noncomputable def projIcc (lo hi : ℝ) (I : Interval ℝ) : Interval ℝ :=
  if h : lo ≤ hi then I ⊓ Interval.ofEndpoints lo hi h else ⊥

theorem projIcc_def (lo hi : ℝ) (I : Interval ℝ) :
    projIcc lo hi I = if h : lo ≤ hi then I ⊓ Interval.ofEndpoints lo hi h else ⊥ := rfl

@[simp] theorem projIcc_bot (lo hi : ℝ) : projIcc lo hi ⊥ = ⊥ := by
  rw [projIcc_def]; split_ifs <;> simp

/-- Closed-form evaluation of `projIcc` when `lo ≤ hi`. -/
theorem projIcc_of_le {lo hi : ℝ} (h : lo ≤ hi) (I : Interval ℝ) :
    projIcc lo hi I = I ⊓ Interval.ofEndpoints lo hi h :=
  dite_eq_left h

/-- `projIcc` returns `⊥` when `hi < lo`. -/
theorem projIcc_of_lt {lo hi : ℝ} (h : hi < lo) (I : Interval ℝ) : projIcc lo hi I = ⊥ :=
  dite_eq_right h.not_ge

/-- Contractance of `projIcc`. -/
theorem projIcc_le (lo hi : ℝ) (I : Interval ℝ) : projIcc lo hi I ≤ I := by
  rw [projIcc_def]; split_ifs
  · exact inf_le_left
  · exact bot_le

/-- Soundness of `projIcc`: if `u ∈ I` and `lo ≤ u ≤ hi`, then `u ∈ projIcc lo hi I`. -/
theorem mem_projIcc {lo hi u : ℝ} {I : Interval ℝ} (hu : u ∈ I) (hlo : lo ≤ u) (hhi : u ≤ hi) :
    u ∈ projIcc lo hi I := by
  rw [projIcc_of_le (hlo.trans hhi), ← SetLike.mem_coe, Interval.coe_inf]
  exact ⟨hu, hlo, hhi⟩

end Optimization
