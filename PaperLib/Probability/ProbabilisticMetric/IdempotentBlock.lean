module

public import PaperLib.Probability.ProbabilisticMetric.TConormDuality

/-!
# Iterated Powers, Idempotent Enclosures, and Ordinal-Sum Splitting

This module develops iterated powers `x^{(n)}_L` and `x^{(n)}_T` of triangular conorms on
`ℝ≥0∞` and triangular norms on `unitInterval` together with their exponential–logarithmic duality,
idempotent elements `E(S)` and closedness of `E(S)` for jointly continuous operations, lower and
upper idempotent enclosures `a_x` and `b_x` on `ℝ≥0∞` and `unitInterval`, ordinal-sum splitting
`L(u, v) = max u v` across idempotents, and restrictions `tconormRestrict` and `tnormRestrict` onto
idempotent intervals `[a, b]`.

## Main declarations

* `ProbabilityTheory.tconormIter`, `ProbabilityTheory.tnormIter`,
  `ProbabilityTheory.negLogUnit_tnormIter`, `ProbabilityTheory.expNegUnit_tconormIter`:
  iterated powers and duality.
* `ProbabilityTheory.IsIdempotentElem`, `ProbabilityTheory.idempotentSet`,
  `ProbabilityTheory.isClosed_idempotentSet`: idempotents and closedness.
* `ProbabilityTheory.lowerIdempotent`, `ProbabilityTheory.upperIdempotent`,
  `ProbabilityTheory.tnormLowerIdempotent`, `ProbabilityTheory.tnormUpperIdempotent`: idempotent
  enclosures in `ℝ≥0∞` and `unitInterval`.
* `ProbabilityTheory.IsTConorm.eq_max_of_le_idempotent_le`,
  `ProbabilityTheory.IsTConorm.exists_idempotent_between_or_mem_Ioo`,
  `ProbabilityTheory.IsTConorm.eq_max_of_not_same_interval`,
  `ProbabilityTheory.tconormRestrict`, `ProbabilityTheory.tnormRestrict`: ordinal-sum splitting
  and restrictions onto `Set.Icc a b`.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter OrderDual Set Topology
open scoped unitInterval ENNReal

namespace ProbabilityTheory

/-! ### 1. Iterated Powers under T-Conorms and T-Norms -/

/-- The `n`-th iterated power `x^{(n)}_L` of `x : ℝ≥0∞` under a binary operation `L`. -/
def tconormIter (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : ℕ → ℝ≥0∞ → ℝ≥0∞
  | 0, _ => 0
  | n + 1, x => L (tconormIter L n x) x

@[simp, grind =]
theorem tconormIter_zero (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) :
    tconormIter L 0 x = 0 := by rw [tconormIter]

@[simp, grind =]
theorem tconormIter_succ (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (n : ℕ) (x : ℝ≥0∞) :
    tconormIter L (n + 1) x = L (tconormIter L n x) x := by rw [tconormIter]

/-- First iterated power `x^{(1)}_L = x` for a t-conorm. -/
theorem tconormIter_one {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (x : ℝ≥0∞) :
    tconormIter L 1 x = x := by rw [tconormIter_succ, tconormIter_zero, hL.zero_left]

/-- Every iterated power of `0` under a t-conorm equals `0`. -/
theorem tconormIter_zero_arg {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (n : ℕ) :
    tconormIter L n 0 = 0 := by
  induction n with | zero => simp | succ _ ih => rw [tconormIter_succ, ih, hL.zero_left]

/-- For a t-conorm, every positive iterated power of `⊤` equals `⊤`. -/
theorem tconormIter_top {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) {n : ℕ} (hn : n ≠ 0) :
    tconormIter L n ⊤ = ⊤ := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; rw [tconormIter_succ, hL.top_right]

/-- Iterated powers under a t-conorm satisfy `x^{(m+n)}_L = L(x^{(m)}_L, x^{(n)}_L)`. -/
theorem tconormIter_add {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (m n : ℕ) (x : ℝ≥0∞) :
    tconormIter L (m + n) x = L (tconormIter L m x) (tconormIter L n x) := by
  induction n with
  | zero => simp [hL.zero_right]
  | succ _ ih => rw [← add_assoc, tconormIter_succ, ih, hL.assoc, tconormIter_succ]

/-- Successor identity with `x` on the left: `x^{(n+1)}_L = L(x, x^{(n)}_L)`. -/
theorem tconormIter_succ_left {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (n : ℕ) (x : ℝ≥0∞) :
    tconormIter L (n + 1) x = L x (tconormIter L n x) := by rw [tconormIter_succ, hL.comm]

/-- Multiplicative law `x^{(m * n)}_L = (x^{(n)}_L)^{(m)}_L` for iterated t-conorm powers. -/
theorem tconormIter_mul {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (m n : ℕ) (x : ℝ≥0∞) :
    tconormIter L (m * n) x = tconormIter L m (tconormIter L n x) := by
  induction m with | zero => simp | succ _ ih =>
    rw [Nat.succ_mul, tconormIter_add hL, ih, tconormIter_succ]

/-- Iterated powers under a t-conorm are monotone nondecreasing in the iteration index. -/
theorem tconormIter_mono_left {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    {m n : ℕ} (hmn : m ≤ n) (x : ℝ≥0∞) : tconormIter L m x ≤ tconormIter L n x := by
  induction hmn with | refl => exact le_rfl | step _ ih => exact ih.trans (hL.le_left _ x)

/-- Iterated powers under a t-conorm are monotone nondecreasing in the base argument. -/
theorem tconormIter_mono_right {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (n : ℕ) {x y : ℝ≥0∞} (hxy : x ≤ y) : tconormIter L n x ≤ tconormIter L n y := by
  induction n with | zero => simp | succ _ ih => exact hL.mono ih hxy

/-- Joint continuity of `L` implies continuity of `x ↦ tconormIter L n x` for every `n`. -/
@[continuity, fun_prop]
theorem continuous_tconormIter {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hc : Continuous (Function.uncurry L)) (n : ℕ) : Continuous (tconormIter L n) := by
  induction n with
  | zero =>
    rw [show tconormIter L 0 = fun _ ↦ 0 from funext (tconormIter_zero L)]
    exact continuous_const
  | succ _ ih => exact hc.comp (ih.prodMk continuous_id)

/-- The `n`-th iterated power of `x : I` under a binary operation `T : I → I → I`. -/
def tnormIter (T : I → I → I) : ℕ → I → I
  | 0, _ => 1
  | n + 1, x => T (tnormIter T n x) x

@[simp, grind =]
theorem tnormIter_zero (T : I → I → I) (x : I) :
    tnormIter T 0 x = 1 := by rw [tnormIter]

@[simp, grind =]
theorem tnormIter_succ (T : I → I → I) (n : ℕ) (x : I) :
    tnormIter T (n + 1) x = T (tnormIter T n x) x := by rw [tnormIter]

/-- First iterated power `x^{(1)}_T = x` for a t-norm. -/
theorem tnormIter_one {T : I → I → I} (hT : IsTNorm T) (x : I) :
    tnormIter T 1 x = x := by rw [tnormIter_succ, tnormIter_zero, hT.toIsTNormPreOp.one_mul]

/-- Iterated powers under a t-norm satisfy `T(x^{(m)}, x^{(n)}) = x^{(m+n)}`. -/
theorem tnormIter_add {T : I → I → I} (hT : IsTNorm T) (m n : ℕ) (x : I) :
    tnormIter T (m + n) x = T (tnormIter T m x) (tnormIter T n x) := by
  induction n with
  | zero => simp [hT.toIsTNormPreOp.mul_one]
  | succ _ ih => rw [← add_assoc, tnormIter_succ, ih, hT.assoc, tnormIter_succ]

/-- Iterated powers under a t-norm are antitone in the iteration index. -/
theorem tnormIter_anti_left {T : I → I → I} (hT : IsTNorm T) {m n : ℕ} (hmn : m ≤ n) (x : I) :
    tnormIter T n x ≤ tnormIter T m x := by
  induction hmn with | refl => exact le_rfl | step _ ih =>
    exact (hT.toIsTNormPreOp.le_left _ x).trans ih

/-- Iterated powers under a t-norm are monotone nondecreasing in the base argument. -/
theorem tnormIter_mono_right {T : I → I → I} (hT : IsTNorm T) (n : ℕ) {x y : I} (hxy : x ≤ y) :
    tnormIter T n x ≤ tnormIter T n y := by
  induction n with | zero => simp | succ _ ih => exact hT.toIsTNormPreOp.mono ih hxy

/-- Exponential–logarithmic duality intertwines iterated t-norm and t-conorm powers. -/
@[simp, grind =]
theorem negLogUnit_tnormIter (T : I → I → I) (n : ℕ) (x : I) :
    negLogUnit (tnormIter T n x) = tconormIter (tnormDual T) n (negLogUnit x) := by
  induction n with | zero => simp | succ _ ih =>
    rw [tnormIter_succ, tconormIter_succ, tnormDual_def, ← ih, expNegUnit_negLogUnit,
      expNegUnit_negLogUnit]

/-- Exponential–logarithmic duality sends iterated t-conorm powers to iterated t-norm powers. -/
@[simp, grind =]
theorem expNegUnit_tconormIter (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (n : ℕ) (x : ℝ≥0∞) :
    expNegUnit (tconormIter L n x) = tnormIter (tconormDual L) n (expNegUnit x) := by
  have h := negLogUnit_tnormIter (tconormDual L) n (expNegUnit x)
  rw [tnormDual_tconormDual, negLogUnit_expNegUnit] at h
  exact (congrArg expNegUnit h.symm).trans (expNegUnit_negLogUnit _)

/-! ### 2. Idempotents, Enclosures, and Ordinal-Sum Splitting -/

/-- An element `x` is **idempotent** for a binary operation `S` if `S x x = x`. -/
def IsIdempotentElem {α : Type*} (S : α → α → α) (x : α) : Prop := S x x = x

@[simp, grind =]
theorem isIdempotentElem_iff {α : Type*} {S : α → α → α} {x : α} :
    IsIdempotentElem S x ↔ S x x = x := Iff.rfl

/-- The set `E(S) = {x | S x x = x}` of all idempotent elements of a binary operation `S`. -/
def idempotentSet {α : Type*} (S : α → α → α) : Set α := {x | IsIdempotentElem S x}

@[simp, grind =]
theorem mem_idempotentSet_iff {α : Type*} {S : α → α → α} {x : α} :
    x ∈ idempotentSet S ↔ IsIdempotentElem S x := Iff.rfl

theorem IsTNorm.zero_mem_idempotentSet {T : I → I → I} (hT : IsTNorm T) :
    (0 : I) ∈ idempotentSet T := hT.toIsTNormPreOp.zero_mul 0

theorem IsTNorm.one_mem_idempotentSet {T : I → I → I} (hT : IsTNorm T) :
    (1 : I) ∈ idempotentSet T := hT.toIsTNormPreOp.one_mul 1

theorem IsTConorm.zero_mem_idempotentSet {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) :
    (0 : ℝ≥0∞) ∈ idempotentSet L := hL.zero_left 0

theorem IsTConorm.top_mem_idempotentSet {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) :
    (⊤ : ℝ≥0∞) ∈ idempotentSet L := hL.top_left ⊤

/-- `negLogUnit` maps idempotents of `T` to idempotents of `tnormDual T`. -/
theorem negLogUnit_mem_idempotentSet_tnormDual_iff {T : I → I → I} {x : I} :
    negLogUnit x ∈ idempotentSet (tnormDual T) ↔ x ∈ idempotentSet T := by
  simp only [mem_idempotentSet_iff, isIdempotentElem_iff, tnormDual_def, expNegUnit_negLogUnit]
  exact ⟨fun h ↦ by simpa using congrArg expNegUnit h, fun h ↦ congrArg negLogUnit h⟩

/-- `expNegUnit` maps idempotents of `L` to idempotents of `tconormDual L`. -/
theorem expNegUnit_mem_idempotentSet_tconormDual_iff
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} {x : ℝ≥0∞} :
    expNegUnit x ∈ idempotentSet (tconormDual L) ↔ x ∈ idempotentSet L := by
  have h := negLogUnit_mem_idempotentSet_tnormDual_iff (T := tconormDual L) (x := expNegUnit x)
  simpa [tnormDual_tconormDual, negLogUnit_expNegUnit] using h.symm

/-- Every positive iterated power of an idempotent element under a t-conorm equals itself. -/
theorem tconormIter_idempotent {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    {x : ℝ≥0∞} (hx : IsIdempotentElem L x) {n : ℕ} (hn : n ≠ 0) : tconormIter L n x = x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction m with | zero => exact tconormIter_one hL x | succ m ih =>
    rw [tconormIter_succ, ih (Nat.succ_ne_zero m), hx]

/-- The idempotent set of a jointly continuous operation on a Hausdorff space is closed. -/
theorem isClosed_idempotentSet {α : Type*} [TopologicalSpace α] [T2Space α]
    {S : α → α → α} (hc : Continuous (Function.uncurry S)) : IsClosed (idempotentSet S) :=
  isClosed_eq (hc.comp (continuous_id.prodMk continuous_id)) continuous_id

/-- The **lower idempotent enclosure** `a_x = sup {e ∈ E(L) | e ≤ x}` of `x : ℝ≥0∞`. -/
def lowerIdempotent (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) : ℝ≥0∞ :=
  sSup {e ∈ idempotentSet L | e ≤ x}

theorem lowerIdempotent_def (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) :
    lowerIdempotent L x = sSup {e ∈ idempotentSet L | e ≤ x} := by rw [lowerIdempotent]

/-- The **upper idempotent enclosure** `b_x = inf {e ∈ E(L) | x ≤ e}` of `x : ℝ≥0∞`. -/
def upperIdempotent (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {e ∈ idempotentSet L | x ≤ e}

theorem upperIdempotent_def (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) :
    upperIdempotent L x = sInf {e ∈ idempotentSet L | x ≤ e} := by rw [upperIdempotent]

/-- `lowerIdempotent L x` is the greatest idempotent of `L` below or equal to `x`. -/
theorem isGreatest_lowerIdempotent {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (x : ℝ≥0∞) :
    IsGreatest {e ∈ idempotentSet L | e ≤ x} (lowerIdempotent L x) := by
  rw [lowerIdempotent_def]
  exact ⟨((isClosed_idempotentSet hc).inter isClosed_Iic).sSup_mem
    ⟨0, hL.zero_mem_idempotentSet, bot_le⟩, fun _ he ↦ le_sSup he⟩

/-- `upperIdempotent L x` is the least idempotent of `L` above or equal to `x`. -/
theorem isLeast_upperIdempotent {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (x : ℝ≥0∞) :
    IsLeast {e ∈ idempotentSet L | x ≤ e} (upperIdempotent L x) := by
  rw [upperIdempotent_def]
  exact ⟨((isClosed_idempotentSet hc).inter isClosed_Ici).sInf_mem
    ⟨⊤, hL.top_mem_idempotentSet, le_top⟩, fun _ he ↦ sInf_le he⟩

/-- For a continuous t-conorm `L`, `lowerIdempotent L x` is idempotent. -/
theorem lowerIdempotent_mem_idempotentSet {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (x : ℝ≥0∞) :
    lowerIdempotent L x ∈ idempotentSet L := (isGreatest_lowerIdempotent hL hc x).1.1

/-- For a continuous t-conorm `L`, `upperIdempotent L x` is idempotent. -/
theorem upperIdempotent_mem_idempotentSet {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (x : ℝ≥0∞) :
    upperIdempotent L x ∈ idempotentSet L := (isLeast_upperIdempotent hL hc x).1.1

theorem lowerIdempotent_le (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) :
    lowerIdempotent L x ≤ x := by rw [lowerIdempotent_def]; exact sSup_le fun _ he ↦ he.2

theorem le_upperIdempotent (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) :
    x ≤ upperIdempotent L x := by rw [upperIdempotent_def]; exact le_sInf fun _ he ↦ he.2

/-- An element `x : ℝ≥0∞` is non-idempotent for a continuous t-conorm `L` iff
`lowerIdempotent L x < x < upperIdempotent L x`. -/
theorem not_isIdempotentElem_iff_lt_enclosure {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) {x : ℝ≥0∞} :
    ¬ IsIdempotentElem L x ↔ lowerIdempotent L x < x ∧ x < upperIdempotent L x := by
  refine ⟨fun hx ↦ ⟨lt_of_le_of_ne (lowerIdempotent_le L x) fun h ↦
      hx (h ▸ lowerIdempotent_mem_idempotentSet hL hc x),
    lt_of_le_of_ne (le_upperIdempotent L x) fun h ↦
      hx (h.symm ▸ upperIdempotent_mem_idempotentSet hL hc x)⟩, ?_⟩
  rintro ⟨hlo, _⟩ hx; exact hlo.not_ge ((isGreatest_lowerIdempotent hL hc x).2 ⟨hx, le_rfl⟩)

/-- No idempotent element of a continuous t-conorm `L` lies strictly between `lowerIdempotent L x`
and `upperIdempotent L x`. -/
theorem not_mem_idempotentSet_between {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (x : ℝ≥0∞) :
    ∀ e ∈ idempotentSet L, ¬ (lowerIdempotent L x < e ∧ e < upperIdempotent L x) := by
  rintro e he ⟨hlo, hhi⟩
  rcases le_total e x with hex | hxe
  · exact hlo.not_ge ((isGreatest_lowerIdempotent hL hc x).2 ⟨he, hex⟩)
  · exact hhi.not_ge ((isLeast_upperIdempotent hL hc x).2 ⟨he, hxe⟩)

/-- Every point `y ∈ (a_x, b_x)` has the same lower idempotent enclosure as `x`. -/
theorem lowerIdempotent_eq_of_mem_Ioo {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) {x y : ℝ≥0∞}
    (hy : y ∈ Set.Ioo (lowerIdempotent L x) (upperIdempotent L x)) :
    lowerIdempotent L y = lowerIdempotent L x := by
  refine le_antisymm ?_ ((isGreatest_lowerIdempotent hL hc y).2
    ⟨lowerIdempotent_mem_idempotentSet hL hc x, hy.1.le⟩)
  rw [lowerIdempotent_def]
  refine sSup_le fun e he ↦ ?_
  by_contra hlt; push Not at hlt
  exact not_mem_idempotentSet_between hL hc x e he.1 ⟨hlt, he.2.trans_lt hy.2⟩

/-- Every point `y ∈ (a_x, b_x)` has the same upper idempotent enclosure as `x`. -/
theorem upperIdempotent_eq_of_mem_Ioo {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) {x y : ℝ≥0∞}
    (hy : y ∈ Set.Ioo (lowerIdempotent L x) (upperIdempotent L x)) :
    upperIdempotent L y = upperIdempotent L x := by
  refine le_antisymm ((isLeast_upperIdempotent hL hc y).2
    ⟨upperIdempotent_mem_idempotentSet hL hc x, hy.2.le⟩) ?_
  rw [upperIdempotent_def]
  refine le_sInf fun e he ↦ ?_
  by_contra hlt; push Not at hlt
  exact not_mem_idempotentSet_between hL hc x e he.1 ⟨hy.1.trans_le he.2, hlt⟩

/-- The lower idempotent enclosure `sup {e ∈ E(T) | e ≤ x}` of `x : I` for a t-norm `T`. -/
def tnormLowerIdempotent (T : I → I → I) (x : I) : I := sSup {e ∈ idempotentSet T | e ≤ x}

theorem tnormLowerIdempotent_def (T : I → I → I) (x : I) :
    tnormLowerIdempotent T x = sSup {e ∈ idempotentSet T | e ≤ x} := by rw [tnormLowerIdempotent]

/-- The upper idempotent enclosure `inf {e ∈ E(T) | x ≤ e}` of `x : I` for a t-norm `T`. -/
def tnormUpperIdempotent (T : I → I → I) (x : I) : I := sInf {e ∈ idempotentSet T | x ≤ e}

theorem tnormUpperIdempotent_def (T : I → I → I) (x : I) :
    tnormUpperIdempotent T x = sInf {e ∈ idempotentSet T | x ≤ e} := by rw [tnormUpperIdempotent]

/-- Duality formula relating `tnormLowerIdempotent` and `upperIdempotent`. -/
theorem tnormLowerIdempotent_eq_expNegUnit (T : I → I → I) (x : I) :
    tnormLowerIdempotent T x = expNegUnit (upperIdempotent (tnormDual T) (negLogUnit x)) := by
  rw [tnormLowerIdempotent_def, upperIdempotent_def]
  refine le_antisymm (sSup_le fun e ⟨he1, he2⟩ ↦ ?_) ?_
  · rw [← expNegUnit_negLogUnit e]
    exact strictAnti_expNegUnit.antitone (sInf_le
      ⟨negLogUnit_mem_idempotentSet_tnormDual_iff.mpr he1, strictAnti_negLogUnit.antitone he2⟩)
  · rw [← expNegUnit_negLogUnit (sSup _)]
    refine strictAnti_expNegUnit.antitone (le_sInf fun d ⟨hd1, hd2⟩ ↦ ?_)
    rw [← negLogUnit_expNegUnit d]
    exact strictAnti_negLogUnit.antitone (le_sSup
      ⟨negLogUnit_mem_idempotentSet_tnormDual_iff.mp (by simpa using hd1),
        strictAnti_negLogUnit.le_iff_ge.mp (by simpa using hd2)⟩)

/-- Duality formula relating `tnormUpperIdempotent` and `lowerIdempotent`. -/
theorem tnormUpperIdempotent_eq_expNegUnit (T : I → I → I) (x : I) :
    tnormUpperIdempotent T x = expNegUnit (lowerIdempotent (tnormDual T) (negLogUnit x)) := by
  rw [tnormUpperIdempotent_def, lowerIdempotent_def]
  refine le_antisymm ?_ (le_sInf fun e ⟨he1, he2⟩ ↦ ?_)
  · rw [← expNegUnit_negLogUnit (sInf _)]
    refine strictAnti_expNegUnit.antitone (sSup_le fun d ⟨hd1, hd2⟩ ↦ ?_)
    rw [← negLogUnit_expNegUnit d]
    exact strictAnti_negLogUnit.antitone (sInf_le
      ⟨negLogUnit_mem_idempotentSet_tnormDual_iff.mp (by simpa using hd1),
        strictAnti_negLogUnit.le_iff_ge.mp (by simpa using hd2)⟩)
  · rw [← expNegUnit_negLogUnit e]
    exact strictAnti_expNegUnit.antitone (le_sSup
      ⟨negLogUnit_mem_idempotentSet_tnormDual_iff.mpr he1, strictAnti_negLogUnit.antitone he2⟩)

/-- For a continuous t-norm `T`, `tnormLowerIdempotent T x` is idempotent. -/
theorem tnormLowerIdempotent_mem_idempotentSet {T : I → I → I}
    (hT : IsTNorm T) (hc : Continuous (Function.uncurry T)) (x : I) :
    tnormLowerIdempotent T x ∈ idempotentSet T := by
  rw [tnormLowerIdempotent_eq_expNegUnit, ← negLogUnit_mem_idempotentSet_tnormDual_iff,
    negLogUnit_expNegUnit]
  exact upperIdempotent_mem_idempotentSet (isTConorm_tnormDual_iff.mpr hT)
    (continuous_tnormDual_iff.mpr hc) (negLogUnit x)

/-- For a continuous t-norm `T`, `tnormUpperIdempotent T x` is idempotent. -/
theorem tnormUpperIdempotent_mem_idempotentSet {T : I → I → I}
    (hT : IsTNorm T) (hc : Continuous (Function.uncurry T)) (x : I) :
    tnormUpperIdempotent T x ∈ idempotentSet T := by
  rw [tnormUpperIdempotent_eq_expNegUnit, ← negLogUnit_mem_idempotentSet_tnormDual_iff,
    negLogUnit_expNegUnit]
  exact lowerIdempotent_mem_idempotentSet (isTConorm_tnormDual_iff.mpr hT)
    (continuous_tnormDual_iff.mpr hc) (negLogUnit x)

/-- For every operation `T`, `tnormLowerIdempotent T x ≤ x`. -/
theorem tnormLowerIdempotent_le (T : I → I → I) (x : I) :
    tnormLowerIdempotent T x ≤ x := by rw [tnormLowerIdempotent_def]; exact sSup_le fun _ he ↦ he.2

/-- For every operation `T`, `x ≤ tnormUpperIdempotent T x`. -/
theorem le_tnormUpperIdempotent (T : I → I → I) (x : I) :
    x ≤ tnormUpperIdempotent T x := by rw [tnormUpperIdempotent_def]; exact le_sInf fun _ he ↦ he.2

/-- An element `x : I` is non-idempotent for a continuous t-norm `T` iff
`tnormLowerIdempotent T x < x < tnormUpperIdempotent T x`. -/
theorem tnorm_not_isIdempotentElem_iff_lt_enclosure {T : I → I → I}
    (hT : IsTNorm T) (hc : Continuous (Function.uncurry T)) {x : I} :
    ¬ IsIdempotentElem T x ↔ tnormLowerIdempotent T x < x ∧ x < tnormUpperIdempotent T x := by
  have h1 : ¬ IsIdempotentElem T x ↔ ¬ IsIdempotentElem (tnormDual T) (negLogUnit x) := by
    rw [← mem_idempotentSet_iff, ← mem_idempotentSet_iff,
      ← negLogUnit_mem_idempotentSet_tnormDual_iff]
  rw [h1, not_isIdempotentElem_iff_lt_enclosure (isTConorm_tnormDual_iff.mpr hT)
    (continuous_tnormDual_iff.mpr hc), tnormLowerIdempotent_eq_expNegUnit,
    tnormUpperIdempotent_eq_expNegUnit]
  have hlo : negLogUnit x < upperIdempotent (tnormDual T) (negLogUnit x) ↔
      expNegUnit (upperIdempotent (tnormDual T) (negLogUnit x)) < x := by
    simpa only [expNegUnit_negLogUnit] using (strictAnti_expNegUnit.lt_iff_gt
      (a := upperIdempotent (tnormDual T) (negLogUnit x)) (b := negLogUnit x)).symm
  have hhi : lowerIdempotent (tnormDual T) (negLogUnit x) < negLogUnit x ↔
      x < expNegUnit (lowerIdempotent (tnormDual T) (negLogUnit x)) := by
    simpa only [expNegUnit_negLogUnit] using (strictAnti_expNegUnit.lt_iff_gt
      (a := negLogUnit x) (b := lowerIdempotent (tnormDual T) (negLogUnit x))).symm
  rw [hlo, hhi, and_comm]

/-- No idempotent element of a continuous t-norm `T` lies strictly between
`tnormLowerIdempotent T x` and `tnormUpperIdempotent T x`. -/
theorem tnorm_not_mem_idempotentSet_between {T : I → I → I}
    (hT : IsTNorm T) (hc : Continuous (Function.uncurry T)) (x : I) :
    ∀ e ∈ idempotentSet T, ¬ (tnormLowerIdempotent T x < e ∧ e < tnormUpperIdempotent T x) := by
  intro e he ⟨hlo, hhi⟩
  rw [tnormLowerIdempotent_eq_expNegUnit] at hlo
  rw [tnormUpperIdempotent_eq_expNegUnit] at hhi
  have hlo' : negLogUnit e < upperIdempotent (tnormDual T) (negLogUnit x) := by
    rwa [← expNegUnit_negLogUnit e, strictAnti_expNegUnit.lt_iff_gt] at hlo
  have hhi' : lowerIdempotent (tnormDual T) (negLogUnit x) < negLogUnit e := by
    rwa [← expNegUnit_negLogUnit e, strictAnti_expNegUnit.lt_iff_gt] at hhi
  exact not_mem_idempotentSet_between (isTConorm_tnormDual_iff.mpr hT)
    (continuous_tnormDual_iff.mpr hc) (negLogUnit x) (negLogUnit e)
    (negLogUnit_mem_idempotentSet_tnormDual_iff.mpr he) ⟨hhi', hlo'⟩

private lemma IsTConorm.eq_right_of_idempotent_le {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    {e v : ℝ≥0∞} (he : e ∈ idempotentSet L) (hev : e ≤ v) : L e v = v := by
  have hcont : Continuous (fun t ↦ L e t) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ v) hcont.continuousOn
    ⟨(hL.zero_right e).symm ▸ hev, hL.le_right e v⟩
  change L e t₀ = v at ht₀
  calc L e v = L e (L e t₀) := by rw [ht₀]
    _ = L (L e e) t₀ := (hL.assoc e e t₀).symm
    _ = L e t₀ := by rw [isIdempotentElem_iff.mp (mem_idempotentSet_iff.mp he)]
    _ = v := ht₀

/-- **Ordinal-sum splitting**: for a continuous t-conorm `L` and an idempotent `e ∈ E(L)`,
whenever `e` separates `u` and `v`, we have `L u v = max u v`. -/
theorem IsTConorm.eq_max_of_le_idempotent_le {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    {e u v : ℝ≥0∞} (he : e ∈ idempotentSet L)
    (hsep : (u ≤ e ∧ e ≤ v) ∨ (v ≤ e ∧ e ≤ u)) : L u v = max u v := by
  have haux : ∀ {a b : ℝ≥0∞}, a ≤ e → e ≤ b → L a b = max a b := fun {a b} ha hb ↦ by
    rw [le_antisymm ((hL.mono_left ha b).trans_eq (hL.eq_right_of_idempotent_le hc he hb))
      (hL.le_right a b), max_eq_right (ha.trans hb)]
  rcases hsep with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact haux hu hv
  · rw [hL.comm, max_comm]; exact haux hv hu

/-- Any pair `u, v : ℝ≥0∞` either is separated by an idempotent of `L` or lies in a common open
complementary interval `(lowerIdempotent L u, upperIdempotent L u)`. -/
theorem IsTConorm.exists_idempotent_between_or_mem_Ioo {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (u v : ℝ≥0∞) :
    (∃ e ∈ idempotentSet L, (u ≤ e ∧ e ≤ v) ∨ (v ≤ e ∧ e ≤ u)) ∨
      (¬ IsIdempotentElem L u ∧ ¬ IsIdempotentElem L v ∧
        u ∈ Set.Ioo (lowerIdempotent L u) (upperIdempotent L u) ∧
        v ∈ Set.Ioo (lowerIdempotent L u) (upperIdempotent L u)) := by
  by_cases hsep : ∃ e ∈ idempotentSet L, (u ≤ e ∧ e ≤ v) ∨ (v ≤ e ∧ e ≤ u)
  · exact Or.inl hsep
  · right
    have hu_not : ¬ IsIdempotentElem L u := fun hu ↦ hsep ⟨u, hu,
      (le_total u v).elim (fun h ↦ Or.inl ⟨le_rfl, h⟩) (fun h ↦ Or.inr ⟨h, le_rfl⟩)⟩
    have hv_not : ¬ IsIdempotentElem L v := fun hv ↦ hsep ⟨v, hv,
      (le_total u v).elim (fun h ↦ Or.inl ⟨h, le_rfl⟩) (fun h ↦ Or.inr ⟨le_rfl, h⟩)⟩
    have hv_lo : lowerIdempotent L u < v := by
      by_contra hle; push Not at hle
      exact hsep ⟨lowerIdempotent L u, lowerIdempotent_mem_idempotentSet hL hc u,
        Or.inr ⟨hle, lowerIdempotent_le L u⟩⟩
    have hv_hi : v < upperIdempotent L u := by
      by_contra hle; push Not at hle
      exact hsep ⟨upperIdempotent L u, upperIdempotent_mem_idempotentSet hL hc u,
        Or.inl ⟨le_upperIdempotent L u, hle⟩⟩
    exact ⟨hu_not, hv_not, (not_isIdempotentElem_iff_lt_enclosure hL hc).mp hu_not,
      ⟨hv_lo, hv_hi⟩⟩

/-- Whenever `u` and `v` do not belong to the same open complementary interval of `E(L)`,
`L u v = max u v`. -/
theorem IsTConorm.eq_max_of_not_same_interval {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) {u v : ℝ≥0∞}
    (hnot : ∀ x : ℝ≥0∞, ¬ (u ∈ Set.Ioo (lowerIdempotent L x) (upperIdempotent L x) ∧
        v ∈ Set.Ioo (lowerIdempotent L x) (upperIdempotent L x))) : L u v = max u v := by
  rcases hL.exists_idempotent_between_or_mem_Ioo hc u v with ⟨e, he, hsep⟩ | ⟨_, _, hu, hv⟩
  · exact hL.eq_max_of_le_idempotent_le hc he hsep
  · exact False.elim (hnot u ⟨hu, hv⟩)

/-- Restriction of a t-conorm `L` to `Set.Icc a b` between idempotents `a, b ∈ idempotentSet L`. -/
def tconormRestrict {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) {a b : ℝ≥0∞}
    (ha : a ∈ idempotentSet L) (hb : b ∈ idempotentSet L) (u v : Set.Icc a b) : Set.Icc a b :=
  ⟨L u.val v.val, (isIdempotentElem_iff.mp (mem_idempotentSet_iff.mp ha)).symm.le.trans
      (hL.mono u.property.1 v.property.1),
    (hL.mono u.property.2 v.property.2).trans_eq (isIdempotentElem_iff.mp
        (mem_idempotentSet_iff.mp hb))⟩

theorem tconormRestrict_def {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) {a b : ℝ≥0∞}
    (ha : a ∈ idempotentSet L) (hb : b ∈ idempotentSet L) (u v : Set.Icc a b) :
    tconormRestrict hL ha hb u v =
      ⟨L u.val v.val, (isIdempotentElem_iff.mp (mem_idempotentSet_iff.mp ha)).symm.le.trans
          (hL.mono u.property.1 v.property.1),
        (hL.mono u.property.2 v.property.2).trans_eq (isIdempotentElem_iff.mp
            (mem_idempotentSet_iff.mp hb))⟩ :=
  by rw [tconormRestrict]

@[simp, grind =]
theorem coe_tconormRestrict {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    {a b : ℝ≥0∞} (ha : a ∈ idempotentSet L) (hb : b ∈ idempotentSet L) (u v : Set.Icc a b) :
    ((tconormRestrict hL ha hb u v : Set.Icc a b) : ℝ≥0∞) = L u.val v.val := by
  rw [tconormRestrict_def]

theorem tconormRestrict_comm {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) {a b : ℝ≥0∞}
    (ha : a ∈ idempotentSet L) (hb : b ∈ idempotentSet L) (u v : Set.Icc a b) :
    tconormRestrict hL ha hb u v = tconormRestrict hL ha hb v u := Subtype.ext (hL.comm u.val v.val)

theorem tconormRestrict_assoc {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) {a b : ℝ≥0∞}
    (ha : a ∈ idempotentSet L) (hb : b ∈ idempotentSet L) (u v w : Set.Icc a b) :
    tconormRestrict hL ha hb (tconormRestrict hL ha hb u v) w =
      tconormRestrict hL ha hb u (tconormRestrict hL ha hb v w) :=
  Subtype.ext (hL.assoc u.val v.val w.val)

theorem tconormRestrict_mono {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) {a b : ℝ≥0∞}
    (ha : a ∈ idempotentSet L) (hb : b ∈ idempotentSet L) {u u' v v' : Set.Icc a b}
    (hu : u ≤ u') (hv : v ≤ v') :
    tconormRestrict hL ha hb u v ≤ tconormRestrict hL ha hb u' v' := hL.mono hu hv

@[continuity, fun_prop]
theorem continuous_tconormRestrict {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) {a b : ℝ≥0∞}
    (ha : a ∈ idempotentSet L) (hb : b ∈ idempotentSet L) :
    Continuous (Function.uncurry (tconormRestrict hL ha hb)) :=
  Continuous.subtype_mk
    (hc.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))) _

theorem tconormRestrict_bot_left {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hc : Continuous (Function.uncurry L)) {a b : ℝ≥0∞} (ha : a ∈ idempotentSet L)
    (hb : b ∈ idempotentSet L) (hab : a ≤ b) (u : Set.Icc a b) :
    tconormRestrict hL ha hb ⟨a, le_rfl, hab⟩ u = u := by
  apply Subtype.ext
  rw [coe_tconormRestrict, hL.eq_max_of_le_idempotent_le hc ha (Or.inl ⟨le_rfl, u.property.1⟩),
    max_eq_right u.property.1]

theorem tconormRestrict_bot_right {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hc : Continuous (Function.uncurry L)) {a b : ℝ≥0∞} (ha : a ∈ idempotentSet L)
    (hb : b ∈ idempotentSet L) (hab : a ≤ b) (u : Set.Icc a b) :
    tconormRestrict hL ha hb u ⟨a, le_rfl, hab⟩ = u := by
  rw [tconormRestrict_comm]; exact tconormRestrict_bot_left hL hc ha hb hab u

theorem tconormRestrict_top_left {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hc : Continuous (Function.uncurry L)) {a b : ℝ≥0∞} (ha : a ∈ idempotentSet L)
    (hb : b ∈ idempotentSet L) (hab : a ≤ b) (u : Set.Icc a b) :
    tconormRestrict hL ha hb ⟨b, hab, le_rfl⟩ u = ⟨b, hab, le_rfl⟩ := by
  apply Subtype.ext
  rw [coe_tconormRestrict, hL.eq_max_of_le_idempotent_le hc hb (Or.inr ⟨u.property.2, le_rfl⟩),
    max_eq_left u.property.2]

theorem tconormRestrict_top_right {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hc : Continuous (Function.uncurry L)) {a b : ℝ≥0∞} (ha : a ∈ idempotentSet L)
    (hb : b ∈ idempotentSet L) (hab : a ≤ b) (u : Set.Icc a b) :
    tconormRestrict hL ha hb u ⟨b, hab, le_rfl⟩ = ⟨b, hab, le_rfl⟩ := by
  rw [tconormRestrict_comm]; exact tconormRestrict_top_left hL hc ha hb hab u

/-- Restriction of a t-norm `T` to `Set.Icc a b` between idempotents `a, b ∈ idempotentSet T`. -/
def tnormRestrict {T : I → I → I} (hT : IsTNorm T) {a b : I}
    (ha : a ∈ idempotentSet T) (hb : b ∈ idempotentSet T) (u v : Set.Icc a b) : Set.Icc a b :=
  ⟨T u.val v.val, (isIdempotentElem_iff.mp (mem_idempotentSet_iff.mp ha)).symm.le.trans
      (hT.toIsTNormPreOp.mono u.property.1 v.property.1),
    (hT.toIsTNormPreOp.mono u.property.2 v.property.2).trans_eq
      (isIdempotentElem_iff.mp (mem_idempotentSet_iff.mp hb))⟩

theorem tnormRestrict_def {T : I → I → I} (hT : IsTNorm T) {a b : I}
    (ha : a ∈ idempotentSet T) (hb : b ∈ idempotentSet T) (u v : Set.Icc a b) :
    tnormRestrict hT ha hb u v =
      ⟨T u.val v.val, (isIdempotentElem_iff.mp (mem_idempotentSet_iff.mp ha)).symm.le.trans
          (hT.toIsTNormPreOp.mono u.property.1 v.property.1),
        (hT.toIsTNormPreOp.mono u.property.2 v.property.2).trans_eq
          (isIdempotentElem_iff.mp (mem_idempotentSet_iff.mp hb))⟩ := by rw [tnormRestrict]

@[simp, grind =]
theorem coe_tnormRestrict {T : I → I → I} (hT : IsTNorm T) {a b : I}
    (ha : a ∈ idempotentSet T) (hb : b ∈ idempotentSet T) (u v : Set.Icc a b) :
    ((tnormRestrict hT ha hb u v : Set.Icc a b) : I) = T u.val v.val := by rw [tnormRestrict_def]

end ProbabilityTheory
