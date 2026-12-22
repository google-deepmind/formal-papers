module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Outward-Rounded Rational and Scaled Fixed-Point Interval Arithmetic

Computable, verified real-number enclosure interval arithmetic in two complementary
representations, together with decidable 1D and 2D rational domain coverage checkers:

1. **Exact rational intervals (`RatInterval`)**: closed intervals `[lo, hi]` with rational endpoints
   and invariant `lo ≤ hi`, enclosing reals via `RatInterval.mem`, with exact interval arithmetic
   (`singleton`, `add`, `neg`, `sub`, `mul`, `inv?`, `div?`, `pow`, `min`, `max`, `posPart`,
   `abs`), widening (`mem_of_le`), and rational-exponent power enclosure lemmas
   (`mem_rpow_of_pow_le`, `mem_rpow_neg_of_pow_le`).
2. **Proof-free integer-scaled fixed-point intervals (`ScaledInterval`)**: proof-free pairs
   `⟨lo, hi⟩ : ℤ × ℤ` representing `[lo / S, hi / S]` at scale `S : ℕ` for fast kernel reduction
   (`by decide`). Provides outward-rounded integer division (`floorDiv`, `ceilDiv`), structurally
   recursive integer $q$-th roots (`natRootFloor`, `natRootCeil`), outward-rounded operations
   (`ofRat`, `ofInt`, `add`, `neg`, `sub`, `mul`, `inv?`, `div?`, `sq`, `pow`, `min`, `max`,
   `posPart`, `abs`, `sqrt?`, `rpowRat?`), and decidable order predicates (`isPos`, `isNonneg`,
   `isNeg`, `lt`), each with a real-enclosure soundness theorem.
3. **Rational domain coverage checkers (`Rat.coversIcc`, `Rat.coversBox`)**: decidable boolean
   checkers verifying 1D segment coverage of `[a, b]` and 2D strip coverage of `[a, b] × [c, d]`,
   with soundness theorems `Rat.mem_of_coversIcc` and `Rat.mem_of_coversBox`.

## Main declarations

- `RatInterval`, `RatInterval.mem`, `RatInterval.mem_lo`, `RatInterval.mem_hi`,
  `RatInterval.nonempty`, `RatInterval.mem_of_le`, `RatInterval.singleton`, `RatInterval.add`,
  `RatInterval.neg`, `RatInterval.sub`, `RatInterval.mul`, `RatInterval.inv?`, `RatInterval.div?`,
  `RatInterval.pow`, `RatInterval.min`, `RatInterval.max`, `RatInterval.posPart`, `RatInterval.abs`,
  `RatInterval.mem_rpow_of_pow_le`, `RatInterval.mem_rpow_neg_of_pow_le`.
- `ScaledInterval`, `ScaledInterval.mem`, `ScaledInterval.floorDiv`, `ScaledInterval.ceilDiv`,
  `ScaledInterval.natRootFloor`, `ScaledInterval.natRootCeil`, `ScaledInterval.ofRat`,
  `ScaledInterval.ofInt`, `ScaledInterval.add`, `ScaledInterval.neg`, `ScaledInterval.sub`,
  `ScaledInterval.mul`, `ScaledInterval.inv?`, `ScaledInterval.div?`, `ScaledInterval.sq`,
  `ScaledInterval.pow`, `ScaledInterval.min`, `ScaledInterval.max`, `ScaledInterval.posPart`,
  `ScaledInterval.abs`, `ScaledInterval.sqrt?`, `ScaledInterval.rpowRat?`, `ScaledInterval.isPos`,
  `ScaledInterval.isNonneg`, `ScaledInterval.isNeg`, `ScaledInterval.lt`.
- `Rat.coversIcc`, `Rat.mem_of_coversIcc`, `Rat.coversBox`, `Rat.mem_of_coversBox`.

## References

* Juncheng Wei, Zetian Yan, Zikai Ye, *Sharp improved Sobolev inequalities on $\mathbb{S}^n$*,
  arXiv:2610.23069 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Private real-analysis helpers -/

private lemma mul_mem_corners {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hrow : ∀ t : ℝ, min (t * c) (t * d) ≤ t * y ∧ t * y ≤ max (t * c) (t * d) := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 ht),
        le_trans (mul_le_mul_of_nonneg_left hy.2 ht) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 ht),
        le_trans (mul_le_mul_of_nonpos_left hy.1 ht) (le_max_left _ _)⟩
  have hcol : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hy0) (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min (hrow a).1 (hrow b).1) hcol.1,
    le_trans hcol.2 (max_le_max (hrow a).2 (hrow b).2)⟩

private lemma rpow_div_mem_of_pow_le {a b u v x : ℝ} {p q : ℕ}
    (hq : 0 < q) (ha : 0 ≤ a) (hv : 0 ≤ v) (hlo : u ^ q ≤ a ^ p) (hhi : b ^ p ≤ v ^ q)
    (hax : a ≤ x) (hxb : x ≤ b) :
    u ≤ x ^ ((p : ℝ) / q) ∧ x ^ ((p : ℝ) / q) ≤ v := by
  have hx0 : 0 ≤ x := le_trans ha hax
  have hpow : (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have hrpow0 : 0 ≤ x ^ ((p : ℝ) / q) := Real.rpow_nonneg hx0 _
  refine ⟨?_, le_of_pow_le_pow_left₀ hq.ne' hv (hpow ▸ le_trans (pow_le_pow_left₀ hx0 hxb p) hhi)⟩
  rcases le_total u 0 with hu | hu
  · exact le_trans hu hrpow0
  · exact le_of_pow_le_pow_left₀ hq.ne' hrpow0 (hpow ▸ le_trans hlo (pow_le_pow_left₀ ha hax p))

private lemma rpow_neg_div_mem_of_pow_le {a b u v x : ℝ} {p q : ℕ}
    (hq : 0 < q) (ha : 0 < a) (hv : 0 ≤ v) (hlo : u ^ q * b ^ p ≤ 1) (hhi : 1 ≤ v ^ q * a ^ p)
    (hax : a ≤ x) (hxb : x ≤ b) :
    u ≤ x ^ (-(p : ℝ) / q) ∧ x ^ (-(p : ℝ) / q) ≤ v := by
  have hx0 : 0 < x := lt_of_lt_of_le ha hax
  have hxp : 0 < x ^ p := pow_pos hx0 p
  have hpow : (x ^ (-(p : ℝ) / q)) ^ q * x ^ p = 1 := by
    rw [neg_div, Real.rpow_neg hx0.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast, inv_mul_cancel₀ hxp.ne']
  have hrpow0 : 0 ≤ x ^ (-(p : ℝ) / q) := Real.rpow_nonneg hx0.le _
  constructor
  · rcases le_total u 0 with hu | hu
    · exact le_trans hu hrpow0
    · refine le_of_pow_le_pow_left₀ hq.ne' hrpow0 (le_of_mul_le_mul_right ?_ hxp)
      exact hpow ▸ le_trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxb p) (pow_nonneg hu q)) hlo
  · refine le_of_pow_le_pow_left₀ hq.ne' hv (le_of_mul_le_mul_right ?_ hxp)
    exact hpow ▸ le_trans hhi
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hax p) (pow_nonneg hv q))

/-! ### Part A: Exact rational intervals (`RatInterval`) -/

/-- A closed real interval `[lo, hi]` with rational endpoints satisfying `lo ≤ hi`. -/
@[ext]
structure RatInterval where
  /-- Rational lower endpoint. -/
  lo : ℚ
  /-- Rational upper endpoint. -/
  hi : ℚ
  /-- Ordering invariant `lo ≤ hi`. -/
  le : lo ≤ hi
  deriving DecidableEq, Repr

namespace RatInterval

/-- Real-number enclosure predicate: `x ∈ ℝ` lies in `[I.lo, I.hi]`. -/
def mem (I : RatInterval) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

lemma mem_def (I : RatInterval) (x : ℝ) : I.mem x ↔ (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) := Iff.rfl

@[simp]
lemma mem_mk (lo hi : ℚ) (h : lo ≤ hi) (x : ℝ) :
    (RatInterval.mk lo hi h).mem x ↔ (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) := Iff.rfl

/-- The degenerate rational interval `[q, q]`. -/
def singleton (q : ℚ) : RatInterval := ⟨q, q, le_rfl⟩

@[simp] lemma singleton_lo (q : ℚ) : (singleton q).lo = q := rfl

@[simp] lemma singleton_hi (q : ℚ) : (singleton q).hi = q := rfl

@[simp]
lemma mem_singleton (q : ℚ) (x : ℝ) : (singleton q).mem x ↔ x = (q : ℝ) :=
  ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Non-vacuity: the lower endpoint lies in `I`. -/
theorem mem_lo (I : RatInterval) : I.mem (I.lo : ℝ) := ⟨le_rfl, Rat.cast_le.mpr I.le⟩

/-- Non-vacuity: the upper endpoint lies in `I`. -/
theorem mem_hi (I : RatInterval) : I.mem (I.hi : ℝ) := ⟨Rat.cast_le.mpr I.le, le_rfl⟩

/-- Non-vacuity: every `RatInterval` encloses at least one real number. -/
theorem nonempty (I : RatInterval) : ∃ x : ℝ, I.mem x := ⟨(I.lo : ℝ), I.mem_lo⟩

/-- Negative membership witness: every `RatInterval` excludes some real number. -/
theorem exists_not_mem (I : RatInterval) : ∃ x : ℝ, ¬ I.mem x :=
  ⟨(I.hi : ℝ) + 1, fun h ↦ by linarith [h.2]⟩

/-- `RatInterval` is nontrivial, witnessed by `[0, 0] ≠ [1, 1]`. -/
instance instNontrivial : Nontrivial RatInterval := ⟨⟨singleton 0, singleton 1, by decide⟩⟩

/-- Interval widening: if `J.lo ≤ I.lo` and `I.hi ≤ J.hi`, then `I` is enclosed by `J`. -/
theorem mem_of_le {I J : RatInterval} {x : ℝ}
    (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) (hx : I.mem x) : J.mem x :=
  ⟨le_trans (Rat.cast_le.mpr hlo) hx.1, le_trans hx.2 (Rat.cast_le.mpr hhi)⟩

/-- Interval addition `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (I J : RatInterval) : RatInterval := ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.le J.le⟩

@[simp] lemma add_lo (I J : RatInterval) : (I.add J).lo = I.lo + J.lo := rfl

@[simp] lemma add_hi (I J : RatInterval) : (I.add J).hi = I.hi + J.hi := rfl

/-- Soundness of rational interval addition. -/
theorem mem_add {I J : RatInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.add J).mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [add_lo, add_hi, Rat.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Interval negation `-[a, b] = [-b, -a]`. -/
def neg (I : RatInterval) : RatInterval := ⟨-I.hi, -I.lo, neg_le_neg I.le⟩

@[simp] lemma neg_lo (I : RatInterval) : I.neg.lo = -I.hi := rfl

@[simp] lemma neg_hi (I : RatInterval) : I.neg.hi = -I.lo := rfl

/-- Soundness of rational interval negation. -/
theorem mem_neg {I : RatInterval} {x : ℝ} (hx : I.mem x) : I.neg.mem (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg_lo, neg_hi, Rat.cast_neg] <;> linarith [hx.1, hx.2]

/-- Interval subtraction `[a, b] - [c, d] = [a - d, b - c]`. -/
def sub (I J : RatInterval) : RatInterval := ⟨I.lo - J.hi, I.hi - J.lo, sub_le_sub I.le J.le⟩

@[simp] lemma sub_lo (I J : RatInterval) : (I.sub J).lo = I.lo - J.hi := rfl

@[simp] lemma sub_hi (I J : RatInterval) : (I.sub J).hi = I.hi - J.lo := rfl

/-- Soundness of rational interval subtraction. -/
theorem mem_sub {I J : RatInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.sub J).mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [sub_lo, sub_hi, Rat.cast_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Interval multiplication via the minimum and maximum of the four endpoint products. -/
def mul (I J : RatInterval) : RatInterval :=
  let p₁ := I.lo * J.lo; let p₂ := I.lo * J.hi
  let p₃ := I.hi * J.lo; let p₄ := I.hi * J.hi
  ⟨Min.min (Min.min p₁ p₂) (Min.min p₃ p₄), Max.max (Max.max p₁ p₂) (Max.max p₃ p₄),
   le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
     (le_trans (le_max_left _ _) (le_max_left _ _))⟩

/-- Soundness of rational interval multiplication. -/
theorem mem_mul {I J : RatInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.mul J).mem (x * y) := by
  simpa [mul, mem_def, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using mul_mem_corners hx hy

/-- Partial interval reciprocal, returning `some [hi⁻¹, lo⁻¹]` when `0 ∉ [lo, hi]`. -/
def inv? (I : RatInterval) : Option RatInterval :=
  if h : 0 < I.lo ∨ I.hi < 0 then
    some ⟨I.hi⁻¹, I.lo⁻¹, by
      rcases h with hpos | hneg
      · exact inv_anti₀ hpos I.le
      · exact (inv_le_inv_of_neg hneg (lt_of_le_of_lt I.le hneg)).mpr I.le⟩
  else none

/-- Soundness of rational interval reciprocal. -/
theorem mem_inv? {I K : RatInterval} {x : ℝ} (hK : I.inv? = some K) (hx : I.mem x) : K.mem x⁻¹ := by
  unfold inv? at hK; split_ifs at hK with h
  obtain rfl := Option.some.inj hK
  rcases h with hpos | hneg
  · have hlo : (0 : ℝ) < I.lo := Rat.cast_pos.mpr hpos
    exact ⟨by simpa [Rat.cast_inv] using inv_anti₀ (lt_of_lt_of_le hlo hx.1) hx.2,
      by simpa [Rat.cast_inv] using inv_anti₀ hlo hx.1⟩
  · have hhi : (I.hi : ℝ) < 0 := Rat.cast_lt_zero.mpr hneg
    have hx0 : x < 0 := lt_of_le_of_lt hx.2 hhi
    exact ⟨by simpa [Rat.cast_inv] using (inv_le_inv_of_neg hhi hx0).mpr hx.2,
      by simpa [Rat.cast_inv] using (inv_le_inv_of_neg hx0 (lt_of_le_of_lt hx.1 hx0)).mpr hx.1⟩

/-- Partial interval division `I / J`, defined when `0 ∉ J`. -/
def div? (I J : RatInterval) : Option RatInterval := J.inv?.map (I.mul ·)

/-- Soundness of rational interval division. -/
theorem mem_div? {I J K : RatInterval} {x y : ℝ}
    (hK : I.div? J = some K) (hx : I.mem x) (hy : J.mem y) : K.mem (x / y) := by
  unfold div? at hK
  cases hinv : J.inv? with
  | none => simp [hinv] at hK
  | some Jinv =>
    simp only [hinv, Option.map_some, Option.some.injEq] at hK
    subst hK; rw [div_eq_mul_inv]; exact mem_mul hx (mem_inv? hinv hy)

/-- Natural-number power of a rational interval. -/
def pow (I : RatInterval) : ℕ → RatInterval
  | 0 => singleton 1
  | k + 1 => I.mul (I.pow k)

/-- Soundness of rational interval natural powers. -/
theorem mem_pow {I : RatInterval} {x : ℝ} (hx : I.mem x) : ∀ k : ℕ, (I.pow k).mem (x ^ k)
  | 0 => by simp [pow]
  | k + 1 => by rw [pow_succ']; exact mem_mul hx (mem_pow hx k)

/-- Pointwise minimum of two rational intervals. -/
def min (I J : RatInterval) : RatInterval :=
  ⟨Min.min I.lo J.lo, Min.min I.hi J.hi, min_le_min I.le J.le⟩

@[simp] lemma min_lo (I J : RatInterval) : (I.min J).lo = Min.min I.lo J.lo := rfl

@[simp] lemma min_hi (I J : RatInterval) : (I.min J).hi = Min.min I.hi J.hi := rfl

/-- Soundness of rational interval minimum. -/
theorem mem_min {I J : RatInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.min J).mem (Min.min x y) := by
  simp only [mem_def, min_lo, min_hi, Rat.cast_min]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

/-- Pointwise maximum of two rational intervals. -/
def max (I J : RatInterval) : RatInterval :=
  ⟨Max.max I.lo J.lo, Max.max I.hi J.hi, max_le_max I.le J.le⟩

@[simp] lemma max_lo (I J : RatInterval) : (I.max J).lo = Max.max I.lo J.lo := rfl

@[simp] lemma max_hi (I J : RatInterval) : (I.max J).hi = Max.max I.hi J.hi := rfl

/-- Soundness of rational interval maximum. -/
theorem mem_max {I J : RatInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.max J).mem (Max.max x y) := by
  simp only [mem_def, max_lo, max_hi, Rat.cast_max]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

/-- Positive part `max I 0` of a rational interval. -/
def posPart (I : RatInterval) : RatInterval :=
  ⟨Max.max I.lo 0, Max.max I.hi 0, max_le_max_right 0 I.le⟩

@[simp] lemma posPart_lo (I : RatInterval) : I.posPart.lo = Max.max I.lo 0 := rfl

@[simp] lemma posPart_hi (I : RatInterval) : I.posPart.hi = Max.max I.hi 0 := rfl

/-- Soundness of rational interval positive part. -/
theorem mem_posPart {I : RatInterval} {x : ℝ} (hx : I.mem x) : I.posPart.mem (Max.max x 0) := by
  simp only [mem_def, posPart_lo, posPart_hi, Rat.cast_max, Rat.cast_zero]
  exact ⟨max_le_max_right 0 hx.1, max_le_max_right 0 hx.2⟩

/-- Absolute value enclosure of a rational interval. -/
def abs (I : RatInterval) : RatInterval :=
  ⟨Max.max 0 (Max.max I.lo (-I.hi)), Max.max (-I.lo) I.hi, by
    refine max_le ?_ (max_le (le_trans I.le (le_max_right _ _))
      (le_trans (neg_le_neg I.le) (le_max_left _ _)))
    rcases le_total 0 I.hi with h | h
    · exact le_trans h (le_max_right _ _)
    · exact le_trans (neg_nonneg.mpr (le_trans I.le h)) (le_max_left _ _)⟩

/-- Soundness of rational interval absolute value. -/
theorem mem_abs {I : RatInterval} {x : ℝ} (hx : I.mem x) : I.abs.mem |x| := by
  simp only [mem_def, abs, Rat.cast_max, Rat.cast_zero, Rat.cast_neg]
  refine ⟨max_le (abs_nonneg x) (max_le (le_trans hx.1 (le_abs_self x))
    (le_trans (neg_le_neg hx.2) (neg_le_abs x))), abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hx.1, le_max_left (-(I.lo : ℝ)) (I.hi : ℝ)]
  · linarith [hx.2, le_max_right (-(I.lo : ℝ)) (I.hi : ℝ)]

/-- Rational-exponent power soundness for nonnegative intervals: if `u^q ≤ a^p` and `b^p ≤ v^q`
with `0 < q`, `0 ≤ a`, `0 ≤ v`, then `x ∈ [a, b]` implies `x^(p/q) ∈ [u, v]`. -/
theorem mem_rpow_of_pow_le {I J : RatInterval} {x : ℝ} {p q : ℕ}
    (hq : 0 < q) (ha : 0 ≤ I.lo) (hv : 0 ≤ J.hi)
    (hlo : J.lo ^ q ≤ I.lo ^ p) (hhi : I.hi ^ p ≤ J.hi ^ q) (hx : I.mem x) :
    J.mem (x ^ ((p : ℝ) / q)) :=
  rpow_div_mem_of_pow_le hq (Rat.cast_nonneg.mpr ha) (Rat.cast_nonneg.mpr hv)
    (by exact_mod_cast hlo) (by exact_mod_cast hhi) hx.1 hx.2

/-- Negative rational-exponent power soundness for strictly positive intervals: if `u^q * b^p ≤ 1`
and `1 ≤ v^q * a^p` with `0 < q`, `0 < a`, `0 ≤ v`, then `x ∈ [a, b]` implies
`x^(-p/q) ∈ [u, v]`. -/
theorem mem_rpow_neg_of_pow_le {I J : RatInterval} {x : ℝ} {p q : ℕ}
    (hq : 0 < q) (ha : 0 < I.lo) (hv : 0 ≤ J.hi)
    (hlo : J.lo ^ q * I.hi ^ p ≤ 1) (hhi : 1 ≤ J.hi ^ q * I.lo ^ p) (hx : I.mem x) :
    J.mem (x ^ (-(p : ℝ) / q)) :=
  rpow_neg_div_mem_of_pow_le hq (Rat.cast_pos.mpr ha) (Rat.cast_nonneg.mpr hv)
    (by exact_mod_cast hlo) (by exact_mod_cast hhi) hx.1 hx.2

end RatInterval

/-! ### Part B: Fast proof-free integer-scaled fixed-point intervals (`ScaledInterval`) -/

/-- Proof-free integer-scaled interval `[lo / S, hi / S]` for fast kernel reduction. -/
@[ext]
structure ScaledInterval where
  /-- Scaled integer lower endpoint. -/
  lo : ℤ
  /-- Scaled integer upper endpoint. -/
  hi : ℤ
  deriving DecidableEq, Repr

namespace ScaledInterval

/-- Real-number enclosure predicate at scale `S`: `x ∈ [I.lo / S, I.hi / S]`. -/
def mem (S : ℕ) (I : ScaledInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) / S ≤ x ∧ x ≤ (I.hi : ℝ) / S

lemma mem_def (S : ℕ) (I : ScaledInterval) (x : ℝ) :
    I.mem S x ↔ (I.lo : ℝ) / S ≤ x ∧ x ≤ (I.hi : ℝ) / S := Iff.rfl

@[simp]
lemma mem_mk (S : ℕ) (lo hi : ℤ) (x : ℝ) :
    (ScaledInterval.mk lo hi).mem S x ↔ (lo : ℝ) / S ≤ x ∧ x ≤ (hi : ℝ) / S := Iff.rfl

/-- `ScaledInterval` is nontrivial, witnessed by `⟨0, 0⟩ ≠ ⟨0, 1⟩`. -/
instance instNontrivial : Nontrivial ScaledInterval := ⟨⟨⟨0, 0⟩, ⟨0, 1⟩, by decide⟩⟩

/-- Negative membership witness: every `ScaledInterval` excludes some real number at any scale. -/
theorem exists_not_mem {S : ℕ} (I : ScaledInterval) : ∃ x : ℝ, ¬ I.mem S x :=
  ⟨(I.hi : ℝ) / S + 1, fun h ↦ by linarith [h.2]⟩

/-- Interval widening at scale `S`. -/
theorem mem_of_le {S : ℕ} {I J : ScaledInterval} {x : ℝ}
    (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) (hx : I.mem S x) : J.mem S x :=
  ⟨le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hlo) (Nat.cast_nonneg S)) hx.1,
   le_trans hx.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr hhi) (Nat.cast_nonneg S))⟩

private lemma lo_le_hi_of_mem {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hx : I.mem S x) : I.lo ≤ I.hi :=
  Int.cast_le.mp ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hS)).mp (le_trans hx.1 hx.2))

/-- Floor division `⌊a / b⌋` rounding toward `-∞` for `b > 0`. -/
def floorDiv (a : ℤ) (b : ℕ) : ℤ := a / (b : ℤ)

/-- Ceiling division `⌈a / b⌉` rounding toward `+∞` for `b > 0`. -/
def ceilDiv (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

/-- Outward lower bound for `floorDiv`: `⌊a / b⌋ ≤ a / b` in `ℝ` when `b > 0`. -/
theorem floorDiv_le_div {a : ℤ} {b : ℕ} (hb : 0 < b) : (floorDiv a b : ℝ) ≤ (a : ℝ) / b := by
  rw [floorDiv, le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Int.ediv_mul_le a (Int.natCast_pos.mpr hb).ne'

/-- Outward upper bound for `ceilDiv`: `a / b ≤ ⌈a / b⌉` in `ℝ` when `b > 0`. -/
theorem div_le_ceilDiv {a : ℤ} {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (ceilDiv a b : ℝ) := by
  have h := floorDiv_le_div (a := -a) hb
  simp only [floorDiv, Int.cast_neg, neg_div] at h
  rw [ceilDiv, Int.cast_neg]; linarith

/-- Binary search helper computing `⌊N^(1/q)⌋` via `fuel` pure structural halving steps. -/
def natRootSearch (N q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid ^ q ≤ N then natRootSearch N q fuel mid hi else natRootSearch N q fuel lo mid

private lemma natRootSearch_spec (N q : ℕ) :
    ∀ (fuel lo hi : ℕ), lo ^ q ≤ N → N < hi ^ q → hi - lo ≤ 2 ^ fuel →
      (natRootSearch N q fuel lo hi) ^ q ≤ N ∧ N < (natRootSearch N q fuel lo hi + 1) ^ q
  | 0, lo, hi, hlo, hhi, hdiff => by
    have hlt : lo < hi := by
      by_contra h; push Not at h
      exact not_lt_of_ge (le_trans (Nat.pow_le_pow_left h q) hlo) hhi
    simpa [natRootSearch, show hi = lo + 1 by omega] using And.intro hlo hhi
  | fuel + 1, lo, hi, hlo, hhi, hdiff => by
    dsimp only [natRootSearch]
    have hpow2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
    split_ifs with hmid
    · exact natRootSearch_spec N q fuel ((lo + hi) / 2) hi hmid hhi (by omega)
    · exact natRootSearch_spec N q fuel lo ((lo + hi) / 2) hlo (Nat.lt_of_not_ge hmid) (by omega)

/-- Structurally recursive integer floor $q$-th root `⌊N^(1/q)⌋` (returns `0` for `q = 0`). -/
def natRootFloor (N q : ℕ) : ℕ :=
  if q = 0 then 0
  else if q = 1 then N
  else if N = 0 then 0
  else
    let k := N.log2 / q + 1
    natRootSearch N q k 0 (2 ^ k)

/-- Integer ceiling $q$-th root `⌈N^(1/q)⌉`. -/
def natRootCeil (N q : ℕ) : ℕ :=
  let r := natRootFloor N q
  if r ^ q = N then r else r + 1

private lemma natRootFloor_spec {N q : ℕ} (hq : 0 < q) :
    (natRootFloor N q) ^ q ≤ N ∧ N < (natRootFloor N q + 1) ^ q := by
  unfold natRootFloor
  have hq0 : q ≠ 0 := hq.ne'
  simp only [hq0, ↓reduceIte]
  split_ifs with hq1 hN0
  · subst hq1; simp
  · subst hN0; simp [zero_pow hq0]
  · set k := N.log2 / q + 1
    have hkq : N.log2 + 1 ≤ k * q := by
      have := Nat.lt_div_mul_add (a := N.log2) hq
      have : k * q = (N.log2 / q) * q + q := by dsimp [k]; ring
      omega
    have hhi : N < (2 ^ k) ^ q := by
      rw [← Nat.pow_mul]
      exact lt_of_lt_of_le ((Nat.log2_lt hN0).mp (Nat.lt_succ_self N.log2))
        (Nat.pow_le_pow_right (by decide : 0 < 2) hkq)
    exact natRootSearch_spec N q k 0 (2 ^ k) (by simp [zero_pow hq0]) hhi (by simp)

/-- Lower bound for `natRootFloor`: `(natRootFloor N q)^q ≤ N` whenever `0 < q`. -/
theorem natRootFloor_pow_le {q : ℕ} (hq : 0 < q) (N : ℕ) : (natRootFloor N q) ^ q ≤ N :=
  (natRootFloor_spec hq).1

/-- Strict upper bound for `natRootFloor`: `N < (natRootFloor N q + 1)^q` whenever `0 < q`. -/
theorem lt_succ_natRootFloor_pow {q : ℕ} (hq : 0 < q) (N : ℕ) : N < (natRootFloor N q + 1) ^ q :=
  (natRootFloor_spec hq).2

/-- Upper bound for `natRootCeil`: `N ≤ (natRootCeil N q)^q` whenever `0 < q`. -/
theorem le_natRootCeil_pow {q : ℕ} (hq : 0 < q) (N : ℕ) : N ≤ (natRootCeil N q) ^ q := by
  unfold natRootCeil; dsimp only
  split_ifs with h
  · exact h.ge
  · exact (lt_succ_natRootFloor_pow hq N).le

/-- Outward-rounded scaled interval enclosing a rational number `q`. -/
def ofRat (S : ℕ) (q : ℚ) : ScaledInterval :=
  ⟨floorDiv (q.num * S) q.den, ceilDiv (q.num * S) q.den⟩

/-- Soundness of `ofRat` at any positive scale `S`. -/
theorem mem_ofRat {S : ℕ} (hS : 0 < S) (q : ℚ) : (ofRat S q).mem S (q : ℝ) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hlo := floorDiv_le_div (a := q.num * S) q.pos
  have hhi := div_le_ceilDiv (a := q.num * S) q.pos
  rw [mem_def, ofRat, div_le_iff₀ hS', le_div_iff₀ hS', Rat.cast_def q]
  simp only [Int.cast_mul, Int.cast_natCast] at hlo hhi
  exact ⟨by linarith [div_mul_eq_mul_div (q.num : ℝ) (q.den : ℝ) (S : ℝ)],
    by linarith [div_mul_eq_mul_div (q.num : ℝ) (q.den : ℝ) (S : ℝ)]⟩

/-- Exact scaled singleton interval enclosing an integer `z`. -/
def ofInt (S : ℕ) (z : ℤ) : ScaledInterval := ⟨z * S, z * S⟩

@[simp] lemma ofInt_lo (S : ℕ) (z : ℤ) : (ofInt S z).lo = z * S := rfl

@[simp] lemma ofInt_hi (S : ℕ) (z : ℤ) : (ofInt S z).hi = z * S := rfl

/-- Soundness of `ofInt` at any positive scale `S`. -/
theorem mem_ofInt {S : ℕ} (hS : 0 < S) (z : ℤ) : (ofInt S z).mem S (z : ℝ) := by
  have hS' : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  simp [mem_def, ofInt, mul_div_cancel_right₀ _ hS']

/-- Exact scaled interval addition. -/
def add (I J : ScaledInterval) : ScaledInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩

@[simp] lemma add_lo (I J : ScaledInterval) : (I.add J).lo = I.lo + J.lo := rfl

@[simp] lemma add_hi (I J : ScaledInterval) : (I.add J).hi = I.hi + J.hi := rfl

/-- Soundness of scaled interval addition. -/
theorem mem_add {S : ℕ} {I J : ScaledInterval} {x y : ℝ}
    (hx : I.mem S x) (hy : J.mem S y) : (I.add J).mem S (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [add_lo, add_hi, Int.cast_add, add_div] <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

/-- Exact scaled interval negation. -/
def neg (I : ScaledInterval) : ScaledInterval := ⟨-I.hi, -I.lo⟩

@[simp] lemma neg_lo (I : ScaledInterval) : I.neg.lo = -I.hi := rfl

@[simp] lemma neg_hi (I : ScaledInterval) : I.neg.hi = -I.lo := rfl

/-- Soundness of scaled interval negation. -/
theorem mem_neg {S : ℕ} {I : ScaledInterval} {x : ℝ} (hx : I.mem S x) : I.neg.mem S (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg_lo, neg_hi, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

/-- Exact scaled interval subtraction. -/
def sub (I J : ScaledInterval) : ScaledInterval := ⟨I.lo - J.hi, I.hi - J.lo⟩

@[simp] lemma sub_lo (I J : ScaledInterval) : (I.sub J).lo = I.lo - J.hi := rfl

@[simp] lemma sub_hi (I J : ScaledInterval) : (I.sub J).hi = I.hi - J.lo := rfl

/-- Soundness of scaled interval subtraction. -/
theorem mem_sub {S : ℕ} {I J : ScaledInterval} {x y : ℝ}
    (hx : I.mem S x) (hy : J.mem S y) : (I.sub J).mem S (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [sub_lo, sub_hi, Int.cast_sub, sub_div] <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

/-- Outward-rounded scaled interval multiplication. -/
def mul (S : ℕ) (I J : ScaledInterval) : ScaledInterval :=
  let p₁ := I.lo * J.lo; let p₂ := I.lo * J.hi
  let p₃ := I.hi * J.lo; let p₄ := I.hi * J.hi
  ⟨floorDiv (Min.min (Min.min p₁ p₂) (Min.min p₃ p₄)) S,
   ceilDiv (Max.max (Max.max p₁ p₂) (Max.max p₃ p₄)) S⟩

/-- Soundness of scaled interval multiplication at any positive scale `S`. -/
theorem mem_mul {S : ℕ} {I J : ScaledInterval} {x y : ℝ}
    (hS : 0 < S) (hx : I.mem S x) (hy : J.mem S y) : (I.mul S J).mem S (x * y) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hc := mul_mem_corners hx hy
  have hprod : ∀ a b : ℤ, ((a : ℝ) / S) * ((b : ℝ) / S) = ((a * b : ℤ) : ℝ) / S / S := fun a b ↦ by
    push_cast; field_simp
  simp only [hprod, min_div_div_right hS'.le, max_div_div_right hS'.le] at hc
  exact ⟨le_trans (div_le_div_of_nonneg_right (floorDiv_le_div hS) hS'.le)
    (by simpa only [Int.cast_min, Int.cast_mul] using hc.1),
    le_trans (by simpa only [Int.cast_max, Int.cast_mul] using hc.2)
      (div_le_div_of_nonneg_right (div_le_ceilDiv hS) hS'.le)⟩

/-- Partial outward-rounded scaled interval reciprocal, defined when `0 ∉ I`. -/
def inv? (S : ℕ) (I : ScaledInterval) : Option ScaledInterval :=
  let s2 : ℤ := (S : ℤ) * (S : ℤ)
  if 0 < I.lo then
    if 0 < I.hi then some ⟨floorDiv s2 I.hi.toNat, ceilDiv s2 I.lo.toNat⟩ else none
  else if I.hi < 0 then
    if I.lo < 0 then some (ScaledInterval.neg ⟨floorDiv s2 (-I.lo).toNat,
      ceilDiv s2 (-I.hi).toNat⟩) else none
  else none

private lemma mem_invPos {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (h1 : 0 < I.lo) (h2 : 0 < I.hi) (hx : I.mem S x) :
    (ScaledInterval.mk (floorDiv ((S : ℤ) * S) I.hi.toNat)
      (ceilDiv ((S : ℤ) * S) I.lo.toNat)).mem S x⁻¹ := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hloC : (I.lo.toNat : ℝ) = (I.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h1.le
  have hhiC : (I.hi.toNat : ℝ) = (I.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2.le
  have hloR : (0 : ℝ) < (I.lo : ℝ) / S := div_pos (Int.cast_pos.mpr h1) hS'
  have hloB : (floorDiv ((S : ℤ) * S) I.hi.toNat : ℝ) / S ≤ ((I.hi : ℝ) / S)⁻¹ := by
    have h := div_le_div_of_nonneg_right
      (floorDiv_le_div (a := (S : ℤ) * S) (by omega : 0 < I.hi.toNat)) hS'.le
    rw [hhiC] at h; convert h using 1; push_cast; field_simp
  have hhiB : ((I.lo : ℝ) / S)⁻¹ ≤ (ceilDiv ((S : ℤ) * S) I.lo.toNat : ℝ) / S := by
    have h := div_le_div_of_nonneg_right
      (div_le_ceilDiv (a := (S : ℤ) * S) (by omega : 0 < I.lo.toNat)) hS'.le
    rw [hloC] at h; convert h using 1; push_cast; field_simp
  exact ⟨le_trans hloB (inv_anti₀ (lt_of_lt_of_le hloR hx.1) hx.2),
    le_trans (inv_anti₀ hloR hx.1) hhiB⟩

/-- Soundness of scaled interval reciprocal at any positive scale `S`. -/
theorem mem_inv? {S : ℕ} {I K : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hK : I.inv? S = some K) (hx : I.mem S x) : K.mem S x⁻¹ := by
  unfold inv? at hK; dsimp only at hK
  split_ifs at hK with h1 h2 h3 h4
  · obtain rfl := Option.some.inj hK; exact mem_invPos hS h1 h2 hx
  · obtain rfl := Option.some.inj hK
    simpa [inv_neg, neg_neg] using
      mem_neg (mem_invPos hS (neg_pos.mpr h3) (neg_pos.mpr h4) (mem_neg hx))

/-- Positive-denominator outward-rounded scaled division helper `I / J` for `0 < J.lo, J.hi`. -/
def divPos (S : ℕ) (I J : ScaledInterval) : ScaledInterval :=
  ⟨floorDiv (I.lo * S) (if 0 ≤ I.lo then J.hi.toNat else J.lo.toNat),
   ceilDiv (I.hi * S) (if 0 ≤ I.hi then J.lo.toNat else J.hi.toNat)⟩

private lemma mem_divPos {S : ℕ} {I J : ScaledInterval} {x y : ℝ}
    (hS : 0 < S) (hJlo : 0 < J.lo) (hJhi : 0 < J.hi)
    (hx : I.mem S x) (hy : J.mem S y) : (divPos S I J).mem S (x / y) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hJloC : (J.lo.toNat : ℝ) = (J.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hJlo.le
  have hJhiC : (J.hi.toNat : ℝ) = (J.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hJhi.le
  have hJloR : (0 : ℝ) < (J.lo : ℝ) := Int.cast_pos.mpr hJlo
  have hJhiR : (0 : ℝ) < (J.hi : ℝ) := Int.cast_pos.mpr hJhi
  have hy0 : 0 < y := lt_of_lt_of_le (div_pos hJloR hS') hy.1
  have hx1 := (div_le_iff₀ hS').mp hx.1; have hx2 := (le_div_iff₀ hS').mp hx.2
  have hy1 := (div_le_iff₀ hS').mp hy.1; have hy2 := (le_div_iff₀ hS').mp hy.2
  have hstepLo : ∀ d : ℕ, 0 < d → (floorDiv (I.lo * S) d : ℝ) / S ≤ (I.lo : ℝ) / d := fun d hd ↦ by
    have h := div_le_div_of_nonneg_right (floorDiv_le_div (a := I.lo * S) hd) hS'.le
    convert h using 1; push_cast; field_simp
  have hstepHi : ∀ d : ℕ, 0 < d → (I.hi : ℝ) / d ≤ (ceilDiv (I.hi * S) d : ℝ) / S := fun d hd ↦ by
    have h := div_le_div_of_nonneg_right (div_le_ceilDiv (a := I.hi * S) hd) hS'.le
    convert h using 1; push_cast; field_simp
  constructor <;> dsimp only [divPos]
  · split_ifs with hIlo
    · refine le_trans (hstepLo J.hi.toNat (by omega)) ?_
      rw [hJhiC, div_le_div_iff₀ hJhiR hy0]; have : (0 : ℝ) ≤ I.lo := by exact_mod_cast hIlo
      nlinarith
    · refine le_trans (hstepLo J.lo.toNat (by omega)) ?_
      rw [hJloC, div_le_div_iff₀ hJloR hy0]
      have : (I.lo : ℝ) < 0 := Int.cast_lt_zero.mpr (by omega)
      nlinarith
  · split_ifs with hIhi
    · refine le_trans ?_ (hstepHi J.lo.toNat (by omega))
      rw [hJloC, div_le_div_iff₀ hy0 hJloR]
      have : (0 : ℝ) ≤ I.hi := by exact_mod_cast hIhi
      nlinarith
    · refine le_trans ?_ (hstepHi J.hi.toNat (by omega))
      rw [hJhiC, div_le_div_iff₀ hy0 hJhiR]
      have : (I.hi : ℝ) < 0 := Int.cast_lt_zero.mpr (by omega)
      nlinarith

/-- Partial outward-rounded scaled interval division `I / J`, defined when `0 ∉ J`. -/
def div? (S : ℕ) (I J : ScaledInterval) : Option ScaledInterval :=
  if 0 < J.lo then (if 0 < J.hi then some (divPos S I J) else none)
  else if J.hi < 0 then (if J.lo < 0 then some (divPos S I.neg J.neg) else none)
  else none

/-- Soundness of scaled interval division at any positive scale `S`. -/
theorem mem_div? {S : ℕ} {I J K : ScaledInterval} {x y : ℝ}
    (hS : 0 < S) (hK : I.div? S J = some K) (hx : I.mem S x) (hy : J.mem S y) :
    K.mem S (x / y) := by
  unfold div? at hK; split_ifs at hK with h1 h2 h3 h4
  · obtain rfl := Option.some.inj hK; exact mem_divPos hS h1 h2 hx hy
  · obtain rfl := Option.some.inj hK; rw [← neg_div_neg_eq]
    exact mem_divPos hS (neg_pos.mpr h3) (neg_pos.mpr h4) (mem_neg hx) (mem_neg hy)

/-- Outward-rounded scaled interval square, preserving nonnegativity when `0 ∈ I`. -/
def sq (S : ℕ) (I : ScaledInterval) : ScaledInterval :=
  ⟨if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else floorDiv (Min.min (I.lo * I.lo) (I.hi * I.hi)) S,
   ceilDiv (Max.max (I.lo * I.lo) (I.hi * I.hi)) S⟩

/-- Soundness of scaled interval squaring at any positive scale `S`. -/
theorem mem_sq {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hx : I.mem S x) : (I.sq S).mem S (x ^ 2) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hle : I.lo ≤ I.hi := lo_le_hi_of_mem hS hx
  constructor <;> dsimp only [sq]
  · split_ifs with h0
    · simp [sq_nonneg x]
    · have hcase : 0 < I.lo ∨ I.hi < 0 := by omega
      have hsq : min ((I.lo : ℝ) * I.lo) ((I.hi : ℝ) * I.hi) / S / S ≤ x ^ 2 := by
        rw [div_div, ← _root_.sq (I.lo : ℝ), ← _root_.sq (I.hi : ℝ), ← _root_.sq (S : ℝ)]
        rcases hcase with hpos | hneg
        · refine le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg (S : ℝ))) ?_
          rw [← div_pow]; exact pow_le_pow_left₀ (div_pos (Int.cast_pos.mpr hpos) hS').le hx.1 2
        · refine le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg (S : ℝ))) ?_
          rw [← div_pow, ← neg_sq, ← neg_sq x]
          exact pow_le_pow_left₀
            (neg_pos.mpr (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hneg) hS')).le
            (neg_le_neg hx.2) 2
      exact le_trans (div_le_div_of_nonneg_right
        (floorDiv_le_div (a := Min.min (I.lo * I.lo) (I.hi * I.hi)) hS) hS'.le)
        (by simpa only [Int.cast_min, Int.cast_mul] using hsq)
  · have hsq : x ^ 2 ≤ max ((I.lo : ℝ) * I.lo) ((I.hi : ℝ) * I.hi) / S / S := by
      rw [div_div, ← _root_.sq (I.lo : ℝ), ← _root_.sq (I.hi : ℝ), ← _root_.sq (S : ℝ)]
      rcases le_total 0 x with hx0 | hx0
      · refine le_trans (pow_le_pow_left₀ hx0 hx.2 2) ?_
        rw [div_pow]; exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg (S : ℝ))
      · rw [← neg_sq x]
        refine le_trans (pow_le_pow_left₀ (neg_nonneg.mpr hx0) (neg_le_neg hx.1) 2) ?_
        rw [neg_sq, div_pow]; exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg (S : ℝ))
    exact le_trans (by simpa only [Int.cast_max, Int.cast_mul] using hsq)
      (div_le_div_of_nonneg_right
        (div_le_ceilDiv (a := Max.max (I.lo * I.lo) (I.hi * I.hi)) hS) hS'.le)

/-- Structurally recursive binary exponentiation helper for `ScaledInterval.pow`. -/
def powAux (S : ℕ) (base acc : ScaledInterval) : ℕ → ℕ → ScaledInterval
  | 0, _ => acc
  | _ + 1, 0 => acc
  | fuel + 1, n + 1 =>
    if (n + 1) % 2 = 0 then powAux S (sq S base) acc fuel ((n + 1) / 2)
    else powAux S (sq S base) (mul S acc base) fuel ((n + 1) / 2)

private lemma mem_powAux {S : ℕ} (hS : 0 < S) :
    ∀ (fuel n : ℕ) (base acc : ScaledInterval) (x y : ℝ),
      n ≤ fuel → base.mem S x → acc.mem S y → (powAux S base acc fuel n).mem S (y * x ^ n)
  | 0, n, _, acc, x, y, hn, _, hy => by
    have : n = 0 := by omega
    subst this; simpa [powAux] using hy
  | _ + 1, 0, _, acc, x, y, _, _, hy => by simpa [powAux] using hy
  | fuel + 1, n + 1, base, acc, x, y, hn, hx, hy => by
    dsimp only [powAux]
    have hhalf : (n + 1) / 2 ≤ fuel := by omega
    have hsq : (sq S base).mem S (x ^ 2) := mem_sq hS hx
    split_ifs with heven
    · rw [show y * x ^ (n + 1) = y * (x ^ 2) ^ ((n + 1) / 2) by rw [← pow_mul]; congr 2; omega]
      exact mem_powAux hS fuel ((n + 1) / 2) (sq S base) acc (x ^ 2) y hhalf hsq hy
    · rw [show y * x ^ (n + 1) = (y * x) * (x ^ 2) ^ ((n + 1) / 2) by
        rw [← pow_mul, mul_assoc, ← pow_succ']; congr 2; omega]
      exact mem_powAux hS fuel ((n + 1) / 2) (sq S base) (mul S acc base) (x ^ 2) (y * x)
        hhalf hsq (mem_mul hS hy hx)

/-- Outward-rounded natural power `I^k` via structurally recursive binary exponentiation. -/
def pow (S : ℕ) (I : ScaledInterval) : ℕ → ScaledInterval
  | 0 => ofInt S 1
  | 1 => I
  | 2 => sq S I
  | k => powAux S I (ofInt S 1) k k

/-- Soundness of scaled interval natural powers at any positive scale `S`. -/
theorem mem_pow {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hx : I.mem S x) (k : ℕ) : (I.pow S k).mem S (x ^ k) := by
  match k with
  | 0 => simpa [pow] using mem_ofInt hS 1
  | 1 => simpa [pow] using hx
  | 2 => exact mem_sq hS hx
  | k + 3 =>
    simpa [pow] using mem_powAux hS (k + 3) (k + 3) I (ofInt S 1) x 1 le_rfl hx
      (by simpa using mem_ofInt hS 1)

/-- Pointwise minimum of two scaled intervals. -/
def min (I J : ScaledInterval) : ScaledInterval := ⟨Min.min I.lo J.lo, Min.min I.hi J.hi⟩

@[simp] lemma min_lo (I J : ScaledInterval) : (I.min J).lo = Min.min I.lo J.lo := rfl

@[simp] lemma min_hi (I J : ScaledInterval) : (I.min J).hi = Min.min I.hi J.hi := rfl

/-- Soundness of scaled interval minimum. -/
theorem mem_min {S : ℕ} {I J : ScaledInterval} {x y : ℝ}
    (hx : I.mem S x) (hy : J.mem S y) : (I.min J).mem S (Min.min x y) := by
  simp only [mem_def, min_lo, min_hi, Int.cast_min, ← min_div_div_right (Nat.cast_nonneg S)]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

/-- Pointwise maximum of two scaled intervals. -/
def max (I J : ScaledInterval) : ScaledInterval := ⟨Max.max I.lo J.lo, Max.max I.hi J.hi⟩

@[simp] lemma max_lo (I J : ScaledInterval) : (I.max J).lo = Max.max I.lo J.lo := rfl

@[simp] lemma max_hi (I J : ScaledInterval) : (I.max J).hi = Max.max I.hi J.hi := rfl

/-- Soundness of scaled interval maximum. -/
theorem mem_max {S : ℕ} {I J : ScaledInterval} {x y : ℝ}
    (hx : I.mem S x) (hy : J.mem S y) : (I.max J).mem S (Max.max x y) := by
  simp only [mem_def, max_lo, max_hi, Int.cast_max, ← max_div_div_right (Nat.cast_nonneg S)]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

/-- Positive part `max I 0` of a scaled interval. -/
def posPart (I : ScaledInterval) : ScaledInterval := ⟨Max.max I.lo 0, Max.max I.hi 0⟩

@[simp] lemma posPart_lo (I : ScaledInterval) : I.posPart.lo = Max.max I.lo 0 := rfl

@[simp] lemma posPart_hi (I : ScaledInterval) : I.posPart.hi = Max.max I.hi 0 := rfl

/-- Soundness of scaled interval positive part. -/
theorem mem_posPart {S : ℕ} {I : ScaledInterval} {x : ℝ} (hx : I.mem S x) :
    I.posPart.mem S (Max.max x 0) := by
  simp only [mem_def, posPart_lo, posPart_hi, Int.cast_max, Int.cast_zero,
    ← max_div_div_right (Nat.cast_nonneg S), zero_div]
  exact ⟨max_le_max_right 0 hx.1, max_le_max_right 0 hx.2⟩

/-- Absolute value enclosure of a scaled interval. -/
def abs (I : ScaledInterval) : ScaledInterval :=
  ⟨Max.max 0 (Max.max I.lo (-I.hi)), Max.max (-I.lo) I.hi⟩

/-- Soundness of scaled interval absolute value. -/
theorem mem_abs {S : ℕ} {I : ScaledInterval} {x : ℝ} (hx : I.mem S x) : I.abs.mem S |x| := by
  simp only [mem_def, abs, Int.cast_max, Int.cast_zero, Int.cast_neg,
    ← max_div_div_right (Nat.cast_nonneg S), zero_div, neg_div]
  refine ⟨max_le (abs_nonneg x) (max_le (le_trans hx.1 (le_abs_self x))
    (le_trans (neg_le_neg hx.2) (neg_le_abs x))), abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hx.1, le_max_left (-((I.lo : ℝ) / S)) ((I.hi : ℝ) / S)]
  · linarith [hx.2, le_max_right (-((I.lo : ℝ) / S)) ((I.hi : ℝ) / S)]

/-- Partial outward-rounded scaled square root enclosure using structurally recursive integer roots
for fast kernel reduction, defined when `0 ≤ I.lo`. -/
def sqrt? (S : ℕ) (I : ScaledInterval) : Option ScaledInterval :=
  if 0 ≤ I.lo then
    some ⟨(natRootFloor (I.lo.toNat * S) 2 : ℤ), (natRootCeil (I.hi.toNat * S) 2 : ℤ)⟩
  else none

/-- Soundness of scaled interval square root at any positive scale `S`. -/
theorem mem_sqrt? {S : ℕ} {I K : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hK : I.sqrt? S = some K) (hx : I.mem S x) : K.mem S (Real.sqrt x) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  unfold sqrt? at hK; split_ifs at hK with hlo; obtain rfl := Option.some.inj hK
  have hhi : 0 ≤ I.hi := le_trans hlo (lo_le_hi_of_mem hS hx)
  have hloC : (I.lo.toNat : ℝ) = (I.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hlo
  have hhiC : (I.hi.toNat : ℝ) = (I.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi
  constructor <;> dsimp only
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ hx.1)
    have hsq : ((natRootFloor (I.lo.toNat * S) 2 : ℤ) : ℝ) ^ 2 ≤ (I.lo.toNat : ℝ) * S := by
      exact_mod_cast natRootFloor_pow_le (by decide : 0 < 2) (I.lo.toNat * S)
    rw [div_pow, ← hloC, div_le_div_iff₀ (sq_pos_of_pos hS') hS']; nlinarith
  · rw [Real.sqrt_le_left (div_nonneg (by positivity) hS'.le)]
    refine le_trans hx.2 ?_
    have hsq : (I.hi.toNat : ℝ) * S ≤ ((natRootCeil (I.hi.toNat * S) 2 : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast le_natRootCeil_pow (by decide : 0 < 2) (I.hi.toNat * S)
    rw [div_pow, ← hhiC, div_le_div_iff₀ hS' (sq_pos_of_pos hS')]; nlinarith

/-- Partial outward-rounded scaled rational power `I^(p/q)`, defined when `0 < q` and `0 ≤ I.lo`. -/
def rpowRat? (S : ℕ) (p q : ℕ) (I : ScaledInterval) : Option ScaledInterval :=
  if 0 < q ∧ 0 ≤ I.lo then
    let sp := S ^ p; let sq := S ^ q
    some ⟨(natRootFloor (I.lo.toNat ^ p * sq / sp) q : ℤ),
          (natRootCeil ((I.hi.toNat ^ p * sq + sp - 1) / sp) q : ℤ)⟩
  else none

/-- Soundness of scaled interval rational power `x^(p/q)` at any positive scale `S`. -/
theorem mem_rpowRat? {S p q : ℕ} {I K : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hK : I.rpowRat? S p q = some K) (hx : I.mem S x) :
    K.mem S (x ^ ((p : ℝ) / q)) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  unfold rpowRat? at hK; split_ifs at hK with hcond
  obtain ⟨hq, hlo⟩ := hcond; obtain rfl := Option.some.inj hK
  have hhi : 0 ≤ I.hi := le_trans hlo (lo_le_hi_of_mem hS hx)
  have hloC : (I.lo.toNat : ℝ) = (I.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hlo
  have hhiC : (I.hi.toNat : ℝ) = (I.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi
  have hloN : (natRootFloor (I.lo.toNat ^ p * S ^ q / S ^ p) q) ^ q * S ^ p ≤
      I.lo.toNat ^ p * S ^ q :=
    le_trans (Nat.mul_le_mul_right (S ^ p) (natRootFloor_pow_le hq _)) (Nat.div_mul_le_self _ _)
  have hceilN : I.hi.toNat ^ p * S ^ q ≤
      ((I.hi.toNat ^ p * S ^ q + S ^ p - 1) / S ^ p) * S ^ p := by
    have := Nat.div_add_mod (I.hi.toNat ^ p * S ^ q + S ^ p - 1) (S ^ p)
    have := Nat.mod_lt (I.hi.toNat ^ p * S ^ q + S ^ p - 1) (pow_pos hS p)
    have := Nat.mul_comm (S ^ p) ((I.hi.toNat ^ p * S ^ q + S ^ p - 1) / S ^ p)
    omega
  have hhiN : I.hi.toNat ^ p * S ^ q ≤
      (natRootCeil ((I.hi.toNat ^ p * S ^ q + S ^ p - 1) / S ^ p) q) ^ q * S ^ p :=
    le_trans hceilN (Nat.mul_le_mul_right (S ^ p) (le_natRootCeil_pow hq _))
  refine rpow_div_mem_of_pow_le hq
    (div_nonneg (by exact_mod_cast hlo) hS'.le) (div_nonneg (by positivity) hS'.le) ?_ ?_ hx.1 hx.2
  · dsimp only; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hS' q) (pow_pos hS' p), ← hloC]
    exact_mod_cast hloN
  · dsimp only; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hS' p) (pow_pos hS' q), ← hhiC]
    exact_mod_cast hhiN

/-- Decidable check that every real enclosed by `I` is strictly positive (at scale `S > 0`). -/
def isPos (I : ScaledInterval) : Bool := decide (0 < I.lo)

/-- Decidable check that every real enclosed by `I` is nonnegative (at scale `S > 0`). -/
def isNonneg (I : ScaledInterval) : Bool := decide (0 ≤ I.lo)

/-- Decidable check that every real enclosed by `I` is strictly negative (at scale `S > 0`). -/
def isNeg (I : ScaledInterval) : Bool := decide (I.hi < 0)

/-- Decidable check that every real in `I` is strictly less than every real in `J` (`S > 0`). -/
def lt (I J : ScaledInterval) : Bool := decide (I.hi < J.lo)

@[simp] lemma isPos_eq_true (I : ScaledInterval) : I.isPos = true ↔ 0 < I.lo := by simp [isPos]

@[simp] lemma isNonneg_eq_true (I : ScaledInterval) : I.isNonneg = true ↔ 0 ≤ I.lo := by
  simp [isNonneg]

@[simp] lemma isNeg_eq_true (I : ScaledInterval) : I.isNeg = true ↔ I.hi < 0 := by simp [isNeg]

@[simp] lemma lt_eq_true (I J : ScaledInterval) : I.lt J = true ↔ I.hi < J.lo := by simp [lt]

/-- Soundness of `isPos` at any positive scale `S`. -/
theorem pos_of_isPos {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (h : I.isPos = true) (hx : I.mem S x) : 0 < x :=
  lt_of_lt_of_le (div_pos (Int.cast_pos.mpr ((isPos_eq_true I).mp h)) (Nat.cast_pos.mpr hS)) hx.1

/-- Soundness of `isNonneg` at any positive scale `S`. -/
theorem nonneg_of_isNonneg {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (h : I.isNonneg = true) (hx : I.mem S x) : 0 ≤ x :=
  le_trans (div_nonneg (by exact_mod_cast (isNonneg_eq_true I).mp h)
    (Nat.cast_pos.mpr hS).le) hx.1

/-- Soundness of `isNeg` at any positive scale `S`. -/
theorem neg_of_isNeg {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (h : I.isNeg = true) (hx : I.mem S x) : x < 0 :=
  lt_of_le_of_lt hx.2
    (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr ((isNeg_eq_true I).mp h)) (Nat.cast_pos.mpr hS))

/-- Soundness of strict interval comparison `lt` at any positive scale `S`. -/
theorem lt_of_lt {S : ℕ} {I J : ScaledInterval} {x y : ℝ}
    (hS : 0 < S) (h : I.lt J = true) (hx : I.mem S x) (hy : J.mem S y) : x < y :=
  lt_of_le_of_lt hx.2 (lt_of_lt_of_le
    (div_lt_div_of_pos_right (Int.cast_lt.mpr ((lt_eq_true I J).mp h)) (Nat.cast_pos.mpr hS)) hy.1)

end ScaledInterval

/-! ### Part C: Rational domain coverage checkers -/

namespace Rat

/-- Decidable check that a list of rational segments `[u, v]` sequentially covers `[a, b]`. -/
def coversIcc (a b : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide (b < a)
  | (u, v) :: rest =>
    if decide (b < a) then true
    else if decide (u ≤ a) then
      if decide (b ≤ v) then true
      else coversIcc (Max.max a v) b rest
    else false

/-- Soundness of 1D rational segment coverage: if `coversIcc a b segs = true`, then every real
`x ∈ [a, b]` lies in at least one segment `(u, v) ∈ segs`. -/
theorem mem_of_coversIcc {a b : ℚ} {segs : List (ℚ × ℚ)} {x : ℝ}
    (hcov : coversIcc a b segs = true) (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) :
    ∃ seg ∈ segs, (seg.1 : ℝ) ≤ x ∧ x ≤ (seg.2 : ℝ) := by
  induction segs generalizing a with
  | nil =>
    simp only [coversIcc, decide_eq_true_eq] at hcov
    linarith [Rat.cast_lt (K := ℝ).mpr hcov]
  | cons seg rest ih =>
    rcases seg with ⟨u, v⟩; simp only [coversIcc] at hcov
    split_ifs at hcov with hba hua hbv
    · linarith [Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true hba)]
    · exact ⟨(u, v), List.mem_cons_self,
        le_trans (Rat.cast_le.mpr (of_decide_eq_true hua)) ha,
        le_trans hb (Rat.cast_le.mpr (of_decide_eq_true hbv))⟩
    · rcases le_total x (v : ℝ) with hxv | hvx
      · exact ⟨(u, v), List.mem_cons_self,
          le_trans (Rat.cast_le.mpr (of_decide_eq_true hua)) ha, hxv⟩
      · obtain ⟨s, hs, h1, h2⟩ := ih hcov (by rw [Rat.cast_max]; exact max_le ha hvx)
        exact ⟨s, List.mem_cons_of_mem _ hs, h1, h2⟩

/-- Decidable check that a list of horizontal strips `(x₀, x₁, ySegs)` covers `[a, b] × [c, d]`. -/
def coversBox (a b c d : ℚ) (strips : List (ℚ × ℚ × List (ℚ × ℚ))) : Bool :=
  if decide (b < a) || decide (d < c) then true
  else
    coversIcc a b (strips.map fun s ↦ (s.1, s.2.1)) &&
      strips.all fun s ↦ coversIcc c d s.2.2

/-- Soundness of 2D rational box coverage: if `coversBox a b c d strips = true`, then every real
pair `(x, y) ∈ [a, b] × [c, d]` lies in some rectangle `[s.1, s.2.1] × [seg.1, seg.2]` of
`strips`. -/
theorem mem_of_coversBox {a b c d : ℚ} {strips : List (ℚ × ℚ × List (ℚ × ℚ))} {x y : ℝ}
    (hcov : coversBox a b c d strips = true)
    (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hyc : (c : ℝ) ≤ y) (hyd : y ≤ (d : ℝ)) :
    ∃ s ∈ strips, ∃ seg ∈ s.2.2,
      (s.1 : ℝ) ≤ x ∧ x ≤ (s.2.1 : ℝ) ∧ (seg.1 : ℝ) ≤ y ∧ y ≤ (seg.2 : ℝ) := by
  have hba : ¬ (b < a) := fun h ↦ by linarith [Rat.cast_lt (K := ℝ).mpr h]
  have hdc : ¬ (d < c) := fun h ↦ by linarith [Rat.cast_lt (K := ℝ).mpr h]
  simp only [coversBox, decide_eq_false hba, decide_eq_false hdc, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcov
  obtain ⟨p, hp, hpx1, hpx2⟩ := mem_of_coversIcc hcov.1 hxa hxb
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  obtain ⟨seg, hseg, hpy1, hpy2⟩ := mem_of_coversIcc (List.all_eq_true.mp hcov.2 s hs) hyc hyd
  exact ⟨s, hs, seg, hseg, hpx1, hpx2, hpy1, hpy2⟩

end Rat

/-! ### Kernel reduction smoke tests (`by decide`) -/

private theorem scaledInterval_mul_decide_test :
    ScaledInterval.mul 1000 ⟨1500, 2500⟩ ⟨-3000, 4000⟩ = ⟨-7500, 10000⟩ := by decide

private theorem scaledInterval_div_decide_test :
    ScaledInterval.div? 1000 ⟨1000, 2000⟩ ⟨3000, 3000⟩ = some ⟨333, 667⟩ := by decide

private theorem scaledInterval_sqrt_decide_test :
    ScaledInterval.sqrt? 1000 ⟨2000, 2000⟩ = some ⟨1414, 1415⟩ := by decide

private theorem scaledInterval_rpowRat_decide_test :
    ScaledInterval.rpowRat? 1000 2 3 ⟨8000, 8000⟩ = some ⟨4000, 4000⟩ := by decide

private theorem scaledInterval_rpowRat_inexact_decide_test :
    ScaledInterval.rpowRat? 1000 1 3 ⟨2000, 2000⟩ = some ⟨1259, 1260⟩ := by decide

private theorem scaledInterval_pow_decide_test :
    ScaledInterval.pow 1000 ⟨-1000, 2000⟩ 4 = ⟨0, 16000⟩ := by decide

private theorem rat_coversBox_decide_test :
    Rat.coversBox 0 2 0 2 [(0, 1, [(0, 1), (1, 2)]), (1, 2, [(0, 2)])] = true := by decide
