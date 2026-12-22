module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.ComplexInterval
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval

/-!
# Horner Polynomial Evaluation and Interval Horner Enclosures

Generic tail-recursive Horner polynomial evaluation, algebraic exactness over arbitrary
commutative semirings, inclusion soundness for interval arithmetic carriers, linear arithmetic
operation complexity, concrete interval Horner evaluators (`RealInterval`, `RatInterval`,
`ComplexRectInterval`, `ComplexDiscInterval`, `RatComplexRect`, and computable fixed-point
`ScaledComplexRect`), and midpoint-radius growth bounds on `ComplexDiscInterval` including zero
degree amplification on the unit circle.

## Main declarations

- `NumericalAnalysis.hornerAux`, `NumericalAnalysis.hornerEval`,
  `NumericalAnalysis.hornerAux_zero`, `NumericalAnalysis.hornerAux_succ`,
  `NumericalAnalysis.hornerEval_def`, `NumericalAnalysis.hornerEval_zero`.
- `NumericalAnalysis.hornerAux_eq_sum`, `NumericalAnalysis.hornerEval_eq_sum`,
  `NumericalAnalysis.hornerEval_eq_poly_eval`, `NumericalAnalysis.hornerAux_mem_of_sound`,
  `NumericalAnalysis.hornerEval_mem_of_sound`.
- `NumericalAnalysis.hornerAuxOpCount`, `NumericalAnalysis.hornerOpCount`,
  `NumericalAnalysis.hornerOpCount_def`, `NumericalAnalysis.hornerOpCount_eq`,
  `NumericalAnalysis.hornerOpCount_isBigO`.
- `NumericalAnalysis.ScaledComplexRect`, `NumericalAnalysis.ScaledComplexRect.mem`,
  `NumericalAnalysis.ScaledComplexRect.instNontrivial`,
  `NumericalAnalysis.ScaledComplexRect.exists_not_mem`,
  `NumericalAnalysis.ScaledComplexRect.mem_of_le`,
  `NumericalAnalysis.ScaledComplexRect.ofRealScaled`,
  `NumericalAnalysis.ScaledComplexRect.ofScaledInterval` (compat alias),
  `NumericalAnalysis.ScaledComplexRect.ofInt`, `NumericalAnalysis.ScaledComplexRect.ofRat`,
  `NumericalAnalysis.ScaledComplexRect.rePart`, `NumericalAnalysis.ScaledComplexRect.imPart`,
  `NumericalAnalysis.ScaledComplexRect.add`, `NumericalAnalysis.ScaledComplexRect.neg`,
  `NumericalAnalysis.ScaledComplexRect.sub`, `NumericalAnalysis.ScaledComplexRect.conj`,
  `NumericalAnalysis.ScaledComplexRect.mul`, `NumericalAnalysis.ScaledComplexRect.horner`,
  `NumericalAnalysis.ScaledComplexRect.mem_add`, `NumericalAnalysis.ScaledComplexRect.mem_mul`,
  `NumericalAnalysis.ScaledComplexRect.mem_horner`,
  `NumericalAnalysis.ScaledComplexRect.mem_rePart`,
  `NumericalAnalysis.ScaledComplexRect.toComplexRectAtScale`,
  `NumericalAnalysis.ScaledComplexRect.mem_toComplexRectAtScale`,
  `NumericalAnalysis.ScaledComplexRect.toComplexRectAtScale_ofRealScaled`,
  `NumericalAnalysis.ScaledComplexRect.ofRealScaled_unordered_not_mem`.
- `NumericalAnalysis.RatInterval.horner`, `NumericalAnalysis.RatInterval.mem_horner`,
  `NumericalAnalysis.RatComplexRect.horner`, `NumericalAnalysis.RatComplexRect.mem_horner`,
  `NumericalAnalysis.RealInterval.horner`, `NumericalAnalysis.RealInterval.mem_horner`,
  `NumericalAnalysis.ComplexRectInterval.horner`,
  `NumericalAnalysis.ComplexRectInterval.mem_horner`,
  `NumericalAnalysis.ComplexDiscInterval.horner`,
  `NumericalAnalysis.ComplexDiscInterval.mem_horner`.
- `NumericalAnalysis.ComplexDiscInterval.hornerAux_rad_of_rad_zero`,
  `NumericalAnalysis.ComplexDiscInterval.horner_rad_of_rad_zero`,
  `NumericalAnalysis.ComplexDiscInterval.norm_hornerAux_mid_le`,
  `NumericalAnalysis.ComplexDiscInterval.hornerAux_rad_le`,
  `NumericalAnalysis.ComplexDiscInterval.horner_rad_le_sum`,
  `NumericalAnalysis.ComplexDiscInterval.horner_rad_le`,
  `NumericalAnalysis.ComplexDiscInterval.horner_rad_le_of_rad_zero`,
  `NumericalAnalysis.ComplexDiscInterval.horner_unit_circle_witness`.

## References

* Jared L. Aurentz, Behnam Hashemi, *The Laurent-Horner method for validated evaluation of
  Chebyshev expansions*, arXiv:2409.14952 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### Part A: Generic Horner recursion, exactness, and inclusion soundness -/

/-- Auxiliary tail-recursive Horner step over a type `α` equipped with binary addition `add` and
multiplication `mul`:
`hornerAux add mul c x 0 acc = acc` and
`hornerAux add mul c x (k + 1) acc = hornerAux add mul c x k (add (mul x acc) (c k))`. -/
def hornerAux {α : Type*} (add mul : α → α → α) (c : ℕ → α) (x : α) : ℕ → α → α
  | 0, acc => acc
  | k + 1, acc => hornerAux add mul c x k (add (mul x acc) (c k))

/-- Degree-`n` Horner polynomial evaluation over `(α, add, mul)` initialized with accumulator
`c n`. -/
def hornerEval {α : Type*} (add mul : α → α → α) (n : ℕ) (c : ℕ → α) (x : α) : α :=
  hornerAux add mul c x n (c n)

/-- Base case of `hornerAux` at zero remaining steps. -/
@[simp, grind =]
lemma hornerAux_zero {α : Type*} (add mul : α → α → α) (c : ℕ → α) (x : α) (acc : α) :
    hornerAux add mul c x 0 acc = acc := rfl

/-- Step case of `hornerAux` at `k + 1` remaining steps. -/
@[simp, grind =]
lemma hornerAux_succ {α : Type*} (add mul : α → α → α) (c : ℕ → α) (x : α)
    (k : ℕ) (acc : α) :
    hornerAux add mul c x (k + 1) acc =
      hornerAux add mul c x k (add (mul x acc) (c k)) := rfl

/-- Definitional expansion of `hornerEval` in terms of `hornerAux`. -/
theorem hornerEval_def {α : Type*} (add mul : α → α → α) (n : ℕ) (c : ℕ → α) (x : α) :
    hornerEval add mul n c x = hornerAux add mul c x n (c n) := rfl

/-- Degree-zero Horner evaluation returns `c 0`. -/
@[simp, grind =]
theorem hornerEval_zero {α : Type*} (add mul : α → α → α) (c : ℕ → α) (x : α) :
    hornerEval add mul 0 c x = c 0 := rfl

/-- Algebraic invariant of `hornerAux` over any commutative semiring `R`:
`hornerAux (· + ·) (· * ·) c x m acc = x ^ m * acc + ∑ k ∈ Finset.range m, c k * x ^ k`. -/
theorem hornerAux_eq_sum {R : Type*} [CommSemiring R] (c : ℕ → R) (x : R) :
    ∀ (m : ℕ) (acc : R),
      hornerAux (· + ·) (· * ·) c x m acc = x ^ m * acc + ∑ k ∈ Finset.range m, c k * x ^ k
  | 0, acc => by simp
  | k + 1, acc => by
    rw [hornerAux_succ, hornerAux_eq_sum c x k (x * acc + c k), Finset.sum_range_succ, pow_succ]
    ring

/-- Exact algebraic equivalence between Horner evaluation and the monomial sum
`∑ k ∈ Finset.range (n + 1), c k * x ^ k` over any commutative semiring `R`. -/
theorem hornerEval_eq_sum {R : Type*} [CommSemiring R] (n : ℕ) (c : ℕ → R) (x : R) :
    hornerEval (· + ·) (· * ·) n c x = ∑ k ∈ Finset.range (n + 1), c k * x ^ k := by
  rw [hornerEval_def, hornerAux_eq_sum, Finset.sum_range_succ]
  ring

/-- Exact equivalence between Horner evaluation and `Polynomial.eval` of
`∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.X ^ k` over any commutative semiring
`R`. -/
theorem hornerEval_eq_poly_eval {R : Type*} [CommSemiring R] (n : ℕ) (c : ℕ → R) (x : R) :
    hornerEval (· + ·) (· * ·) n c x =
      (∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.X ^ k).eval x := by
  rw [hornerEval_eq_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Inclusion-soundness invariant for `hornerAux`: if `addI` and `mulI` preserve `mem`, `Z` encloses
`z`, `A` encloses `a`, and `C k` encloses `c k` for all `k < m`, then `hornerAux addI mulI C Z m A`
encloses `hornerAux (· + ·) (· * ·) c z m a`. -/
theorem hornerAux_mem_of_sound {R I : Type*} [CommSemiring R]
    (mem : I → R → Prop) (addI mulI : I → I → I)
    (hAdd : ∀ {A B x y}, mem A x → mem B y → mem (addI A B) (x + y))
    (hMul : ∀ {A B x y}, mem A x → mem B y → mem (mulI A B) (x * y))
    {m : ℕ} {C : ℕ → I} {c : ℕ → R} {Z : I} {z : R} {A : I} {a : R}
    (hz : mem Z z) (ha : mem A a) (hc : ∀ k < m, mem (C k) (c k)) :
    mem (hornerAux addI mulI C Z m A) (hornerAux (· + ·) (· * ·) c z m a) := by
  induction m generalizing A a with
  | zero => exact ha
  | succ k ih =>
    rw [hornerAux_succ, hornerAux_succ]
    exact ih (hAdd (hMul hz ha) (hc k (Nat.lt_succ_self k)))
      fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)

/-- Generic inclusion soundness of interval Horner evaluation over any commutative semiring `R`:
if `addI` and `mulI` preserve `mem`, `Z` encloses `z`, and `C k` encloses `c k` for all `k ≤ n`,
then `hornerEval addI mulI n C Z` encloses `∑ k ∈ Finset.range (n + 1), c k * z ^ k`. -/
theorem hornerEval_mem_of_sound {R I : Type*} [CommSemiring R]
    (mem : I → R → Prop) (addI mulI : I → I → I)
    (hAdd : ∀ {A B x y}, mem A x → mem B y → mem (addI A B) (x + y))
    (hMul : ∀ {A B x y}, mem A x → mem B y → mem (mulI A B) (x * y))
    {n : ℕ} {C : ℕ → I} {c : ℕ → R} {Z : I} {z : R}
    (hz : mem Z z) (hc : ∀ k ≤ n, mem (C k) (c k)) :
    mem (hornerEval addI mulI n C Z) (∑ k ∈ Finset.range (n + 1), c k * z ^ k) := by
  rw [← hornerEval_eq_sum n c z, hornerEval_def, hornerEval_def]
  exact hornerAux_mem_of_sound mem addI mulI hAdd hMul hz (hc n le_rfl)
    fun k hk ↦ hc k hk.le

/-! ### Part B: Operation count and `O(n)` complexity -/

/-- Arithmetic operation count (one multiplication and one addition per step) of `hornerAux`
over `k` recursion steps. -/
def hornerAuxOpCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerAuxOpCount k + 2

/-- Arithmetic operation count of degree-`n` Horner polynomial evaluation. -/
def hornerOpCount (n : ℕ) : ℕ := hornerAuxOpCount n

/-- Base case of `hornerAuxOpCount` at `0`. -/
@[simp, grind =]
lemma hornerAuxOpCount_zero : hornerAuxOpCount 0 = 0 := rfl

/-- Step case of `hornerAuxOpCount` at `k + 1`. -/
@[simp, grind =]
lemma hornerAuxOpCount_succ (k : ℕ) : hornerAuxOpCount (k + 1) = hornerAuxOpCount k + 2 := rfl

/-- Definitional expansion of `hornerOpCount`. -/
theorem hornerOpCount_def (n : ℕ) : hornerOpCount n = hornerAuxOpCount n := rfl

/-- Degree-zero Horner evaluation performs `0` arithmetic operations. -/
@[simp, grind =]
theorem hornerOpCount_zero : hornerOpCount 0 = 0 := rfl

/-- Exact operation count of degree-`n` Horner evaluation: `2 * n` arithmetic operations. -/
theorem hornerOpCount_eq (n : ℕ) : hornerOpCount n = 2 * n := by
  rw [hornerOpCount_def]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [hornerAuxOpCount_succ, ih]
    omega

/-- Linear asymptotic complexity of Horner evaluation: `hornerOpCount n = O(n)` as `n → ∞`. -/
theorem hornerOpCount_isBigO :
    (fun n : ℕ ↦ (hornerOpCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [hornerOpCount_eq, Nat.cast_mul, Nat.cast_ofNat,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n)]

/-! ### Part C: Computable `ScaledComplexRect` and computable Horner evaluators -/

/-- Proof-free integer-scaled complex rectangle `[re.lo / S, re.hi / S] × [im.lo / S, im.hi / S]`
for fast kernel-reducible complex interval arithmetic (`by decide`). -/
@[ext]
structure ScaledComplexRect where
  /-- Scaled integer interval enclosing the real part. -/
  re : ScaledInterval
  /-- Scaled integer interval enclosing the imaginary part. -/
  im : ScaledInterval
  deriving DecidableEq, Repr

namespace ScaledComplexRect

/-- Complex-number enclosure predicate at scale `S`: `z.re ∈ Z.re` and `z.im ∈ Z.im`. -/
def mem (S : ℕ) (Z : ScaledComplexRect) (z : ℂ) : Prop :=
  Z.re.mem S z.re ∧ Z.im.mem S z.im

/-- Definitional characterization of scaled complex rectangular membership. -/
theorem mem_def (S : ℕ) (Z : ScaledComplexRect) (z : ℂ) :
    Z.mem S z ↔ Z.re.mem S z.re ∧ Z.im.mem S z.im := Iff.rfl

/-- Simplification of membership for a constructor application `ScaledComplexRect.mk`. -/
@[simp, grind =]
lemma mem_mk (S : ℕ) (re im : ScaledInterval) (z : ℂ) :
    (ScaledComplexRect.mk re im).mem S z ↔ re.mem S z.re ∧ im.mem S z.im := Iff.rfl

/-- Real-part membership extracted from scaled complex rectangular membership. -/
theorem mem_re {S : ℕ} {Z : ScaledComplexRect} {z : ℂ} (hz : Z.mem S z) : Z.re.mem S z.re :=
  hz.1

/-- Imaginary-part membership extracted from scaled complex rectangular membership. -/
theorem mem_im {S : ℕ} {Z : ScaledComplexRect} {z : ℂ} (hz : Z.mem S z) : Z.im.mem S z.im :=
  hz.2

/-- Negative membership witness: every `ScaledComplexRect` excludes some complex number at any
scale `S`. -/
theorem exists_not_mem {S : ℕ} (Z : ScaledComplexRect) : ∃ z : ℂ, ¬ Z.mem S z := by
  obtain ⟨x, hx⟩ := Z.re.exists_not_mem (S := S)
  exact ⟨⟨x, 0⟩, fun h ↦ hx h.1⟩

/-- `ScaledComplexRect` is nontrivial, witnessed by `⟨⟨0, 0⟩, ⟨0, 0⟩⟩ ≠ ⟨⟨0, 1⟩, ⟨0, 0⟩⟩`. -/
instance instNontrivial : Nontrivial ScaledComplexRect :=
  ⟨⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩⟩, by decide⟩⟩

/-- Interval widening for `ScaledComplexRect` at scale `S`. -/
theorem mem_of_le {S : ℕ} {Z W : ScaledComplexRect} {z : ℂ}
    (hreLo : W.re.lo ≤ Z.re.lo) (hreHi : Z.re.hi ≤ W.re.hi)
    (himLo : W.im.lo ≤ Z.im.lo) (himHi : Z.im.hi ≤ W.im.hi)
    (hz : Z.mem S z) : W.mem S z :=
  ⟨ScaledInterval.mem_of_le hreLo hreHi hz.1, ScaledInterval.mem_of_le himLo himHi hz.2⟩

/-- Embedding of a proof-free scaled real interval `I` into `ScaledComplexRect` as
`I × [0, 0]`.

Unlike `NumericalAnalysis.RealInterval.ofScaledInterval`, which interprets an ordered
`ScaledInterval` (`I.lo ≤ I.hi`) at a positive scale `S > 0` as a real closed interval
`[I.lo / S, I.hi / S] : RealInterval`, `ofRealScaled` is scale-independent and proof-free,
lifting `I` directly to the real axis of computable integer-scaled complex rectangles. On
ordered intervals at positive scale `S > 0`, the two embeddings commute via
`toComplexRectAtScale_ofRealScaled`. -/
def ofRealScaled (I : ScaledInterval) : ScaledComplexRect := ⟨I, ⟨0, 0⟩⟩

/-- Real-part scaled interval of `ofRealScaled I`. -/
@[simp]
lemma ofRealScaled_re (I : ScaledInterval) : (ofRealScaled I).re = I := rfl

/-- Imaginary-part scaled interval of `ofRealScaled I`. -/
@[simp]
lemma ofRealScaled_im (I : ScaledInterval) : (ofRealScaled I).im = ⟨0, 0⟩ := rfl

/-- Soundness of embedding a `ScaledInterval` into `ScaledComplexRect` at any scale `S`. -/
theorem mem_ofRealScaled {S : ℕ} {I : ScaledInterval} {x : ℝ} (hx : I.mem S x) :
    (ofRealScaled I).mem S (x : ℂ) := by
  rw [mem_def, ofRealScaled_re, ofRealScaled_im, Complex.ofReal_re, Complex.ofReal_im,
    ScaledInterval.mem_mk]
  exact ⟨hx, by simp⟩

/-- Characterization of complex membership in `ofRealScaled I`. -/
theorem mem_ofRealScaled_iff (S : ℕ) (I : ScaledInterval) (z : ℂ) :
    (ofRealScaled I).mem S z ↔ I.mem S z.re ∧ z.im = 0 := by
  rw [mem_def, ofRealScaled_re, ofRealScaled_im, ScaledInterval.mem_mk]
  simp [le_antisymm_iff, and_comm]

/-- Mathematical distinction from `RealInterval.ofScaledInterval`: `ofRealScaled` is proof-free
and scale-independent, so it accepts unordered scaled intervals such as `⟨1, 0⟩` (which enclose
no complex number at any positive scale `S`), whereas `RealInterval.ofScaledInterval` requires
both `0 < S` and `I.lo ≤ I.hi`. -/
theorem ofRealScaled_unordered_not_mem {S : ℕ} (hS : 0 < S) (z : ℂ) :
    ¬ (ofRealScaled ⟨1, 0⟩).mem S z := by
  rw [mem_ofRealScaled_iff, ScaledInterval.mem_mk]
  intro ⟨⟨hlo, hhi⟩, _⟩
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hpos : (0 : ℝ) < (1 : ℝ) / (S : ℝ) := one_div_pos.mpr hSpos
  simp only [Int.cast_one, Int.cast_zero, zero_div] at hlo hhi
  linarith

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `ScaledComplexRect.ofRealScaled`. Distinct from
`NumericalAnalysis.RealInterval.ofScaledInterval`, which maps an ordered `ScaledInterval` at
positive scale `S` to a `RealInterval`. -/
abbrev ofScaledInterval (I : ScaledInterval) : ScaledComplexRect :=
  ofRealScaled I

/-- Real-part scaled interval of `ofScaledInterval I`. -/
lemma ofScaledInterval_re (I : ScaledInterval) : (ofScaledInterval I).re = I := rfl

/-- Imaginary-part scaled interval of `ofScaledInterval I`. -/
lemma ofScaledInterval_im (I : ScaledInterval) : (ofScaledInterval I).im = ⟨0, 0⟩ := rfl

/-- Soundness of embedding a `ScaledInterval` into `ScaledComplexRect` at any scale `S`. -/
theorem mem_ofScaledInterval {S : ℕ} {I : ScaledInterval} {x : ℝ} (hx : I.mem S x) :
    (ofScaledInterval I).mem S (x : ℂ) :=
  mem_ofRealScaled hx

/-- Characterization of complex membership in `ofScaledInterval I`. -/
theorem mem_ofScaledInterval_iff (S : ℕ) (I : ScaledInterval) (z : ℂ) :
    (ofScaledInterval I).mem S z ↔ I.mem S z.re ∧ z.im = 0 :=
  mem_ofRealScaled_iff S I z

/-- Exact scaled integer complex rectangle enclosing `re + I * im`. -/
def ofInt (S : ℕ) (re im : ℤ) : ScaledComplexRect :=
  ⟨ScaledInterval.ofInt S re, ScaledInterval.ofInt S im⟩

/-- Real-part scaled interval of `ofInt S re im`. -/
@[simp]
lemma ofInt_re (S : ℕ) (re im : ℤ) : (ofInt S re im).re = ScaledInterval.ofInt S re := rfl

/-- Imaginary-part scaled interval of `ofInt S re im`. -/
@[simp]
lemma ofInt_im (S : ℕ) (re im : ℤ) : (ofInt S re im).im = ScaledInterval.ofInt S im := rfl

/-- Soundness of `ofInt` at any positive scale `S`. -/
theorem mem_ofInt {S : ℕ} (hS : 0 < S) (re im : ℤ) :
    (ofInt S re im).mem S ⟨(re : ℝ), (im : ℝ)⟩ :=
  ⟨ScaledInterval.mem_ofInt hS re, ScaledInterval.mem_ofInt hS im⟩

/-- Outward-rounded scaled complex rectangle enclosing `re + I * im` for `re, im : ℚ`. -/
def ofRat (S : ℕ) (re im : ℚ) : ScaledComplexRect :=
  ⟨ScaledInterval.ofRat S re, ScaledInterval.ofRat S im⟩

/-- Real-part scaled interval of `ofRat S re im`. -/
@[simp]
lemma ofRat_re (S : ℕ) (re im : ℚ) : (ofRat S re im).re = ScaledInterval.ofRat S re := rfl

/-- Imaginary-part scaled interval of `ofRat S re im`. -/
@[simp]
lemma ofRat_im (S : ℕ) (re im : ℚ) : (ofRat S re im).im = ScaledInterval.ofRat S im := rfl

/-- Soundness of `ofRat` at any positive scale `S`. -/
theorem mem_ofRat {S : ℕ} (hS : 0 < S) (re im : ℚ) :
    (ofRat S re im).mem S ⟨(re : ℝ), (im : ℝ)⟩ :=
  ⟨ScaledInterval.mem_ofRat hS re, ScaledInterval.mem_ofRat hS im⟩

/-- Real-part projection of a `ScaledComplexRect`. -/
def rePart (Z : ScaledComplexRect) : ScaledInterval := Z.re

/-- Imaginary-part projection of a `ScaledComplexRect`. -/
def imPart (Z : ScaledComplexRect) : ScaledInterval := Z.im

/-- Simplification of `Z.rePart` to `Z.re`. -/
@[simp]
lemma rePart_eq (Z : ScaledComplexRect) : Z.rePart = Z.re := rfl

/-- Simplification of `Z.imPart` to `Z.im`. -/
@[simp]
lemma imPart_eq (Z : ScaledComplexRect) : Z.imPart = Z.im := rfl

/-- Soundness of the real-part projection on `ScaledComplexRect`. -/
theorem mem_rePart {S : ℕ} {Z : ScaledComplexRect} {z : ℂ} (hz : Z.mem S z) :
    Z.rePart.mem S z.re := hz.1

/-- Soundness of the imaginary-part projection on `ScaledComplexRect`. -/
theorem mem_imPart {S : ℕ} {Z : ScaledComplexRect} {z : ℂ} (hz : Z.mem S z) :
    Z.imPart.mem S z.im := hz.2

/-- Componentwise addition of scaled complex rectangles. -/
def add (Z W : ScaledComplexRect) : ScaledComplexRect := ⟨Z.re.add W.re, Z.im.add W.im⟩

/-- Real-part scaled interval of `Z.add W`. -/
@[simp]
lemma add_re (Z W : ScaledComplexRect) : (Z.add W).re = Z.re.add W.re := rfl

/-- Imaginary-part scaled interval of `Z.add W`. -/
@[simp]
lemma add_im (Z W : ScaledComplexRect) : (Z.add W).im = Z.im.add W.im := rfl

/-- Soundness of scaled complex rectangular addition. -/
theorem mem_add {S : ℕ} {Z W : ScaledComplexRect} {z w : ℂ}
    (hz : Z.mem S z) (hw : W.mem S w) : (Z.add W).mem S (z + w) := by
  rw [mem_def, add_re, add_im, Complex.add_re, Complex.add_im]
  exact ⟨ScaledInterval.mem_add hz.1 hw.1, ScaledInterval.mem_add hz.2 hw.2⟩

/-- Componentwise negation of a scaled complex rectangle. -/
def neg (Z : ScaledComplexRect) : ScaledComplexRect := ⟨Z.re.neg, Z.im.neg⟩

/-- Real-part scaled interval of `Z.neg`. -/
@[simp]
lemma neg_re (Z : ScaledComplexRect) : Z.neg.re = Z.re.neg := rfl

/-- Imaginary-part scaled interval of `Z.neg`. -/
@[simp]
lemma neg_im (Z : ScaledComplexRect) : Z.neg.im = Z.im.neg := rfl

/-- Double negation on `ScaledComplexRect` is the identity. -/
@[simp]
theorem neg_neg (Z : ScaledComplexRect) : Z.neg.neg = Z := by
  ext <;> simp

/-- Soundness of scaled complex rectangular negation. -/
theorem mem_neg {S : ℕ} {Z : ScaledComplexRect} {z : ℂ} (hz : Z.mem S z) : Z.neg.mem S (-z) := by
  rw [mem_def, neg_re, neg_im, Complex.neg_re, Complex.neg_im]
  exact ⟨ScaledInterval.mem_neg hz.1, ScaledInterval.mem_neg hz.2⟩

/-- Componentwise subtraction of scaled complex rectangles. -/
def sub (Z W : ScaledComplexRect) : ScaledComplexRect := ⟨Z.re.sub W.re, Z.im.sub W.im⟩

/-- Real-part scaled interval of `Z.sub W`. -/
@[simp]
lemma sub_re (Z W : ScaledComplexRect) : (Z.sub W).re = Z.re.sub W.re := rfl

/-- Imaginary-part scaled interval of `Z.sub W`. -/
@[simp]
lemma sub_im (Z W : ScaledComplexRect) : (Z.sub W).im = Z.im.sub W.im := rfl

/-- Soundness of scaled complex rectangular subtraction. -/
theorem mem_sub {S : ℕ} {Z W : ScaledComplexRect} {z w : ℂ}
    (hz : Z.mem S z) (hw : W.mem S w) : (Z.sub W).mem S (z - w) := by
  rw [mem_def, sub_re, sub_im, Complex.sub_re, Complex.sub_im]
  exact ⟨ScaledInterval.mem_sub hz.1 hw.1, ScaledInterval.mem_sub hz.2 hw.2⟩

/-- Complex conjugation of a scaled complex rectangle: `(re, -im)`. -/
def conj (Z : ScaledComplexRect) : ScaledComplexRect := ⟨Z.re, Z.im.neg⟩

/-- Real-part scaled interval of `Z.conj`. -/
@[simp]
lemma conj_re (Z : ScaledComplexRect) : Z.conj.re = Z.re := rfl

/-- Imaginary-part scaled interval of `Z.conj`. -/
@[simp]
lemma conj_im (Z : ScaledComplexRect) : Z.conj.im = Z.im.neg := rfl

/-- Double conjugation on `ScaledComplexRect` is the identity. -/
@[simp]
theorem conj_conj (Z : ScaledComplexRect) : Z.conj.conj = Z := by
  ext <;> simp

/-- Soundness of scaled complex rectangular conjugation. -/
theorem mem_conj {S : ℕ} {Z : ScaledComplexRect} {z : ℂ} (hz : Z.mem S z) :
    Z.conj.mem S (starRingEnd ℂ z) := by
  rw [mem_def, conj_re, conj_im, Complex.conj_re, Complex.conj_im]
  exact ⟨hz.1, ScaledInterval.mem_neg hz.2⟩

/-- Outward-rounded multiplication of scaled complex rectangles via Cartesian components at scale
`S`. -/
def mul (S : ℕ) (Z W : ScaledComplexRect) : ScaledComplexRect :=
  ⟨(Z.re.mul S W.re).sub (Z.im.mul S W.im), (Z.re.mul S W.im).add (Z.im.mul S W.re)⟩

/-- Real-part scaled interval of `Z.mul S W`. -/
@[simp]
lemma mul_re (S : ℕ) (Z W : ScaledComplexRect) :
    (Z.mul S W).re = (Z.re.mul S W.re).sub (Z.im.mul S W.im) := rfl

/-- Imaginary-part scaled interval of `Z.mul S W`. -/
@[simp]
lemma mul_im (S : ℕ) (Z W : ScaledComplexRect) :
    (Z.mul S W).im = (Z.re.mul S W.im).add (Z.im.mul S W.re) := rfl

/-- Soundness of scaled complex rectangular multiplication at any positive scale `S`. -/
theorem mem_mul {S : ℕ} {Z W : ScaledComplexRect} {z w : ℂ}
    (hS : 0 < S) (hz : Z.mem S z) (hw : W.mem S w) : (Z.mul S W).mem S (z * w) := by
  rw [mem_def, mul_re, mul_im, Complex.mul_re, Complex.mul_im]
  exact ⟨ScaledInterval.mem_sub (ScaledInterval.mem_mul hS hz.1 hw.1)
      (ScaledInterval.mem_mul hS hz.2 hw.2),
    ScaledInterval.mem_add (ScaledInterval.mem_mul hS hz.1 hw.2)
      (ScaledInterval.mem_mul hS hz.2 hw.1)⟩

/-- Degree-`n` Horner polynomial evaluator on computable `ScaledComplexRect` intervals at scale
`S`. -/
def horner (S : ℕ) (n : ℕ) (C : ℕ → ScaledComplexRect) (Z : ScaledComplexRect) :
    ScaledComplexRect :=
  hornerEval ScaledComplexRect.add (ScaledComplexRect.mul S) n C Z

/-- Definitional expansion of `ScaledComplexRect.horner`. -/
theorem horner_def (S : ℕ) (n : ℕ) (C : ℕ → ScaledComplexRect) (Z : ScaledComplexRect) :
    horner S n C Z = hornerEval ScaledComplexRect.add (ScaledComplexRect.mul S) n C Z := rfl

/-- Degree-zero `ScaledComplexRect.horner` returns `C 0`. -/
@[simp, grind =]
lemma horner_zero (S : ℕ) (C : ℕ → ScaledComplexRect) (Z : ScaledComplexRect) :
    horner S 0 C Z = C 0 := rfl

/-- Inclusion soundness of `ScaledComplexRect.horner` at any positive scale `S`. -/
theorem mem_horner {S : ℕ} (hS : 0 < S) {n : ℕ} {C : ℕ → ScaledComplexRect} {c : ℕ → ℂ}
    {Z : ScaledComplexRect} {z : ℂ} (hz : Z.mem S z) (hc : ∀ k ≤ n, (C k).mem S (c k)) :
    (horner S n C Z).mem S (∑ k ∈ Finset.range (n + 1), c k * z ^ k) :=
  hornerEval_mem_of_sound (ScaledComplexRect.mem S) ScaledComplexRect.add
    (ScaledComplexRect.mul S) (fun hx hy ↦ ScaledComplexRect.mem_add hx hy)
    (fun hx hy ↦ ScaledComplexRect.mem_mul hS hx hy) hz hc

/-- Lift an ordered `ScaledComplexRect` at positive scale `S` to `ComplexRectInterval` via
`RealInterval.ofScaledInterval`. -/
noncomputable def toComplexRectAtScale {S : ℕ} (hS : 0 < S) (Z : ScaledComplexRect)
    (hre : Z.re.lo ≤ Z.re.hi) (him : Z.im.lo ≤ Z.im.hi) : ComplexRectInterval :=
  ⟨RealInterval.ofScaledInterval hS Z.re hre, RealInterval.ofScaledInterval hS Z.im him⟩

/-- Real-part real interval of `Z.toComplexRectAtScale hS hre him`. -/
@[simp]
lemma toComplexRectAtScale_re {S : ℕ} (hS : 0 < S) (Z : ScaledComplexRect)
    (hre : Z.re.lo ≤ Z.re.hi) (him : Z.im.lo ≤ Z.im.hi) :
    (Z.toComplexRectAtScale hS hre him).re = RealInterval.ofScaledInterval hS Z.re hre := rfl

/-- Imaginary-part real interval of `Z.toComplexRectAtScale hS hre him`. -/
@[simp]
lemma toComplexRectAtScale_im {S : ℕ} (hS : 0 < S) (Z : ScaledComplexRect)
    (hre : Z.re.lo ≤ Z.re.hi) (him : Z.im.lo ≤ Z.im.hi) :
    (Z.toComplexRectAtScale hS hre him).im = RealInterval.ofScaledInterval hS Z.im him := rfl

/-- Complex membership in `Z.toComplexRectAtScale hS hre him` coincides with `Z.mem S`. -/
theorem mem_toComplexRectAtScale {S : ℕ} (hS : 0 < S) (Z : ScaledComplexRect)
    (hre : Z.re.lo ≤ Z.re.hi) (him : Z.im.lo ≤ Z.im.hi) (z : ℂ) :
    (Z.toComplexRectAtScale hS hre him).mem z ↔ Z.mem S z := by
  rw [ComplexRectInterval.mem_def, toComplexRectAtScale_re, toComplexRectAtScale_im, mem_def,
    RealInterval.mem_ofScaledInterval, RealInterval.mem_ofScaledInterval]

/-- Commutation bridge between `ScaledComplexRect.ofRealScaled` and the canonical real coercion
`RealInterval.ofScaledInterval`: on any ordered `ScaledInterval` at positive scale `S`, lifting
`ofRealScaled I` to `ComplexRectInterval` yields
`ComplexRectInterval.ofRealInterval (RealInterval.ofScaledInterval hS I hI)`. -/
theorem toComplexRectAtScale_ofRealScaled {S : ℕ} (hS : 0 < S) (I : ScaledInterval)
    (hI : I.lo ≤ I.hi) :
    (ofRealScaled I).toComplexRectAtScale hS hI (le_refl 0) =
      ComplexRectInterval.ofRealInterval (RealInterval.ofScaledInterval hS I hI) := by
  ext <;> simp [toComplexRectAtScale]

end ScaledComplexRect

namespace RatInterval

/-- Degree-`n` Horner polynomial evaluator on computable rational intervals `RatInterval`. -/
def horner (n : ℕ) (C : ℕ → RatInterval) (X : RatInterval) : RatInterval :=
  hornerEval RatInterval.add RatInterval.mul n C X

/-- Definitional expansion of `RatInterval.horner`. -/
theorem horner_def (n : ℕ) (C : ℕ → RatInterval) (X : RatInterval) :
    horner n C X = hornerEval RatInterval.add RatInterval.mul n C X := rfl

/-- Degree-zero `RatInterval.horner` returns `C 0`. -/
@[simp, grind =]
lemma horner_zero (C : ℕ → RatInterval) (X : RatInterval) : horner 0 C X = C 0 := rfl

/-- Inclusion soundness of `RatInterval.horner`. -/
theorem mem_horner {n : ℕ} {C : ℕ → RatInterval} {c : ℕ → ℝ} {X : RatInterval} {x : ℝ}
    (hx : X.mem x) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (horner n C X).mem (∑ k ∈ Finset.range (n + 1), c k * x ^ k) :=
  hornerEval_mem_of_sound RatInterval.mem RatInterval.add RatInterval.mul
    (fun ha hb ↦ RatInterval.mem_add ha hb) (fun ha hb ↦ RatInterval.mem_mul ha hb) hx hc

end RatInterval

namespace RatComplexRect

/-- Degree-`n` Horner polynomial evaluator on computable rational complex rectangles
`RatComplexRect`. -/
def horner (n : ℕ) (C : ℕ → RatComplexRect) (Z : RatComplexRect) : RatComplexRect :=
  hornerEval RatComplexRect.add RatComplexRect.mul n C Z

/-- Definitional expansion of `RatComplexRect.horner`. -/
theorem horner_def (n : ℕ) (C : ℕ → RatComplexRect) (Z : RatComplexRect) :
    horner n C Z = hornerEval RatComplexRect.add RatComplexRect.mul n C Z := rfl

/-- Degree-zero `RatComplexRect.horner` returns `C 0`. -/
@[simp, grind =]
lemma horner_zero (C : ℕ → RatComplexRect) (Z : RatComplexRect) : horner 0 C Z = C 0 := rfl

/-- Inclusion soundness of `RatComplexRect.horner`. -/
theorem mem_horner {n : ℕ} {C : ℕ → RatComplexRect} {c : ℕ → ℂ} {Z : RatComplexRect} {z : ℂ}
    (hz : Z.mem z) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (horner n C Z).mem (∑ k ∈ Finset.range (n + 1), c k * z ^ k) :=
  hornerEval_mem_of_sound RatComplexRect.mem RatComplexRect.add RatComplexRect.mul
    (fun ha hb ↦ RatComplexRect.mem_add ha hb) (fun ha hb ↦ RatComplexRect.mem_mul ha hb) hz hc

end RatComplexRect

/-! ### Part D: Real and complex interval Horner evaluators and disc radius bounds -/

noncomputable section

namespace RealInterval

/-- Degree-`n` Horner polynomial evaluator on `RealInterval`. -/
def horner (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) : RealInterval :=
  hornerEval RealInterval.add RealInterval.mul n C X

/-- Definitional expansion of `RealInterval.horner`. -/
theorem horner_def (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) :
    horner n C X = hornerEval RealInterval.add RealInterval.mul n C X := rfl

/-- Degree-zero `RealInterval.horner` returns `C 0`. -/
@[simp, grind =]
lemma horner_zero (C : ℕ → RealInterval) (X : RealInterval) : horner 0 C X = C 0 := rfl

/-- Inclusion soundness of `RealInterval.horner`. -/
theorem mem_horner {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ} {X : RealInterval} {x : ℝ}
    (hx : X.mem x) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (horner n C X).mem (∑ k ∈ Finset.range (n + 1), c k * x ^ k) :=
  hornerEval_mem_of_sound RealInterval.mem RealInterval.add RealInterval.mul
    (fun ha hb ↦ RealInterval.mem_add ha hb) (fun ha hb ↦ RealInterval.mem_mul ha hb) hx hc

end RealInterval

namespace ComplexRectInterval

/-- Degree-`n` Horner polynomial evaluator on `ComplexRectInterval`. -/
def horner (n : ℕ) (C : ℕ → ComplexRectInterval) (Z : ComplexRectInterval) :
    ComplexRectInterval :=
  hornerEval ComplexRectInterval.add ComplexRectInterval.mul n C Z

/-- Definitional expansion of `ComplexRectInterval.horner`. -/
theorem horner_def (n : ℕ) (C : ℕ → ComplexRectInterval) (Z : ComplexRectInterval) :
    horner n C Z = hornerEval ComplexRectInterval.add ComplexRectInterval.mul n C Z := rfl

/-- Degree-zero `ComplexRectInterval.horner` returns `C 0`. -/
@[simp, grind =]
lemma horner_zero (C : ℕ → ComplexRectInterval) (Z : ComplexRectInterval) :
    horner 0 C Z = C 0 := rfl

/-- Inclusion soundness of `ComplexRectInterval.horner`. -/
theorem mem_horner {n : ℕ} {C : ℕ → ComplexRectInterval} {c : ℕ → ℂ} {Z : ComplexRectInterval}
    {z : ℂ} (hz : Z.mem z) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (horner n C Z).mem (∑ k ∈ Finset.range (n + 1), c k * z ^ k) :=
  hornerEval_mem_of_sound ComplexRectInterval.mem ComplexRectInterval.add ComplexRectInterval.mul
    (fun ha hb ↦ ComplexRectInterval.mem_add ha hb)
    (fun ha hb ↦ ComplexRectInterval.mem_mul ha hb) hz hc

end ComplexRectInterval

namespace ComplexDiscInterval

/-- Degree-`n` Horner polynomial evaluator on midpoint-radius discs `ComplexDiscInterval`. -/
def horner (n : ℕ) (C : ℕ → ComplexDiscInterval) (Z : ComplexDiscInterval) :
    ComplexDiscInterval :=
  hornerEval ComplexDiscInterval.add ComplexDiscInterval.mul n C Z

/-- Definitional expansion of `ComplexDiscInterval.horner`. -/
theorem horner_def (n : ℕ) (C : ℕ → ComplexDiscInterval) (Z : ComplexDiscInterval) :
    horner n C Z = hornerEval ComplexDiscInterval.add ComplexDiscInterval.mul n C Z := rfl

/-- Degree-zero `ComplexDiscInterval.horner` returns `C 0`. -/
@[simp, grind =]
lemma horner_zero (C : ℕ → ComplexDiscInterval) (Z : ComplexDiscInterval) :
    horner 0 C Z = C 0 := rfl

/-- Inclusion soundness of `ComplexDiscInterval.horner`. -/
theorem mem_horner {n : ℕ} {C : ℕ → ComplexDiscInterval} {c : ℕ → ℂ} {Z : ComplexDiscInterval}
    {z : ℂ} (hz : Z.mem z) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (horner n C Z).mem (∑ k ∈ Finset.range (n + 1), c k * z ^ k) :=
  hornerEval_mem_of_sound ComplexDiscInterval.mem ComplexDiscInterval.add ComplexDiscInterval.mul
    (fun ha hb ↦ ComplexDiscInterval.mem_add ha hb)
    (fun ha hb ↦ ComplexDiscInterval.mem_mul ha hb) hz hc

/-- Exact radius propagation of `hornerAux` on an exact unit-circle disc (`Z.rad = 0` and
`‖Z.mid‖ = 1`): `(hornerAux add mul C Z m A).rad = A.rad + ∑ k ∈ Finset.range m, (C k).rad`. -/
theorem hornerAux_rad_of_rad_zero {Z : ComplexDiscInterval} (hrad : Z.rad = 0)
    (hnorm : ‖Z.mid‖ = 1) (C : ℕ → ComplexDiscInterval) :
    ∀ (m : ℕ) (A : ComplexDiscInterval),
      (hornerAux ComplexDiscInterval.add ComplexDiscInterval.mul C Z m A).rad =
        A.rad + ∑ k ∈ Finset.range m, (C k).rad
  | 0, A => by simp
  | k + 1, A => by
    rw [hornerAux_succ, hornerAux_rad_of_rad_zero hrad hnorm C k, add_rad, mul_rad, hrad, hnorm,
      Finset.sum_range_succ]
    ring

/-- Zero-amplification unit-circle radius identity for `ComplexDiscInterval.horner`:
when `Z.rad = 0` and `‖Z.mid‖ = 1`, `(horner n C Z).rad = ∑ k ∈ Finset.range (n + 1), (C k).rad`. -/
theorem horner_rad_of_rad_zero (n : ℕ) (C : ℕ → ComplexDiscInterval)
    {Z : ComplexDiscInterval} (hrad : Z.rad = 0) (hnorm : ‖Z.mid‖ = 1) :
    (horner n C Z).rad = ∑ k ∈ Finset.range (n + 1), (C k).rad := by
  rw [horner_def, hornerEval_def, hornerAux_rad_of_rad_zero hrad hnorm, Finset.sum_range_succ,
    add_comm]

/-- Midpoint norm propagation bound for `hornerAux` on `ComplexDiscInterval`:
if `‖Z.mid‖ ≤ M` and `‖(C k).mid‖ ≤ B` for all `k < m`, then
`‖(hornerAux add mul C Z m A).mid‖ ≤ M ^ m * ‖A.mid‖ + B * ∑ j ∈ Finset.range m, M ^ j`. -/
theorem norm_hornerAux_mid_le {C : ℕ → ComplexDiscInterval} {Z : ComplexDiscInterval}
    {M B : ℝ} (hM : ‖Z.mid‖ ≤ M) {m : ℕ} (A : ComplexDiscInterval)
    (hCmid : ∀ k < m, ‖(C k).mid‖ ≤ B) :
    ‖(hornerAux ComplexDiscInterval.add ComplexDiscInterval.mul C Z m A).mid‖ ≤
      M ^ m * ‖A.mid‖ + B * ∑ j ∈ Finset.range m, M ^ j := by
  induction m generalizing A with
  | zero => simp
  | succ k ih =>
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM
    rw [hornerAux_succ]
    have hih := ih ((Z.mul A).add (C k)) fun j hj ↦ hCmid j (Nat.lt_succ_of_lt hj)
    have hstep : ‖((Z.mul A).add (C k)).mid‖ ≤ M * ‖A.mid‖ + B := by
      rw [add_mid, mul_mid]
      calc
        ‖Z.mid * A.mid + (C k).mid‖ ≤ ‖Z.mid * A.mid‖ + ‖(C k).mid‖ := norm_add_le _ _
        _ = ‖Z.mid‖ * ‖A.mid‖ + ‖(C k).mid‖ := by rw [norm_mul]
        _ ≤ M * ‖A.mid‖ + B :=
          add_le_add (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (hCmid k (Nat.lt_succ_self k))
    have hpow : 0 ≤ M ^ k := pow_nonneg hM0 k
    calc
      ‖(hornerAux add mul C Z k ((Z.mul A).add (C k))).mid‖
        ≤ M ^ k * ‖((Z.mul A).add (C k)).mid‖ + B * ∑ j ∈ Finset.range k, M ^ j := hih
      _ ≤ M ^ k * (M * ‖A.mid‖ + B) + B * ∑ j ∈ Finset.range k, M ^ j := by
          gcongr
      _ = M ^ (k + 1) * ‖A.mid‖ + B * ∑ j ∈ Finset.range (k + 1), M ^ j := by
          rw [Finset.sum_range_succ, pow_succ]
          ring

private lemma add_mul_pred_div_two (k : ℕ) : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  cases k with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [← Nat.mul_add_div (by decide : 0 < 2) (m + 1) ((m + 1) * m)]
    congr 1
    ring

/-- Explicit radius propagation bound for `hornerAux` on `ComplexDiscInterval`:
whenever `1 ≤ R`, `‖Z.mid‖ + Z.rad ≤ R`, `‖(C k).mid‖ ≤ B`, and `(C k).rad ≤ rc` for all `k < m`,
the accumulated radius is bounded by
`R ^ m * A.rad + m * R ^ (m - 1) * ‖A.mid‖ * Z.rad + (m * (m - 1) / 2) * R ^ (m - 1) * B * Z.rad +
(∑ j ∈ Finset.range m, R ^ j) * rc`. -/
theorem hornerAux_rad_le {C : ℕ → ComplexDiscInterval} {Z : ComplexDiscInterval}
    {R B rc : ℝ} (hR1 : 1 ≤ R) (hZR : ‖Z.mid‖ + Z.rad ≤ R) {m : ℕ} (A : ComplexDiscInterval)
    (hCmid : ∀ k < m, ‖(C k).mid‖ ≤ B) (hCrad : ∀ k < m, (C k).rad ≤ rc) :
    (hornerAux ComplexDiscInterval.add ComplexDiscInterval.mul C Z m A).rad ≤
      R ^ m * A.rad + (m : ℝ) * R ^ (m - 1) * ‖A.mid‖ * Z.rad +
        ((m * (m - 1) / 2 : ℕ) : ℝ) * R ^ (m - 1) * B * Z.rad +
          (∑ j ∈ Finset.range m, R ^ j) * rc := by
  induction m generalizing A with
  | zero => simp
  | succ k ih =>
    have hR0 : 0 ≤ R := le_trans zero_le_one hR1
    have hZ0 : 0 ≤ Z.rad := Z.rad_nonneg
    have hZmid : ‖Z.mid‖ ≤ R := le_trans (le_add_of_nonneg_right hZ0) hZR
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hCmid 0 (Nat.zero_lt_succ k))
    have hrc0 : 0 ≤ rc := le_trans (C 0).rad_nonneg (hCrad 0 (Nat.zero_lt_succ k))
    rw [hornerAux_succ]
    have hih := ih ((Z.mul A).add (C k))
      (fun j hj ↦ hCmid j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hCrad j (Nat.lt_succ_of_lt hj))
    have hA'rad : ((Z.mul A).add (C k)).rad ≤ R * A.rad + ‖A.mid‖ * Z.rad + rc := by
      rw [add_rad, mul_rad]
      have hmul : (‖Z.mid‖ + Z.rad) * A.rad ≤ R * A.rad :=
        mul_le_mul_of_nonneg_right hZR A.rad_nonneg
      linarith [hCrad k (Nat.lt_succ_self k)]
    have hA'mid : ‖((Z.mul A).add (C k)).mid‖ ≤ R * ‖A.mid‖ + B := by
      rw [add_mid, mul_mid]
      calc
        ‖Z.mid * A.mid + (C k).mid‖ ≤ ‖Z.mid * A.mid‖ + ‖(C k).mid‖ := norm_add_le _ _
        _ = ‖Z.mid‖ * ‖A.mid‖ + ‖(C k).mid‖ := by rw [norm_mul]
        _ ≤ R * ‖A.mid‖ + B :=
          add_le_add (mul_le_mul_of_nonneg_right hZmid (norm_nonneg _))
            (hCmid k (Nat.lt_succ_self k))
    have hRk : 0 ≤ R ^ k := pow_nonneg hR0 k
    have hRk1 : 0 ≤ R ^ (k - 1) := pow_nonneg hR0 (k - 1)
    have hk_term : (k : ℝ) * R ^ (k - 1) * ‖((Z.mul A).add (C k)).mid‖ * Z.rad ≤
        (k : ℝ) * R ^ (k - 1) * (R * ‖A.mid‖ + B) * Z.rad :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA'mid (mul_nonneg (Nat.cast_nonneg k) hRk1)) hZ0
    have hpow_mono : R ^ (k - 1) ≤ R ^ k := pow_le_pow_right₀ hR1 (Nat.sub_le k 1)
    have hB_mono : (((k + 1) * k / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad ≤
        (((k + 1) * k / 2 : ℕ) : ℝ) * R ^ k * B * Z.rad := by
      gcongr
    have hnat_id : (k : ℝ) + ((k * (k - 1) / 2 : ℕ) : ℝ) = (((k + 1) * k / 2 : ℕ) : ℝ) := by
      exact_mod_cast add_mul_pred_div_two k
    have hmid_comb : R ^ k * (‖A.mid‖ * Z.rad) + (k : ℝ) * R ^ (k - 1) * (R * ‖A.mid‖) * Z.rad =
        ((k + 1 : ℕ) : ℝ) * R ^ k * ‖A.mid‖ * Z.rad := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
    have hcomb :
        R ^ k * (R * A.rad + ‖A.mid‖ * Z.rad + rc) +
            (k : ℝ) * R ^ (k - 1) * (R * ‖A.mid‖ + B) * Z.rad +
            ((k * (k - 1) / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad +
            (∑ j ∈ Finset.range k, R ^ j) * rc =
          R ^ (k + 1) * A.rad + ((k + 1 : ℕ) : ℝ) * R ^ k * ‖A.mid‖ * Z.rad +
            (((k + 1) * k / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad +
            (∑ j ∈ Finset.range (k + 1), R ^ j) * rc := by
      have hB_collect : (k : ℝ) * R ^ (k - 1) * B * Z.rad +
          ((k * (k - 1) / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad =
          (((k + 1) * k / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad := by
        rw [← hnat_id]
        ring
      have hrc_collect : R ^ k * rc + (∑ j ∈ Finset.range k, R ^ j) * rc =
          (∑ j ∈ Finset.range (k + 1), R ^ j) * rc := by
        rw [Finset.sum_range_succ]
        ring
      calc
        R ^ k * (R * A.rad + ‖A.mid‖ * Z.rad + rc) +
              (k : ℝ) * R ^ (k - 1) * (R * ‖A.mid‖ + B) * Z.rad +
              ((k * (k - 1) / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad +
              (∑ j ∈ Finset.range k, R ^ j) * rc
          = R ^ (k + 1) * A.rad +
              (R ^ k * (‖A.mid‖ * Z.rad) + (k : ℝ) * R ^ (k - 1) * (R * ‖A.mid‖) * Z.rad) +
              ((k : ℝ) * R ^ (k - 1) * B * Z.rad +
                ((k * (k - 1) / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad) +
              (R ^ k * rc + (∑ j ∈ Finset.range k, R ^ j) * rc) := by
            rw [pow_succ]; ring
        _ = R ^ (k + 1) * A.rad + ((k + 1 : ℕ) : ℝ) * R ^ k * ‖A.mid‖ * Z.rad +
              (((k + 1) * k / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad +
              (∑ j ∈ Finset.range (k + 1), R ^ j) * rc := by
            rw [hmid_comb, hB_collect, hrc_collect]
    calc
      (hornerAux add mul C Z k ((Z.mul A).add (C k))).rad
        ≤ R ^ k * ((Z.mul A).add (C k)).rad +
            (k : ℝ) * R ^ (k - 1) * ‖((Z.mul A).add (C k)).mid‖ * Z.rad +
            ((k * (k - 1) / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad +
            (∑ j ∈ Finset.range k, R ^ j) * rc := hih
      _ ≤ R ^ k * (R * A.rad + ‖A.mid‖ * Z.rad + rc) +
            (k : ℝ) * R ^ (k - 1) * (R * ‖A.mid‖ + B) * Z.rad +
            ((k * (k - 1) / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad +
            (∑ j ∈ Finset.range k, R ^ j) * rc := by
          gcongr
      _ = R ^ (k + 1) * A.rad + ((k + 1 : ℕ) : ℝ) * R ^ k * ‖A.mid‖ * Z.rad +
            (((k + 1) * k / 2 : ℕ) : ℝ) * R ^ (k - 1) * B * Z.rad +
            (∑ j ∈ Finset.range (k + 1), R ^ j) * rc := hcomb
      _ ≤ R ^ (k + 1) * A.rad + ((k + 1 : ℕ) : ℝ) * R ^ k * ‖A.mid‖ * Z.rad +
            (((k + 1) * k / 2 : ℕ) : ℝ) * R ^ k * B * Z.rad +
            (∑ j ∈ Finset.range (k + 1), R ^ j) * rc := by
          linarith [hB_mono]

/-- Geometric-sum radius bound for `ComplexDiscInterval.horner`:
under `1 ≤ R`, `‖Z.mid‖ + Z.rad ≤ R`, `‖(C k).mid‖ ≤ B`, and `(C k).rad ≤ rc` for `k ≤ n`,
`(horner n C Z).rad ≤
((n + 1) * n / 2) * R ^ (n - 1) * B * Z.rad + (∑ j ∈ Finset.range (n + 1), R ^ j) * rc`. -/
theorem horner_rad_le_sum {n : ℕ} {C : ℕ → ComplexDiscInterval} {Z : ComplexDiscInterval}
    {R B rc : ℝ} (hR1 : 1 ≤ R) (hZR : ‖Z.mid‖ + Z.rad ≤ R)
    (hCmid : ∀ k ≤ n, ‖(C k).mid‖ ≤ B) (hCrad : ∀ k ≤ n, (C k).rad ≤ rc) :
    (horner n C Z).rad ≤
      (((n + 1) * n / 2 : ℕ) : ℝ) * R ^ (n - 1) * B * Z.rad +
        (∑ j ∈ Finset.range (n + 1), R ^ j) * rc := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have haux := hornerAux_rad_le hR1 hZR (A := C n)
    (fun k hk ↦ hCmid k hk.le) (fun k hk ↦ hCrad k hk.le)
  have hnat_id : (n : ℝ) + ((n * (n - 1) / 2 : ℕ) : ℝ) = (((n + 1) * n / 2 : ℕ) : ℝ) := by
    exact_mod_cast add_mul_pred_div_two n
  have hCn_rad : R ^ n * (C n).rad ≤ R ^ n * rc :=
    mul_le_mul_of_nonneg_left (hCrad n le_rfl) (pow_nonneg hR0 n)
  have hCn_mid : (n : ℝ) * R ^ (n - 1) * ‖(C n).mid‖ * Z.rad ≤
      (n : ℝ) * R ^ (n - 1) * B * Z.rad :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hCmid n le_rfl)
        (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hR0 (n - 1))))
      Z.rad_nonneg
  rw [horner_def, hornerEval_def, Finset.sum_range_succ]
  calc
    (hornerAux add mul C Z n (C n)).rad
      ≤ R ^ n * (C n).rad + (n : ℝ) * R ^ (n - 1) * ‖(C n).mid‖ * Z.rad +
          ((n * (n - 1) / 2 : ℕ) : ℝ) * R ^ (n - 1) * B * Z.rad +
          (∑ j ∈ Finset.range n, R ^ j) * rc := haux
    _ ≤ R ^ n * rc + (n : ℝ) * R ^ (n - 1) * B * Z.rad +
          ((n * (n - 1) / 2 : ℕ) : ℝ) * R ^ (n - 1) * B * Z.rad +
          (∑ j ∈ Finset.range n, R ^ j) * rc := by linarith
    _ = (((n + 1) * n / 2 : ℕ) : ℝ) * R ^ (n - 1) * B * Z.rad +
          ((∑ j ∈ Finset.range n, R ^ j) + R ^ n) * rc := by
        rw [← hnat_id]
        ring

/-- Power-growth radius bound for `ComplexDiscInterval.horner`:
under `1 ≤ R`, `‖Z.mid‖ + Z.rad ≤ R`, `‖(C k).mid‖ ≤ B`, and `(C k).rad ≤ rc` for `k ≤ n`,
`(horner n C Z).rad ≤ R ^ n * (((n + 1) * n / 2) * B * Z.rad + (n + 1) * rc)`,
which collapses to `(n + 1) * rc` when `R = 1` and `Z.rad = 0`. -/
theorem horner_rad_le {n : ℕ} {C : ℕ → ComplexDiscInterval} {Z : ComplexDiscInterval}
    {R B rc : ℝ} (hR1 : 1 ≤ R) (hZR : ‖Z.mid‖ + Z.rad ≤ R)
    (hCmid : ∀ k ≤ n, ‖(C k).mid‖ ≤ B) (hCrad : ∀ k ≤ n, (C k).rad ≤ rc) :
    (horner n C Z).rad ≤
      R ^ n * ((((n + 1) * n / 2 : ℕ) : ℝ) * B * Z.rad + ((n + 1 : ℕ) : ℝ) * rc) := by
  have hZ0 : 0 ≤ Z.rad := Z.rad_nonneg
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hCmid 0 (Nat.zero_le n))
  have hrc0 : 0 ≤ rc := le_trans (C 0).rad_nonneg (hCrad 0 (Nat.zero_le n))
  have hsum := horner_rad_le_sum hR1 hZR hCmid hCrad
  have hpow_mono : R ^ (n - 1) ≤ R ^ n := pow_le_pow_right₀ hR1 (Nat.sub_le n 1)
  have hgeom : ∑ j ∈ Finset.range (n + 1), R ^ j ≤ ((n + 1 : ℕ) : ℝ) * R ^ n := by
    calc
      ∑ j ∈ Finset.range (n + 1), R ^ j
        ≤ ∑ _j ∈ Finset.range (n + 1), R ^ n :=
          Finset.sum_le_sum fun j hj ↦
            pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((n + 1 : ℕ) : ℝ) * R ^ n := by simp
  have hquad : (((n + 1) * n / 2 : ℕ) : ℝ) * R ^ (n - 1) * B * Z.rad ≤
      (((n + 1) * n / 2 : ℕ) : ℝ) * R ^ n * B * Z.rad := by
    gcongr
  have hlin : (∑ j ∈ Finset.range (n + 1), R ^ j) * rc ≤ ((n + 1 : ℕ) : ℝ) * R ^ n * rc :=
    mul_le_mul_of_nonneg_right hgeom hrc0
  calc
    (horner n C Z).rad
      ≤ (((n + 1) * n / 2 : ℕ) : ℝ) * R ^ (n - 1) * B * Z.rad +
          (∑ j ∈ Finset.range (n + 1), R ^ j) * rc := hsum
    _ ≤ (((n + 1) * n / 2 : ℕ) : ℝ) * R ^ n * B * Z.rad +
          ((n + 1 : ℕ) : ℝ) * R ^ n * rc := add_le_add hquad hlin
    _ = R ^ n * ((((n + 1) * n / 2 : ℕ) : ℝ) * B * Z.rad + ((n + 1 : ℕ) : ℝ) * rc) := by
        ring

/-- Linear-in-degree specialization of `horner_rad_le` for exact points (`Z.rad = 0`) in the
closed unit disc (`‖Z.mid‖ ≤ 1`). -/
theorem horner_rad_le_of_rad_zero {n : ℕ} {C : ℕ → ComplexDiscInterval} {Z : ComplexDiscInterval}
    {rc : ℝ} (hrad : Z.rad = 0) (hnorm : ‖Z.mid‖ ≤ 1) (hCrad : ∀ k ≤ n, (C k).rad ≤ rc) :
    (horner n C Z).rad ≤ ((n + 1 : ℕ) : ℝ) * rc := by
  let B : ℝ := ∑ k ∈ Finset.range (n + 1), ‖(C k).mid‖
  have hB : ∀ k ≤ n, ‖(C k).mid‖ ≤ B := fun k hk ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg ((C j).mid))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hle := horner_rad_le (R := 1) (B := B) (rc := rc) le_rfl (by linarith) hB hCrad
  simpa [hrad] using hle

/-- Concrete unit-circle benchmark witness for `ComplexDiscInterval.horner`:
for `Z = singleton Complex.I` and degree-2 disc coefficients `C` with radii `(1/8, 1/8, 1/4)`,
the Horner enclosure radius equals `1/2` (zero amplification), encloses a perturbed evaluation
`∑ k ≤ 2, c k * I ^ k`, excludes `-1 + 1/8` outside the disc, and strictly contrasts with a
positive-radius disc `Z' = ⟨I, 1/2⟩` whose Horner radius strictly exceeds `1/2`. -/
theorem horner_unit_circle_witness :
    let C : ℕ → ComplexDiscInterval := fun k ↦
      if k = 0 then ⟨1, 1 / 8, by norm_num⟩
      else if k = 1 then ⟨Complex.I, 1 / 8, by norm_num⟩
      else ⟨2, 1 / 4, by norm_num⟩
    let c : ℕ → ℂ := fun k ↦
      if k = 0 then 1 + 1 / 8
      else if k = 1 then Complex.I
      else 2
    let Z : ComplexDiscInterval := singleton Complex.I
    let Z' : ComplexDiscInterval := ⟨Complex.I, 1 / 2, by norm_num⟩
    (horner 2 C Z).rad = 1 / 2 ∧
      (horner 2 C Z).mem (∑ k ∈ Finset.range 3, c k * Complex.I ^ k) ∧
      ¬ (horner 2 C Z).mem ((∑ k ∈ Finset.range 3, c k * Complex.I ^ k) + 1) ∧
      1 / 2 < (horner 2 C Z').rad := by
  intro C c Z Z'
  have hZrad : Z.rad = 0 := singleton_rad Complex.I
  have hZnorm : ‖Z.mid‖ = 1 := by simp [Z]
  have hrad_eq : (horner 2 C Z).rad = 1 / 2 := by
    rw [horner_rad_of_rad_zero 2 C hZrad hZnorm]
    norm_num [Finset.sum_range_succ, C]
  have hCmem : ∀ k ≤ 2, (C k).mem (c k) := by
    intro k hk
    rw [mem_def]
    rcases k with _ | _ | k
    · norm_num [C, c]
    · norm_num [C, c]
    · have hk2 : k = 0 := by omega
      subst hk2
      norm_num [C, c]
  have hmem_pos : (horner 2 C Z).mem (∑ k ∈ Finset.range 3, c k * Complex.I ^ k) :=
    mem_horner (mem_mid Z) hCmem
  have hhorner_mid : (horner 2 C Z).mid = -2 := by
    rw [horner_def, hornerEval_def, hornerAux_succ, hornerAux_succ, hornerAux_zero]
    simp only [add_mid, mul_mid, singleton_mid, Z, C]
    ring_nf
    simp [Complex.I_sq]
  have hnot_mem : ¬ (horner 2 C Z).mem ((∑ k ∈ Finset.range 3, c k * Complex.I ^ k) + 1) := by
    rw [mem_def, hrad_eq, hhorner_mid]
    have hsum_val : ∑ k ∈ Finset.range 3, c k * Complex.I ^ k = (-2 : ℂ) + 1 / 8 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one, mul_one, c]
      norm_num
    rw [hsum_val]
    have hdiff : ((-2 : ℂ) + 1 / 8 + 1) - (-2 : ℂ) = ((9 / 8 : ℝ) : ℂ) := by norm_num
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    norm_num
  have hZ'_rad : 1 / 2 < (horner 2 C Z').rad := by
    rw [horner_def, hornerEval_def, hornerAux_succ, hornerAux_succ, hornerAux_zero]
    simp only [add_rad, mul_rad, add_mid, mul_mid, Z', C]
    norm_num
    have h1 : ‖Complex.I * (2 : ℂ) + Complex.I‖ = 3 := by
      calc
        ‖Complex.I * (2 : ℂ) + Complex.I‖ = ‖(3 : ℂ) * Complex.I‖ := by
          congr 1; ring
        _ = 3 := by norm_num
    rw [h1]
    norm_num
  exact ⟨hrad_eq, hmem_pos, hnot_mem, hZ'_rad⟩

end ComplexDiscInterval

end

end NumericalAnalysis

/-! ### Kernel reduction smoke tests (`by decide`) -/

private theorem scaledComplexRect_horner_decide_test :
    NumericalAnalysis.ScaledComplexRect.horner 1000 2
      (fun k ↦
        if k = 0 then ⟨⟨1000, 1000⟩, ⟨0, 0⟩⟩
        else if k = 1 then ⟨⟨500, 500⟩, ⟨0, 0⟩⟩
        else ⟨⟨250, 250⟩, ⟨0, 0⟩⟩)
      ⟨⟨500, 500⟩, ⟨500, 500⟩⟩ = ⟨⟨1249, 1251⟩, ⟨374, 376⟩⟩ := by decide

private theorem scaledComplexRect_horner_box_decide_test :
    NumericalAnalysis.ScaledComplexRect.horner 100 2
      (fun k ↦
        if k = 0 then ⟨⟨100, 100⟩, ⟨0, 0⟩⟩
        else if k = 1 then ⟨⟨0, 50⟩, ⟨0, 0⟩⟩
        else ⟨⟨0, 0⟩, ⟨100, 100⟩⟩)
      ⟨⟨-50, 50⟩, ⟨0, 50⟩⟩ = ⟨⟨50, 150⟩, ⟨-50, 50⟩⟩ := by decide
