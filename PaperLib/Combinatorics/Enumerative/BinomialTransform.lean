module

public import PaperLib.Combinatorics.Enumerative.BinomialTransform.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# The Self-Inverse Alternating Binomial Transform

This module develops the self-inverse alternating binomial transform on sequences `ℕ → M`
taking values in an additive commutative group `M`, verified under standard Lean axioms:
$$
  (\mathrm{altBinomialTransform}\; f)\; n
  = \sum_{k=0}^{n} \left((-1)^k \binom{n}{k}\right) \bullet f(k)
  = (-1)^n \bullet (\mathrm{invBinomialTransform}\; f)\; n.
$$

It is factored onto `PaperLib.Combinatorics.invBinomialTransform` and
`PaperLib.Combinatorics.binomialTransform` from
`PaperLib.Combinatorics.Enumerative.BinomialTransform.Basic`.

## Main definitions

- `PaperLib.Combinatorics.altBinomialTransform`: alternating binomial transform of a sequence
  `ℕ → M` into an additive commutative group `M`.
- `PaperLib.Combinatorics.altBinomialTransformAddEquiv`: `altBinomialTransform` bundled as an
  involutive additive automorphism of `ℕ → M`.

## Main results

- `PaperLib.Combinatorics.altBinomialTransform_eq_neg_one_pow_smul_invBinomialTransform`,
  `PaperLib.Combinatorics.invBinomialTransform_eq_neg_one_pow_smul_altBinomialTransform`,
  `PaperLib.Combinatorics.altBinomialTransform_eq_binomialTransform_neg_one_pow_smul`:
  bridges to `PaperLib.Combinatorics.invBinomialTransform` and
  `PaperLib.Combinatorics.binomialTransform`.
- `PaperLib.Combinatorics.altBinomialTransform_zero`,
  `PaperLib.Combinatorics.altBinomialTransform_one`,
  `PaperLib.Combinatorics.altBinomialTransform_two`,
  `PaperLib.Combinatorics.altBinomialTransform_zero_fun`,
  `PaperLib.Combinatorics.altBinomialTransform_add`,
  `PaperLib.Combinatorics.altBinomialTransform_neg`,
  `PaperLib.Combinatorics.altBinomialTransform_sub`,
  `PaperLib.Combinatorics.altBinomialTransform_smul`,
  `PaperLib.Combinatorics.altBinomialTransform_ring_apply`,
  `PaperLib.Combinatorics.altBinomialTransform_congr`:
  small-index evaluations, linearity, distributive scalar compatibility, ring specialization, and
  prefix congruence.
- `PaperLib.Combinatorics.altBinomialTransform_altBinomialTransform`,
  `PaperLib.Combinatorics.altBinomialTransform_involutive`,
  `PaperLib.Combinatorics.involutive_altBinomialTransform`,
  `PaperLib.Combinatorics.altBinomialTransform_eq_iff`:
  involution theorem and bidirectional equivalence.
- `PaperLib.Combinatorics.sum_neg_one_pow_choose_eq_iff`,
  `PaperLib.Combinatorics.altBinomialTransform_eq_of_eq_on`,
  `PaperLib.Combinatorics.altBinomialTransform_eq_of_eq_on_pos`,
  `PaperLib.Combinatorics.sum_neg_one_pow_choose_eq_of_eq_on_pos`,
  `PaperLib.Combinatorics.altBinomialTransform_eq_add_sum_Icc`,
  `PaperLib.Combinatorics.altBinomialTransform_eq_sum_Icc_of_zero`,
  `PaperLib.Combinatorics.sum_range_neg_one_pow_choose_eq_add_Icc`,
  `PaperLib.Combinatorics.sum_range_neg_one_pow_choose_eq_sum_Icc`,
  `PaperLib.Combinatorics.sum_Icc_neg_one_pow_choose_eq`,
  `PaperLib.Combinatorics.sum_Icc_neg_one_pow_choose_eq_of_zero`,
  `PaperLib.Combinatorics.sum_Icc_neg_one_pow_choose_eq_iff`: ring inversion, bounded inversion
  at a single index `n`, and positive-index (`Finset.Icc 1 n`) variants.
- `PaperLib.Combinatorics.altBinomialTransform_const`,
  `PaperLib.Combinatorics.altBinomialTransform_single_zero`,
  `PaperLib.Combinatorics.altBinomialTransform_natCast_smul`,
  `PaperLib.Combinatorics.altBinomialTransform_natCast_id`,
  `PaperLib.Combinatorics.altBinomialTransform_one_sub`,
  `PaperLib.Combinatorics.altBinomialTransform_two_pow`,
  `PaperLib.Combinatorics.exists_sum_neg_one_pow_choose_ne_of_ne_zero`,
  `PaperLib.Combinatorics.exists_sum_Icc_neg_one_pow_choose_ne_at_zero`: closed-form evaluations
  and hypothesis-sharpness counterexamples.

## References

- Louis Comtet, *Advanced Combinatorics*, Springer, 1974, doi:10.1007/978-94-010-2196-8.
- Robert Brawer and Magnus Pirovino, *The linear algebra of the Pascal matrix*, Linear Algebra and
  its Applications 174 (1992), 13–23, doi:10.1016/0024-3795(92)90038-c.
- Kwang-Wu Chen, *Identities from the binomial transform*, Journal of Number Theory 124 (2007),
  no. 1, 142–150, doi:10.1016/j.jnt.2006.07.015.
- Khristo N. Boyadzhiev, *Notes on the Binomial Transform*, World Scientific, 2017,
  doi:10.1142/10848.
* Kunle Adegoke, Robert Frontczak, *Some notes on an identity of Frisch*, arXiv:2405.10978
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

/-! ### Definition and basic algebraic properties -/

section AddCommGroup

variable {M : Type*} [AddCommGroup M]

/-- The **alternating binomial transform** of a sequence `f : ℕ → M` into an additive commutative
group `M`, defined via `PaperLib.Combinatorics.invBinomialTransform` by
`altBinomialTransform f n = (-1 : ℤ) ^ n • invBinomialTransform f n`, which expands to
`∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • f k`. -/
@[expose]
def altBinomialTransform (f : ℕ → M) (n : ℕ) : M :=
  (-1 : ℤ) ^ n • invBinomialTransform f n

/-- Bridge between `PaperLib.Combinatorics.altBinomialTransform` and
`PaperLib.Combinatorics.invBinomialTransform`. -/
theorem altBinomialTransform_eq_neg_one_pow_smul_invBinomialTransform
    (f : ℕ → M) (n : ℕ) :
    altBinomialTransform f n = (-1 : ℤ) ^ n • invBinomialTransform f n :=
  rfl

/-- Recovering `PaperLib.Combinatorics.invBinomialTransform` from
`PaperLib.Combinatorics.altBinomialTransform`. -/
theorem invBinomialTransform_eq_neg_one_pow_smul_altBinomialTransform
    (f : ℕ → M) (n : ℕ) :
    invBinomialTransform f n = (-1 : ℤ) ^ n • altBinomialTransform f n := by
  rw [altBinomialTransform_eq_neg_one_pow_smul_invBinomialTransform, smul_smul, ← pow_add,
    ← two_mul, pow_mul]
  simp

/-- Pointwise definitional expansion of `PaperLib.Combinatorics.altBinomialTransform`. -/
theorem altBinomialTransform_apply (f : ℕ → M) (n : ℕ) :
    altBinomialTransform f n =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • f k := by
  rw [altBinomialTransform_eq_neg_one_pow_smul_invBinomialTransform,
    invBinomialTransform_zsmul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [smul_smul]
  congr 1
  rw [← mul_assoc, ← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul]
  simp

/-- Function-level definitional expansion of `PaperLib.Combinatorics.altBinomialTransform`. -/
theorem altBinomialTransform_def (f : ℕ → M) :
    altBinomialTransform f =
      fun n ↦ ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • f k :=
  funext (altBinomialTransform_apply f)

/-- Bridge expressing `PaperLib.Combinatorics.altBinomialTransform` as the forward
`PaperLib.Combinatorics.binomialTransform` of the sign-alternating sequence `k ↦ (-1) ^ k • f k`. -/
theorem altBinomialTransform_eq_binomialTransform_neg_one_pow_smul
    (f : ℕ → M) (n : ℕ) :
    altBinomialTransform f n = binomialTransform (fun k ↦ (-1 : ℤ) ^ k • f k) n := by
  rw [altBinomialTransform_apply, binomialTransform_nsmul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← natCast_zsmul, smul_smul, mul_comm]

/-- At index `0`, the binomial transform returns `f 0`. -/
@[simp, grind =]
theorem altBinomialTransform_zero (f : ℕ → M) : altBinomialTransform f 0 = f 0 := by
  simp [altBinomialTransform, invBinomialTransform_zero_index]

/-- At index `1`, the binomial transform evaluates to `f 0 - f 1`. -/
@[simp, grind =]
theorem altBinomialTransform_one (f : ℕ → M) : altBinomialTransform f 1 = f 0 - f 1 := by
  rw [altBinomialTransform_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg]

/-- At index `2`, the binomial transform evaluates to `f 0 - (2 : ℤ) • f 1 + f 2`. -/
theorem altBinomialTransform_two (f : ℕ → M) :
    altBinomialTransform f 2 = f 0 - (2 : ℤ) • f 1 + f 2 := by
  rw [altBinomialTransform_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [sub_eq_add_neg, neg_smul]

/-- The binomial transform of the identically zero sequence is zero. -/
@[simp, grind =]
theorem altBinomialTransform_zero_fun (n : ℕ) :
    altBinomialTransform (fun _ : ℕ ↦ (0 : M)) n = 0 := by
  simp [altBinomialTransform, show (fun _ : ℕ ↦ (0 : M)) = 0 from rfl, invBinomialTransform_zero]

/-- Additivity of `PaperLib.Combinatorics.altBinomialTransform` in the sequence `f`. -/
theorem altBinomialTransform_add (f g : ℕ → M) (n : ℕ) :
    altBinomialTransform (f + g) n = altBinomialTransform f n + altBinomialTransform g n := by
  simp only [altBinomialTransform, invBinomialTransform_add, Pi.add_apply, smul_add]

/-- Compatibility of `PaperLib.Combinatorics.altBinomialTransform` with pointwise negation. -/
theorem altBinomialTransform_neg (f : ℕ → M) (n : ℕ) :
    altBinomialTransform (-f) n = -altBinomialTransform f n := by
  simp only [altBinomialTransform, invBinomialTransform_neg, Pi.neg_apply, smul_neg]

/-- Compatibility of `PaperLib.Combinatorics.altBinomialTransform` with pointwise subtraction. -/
theorem altBinomialTransform_sub (f g : ℕ → M) (n : ℕ) :
    altBinomialTransform (f - g) n = altBinomialTransform f n - altBinomialTransform g n := by
  simp only [altBinomialTransform, invBinomialTransform_sub, Pi.sub_apply, smul_sub]

/-- Compatibility of `PaperLib.Combinatorics.altBinomialTransform` with any distributive scalar
action `[DistribSMul R M]`. -/
theorem altBinomialTransform_smul {R : Type*} [DistribSMul R M] (c : R) (f : ℕ → M) (n : ℕ) :
    altBinomialTransform (c • f) n = c • altBinomialTransform f n := by
  rw [altBinomialTransform, invBinomialTransform_smul, Pi.smul_apply]
  exact (map_zsmul (DistribSMul.toAddMonoidHom M c) _ _).symm

/-- Congruence of `PaperLib.Combinatorics.altBinomialTransform`: `(altBinomialTransform f) n`
depends only on `f k` for `k ≤ n`. -/
theorem altBinomialTransform_congr {f g : ℕ → M} {n : ℕ} (h : ∀ k ≤ n, f k = g k) :
    altBinomialTransform f n = altBinomialTransform g n := by
  rw [altBinomialTransform, invBinomialTransform_congr h, altBinomialTransform]

/-- Splitting the `k = 0` term out of `PaperLib.Combinatorics.altBinomialTransform` expresses it as
`f 0` plus a sum over `Finset.Icc 1 n`. -/
theorem altBinomialTransform_eq_add_sum_Icc (f : ℕ → M) (n : ℕ) :
    altBinomialTransform f n =
      f 0 + ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • f k := by
  rw [altBinomialTransform_apply, Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ n),
    Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
  simp

/-- When `f 0 = 0`, `PaperLib.Combinatorics.altBinomialTransform f n` reduces to the sum over
`Finset.Icc 1 n`. -/
theorem altBinomialTransform_eq_sum_Icc_of_zero {f : ℕ → M} (hf0 : f 0 = 0) (n : ℕ) :
    altBinomialTransform f n =
      ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • f k := by
  rw [altBinomialTransform_eq_add_sum_Icc, hf0, zero_add]

/-! ### Involution theorem and bounded inversion -/

/-- Pointwise involution property of `PaperLib.Combinatorics.altBinomialTransform`: applying the
transform twice returns `f n` for every additive commutative group `M` and index `n`. -/
@[simp, grind =]
theorem altBinomialTransform_altBinomialTransform (f : ℕ → M) (n : ℕ) :
    altBinomialTransform (altBinomialTransform f) n = f n := by
  rw [altBinomialTransform_eq_neg_one_pow_smul_invBinomialTransform]
  have hinner : altBinomialTransform f = binomialTransform (fun k ↦ (-1 : ℤ) ^ k • f k) :=
    funext (altBinomialTransform_eq_binomialTransform_neg_one_pow_smul f)
  rw [hinner, invBinomialTransform_binomialTransform, smul_smul, ← pow_add, ← two_mul,
    pow_mul]
  simp

/-- Function-level involution property of `PaperLib.Combinatorics.altBinomialTransform`. -/
theorem altBinomialTransform_involutive (f : ℕ → M) :
    altBinomialTransform (altBinomialTransform f) = f :=
  funext (altBinomialTransform_altBinomialTransform f)

/-- `PaperLib.Combinatorics.altBinomialTransform` is an involution in the sense of
`Function.Involutive`. -/
theorem involutive_altBinomialTransform :
    Function.Involutive (altBinomialTransform : (ℕ → M) → (ℕ → M)) :=
  altBinomialTransform_involutive

/-- Injectivity of `PaperLib.Combinatorics.altBinomialTransform` on `ℕ → M`. -/
theorem altBinomialTransform_injective :
    Function.Injective (altBinomialTransform : (ℕ → M) → (ℕ → M)) :=
  involutive_altBinomialTransform.injective

/-- Surjectivity of `PaperLib.Combinatorics.altBinomialTransform` on `ℕ → M`. -/
theorem altBinomialTransform_surjective :
    Function.Surjective (altBinomialTransform : (ℕ → M) → (ℕ → M)) :=
  involutive_altBinomialTransform.surjective

/-- Bijectivity of `PaperLib.Combinatorics.altBinomialTransform` on `ℕ → M`. -/
theorem altBinomialTransform_bijective :
    Function.Bijective (altBinomialTransform : (ℕ → M) → (ℕ → M)) :=
  involutive_altBinomialTransform.bijective

/-- Bidirectional equivalence for `PaperLib.Combinatorics.altBinomialTransform`:
`altBinomialTransform f = g ↔ altBinomialTransform g = f`. -/
theorem altBinomialTransform_eq_iff {f g : ℕ → M} :
    altBinomialTransform f = g ↔ altBinomialTransform g = f :=
  involutive_altBinomialTransform.eq_iff.trans eq_comm

/-- `PaperLib.Combinatorics.altBinomialTransform` bundled as an involutive additive automorphism
of `ℕ → M`. -/
@[expose]
def altBinomialTransformAddEquiv : (ℕ → M) ≃+ (ℕ → M) where
  toFun := altBinomialTransform
  invFun := altBinomialTransform
  left_inv := altBinomialTransform_involutive
  right_inv := altBinomialTransform_involutive
  map_add' f g := funext (altBinomialTransform_add f g)

/-- Forward evaluation of `PaperLib.Combinatorics.altBinomialTransformAddEquiv`. -/
@[simp]
theorem altBinomialTransformAddEquiv_apply (f : ℕ → M) :
    altBinomialTransformAddEquiv f = altBinomialTransform f :=
  rfl

/-- The inverse of `PaperLib.Combinatorics.altBinomialTransformAddEquiv` is itself. -/
theorem altBinomialTransformAddEquiv_symm :
    (altBinomialTransformAddEquiv (M := M)).symm = altBinomialTransformAddEquiv :=
  rfl

/-- Inverse evaluation of `PaperLib.Combinatorics.altBinomialTransformAddEquiv`. -/
@[simp]
theorem altBinomialTransformAddEquiv_symm_apply (f : ℕ → M) :
    altBinomialTransformAddEquiv.symm f = altBinomialTransform f :=
  rfl

/-- Bounded inversion over `[AddCommGroup M]`: if `altBinomialTransform f k = g k` for all `k ≤ n`,
then `altBinomialTransform g n = f n`. -/
theorem altBinomialTransform_eq_of_eq_on {f g : ℕ → M} {n : ℕ}
    (h : ∀ k ≤ n, altBinomialTransform f k = g k) :
    altBinomialTransform g n = f n := by
  rw [← altBinomialTransform_altBinomialTransform f n]
  exact altBinomialTransform_congr fun k hk ↦ (h k hk).symm

/-- Bounded inversion over `[AddCommGroup M]` from a `k = 0` boundary condition and positive-index
hypotheses `1 ≤ k ≤ n`. -/
theorem altBinomialTransform_eq_of_eq_on_pos {f g : ℕ → M} {n : ℕ} (h0 : g 0 = f 0)
    (hpos : ∀ k ≤ n, 1 ≤ k → altBinomialTransform f k = g k) :
    altBinomialTransform g n = f n := by
  refine altBinomialTransform_eq_of_eq_on fun k hk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [h0]
  · exact hpos k hk (Nat.pos_of_ne_zero hk0)

end AddCommGroup

section Ring

variable {R : Type*} [Ring R]

/-- Specialization of `PaperLib.Combinatorics.altBinomialTransform` to any associative unital ring
`R`:
`altBinomialTransform f n = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * f k`. -/
theorem altBinomialTransform_ring_apply (f : ℕ → R) (n : ℕ) :
    altBinomialTransform f n =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * f k := by
  rw [altBinomialTransform_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul]
  push_cast
  rfl

/-- Splitting out the `k = 0` term from the alternating binomial sum over any ring `R`:
`∑ k ∈ Finset.range (n + 1), (-1) ^ k * n.choose k * f k = f 0 + ∑ k ∈ Finset.Icc 1 n, ...`. -/
theorem sum_range_neg_one_pow_choose_eq_add_Icc (f : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * f k) =
      f 0 + ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (n.choose k : R) * f k := by
  rw [Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ n), Nat.succ_eq_add_one,
    Finset.Ico_add_one_right_eq_Icc]
  simp

/-- When `f 0 = 0`, the alternating binomial sum over `Finset.range (n + 1)` equals the sum
over `Finset.Icc 1 n`. -/
theorem sum_range_neg_one_pow_choose_eq_sum_Icc {f : ℕ → R} (hf0 : f 0 = 0) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * f k) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (n.choose k : R) * f k := by
  rw [sum_range_neg_one_pow_choose_eq_add_Icc, hf0, zero_add]

/-- Global bidirectional binomial inversion over any ring `R`. -/
theorem sum_neg_one_pow_choose_eq_iff {f g : ℕ → R} :
    (∀ n, ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * f k = g n) ↔
      (∀ n, ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * g k = f n) := by
  simp_rw [← altBinomialTransform_ring_apply, ← funext_iff]
  exact altBinomialTransform_eq_iff

/-- **Bounded binomial inversion lemma** over any ring `R`: given `g 0 = f 0` and the alternating
binomial transform relation for all `1 ≤ k ≤ n`, the inverse relation holds at `n`. -/
theorem sum_neg_one_pow_choose_eq_of_eq_on_pos {f g : ℕ → R} {n : ℕ} (h0 : g 0 = f 0)
    (hpos : ∀ k ≤ n, 1 ≤ k →
      ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * f j = g k) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * g k = f n := by
  rw [← altBinomialTransform_ring_apply]
  refine altBinomialTransform_eq_of_eq_on_pos h0 fun k hk hk1 ↦ ?_
  rw [altBinomialTransform_ring_apply]
  exact hpos k hk hk1

/-- **Positive-index bounded binomial inversion** over `Finset.Icc 1 n` for `1 ≤ n`: if
`∑ j ∈ Finset.Icc 1 k, (-1 : R) ^ j * (k.choose j : R) * f j = g k` for all `1 ≤ k ≤ n`, then
`∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (n.choose k : R) * g k = f n` (with no assumption on `f 0`
or `g 0`). -/
theorem sum_Icc_neg_one_pow_choose_eq {f g : ℕ → R} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ k ≤ n, 1 ≤ k →
      ∑ j ∈ Finset.Icc 1 k, (-1 : R) ^ j * (k.choose j : R) * f j = g k) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (n.choose k : R) * g k = f n := by
  let zeroAtZero (h : ℕ → R) : ℕ → R := fun m ↦ if m = 0 then 0 else h m
  have hcongr (h : ℕ → R) (m : ℕ) :
      (∑ j ∈ Finset.Icc 1 m, (-1 : R) ^ j * (m.choose j : R) * zeroAtZero h j) =
        ∑ j ∈ Finset.Icc 1 m, (-1 : R) ^ j * (m.choose j : R) * h j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
    simp [zeroAtZero, hj0]
  have hinv := sum_neg_one_pow_choose_eq_of_eq_on_pos
    (f := zeroAtZero f) (g := zeroAtZero g) (n := n) rfl fun k hk hk1 ↦ by
      rw [sum_range_neg_one_pow_choose_eq_sum_Icc (rfl : zeroAtZero f 0 = 0) k,
        hcongr f k, hpos k hk hk1]
      simp [zeroAtZero, Nat.ne_of_gt hk1]
  rw [sum_range_neg_one_pow_choose_eq_sum_Icc (rfl : zeroAtZero g 0 = 0) n, hcongr g n] at hinv
  simpa [zeroAtZero, Nat.ne_of_gt hn] using hinv

/-- **Positive-index bounded binomial inversion** for arbitrary `n : ℕ` when `f 0 = 0`. -/
theorem sum_Icc_neg_one_pow_choose_eq_of_zero {f g : ℕ → R} {n : ℕ} (hf0 : f 0 = 0)
    (hpos : ∀ k ≤ n, 1 ≤ k →
      ∑ j ∈ Finset.Icc 1 k, (-1 : R) ^ j * (k.choose j : R) * f j = g k) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (n.choose k : R) * g k = f n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hf0]
  · exact sum_Icc_neg_one_pow_choose_eq (Nat.pos_of_ne_zero hn0) hpos

/-- Global bidirectional positive-index binomial inversion over `Finset.Icc 1 n`. -/
theorem sum_Icc_neg_one_pow_choose_eq_iff {f g : ℕ → R} :
    (∀ n, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (n.choose k : R) * f k = g n) ↔
      (∀ n, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (n.choose k : R) * g k = f n) := by
  constructor
  · intro h n hn
    exact sum_Icc_neg_one_pow_choose_eq hn fun k _ hk1 ↦ h k hk1
  · intro h n hn
    exact sum_Icc_neg_one_pow_choose_eq hn fun k _ hk1 ↦ h k hk1

end Ring

/-! ### Closed-form evaluations and sharpness witnesses -/

section Witnesses

private lemma sum_range_neg_one_pow_choose_mul_natCast (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) * (k : ℤ)) =
      if n = 1 then -1 else 0 := by
  rcases n with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · rw [ite_eq_right (by omega), Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hshift :
        (∑ j ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ (j + 1) * ((m + 2).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ)) =
          -((m + 2 : ℕ) : ℤ) *
            ∑ j ∈ Finset.range (m + 2), (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hch : (m + 2) * (m + 1).choose j = (m + 2).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq (m + 1) j
      have hchZ : ((m + 2 : ℕ) : ℤ) * ((m + 1).choose j : ℤ) =
          ((m + 2).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) := by exact_mod_cast hch
      rw [pow_succ']
      calc
        (-1 : ℤ) * (-1 : ℤ) ^ j * ((m + 2).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ)
            = -((-1 : ℤ) ^ j * (((m + 2).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ))) := by ring
        _ = -((-1 : ℤ) ^ j * (((m + 2 : ℕ) : ℤ) * ((m + 1).choose j : ℤ))) := by rw [hchZ]
        _ = -((m + 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)) := by ring
    rw [hshift, Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero m), mul_zero]

/-- Binomial transform of a constant sequence `fun _ ↦ c` in any additive commutative group `M`:
returns `c` at `n = 0` and `0` for `n ≠ 0`. -/
theorem altBinomialTransform_const {M : Type*} [AddCommGroup M] (c : M) (n : ℕ) :
    altBinomialTransform (fun _ ↦ c) n = if n = 0 then c else 0 := by
  rw [altBinomialTransform_eq_neg_one_pow_smul_invBinomialTransform, invBinomialTransform_const]
  split_ifs with hn <;> simp [hn]

/-- Binomial transform of the impulse sequence `fun k ↦ if k = 0 then c else 0` is the
constant sequence `c`. -/
theorem altBinomialTransform_single_zero {M : Type*} [AddCommGroup M] (c : M) (n : ℕ) :
    altBinomialTransform (fun k ↦ if k = 0 then c else 0) n = c := by
  trans altBinomialTransform (altBinomialTransform (fun _ ↦ c)) n
  · exact altBinomialTransform_congr fun k _ ↦ (altBinomialTransform_const c k).symm
  · exact altBinomialTransform_altBinomialTransform _ n

/-- Binomial transform of the linear sequence `fun k ↦ (k : ℤ) • c` in any additive commutative
group `M`: evaluates to `-c` at `n = 1` and `0` for `n ≠ 1`. -/
theorem altBinomialTransform_natCast_smul {M : Type*} [AddCommGroup M] (c : M) (n : ℕ) :
    altBinomialTransform (fun k ↦ (k : ℤ) • c) n = if n = 1 then -c else 0 := by
  have hpull :
      altBinomialTransform (fun k ↦ (k : ℤ) • c) n =
        (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) * (k : ℤ)) • c := by
    rw [altBinomialTransform_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
  rw [hpull, sum_range_neg_one_pow_choose_mul_natCast]
  split_ifs <;> simp

/-- Binomial transform of `fun k ↦ (k : R)` over any ring `R`: evaluates to `-1` at `n = 1`
and `0` for `n ≠ 1`. -/
theorem altBinomialTransform_natCast_id {R : Type*} [Ring R] (n : ℕ) :
    altBinomialTransform (fun k : ℕ ↦ (k : R)) n = if n = 1 then -1 else 0 := by
  have h := altBinomialTransform_natCast_smul (1 : R) n
  have hfun : (fun k : ℕ ↦ (k : ℤ) • (1 : R)) = fun k : ℕ ↦ (k : R) := by
    ext k
    simp [zsmul_eq_mul]
  rwa [hfun] at h

/-- Binomial transform of a geometric sequence `fun k ↦ x ^ k` over any ring `R` equals
`(1 - x) ^ n`. -/
theorem altBinomialTransform_one_sub {R : Type*} [Ring R] (x : R) (n : ℕ) :
    altBinomialTransform (fun k ↦ x ^ k) n = (1 - x) ^ n := by
  rw [altBinomialTransform_eq_neg_one_pow_smul_invBinomialTransform, invBinomialTransform_pow,
    zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← (Commute.neg_one_left (x - 1)).mul_pow n]
  simp [neg_sub]

/-- Specialization of `PaperLib.Combinatorics.altBinomialTransform_one_sub` at `x = 2`:
`altBinomialTransform (fun k ↦ (2 : R) ^ k) n = (-1 : R) ^ n` over any ring `R`. -/
theorem altBinomialTransform_two_pow {R : Type*} [Ring R] (n : ℕ) :
    altBinomialTransform (fun k ↦ (2 : R) ^ k) n = (-1 : R) ^ n := by
  rw [altBinomialTransform_one_sub, show (1 : R) - 2 = -1 by norm_num]

-- Concrete small-index evaluations and non-vacuity sanity checks on `ℤ`.
example :
    altBinomialTransform (fun k : ℕ ↦ (k : ℤ) ^ 2) 0 = 0 ∧
      altBinomialTransform (fun k : ℕ ↦ (k : ℤ) ^ 2) 1 = -1 ∧
      altBinomialTransform (fun k : ℕ ↦ (k : ℤ) ^ 2) 2 = 2 ∧
      altBinomialTransform (fun k : ℕ ↦ (k : ℤ) ^ 2) 3 = 0 ∧
      altBinomialTransform (altBinomialTransform (fun k : ℕ ↦ (k : ℤ) ^ 2)) 3 = 9 ∧
      (∀ n, 1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((-1 : ℤ) ^ k - 1) =
          (2 : ℤ) ^ n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [altBinomialTransform_two]; norm_num
  · rw [altBinomialTransform_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose]
  · rw [altBinomialTransform_altBinomialTransform]; norm_num
  · intro n hn
    refine sum_Icc_neg_one_pow_choose_eq hn fun k _ _ ↦ ?_
    have h2 := altBinomialTransform_two_pow (R := ℤ) k
    rw [altBinomialTransform_ring_apply, sum_range_neg_one_pow_choose_eq_add_Icc] at h2
    simp only [pow_zero] at h2
    omega

/-- **Sharpness witness** showing that `g 0 = f 0` cannot be omitted in
`PaperLib.Combinatorics.sum_neg_one_pow_choose_eq_of_eq_on_pos`: in any nontrivial ring `R`
(such as `ℤ`), taking `f k = 0` and `g k = if k = 0 then 1 else 0` satisfies the positive-index
hypotheses for all `n` and `1 ≤ k ≤ n`, while `g 0 ≠ f 0` and the inverse sum fails to recover
`f n` at every `n`. -/
theorem exists_sum_neg_one_pow_choose_ne_of_ne_zero (R : Type*) [Ring R] [Nontrivial R] :
    ∃ f g : ℕ → R,
      g 0 ≠ f 0 ∧
      (∀ n k, k ≤ n → 1 ≤ k →
        ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * f j = g k) ∧
      ∀ n, ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * g k ≠ f n := by
  refine ⟨fun _ ↦ 0, fun k ↦ if k = 0 then 1 else 0, by simp, ?_, ?_⟩
  · intro n k _ hk1
    simp [Nat.ne_of_gt hk1]
  · intro n
    rw [sum_range_neg_one_pow_choose_eq_add_Icc]
    have hzero : (∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ k * (n.choose k : R) * (if k = 0 then (1 : R) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
      simp [hk0]
    rw [hzero, ite_eq_left rfl, add_zero]
    exact one_ne_zero

/-- **Sharpness witness** showing that `1 ≤ n` (or `f 0 = 0`) cannot be omitted in
`PaperLib.Combinatorics.sum_Icc_neg_one_pow_choose_eq`: in any nontrivial ring `R`, taking
`f _ = 1` and `g _ = -1` satisfies the positive-index hypothesis for all `k ≥ 1`, yet inversion
fails at `n = 0`. -/
theorem exists_sum_Icc_neg_one_pow_choose_ne_at_zero (R : Type*) [Ring R] [Nontrivial R] :
    ∃ f g : ℕ → R,
      (∀ k, 1 ≤ k →
        ∑ j ∈ Finset.Icc 1 k, (-1 : R) ^ j * (k.choose j : R) * f j = g k) ∧
      ∑ k ∈ Finset.Icc 1 0, (-1 : R) ^ k * ((0 : ℕ).choose k : R) * g k ≠ f 0 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ -1, ?_, by simp⟩
  intro k hk1
  have hc := altBinomialTransform_const (1 : R) k
  rw [altBinomialTransform_ring_apply, sum_range_neg_one_pow_choose_eq_add_Icc,
    ite_eq_right (Nat.ne_of_gt hk1)] at hc
  simp only [mul_one] at hc ⊢
  exact eq_neg_of_add_eq_zero_right hc

end Witnesses

end PaperLib.Combinatorics
