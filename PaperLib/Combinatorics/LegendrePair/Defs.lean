module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Quaternary Legendre Pairs, Periodic Correlations, and the Gray Map

This module develops sequence alphabets, reflection symmetry, periodic cross-correlations and
autocorrelations, complementary and Legendre sequence pairs, amicable binary sets, Gaussian
norm-sum obstructions, the Krone–Sarwate Gray map correspondence, computable `GaussianInt` and `ℤ`
cast bridges, and the Kotsireas–Winterhof conjecture on even-length quaternary Legendre pairs:

1. **Sequence alphabets (`IsBinarySeq`, `IsTernarySeq`, `IsQuaternarySeq`)**: `{+1, -1}`,
   `{+1, 0, -1}`, and `{+1, i, -1, -i}` sequences, conjugation/unitary norms, phase scaling, and
   imaginary-entry characterizations (`im_ne_zero_iff`, `not_mem_one_neg_one_iff_im_ne_zero`).
2. **Symmetry and periodic correlations (`IsSymmetricSeq`, `periodicCrossCorr`,
   `periodicAutocorr`)**: shift negation $R_{a, b}(-u) = \overline{R_{b, a}(u)}$, zero-shift norms,
   bilinearity, symmetry $R_{w, x}(u) = R_{x, w}(u)$, total-sum factorization, and ring
   pushforwards.
3. **Pair predicates (`IsComplementaryPair`, `IsLegendrePair`, `IsAmicableSet`)**: length-agnostic
   `u.val ≠ 0` formulations on `Fin N`, unit-phase invariance, and symmetric amicability.
4. **Gaussian norm-sum obstructions (`normSq_sum_add_of_isLegendrePair`)**: $|\sum a_k|^2 +
   |\sum b_k|^2 = 2$, odd-length necessity for binary Legendre pairs, and row-sum normalizations.
5. **Gray map and Krone–Sarwate identity (`grayPairSeq`, `periodicAutocorr_grayPairSeq`,
   `isLegendrePair_grayPairSeq_iff`)**: bijection with binary pairs and Legendre pair criterion.
6. **Computable bridges, conjecture, and witnesses**: `IsGaussianQuaternarySeq`, `GaussianInt`/`ℤ`
   cast equivalences, `KotsireasWinterhofConjecture`, and length-$2$ existence/sharpness witnesses.

## Main declarations

- `IsBinarySeq`, `IsTernarySeq`, `IsQuaternarySeq`, `IsBinarySeq.isTernarySeq`,
  `IsBinarySeq.isQuaternarySeq`, `IsBinarySeq.star_eq`, `IsTernarySeq.star_eq`,
  `IsBinarySeq.mul_self_eq_one`, `IsQuaternarySeq.mul_star_self`, `IsQuaternarySeq.mem_unitary`,
  `IsBinarySeq.const_mul`, `IsQuaternarySeq.const_mul`,
  `IsQuaternarySeq.not_mem_one_neg_one_iff_im_ne_zero`, `IsQuaternarySeq.im_ne_zero_iff`.
- `IsSymmetricSeq`, `isSymmetricSeq_iff_forall`, `isSymmetricSeq_iff_nat`, `periodicCrossCorr`,
  `periodicAutocorr`, `periodicCrossCorr_neg`, `periodicAutocorr_neg`,
  `periodicAutocorr_zero_of_isBinarySeq`, `periodicAutocorr_zero_of_isQuaternarySeq`,
  `periodicCrossCorr_const_mul_left`, `periodicCrossCorr_const_mul_right`,
  `periodicAutocorr_const_mul`, `periodicCrossCorr_eq_self_of_isSymmetricSeq`,
  `sum_periodicCrossCorr_eq_sum_mul_star_sum`, `periodicCrossCorr_comp_ringHom`.
- `IsComplementaryPair`, `IsLegendrePair`, `IsAmicableSet`, `IsLegendrePair.const_mul_left`,
  `IsLegendrePair.const_mul_right`, `isAmicableSet_of_isSymmetricSeq`,
  `isAmicableSet_self_right_of_isSymmetricSeq`.
- `normSq_sum_add_of_isLegendrePair`, `odd_of_isLegendrePair_of_isBinarySeq`,
  `exists_phase_sum_eq_of_isLegendrePair_even`, `exists_phase_sum_eq_one_of_isLegendrePair_odd`.
- `grayPairSeq`, `grayPairSeq_self`, `isQuaternarySeq_grayPairSeq`,
  `exists_grayPairSeq_eq_of_isQuaternarySeq`, `periodicAutocorr_grayPairSeq`,
  `isLegendrePair_grayPairSeq_iff`.
- `IsGaussianQuaternarySeq`, `isLegendrePair_comp_gaussianIntToComplex`,
  `isBinarySeq_comp_intCast`, `isComplementaryPair_comp_intCast`, `isAmicableSet_comp_intCast`.
- `KotsireasWinterhofConjecture`, `exists_isLegendrePair_two`,
  `not_exists_isLegendrePair_isBinarySeq_two`.

## References

* Jonathan Jedwab, Thomas Pender, *Two constructions of quaternary Legendre pairs of even
  length*, arXiv:2408.08472 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### 1. Sequence Alphabets -/

section Alphabets

variable {ι R : Type*}

/-- A sequence `a : ι → R` is **binary** if every entry equals `1` or `-1`. -/
def IsBinarySeq [One R] [Neg R] (a : ι → R) : Prop := ∀ k, a k = 1 ∨ a k = -1

theorem isBinarySeq_def [One R] [Neg R] (a : ι → R) :
    IsBinarySeq a = (∀ k, a k = 1 ∨ a k = -1) := rfl

@[simp, grind =]
theorem isBinarySeq_iff [One R] [Neg R] {a : ι → R} :
    IsBinarySeq a ↔ ∀ k, a k = 1 ∨ a k = -1 := Iff.rfl

/-- Decidability of `Combinatorics.IsBinarySeq` over a finite index type with decidable equality. -/
instance instDecidableIsBinarySeq [Fintype ι] [One R] [Neg R] [DecidableEq R] (a : ι → R) :
    Decidable (IsBinarySeq a) :=
  inferInstanceAs (Decidable (∀ k, a k = 1 ∨ a k = -1))

/-- A sequence `a : ι → R` is **ternary** if every entry lies in `{1, 0, -1}`. -/
def IsTernarySeq [Zero R] [One R] [Neg R] (a : ι → R) : Prop :=
  ∀ k, a k = 1 ∨ a k = 0 ∨ a k = -1

theorem isTernarySeq_def [Zero R] [One R] [Neg R] (a : ι → R) :
    IsTernarySeq a = (∀ k, a k = 1 ∨ a k = 0 ∨ a k = -1) := rfl

@[simp, grind =]
theorem isTernarySeq_iff [Zero R] [One R] [Neg R] {a : ι → R} :
    IsTernarySeq a ↔ ∀ k, a k = 1 ∨ a k = 0 ∨ a k = -1 := Iff.rfl

/-- Decidability of `Combinatorics.IsTernarySeq` over a finite index type with decidable
equality. -/
instance instDecidableIsTernarySeq [Fintype ι] [Zero R] [One R] [Neg R] [DecidableEq R]
    (a : ι → R) : Decidable (IsTernarySeq a) :=
  inferInstanceAs (Decidable (∀ k, a k = 1 ∨ a k = 0 ∨ a k = -1))

/-- A complex sequence `a : ι → ℂ` is **quaternary** if every entry lies in `{1, i, -1, -i}`. -/
def IsQuaternarySeq (a : ι → ℂ) : Prop :=
  ∀ k, a k = 1 ∨ a k = Complex.I ∨ a k = -1 ∨ a k = -Complex.I

theorem isQuaternarySeq_def (a : ι → ℂ) :
    IsQuaternarySeq a = (∀ k, a k = 1 ∨ a k = Complex.I ∨ a k = -1 ∨ a k = -Complex.I) := rfl

@[simp, grind =]
theorem isQuaternarySeq_iff {a : ι → ℂ} :
    IsQuaternarySeq a ↔ ∀ k, a k = 1 ∨ a k = Complex.I ∨ a k = -1 ∨ a k = -Complex.I := Iff.rfl

/-- Every binary sequence is ternary. -/
theorem IsBinarySeq.isTernarySeq [Zero R] [One R] [Neg R] {a : ι → R} (ha : IsBinarySeq a) :
    IsTernarySeq a :=
  fun k ↦ (ha k).imp_right Or.inr

/-- Every complex binary sequence is quaternary. -/
theorem IsBinarySeq.isQuaternarySeq {a : ι → ℂ} (ha : IsBinarySeq a) : IsQuaternarySeq a :=
  fun k ↦ (ha k).imp_right fun hk ↦ Or.inr (Or.inl hk)

/-- Every entry of a binary sequence in a `StarRing` is fixed by `star`. -/
theorem IsBinarySeq.star_eq [Ring R] [StarRing R] {a : ι → R} (ha : IsBinarySeq a) (k : ι) :
    star (a k) = a k := by
  rcases ha k with h | h <;> simp [h]

/-- Every entry of a ternary sequence in a `StarRing` is fixed by `star`. -/
theorem IsTernarySeq.star_eq [Ring R] [StarRing R] {a : ι → R} (ha : IsTernarySeq a) (k : ι) :
    star (a k) = a k := by
  rcases ha k with h | h | h <;> simp [h]

/-- Every entry of a binary sequence in a ring squares to `1`. -/
theorem IsBinarySeq.mul_self_eq_one [Ring R] {a : ι → R} (ha : IsBinarySeq a) (k : ι) :
    a k * a k = 1 := by
  rcases ha k with h | h <;> simp [h]

/-- Every entry of a quaternary sequence has unit modulus squared `a k * star (a k) = 1`. -/
theorem IsQuaternarySeq.mul_star_self {a : ι → ℂ} (ha : IsQuaternarySeq a) (k : ι) :
    a k * star (a k) = 1 := by
  rcases ha k with h | h | h | h <;> simp [h]

/-- Every entry of a quaternary sequence belongs to `unitary ℂ`. -/
theorem IsQuaternarySeq.mem_unitary {a : ι → ℂ} (ha : IsQuaternarySeq a) (k : ι) :
    a k ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  exact ⟨mul_comm (star (a k)) (a k) ▸ ha.mul_star_self k, ha.mul_star_self k⟩

/-- Scaling a binary sequence by `c ∈ {1, -1}` preserves `Combinatorics.IsBinarySeq`. -/
theorem IsBinarySeq.const_mul [Ring R] {a : ι → R} (ha : IsBinarySeq a) {c : R}
    (hc : c = 1 ∨ c = -1) : IsBinarySeq (fun k ↦ c * a k) := by
  intro k; rcases hc with rfl | rfl <;> rcases ha k with h | h <;> simp [h]

/-- Pointwise negation preserves `Combinatorics.IsBinarySeq`. -/
theorem IsBinarySeq.neg [Ring R] {a : ι → R} (ha : IsBinarySeq a) : IsBinarySeq (fun k ↦ -a k) := by
  simpa using ha.const_mul (Or.inr rfl)

private lemma mul_star_self_of_mem_fourthRoots {c : ℂ}
    (hc : c ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ)) : c * star c = 1 := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp

/-- Scaling a quaternary sequence by a fourth root of unity `c ∈ {1, i, -1, -i}` preserves
`Combinatorics.IsQuaternarySeq`. -/
theorem IsQuaternarySeq.const_mul {a : ι → ℂ} (ha : IsQuaternarySeq a)
    {c : ℂ} (hc : c ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ)) :
    IsQuaternarySeq (fun k ↦ c * a k) := by
  intro k; rcases hc with rfl | rfl | rfl | rfl <;> rcases ha k with h | h | h | h <;> simp [h]

/-- An entry `a k` of a quaternary sequence has nonzero imaginary part if and only if
`a k = Complex.I ∨ a k = -Complex.I`. -/
theorem IsQuaternarySeq.im_ne_zero_iff {a : ι → ℂ} (ha : IsQuaternarySeq a) (k : ι) :
    (a k).im ≠ 0 ↔ a k = Complex.I ∨ a k = -Complex.I := by
  rcases ha k with h | h | h | h <;> simp [h, Complex.ext_iff]

/-- An entry `a k` of a quaternary sequence lies outside `{1, -1}` if and only if its imaginary
part is nonzero. -/
theorem IsQuaternarySeq.not_mem_one_neg_one_iff_im_ne_zero {a : ι → ℂ}
    (ha : IsQuaternarySeq a) (k : ι) :
    a k ∉ ({(1 : ℂ), -1} : Set ℂ) ↔ (a k).im ≠ 0 := by
  rcases ha k with h | h | h | h <;> simp [h, Complex.ext_iff]

end Alphabets

/-! ### 2. Reflection Symmetry and Periodic Correlations -/

section SymmetryAndCorrelations

variable {N : ℕ} {ι R S : Type*}

/-- A finite sequence `a : Fin N → R` is **symmetric** if `a (-k) = a k` for every `k` with
`k.val ≠ 0`. -/
def IsSymmetricSeq (a : Fin N → R) : Prop := ∀ k : Fin N, k.val ≠ 0 → a (-k) = a k

theorem isSymmetricSeq_def (a : Fin N → R) :
    IsSymmetricSeq a = (∀ k : Fin N, k.val ≠ 0 → a (-k) = a k) := rfl

@[simp, grind =]
theorem isSymmetricSeq_iff {a : Fin N → R} :
    IsSymmetricSeq a ↔ ∀ k : Fin N, k.val ≠ 0 → a (-k) = a k := Iff.rfl

/-- Decidability of `Combinatorics.IsSymmetricSeq` when `R` has decidable equality. -/
instance instDecidableIsSymmetricSeq [DecidableEq R] (a : Fin N → R) :
    Decidable (IsSymmetricSeq a) :=
  inferInstanceAs (Decidable (∀ k : Fin N, k.val ≠ 0 → a (-k) = a k))

/-- Every entry `k : Fin N` (including `k.val = 0`) of a symmetric sequence satisfies
`a (-k) = a k`. -/
theorem IsSymmetricSeq.apply_neg {a : Fin N → R} (ha : IsSymmetricSeq a) (k : Fin N) :
    a (-k) = a k := by
  by_cases hk : k.val = 0
  · have hneg : -k = k := by ext; simp [Fin.neg_def, hk]
    rw [hneg]
  · exact ha k hk

/-- Unquantified-zero characterization of `Combinatorics.IsSymmetricSeq`: `a (-k) = a k` holds for
all `k : Fin N` (since `-k = k` when `k.val = 0`). -/
theorem isSymmetricSeq_iff_forall {a : Fin N → R} : IsSymmetricSeq a ↔ ∀ k : Fin N, a (-k) = a k :=
  ⟨fun ha k ↦ ha.apply_neg k, fun ha k _ ↦ ha k⟩

/-- Under `[NeZero N]`, `Combinatorics.IsSymmetricSeq a` is equivalent to `a (-k) = a k` for every
`k ≠ 0`. -/
theorem isSymmetricSeq_iff_ne_zero [NeZero N] {a : Fin N → R} :
    IsSymmetricSeq a ↔ ∀ k : Fin N, k ≠ 0 → a (-k) = a k := by
  simp only [IsSymmetricSeq, ne_eq, Fin.ext_iff, Fin.val_zero]

/-- Natural-index characterization of `Combinatorics.IsSymmetricSeq`: `a` is symmetric if and only
if `a ⟨N - k.val, _⟩ = a k` for every `k : Fin N` with `0 < k.val`. -/
theorem isSymmetricSeq_iff_nat {a : Fin N → R} :
    IsSymmetricSeq a ↔ ∀ (k : Fin N) (hk : 0 < k.val),
      a ⟨N - k.val, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) hk⟩ = a k := by
  refine ⟨fun ha k hk ↦ ?_, fun ha k hk ↦ ?_⟩
  · have hneg : (-k : Fin N) = ⟨N - k.val, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) hk⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) hk))
    rw [← hneg]; exact ha k (Nat.ne_of_gt hk)
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk
    have hneg : (-k : Fin N) = ⟨N - k.val, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) hk_pos⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) hk_pos))
    rw [hneg]; exact ha k hk_pos

/-- The **periodic cross-correlation** $R_{a, b}(u) = \sum_{k \in \iota} a_k \overline{b_{k + u}}$
of two sequences `a b : ι → R` at shift `u : ι`. -/
def periodicCrossCorr [Fintype ι] [Add ι] [Semiring R] [Star R] (a b : ι → R) (u : ι) : R :=
  ∑ k : ι, a k * star (b (k + u))

theorem periodicCrossCorr_def [Fintype ι] [Add ι] [Semiring R] [Star R] (a b : ι → R) (u : ι) :
    periodicCrossCorr a b u = ∑ k : ι, a k * star (b (k + u)) := rfl

/-- The **periodic autocorrelation**
$R_a(u) = R_{a, a}(u) = \sum_{k \in \iota} a_k \overline{a_{k + u}}$ of a sequence `a : ι → R` at
shift `u : ι`. -/
def periodicAutocorr [Fintype ι] [Add ι] [Semiring R] [Star R] (a : ι → R) (u : ι) : R :=
  periodicCrossCorr a a u

theorem periodicAutocorr_def [Fintype ι] [Add ι] [Semiring R] [Star R] (a : ι → R) (u : ι) :
    periodicAutocorr a u = periodicCrossCorr a a u := rfl

theorem periodicAutocorr_eq_sum [Fintype ι] [Add ι] [Semiring R] [Star R] (a : ι → R) (u : ι) :
    periodicAutocorr a u = ∑ k : ι, a k * star (a (k + u)) := rfl

/-- Negating the shift conjugates and swaps arguments of `Combinatorics.periodicCrossCorr`:
$R_{a, b}(-u) = \overline{R_{b, a}(u)}$. -/
theorem periodicCrossCorr_neg [Fintype ι] [AddCommGroup ι] [Semiring R] [StarRing R]
    (a b : ι → R) (u : ι) : periodicCrossCorr a b (-u) = star (periodicCrossCorr b a u) := by
  rw [periodicCrossCorr_def, periodicCrossCorr_def, star_sum]
  exact (Fintype.sum_equiv (Equiv.addRight u) _ _ fun k ↦ by simp [star_mul]).symm

/-- Negating the shift conjugates `Combinatorics.periodicAutocorr`:
$R_a(-u) = \overline{R_a(u)}$. -/
theorem periodicAutocorr_neg [Fintype ι] [AddCommGroup ι] [Semiring R] [StarRing R]
    (a : ι → R) (u : ι) : periodicAutocorr a (-u) = star (periodicAutocorr a u) :=
  periodicCrossCorr_neg a a u

/-- At shift `0`, the periodic autocorrelation of any binary sequence equals `Fintype.card ι`. -/
theorem periodicAutocorr_zero_of_isBinarySeq [Fintype ι] [AddZeroClass ι] [Ring R] [StarRing R]
    {a : ι → R} (ha : IsBinarySeq a) : periodicAutocorr a 0 = Fintype.card ι := by
  rw [periodicAutocorr_eq_sum]
  have hterm : ∀ k : ι, a k * star (a (k + 0)) = 1 := fun k ↦ by
    rw [add_zero, ha.star_eq k, ha.mul_self_eq_one k]
  simp_rw [hterm]; simp

/-- At shift `0`, the periodic autocorrelation of any complex quaternary sequence equals
`Fintype.card ι`. -/
theorem periodicAutocorr_zero_of_isQuaternarySeq [Fintype ι] [AddZeroClass ι]
    {a : ι → ℂ} (ha : IsQuaternarySeq a) : periodicAutocorr a 0 = Fintype.card ι := by
  rw [periodicAutocorr_eq_sum]
  have hterm : ∀ k : ι, a k * star (a (k + 0)) = 1 := fun k ↦ by
    rw [add_zero, ha.mul_star_self k]
  simp_rw [hterm]; simp

@[simp]
theorem periodicCrossCorr_const_mul_left [Fintype ι] [Add ι] [Semiring R] [Star R]
    (c : R) (a b : ι → R) (u : ι) :
    periodicCrossCorr (fun k ↦ c * a k) b u = c * periodicCrossCorr a b u := by
  simp only [periodicCrossCorr_def, mul_assoc, ← Finset.mul_sum]

@[simp]
theorem periodicCrossCorr_const_mul_right [Fintype ι] [Add ι] [CommSemiring R] [StarRing R]
    (c : R) (a b : ι → R) (u : ι) :
    periodicCrossCorr a (fun k ↦ c * b k) u = star c * periodicCrossCorr a b u := by
  rw [periodicCrossCorr_def, periodicCrossCorr_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul]; ring

@[simp]
theorem periodicAutocorr_const_mul [Fintype ι] [Add ι] [CommSemiring R] [StarRing R]
    (c : R) (a : ι → R) (u : ι) :
    periodicAutocorr (fun k ↦ c * a k) u = (c * star c) * periodicAutocorr a u := by
  rw [periodicAutocorr_def, periodicCrossCorr_const_mul_left, periodicCrossCorr_const_mul_right,
    mul_assoc, periodicAutocorr_def]

theorem periodicCrossCorr_add_left [Fintype ι] [Add ι] [Semiring R] [Star R]
    (a₁ a₂ b : ι → R) (u : ι) :
    periodicCrossCorr (fun k ↦ a₁ k + a₂ k) b u =
      periodicCrossCorr a₁ b u + periodicCrossCorr a₂ b u := by
  simp only [periodicCrossCorr_def, add_mul, Finset.sum_add_distrib]

theorem periodicCrossCorr_add_right [Fintype ι] [Add ι] [Semiring R] [StarRing R]
    (a b₁ b₂ : ι → R) (u : ι) :
    periodicCrossCorr a (fun k ↦ b₁ k + b₂ k) u =
      periodicCrossCorr a b₁ u + periodicCrossCorr a b₂ u := by
  simp only [periodicCrossCorr_def, star_add, mul_add, Finset.sum_add_distrib]

/-- Symmetric self-conjugate sequences on `Fin N` have symmetric periodic cross-correlations:
$R_{w, x}(u) = R_{x, w}(u)$ for every shift `u : Fin N`. -/
theorem periodicCrossCorr_eq_self_of_isSymmetricSeq [CommSemiring R] [Star R] {w x : Fin N → R}
    (hw : IsSymmetricSeq w) (hx : IsSymmetricSeq x)
    (hw_star : ∀ k, star (w k) = w k) (hx_star : ∀ k, star (x k) = x k) (u : Fin N) :
    periodicCrossCorr w x u = periodicCrossCorr x w u := by
  have : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt)⟩
  rw [periodicCrossCorr_def, periodicCrossCorr_def]
  let e : Fin N ≃ Fin N := (Equiv.neg (Fin N)).trans (Equiv.subRight u)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hek : e k = -(k + u) := by simp [e, sub_eq_add_neg, add_comm]
  have heku : e k + u = -k := by simp [e]
  rw [heku, hek, hw.apply_neg (k + u), hx.apply_neg k, hx_star k, hw_star (k + u), mul_comm]

/-- Summing `Combinatorics.periodicCrossCorr a b u` over all shifts `u : Fin N` factors as
$(\sum_k a_k) \overline{(\sum_k b_k)}$. -/
theorem sum_periodicCrossCorr_eq_sum_mul_star_sum [Semiring R] [StarRing R] (a b : Fin N → R) :
    ∑ u : Fin N, periodicCrossCorr a b u = (∑ k : Fin N, a k) * star (∑ k : Fin N, b k) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : NeZero N := ⟨hN.ne'⟩
    simp_rw [periodicCrossCorr_def]
    rw [Finset.sum_comm, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    exact congrArg (a k * ·) (Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ ↦ rfl)

/-- Any ring homomorphism intertwining `star` commutes with `Combinatorics.periodicCrossCorr`. -/
theorem periodicCrossCorr_comp_ringHom [Fintype ι] [Add ι] [Semiring R] [Star R]
    [Semiring S] [Star S] (f : R →+* S) (hf : ∀ x, f (star x) = star (f x))
    (a b : ι → R) (u : ι) :
    periodicCrossCorr (f ∘ a) (f ∘ b) u = f (periodicCrossCorr a b u) := by
  simp only [periodicCrossCorr_def, Function.comp_apply, map_sum, map_mul, hf]

/-- Any ring homomorphism intertwining `star` commutes with `Combinatorics.periodicAutocorr`. -/
theorem periodicAutocorr_comp_ringHom [Fintype ι] [Add ι] [Semiring R] [Star R]
    [Semiring S] [Star S] (f : R →+* S) (hf : ∀ x, f (star x) = star (f x)) (a : ι → R) (u : ι) :
    periodicAutocorr (f ∘ a) u = f (periodicAutocorr a u) :=
  periodicCrossCorr_comp_ringHom f hf a a u

@[simp, grind =]
theorem periodicCrossCorr_comp_gaussianIntToComplex [Fintype ι] [Add ι]
    (a b : ι → GaussianInt) (u : ι) :
    periodicCrossCorr (GaussianInt.toComplex ∘ a) (GaussianInt.toComplex ∘ b) u =
      GaussianInt.toComplex (periodicCrossCorr a b u) :=
  periodicCrossCorr_comp_ringHom GaussianInt.toComplex GaussianInt.toComplex_star a b u

@[simp, grind =]
theorem periodicAutocorr_comp_gaussianIntToComplex [Fintype ι] [Add ι]
    (a : ι → GaussianInt) (u : ι) :
    periodicAutocorr (GaussianInt.toComplex ∘ a) u =
      GaussianInt.toComplex (periodicAutocorr a u) :=
  periodicCrossCorr_comp_gaussianIntToComplex a a u

@[simp, grind =]
theorem periodicCrossCorr_comp_intCast [Fintype ι] [Add ι] [Ring R] [StarRing R]
    (a b : ι → ℤ) (u : ι) :
    periodicCrossCorr ((Int.cast : ℤ → R) ∘ a) ((Int.cast : ℤ → R) ∘ b) u =
      ((periodicCrossCorr a b u : ℤ) : R) := by
  change periodicCrossCorr (Int.castRingHom R ∘ a) (Int.castRingHom R ∘ b) u =
    Int.castRingHom R (periodicCrossCorr a b u)
  exact periodicCrossCorr_comp_ringHom (Int.castRingHom R) (fun x ↦ by simp) a b u

@[simp, grind =]
theorem periodicAutocorr_comp_intCast [Fintype ι] [Add ι] [Ring R] [StarRing R]
    (a : ι → ℤ) (u : ι) :
    periodicAutocorr ((Int.cast : ℤ → R) ∘ a) u = ((periodicAutocorr a u : ℤ) : R) :=
  periodicCrossCorr_comp_intCast a a u

end SymmetryAndCorrelations

/-! ### 3. Complementary Pairs, Legendre Pairs, and Amicable Sets -/

section PairPredicates

variable {N : ℕ}

/-- Two sequences `a b : Fin N → R` form a **periodic complementary pair** if
$R_a(u) + R_b(u) = 0$ for every nonzero shift `u` (`u.val ≠ 0`). -/
def IsComplementaryPair {R : Type*} [Semiring R] [Star R] (a b : Fin N → R) : Prop :=
  ∀ u : Fin N, u.val ≠ 0 → periodicAutocorr a u + periodicAutocorr b u = 0

theorem isComplementaryPair_def {R : Type*} [Semiring R] [Star R] (a b : Fin N → R) :
    IsComplementaryPair a b =
      (∀ u : Fin N, u.val ≠ 0 → periodicAutocorr a u + periodicAutocorr b u = 0) := rfl

@[simp, grind =]
theorem isComplementaryPair_iff {R : Type*} [Semiring R] [Star R] {a b : Fin N → R} :
    IsComplementaryPair a b ↔
      ∀ u : Fin N, u.val ≠ 0 → periodicAutocorr a u + periodicAutocorr b u = 0 := Iff.rfl

/-- Decidability of `Combinatorics.IsComplementaryPair` over a ring with decidable equality. -/
instance instDecidableIsComplementaryPair {R : Type*} [Semiring R] [Star R] [DecidableEq R]
    (a b : Fin N → R) : Decidable (IsComplementaryPair a b) :=
  inferInstanceAs
    (Decidable (∀ u : Fin N, u.val ≠ 0 → periodicAutocorr a u + periodicAutocorr b u = 0))

/-- Symmetry of `Combinatorics.IsComplementaryPair`. -/
theorem IsComplementaryPair.symm {R : Type*} [Semiring R] [Star R] {a b : Fin N → R}
    (h : IsComplementaryPair a b) : IsComplementaryPair b a :=
  fun u hu ↦ add_comm (periodicAutocorr b u) (periodicAutocorr a u) ▸ h u hu

/-- Two complex sequences `a b : Fin N → ℂ` form a **quaternary Legendre pair** if both are
quaternary and $R_a(u) + R_b(u) = -2$ for every nonzero shift `u` (`u.val ≠ 0`). -/
def IsLegendrePair (a b : Fin N → ℂ) : Prop :=
  IsQuaternarySeq a ∧ IsQuaternarySeq b ∧
    ∀ u : Fin N, u.val ≠ 0 → periodicAutocorr a u + periodicAutocorr b u = -2

theorem isLegendrePair_def (a b : Fin N → ℂ) :
    IsLegendrePair a b = (IsQuaternarySeq a ∧ IsQuaternarySeq b ∧
      ∀ u : Fin N, u.val ≠ 0 → periodicAutocorr a u + periodicAutocorr b u = -2) := rfl

@[simp, grind =]
theorem isLegendrePair_iff {a b : Fin N → ℂ} :
    IsLegendrePair a b ↔ IsQuaternarySeq a ∧ IsQuaternarySeq b ∧
      ∀ u : Fin N, u.val ≠ 0 → periodicAutocorr a u + periodicAutocorr b u = -2 := Iff.rfl

/-- Symmetry of `Combinatorics.IsLegendrePair`. -/
theorem IsLegendrePair.symm {a b : Fin N → ℂ} (h : IsLegendrePair a b) : IsLegendrePair b a :=
  ⟨h.2.1, h.1, fun u hu ↦ add_comm (periodicAutocorr b u) (periodicAutocorr a u) ▸ h.2.2 u hu⟩

/-- Scaling the first component by `c ∈ {1, i, -1, -i}` preserves `Combinatorics.IsLegendrePair`. -/
theorem IsLegendrePair.const_mul_left {a b : Fin N → ℂ} (h : IsLegendrePair a b)
    {c : ℂ} (hc : c ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ)) :
    IsLegendrePair (fun k ↦ c * a k) b := by
  refine ⟨h.1.const_mul hc, h.2.1, fun u hu ↦ ?_⟩
  rw [periodicAutocorr_const_mul, mul_star_self_of_mem_fourthRoots hc, one_mul]
  exact h.2.2 u hu

/-- Scaling the second component by `c ∈ {1, i, -1, -i}` preserves
`Combinatorics.IsLegendrePair`. -/
theorem IsLegendrePair.const_mul_right {a b : Fin N → ℂ} (h : IsLegendrePair a b)
    {c : ℂ} (hc : c ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ)) :
    IsLegendrePair a (fun k ↦ c * b k) :=
  (h.symm.const_mul_left hc).symm

/-- Four binary sequences `w x y z : Fin N → R` form an **amicable set** if
$R_{w, x}(u) + R_{y, z}(u) = R_{x, w}(u) + R_{z, y}(u)$ for every nonzero shift `u`
(`u.val ≠ 0`). -/
def IsAmicableSet {R : Type*} [Semiring R] [Star R] [Neg R] (w x y z : Fin N → R) : Prop :=
  IsBinarySeq w ∧ IsBinarySeq x ∧ IsBinarySeq y ∧ IsBinarySeq z ∧
    ∀ u : Fin N, u.val ≠ 0 →
      periodicCrossCorr w x u + periodicCrossCorr y z u =
        periodicCrossCorr x w u + periodicCrossCorr z y u

theorem isAmicableSet_def {R : Type*} [Semiring R] [Star R] [Neg R] (w x y z : Fin N → R) :
    IsAmicableSet w x y z = (IsBinarySeq w ∧ IsBinarySeq x ∧ IsBinarySeq y ∧ IsBinarySeq z ∧
      ∀ u : Fin N, u.val ≠ 0 →
        periodicCrossCorr w x u + periodicCrossCorr y z u =
          periodicCrossCorr x w u + periodicCrossCorr z y u) := rfl

@[simp, grind =]
theorem isAmicableSet_iff {R : Type*} [Semiring R] [Star R] [Neg R] {w x y z : Fin N → R} :
    IsAmicableSet w x y z ↔ IsBinarySeq w ∧ IsBinarySeq x ∧ IsBinarySeq y ∧ IsBinarySeq z ∧
      ∀ u : Fin N, u.val ≠ 0 →
        periodicCrossCorr w x u + periodicCrossCorr y z u =
          periodicCrossCorr x w u + periodicCrossCorr z y u := Iff.rfl

/-- Decidability of `Combinatorics.IsAmicableSet` over a ring with decidable equality. -/
instance instDecidableIsAmicableSet {R : Type*} [Semiring R] [Star R] [Neg R] [DecidableEq R]
    (w x y z : Fin N → R) : Decidable (IsAmicableSet w x y z) :=
  inferInstanceAs (Decidable (IsBinarySeq w ∧ IsBinarySeq x ∧ IsBinarySeq y ∧ IsBinarySeq z ∧
    ∀ u : Fin N, u.val ≠ 0 →
      periodicCrossCorr w x u + periodicCrossCorr y z u =
        periodicCrossCorr x w u + periodicCrossCorr z y u))

/-- Interchanging the two pairs `(w, x)` and `(y, z)` preserves `Combinatorics.IsAmicableSet`. -/
theorem IsAmicableSet.symm {R : Type*} [Semiring R] [Star R] [Neg R] {w x y z : Fin N → R}
    (h : IsAmicableSet w x y z) : IsAmicableSet y z w x := by
  refine ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, fun u hu ↦ ?_⟩
  rw [add_comm (periodicCrossCorr y z u), add_comm (periodicCrossCorr z y u)]
  exact h.2.2.2.2 u hu

/-- Reversing the order within both pairs `(w, x)` and `(y, z)` preserves
`Combinatorics.IsAmicableSet`. -/
theorem IsAmicableSet.swap {R : Type*} [Semiring R] [Star R] [Neg R] {w x y z : Fin N → R}
    (h : IsAmicableSet w x y z) : IsAmicableSet x w z y :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun u hu ↦ (h.2.2.2.2 u hu).symm⟩

/-- Four symmetric binary sequences over a commutative `StarRing` automatically form an amicable
set. -/
theorem isAmicableSet_of_isSymmetricSeq {R : Type*} [CommRing R] [StarRing R]
    {w x y z : Fin N → R} (hw : IsBinarySeq w) (hx : IsBinarySeq x)
    (hy : IsBinarySeq y) (hz : IsBinarySeq z)
    (hw_symm : IsSymmetricSeq w) (hx_symm : IsSymmetricSeq x)
    (hy_symm : IsSymmetricSeq y) (hz_symm : IsSymmetricSeq z) :
    IsAmicableSet w x y z := by
  refine ⟨hw, hx, hy, hz, fun u _ ↦ ?_⟩
  rw [periodicCrossCorr_eq_self_of_isSymmetricSeq hw_symm hx_symm hw.star_eq hx.star_eq u,
    periodicCrossCorr_eq_self_of_isSymmetricSeq hy_symm hz_symm hy.star_eq hz.star_eq u]

/-- Any pair of symmetric binary sequences `(w, x)` forms an amicable set together with a repeated
binary pair `(y, y)`. -/
theorem isAmicableSet_self_right_of_isSymmetricSeq {R : Type*} [CommRing R] [StarRing R]
    {w x y : Fin N → R} (hw : IsBinarySeq w) (hx : IsBinarySeq x) (hy : IsBinarySeq y)
    (hw_symm : IsSymmetricSeq w) (hx_symm : IsSymmetricSeq x) :
    IsAmicableSet w x y y := by
  refine ⟨hw, hx, hy, hy, fun u _ ↦ ?_⟩
  rw [periodicCrossCorr_eq_self_of_isSymmetricSeq hw_symm hx_symm hw.star_eq hx.star_eq u]

end PairPredicates

/-! ### 4. Gaussian Norm-Sum Identity and Parity Obstructions -/

section NormSumObstructions

/-- For any quaternary Legendre pair `(a, b)` of positive length `1 ≤ N`, the squared Gaussian
norms of the sequence sums satisfy $|\sum_k a_k|^2 + |\sum_k b_k|^2 = 2$. -/
theorem normSq_sum_add_of_isLegendrePair {N : ℕ} (hN : 1 ≤ N) {a b : Fin N → ℂ}
    (hab : IsLegendrePair a b) :
    Complex.normSq (∑ k, a k) + Complex.normSq (∑ k, b k) = 2 := by
  have : NeZero N := ⟨by omega⟩
  have hsum_a : ∑ u : Fin N, periodicAutocorr a u = (Complex.normSq (∑ k, a k) : ℂ) := by
    simp_rw [periodicAutocorr_def]
    rw [sum_periodicCrossCorr_eq_sum_mul_star_sum, Complex.star_def, Complex.mul_conj]
  have hsum_b : ∑ u : Fin N, periodicAutocorr b u = (Complex.normSq (∑ k, b k) : ℂ) := by
    simp_rw [periodicAutocorr_def]
    rw [sum_periodicCrossCorr_eq_sum_mul_star_sum, Complex.star_def, Complex.mul_conj]
  have htot : ∑ u : Fin N, (periodicAutocorr a u + periodicAutocorr b u) = 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    rw [periodicAutocorr_zero_of_isQuaternarySeq hab.1,
      periodicAutocorr_zero_of_isQuaternarySeq hab.2.1, Fintype.card_fin]
    have herase : ∑ u ∈ (Finset.univ : Finset (Fin N)).erase 0,
        (periodicAutocorr a u + periodicAutocorr b u) = ((N - 1 : ℕ) : ℂ) * (-2) := by
      have hcongr : ∑ u ∈ (Finset.univ : Finset (Fin N)).erase 0,
          (periodicAutocorr a u + periodicAutocorr b u) =
          ∑ _u ∈ (Finset.univ : Finset (Fin N)).erase 0, (-2 : ℂ) :=
        Finset.sum_congr rfl fun u hu ↦
          hab.2.2 u (Fin.val_ne_of_ne (Finset.mem_erase.mp hu).1)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [herase, Nat.cast_sub hN]
    ring
  rw [Finset.sum_add_distrib, hsum_a, hsum_b] at htot
  exact Complex.ofReal_inj.mp (by simpa using htot)

private lemma exists_int_coords_of_isQuaternarySeq {N : ℕ} {a : Fin N → ℂ}
    (ha : IsQuaternarySeq a) :
    ∃ p q m : ℤ,
      ∑ k : Fin N, a k = (p : ℂ) + (q : ℂ) * Complex.I ∧
        p + q = 2 * m + (N : ℤ) := by
  have hentry : ∀ k : Fin N, ∃ pk qk mk : ℤ,
      a k = (pk : ℂ) + (qk : ℂ) * Complex.I ∧ pk + qk = 2 * mk + 1 := by
    intro k
    rcases ha k with h | h | h | h
    · exact ⟨1, 0, 0, by simp [h], by omega⟩
    · exact ⟨0, 1, 0, by simp [h], by omega⟩
    · exact ⟨-1, 0, -1, by simp [h], by omega⟩
    · exact ⟨0, -1, -1, by simp [h], by omega⟩
  choose p q m hpqm using hentry
  refine ⟨∑ k, p k, ∑ k, q k, ∑ k, m k, ?_, ?_⟩
  · simp_rw [fun k ↦ (hpqm k).1]
    simp [Finset.sum_add_distrib, Finset.sum_mul]
  · have hsum : ∑ k : Fin N, (p k + q k) = ∑ k : Fin N, (2 * m k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ (hpqm k).2
    rw [Finset.sum_add_distrib] at hsum
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using hsum

private lemma normSq_int_add_mul_I (p q : ℤ) :
    Complex.normSq ((p : ℂ) + (q : ℂ) * Complex.I) = ((p ^ 2 + q ^ 2 : ℤ) : ℝ) := by
  have hEq : (p : ℂ) + (q : ℂ) * Complex.I = ((⟨p, q⟩ : GaussianInt) : ℂ) := by
    rw [GaussianInt.toComplex_def']
  rw [hEq, ← GaussianInt.intCast_real_norm]
  simp [Zsqrtd.norm, sq]

private lemma int_cases_of_sq_add_sq_le_two {p q : ℤ} (h : p ^ 2 + q ^ 2 ≤ 2) :
    (p = -1 ∨ p = 0 ∨ p = 1) ∧ (q = -1 ∨ q = 0 ∨ q = 1) := by
  have hp_le : p ≤ 1 := by nlinarith [sq_nonneg q]
  have hp_ge : -1 ≤ p := by nlinarith [sq_nonneg q]
  have hq_le : q ≤ 1 := by nlinarith [sq_nonneg p]
  have hq_ge : -1 ≤ q := by nlinarith [sq_nonneg p]
  exact ⟨by omega, by omega⟩

private lemma eq_zero_of_sq_add_sq_eq_zero {p q : ℤ} (h : p ^ 2 + q ^ 2 = 0) : p = 0 ∧ q = 0 :=
  ⟨by nlinarith [sq_nonneg p, sq_nonneg q], by nlinarith [sq_nonneg p, sq_nonneg q]⟩

private lemma exists_phase_mul_eq_one_add_I_of_sq_add_sq_eq_two {p q : ℤ}
    (hpq : p ^ 2 + q ^ 2 = 2) :
    ∃ c ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ),
      c * ((p : ℂ) + (q : ℂ) * Complex.I) = 1 + Complex.I := by
  obtain ⟨hp_cases, hq_cases⟩ := int_cases_of_sq_add_sq_le_two hpq.le
  rcases hp_cases with rfl | rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl
  · refine ⟨-1, by simp, ?_⟩; push_cast; ring
  · norm_num at hpq
  · refine ⟨-Complex.I, by simp, by push_cast; linear_combination -Complex.I_sq⟩
  · norm_num at hpq
  · norm_num at hpq
  · norm_num at hpq
  · refine ⟨Complex.I, by simp, by push_cast; linear_combination -Complex.I_sq⟩
  · norm_num at hpq
  · refine ⟨1, by simp, ?_⟩; push_cast; ring

private lemma exists_phase_mul_eq_one_of_sq_add_sq_eq_one {p q : ℤ} (hpq : p ^ 2 + q ^ 2 = 1) :
    ∃ c ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ),
      c * ((p : ℂ) + (q : ℂ) * Complex.I) = 1 := by
  have hle : p ^ 2 + q ^ 2 ≤ 2 := by omega
  obtain ⟨hp_cases, hq_cases⟩ := int_cases_of_sq_add_sq_le_two hle
  rcases hp_cases with rfl | rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl
  · norm_num at hpq
  · refine ⟨-1, by simp, ?_⟩; push_cast; ring
  · norm_num at hpq
  · refine ⟨Complex.I, by simp, by push_cast; linear_combination -Complex.I_sq⟩
  · norm_num at hpq
  · refine ⟨-Complex.I, by simp, by push_cast; linear_combination -Complex.I_sq⟩
  · norm_num at hpq
  · refine ⟨1, by simp, ?_⟩; push_cast; ring
  · norm_num at hpq

private lemma exists_even_int_sum_of_isBinarySeq {r : ℕ} {s : Fin (r + r) → ℂ}
    (hs : IsBinarySeq s) :
    ∃ m : ℤ, Complex.normSq (∑ k, s k) = ((4 * (m + r) ^ 2 : ℤ) : ℝ) := by
  have hk : ∀ k : Fin (r + r), ∃ mk : ℤ, s k = ((2 * mk + 1 : ℤ) : ℂ) := fun k ↦ by
    rcases hs k with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose m hm using hk
  refine ⟨∑ k, m k, ?_⟩
  have hsum : ∑ k, s k = ((2 * ∑ k, m k + 2 * (r : ℤ) : ℤ) : ℂ) := by
    simp_rw [hm]; push_cast; simp [Finset.sum_add_distrib, Finset.mul_sum]; ring
  have hz := normSq_int_add_mul_I (2 * ∑ k, m k + 2 * r) 0
  simp only [Int.cast_zero, zero_mul, add_zero] at hz
  rw [hsum, hz]; push_cast; ring

/-- **Fletcher–Gysin–Seberry parity obstruction**: every binary Legendre pair of length `1 ≤ N`
must have odd length `Odd N`. -/
theorem odd_of_isLegendrePair_of_isBinarySeq {N : ℕ} (hN : 1 ≤ N) {a b : Fin N → ℂ}
    (ha : IsBinarySeq a) (hb : IsBinarySeq b) (hab : IsLegendrePair a b) : Odd N := by
  rw [← Nat.not_even_iff_odd]
  rintro ⟨r, rfl⟩
  obtain ⟨ma, hsq_a⟩ := exists_even_int_sum_of_isBinarySeq ha
  obtain ⟨mb, hsq_b⟩ := exists_even_int_sum_of_isBinarySeq hb
  have hnorm := normSq_sum_add_of_isLegendrePair hN hab
  rw [hsq_a, hsq_b] at hnorm
  have hint : 4 * (ma + (r : ℤ)) ^ 2 + 4 * (mb + (r : ℤ)) ^ 2 = 2 := by exact_mod_cast hnorm
  omega

/-- **Kotsireas–Winterhof even-length row-sum normalization**: for any quaternary Legendre pair
`(a, b)` of positive even length `N`, there exists `c ∈ {1, i, -1, -i}` such that either
`∑ k, c * a k = 1 + Complex.I ∧ ∑ k, b k = 0` or `∑ k, c * b k = 1 + Complex.I ∧ ∑ k, a k = 0`. -/
theorem exists_phase_sum_eq_of_isLegendrePair_even {N : ℕ} (hN : 1 ≤ N) (heven : Even N)
    {a b : Fin N → ℂ} (hab : IsLegendrePair a b) :
    ∃ c ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ),
      (∑ k, c * a k = 1 + Complex.I ∧ ∑ k, b k = 0) ∨
        (∑ k, c * b k = 1 + Complex.I ∧ ∑ k, a k = 0) := by
  obtain ⟨r, hr⟩ := heven
  obtain ⟨p₁, q₁, m₁, hSa, hpar₁⟩ := exists_int_coords_of_isQuaternarySeq hab.1
  obtain ⟨p₂, q₂, m₂, hSb, _⟩ := exists_int_coords_of_isQuaternarySeq hab.2.1
  have hnorm := normSq_sum_add_of_isLegendrePair hN hab
  rw [hSa, hSb, normSq_int_add_mul_I, normSq_int_add_mul_I] at hnorm
  have hsum_sq : (p₁ ^ 2 + q₁ ^ 2) + (p₂ ^ 2 + q₂ ^ 2) = 2 := by exact_mod_cast hnorm
  have heven_sq₁ : (p₁ + q₁) ^ 2 = 4 * (m₁ + r) ^ 2 := by
    subst hr; push_cast at hpar₁; linear_combination (p₁ + q₁ + 2 * (m₁ + r)) * hpar₁
  have hmod₁ : p₁ ^ 2 + q₁ ^ 2 = 4 * (m₁ + r) ^ 2 - 2 * (p₁ * q₁) := by linarith
  have hnn₁ : 0 ≤ p₁ ^ 2 + q₁ ^ 2 := by positivity
  have hnn₂ : 0 ≤ p₂ ^ 2 + q₂ ^ 2 := by positivity
  have hdichot : (p₁ ^ 2 + q₁ ^ 2 = 2 ∧ p₂ ^ 2 + q₂ ^ 2 = 0) ∨
      (p₁ ^ 2 + q₁ ^ 2 = 0 ∧ p₂ ^ 2 + q₂ ^ 2 = 2) := by omega
  rcases hdichot with ⟨h₂, h₀⟩ | ⟨h₀, h₂⟩
  · obtain ⟨c, hc, hcmul⟩ := exists_phase_mul_eq_one_add_I_of_sq_add_sq_eq_two h₂
    obtain ⟨hp₂, hq₂⟩ := eq_zero_of_sq_add_sq_eq_zero h₀
    exact ⟨c, hc, Or.inl ⟨by rw [← Finset.mul_sum, hSa, hcmul], by simp [hSb, hp₂, hq₂]⟩⟩
  · obtain ⟨c, hc, hcmul⟩ := exists_phase_mul_eq_one_add_I_of_sq_add_sq_eq_two h₂
    obtain ⟨hp₁, hq₁⟩ := eq_zero_of_sq_add_sq_eq_zero h₀
    exact ⟨c, hc, Or.inr ⟨by rw [← Finset.mul_sum, hSb, hcmul], by simp [hSa, hp₁, hq₁]⟩⟩

/-- **Odd-length row-sum normalization**: for any quaternary Legendre pair `(a, b)` of odd length
`N`, there exist fourth roots of unity `c₁, c₂ ∈ {1, i, -1, -i}` such that
`∑ k, c₁ * a k = 1` and `∑ k, c₂ * b k = 1`. -/
theorem exists_phase_sum_eq_one_of_isLegendrePair_odd {N : ℕ} (hodd : Odd N)
    {a b : Fin N → ℂ} (hab : IsLegendrePair a b) :
    ∃ c₁ ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ),
      ∃ c₂ ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ),
        ∑ k, c₁ * a k = 1 ∧ ∑ k, c₂ * b k = 1 := by
  obtain ⟨r, hr⟩ := hodd
  obtain ⟨p₁, q₁, m₁, hSa, hpar₁⟩ := exists_int_coords_of_isQuaternarySeq hab.1
  obtain ⟨p₂, q₂, m₂, hSb, hpar₂⟩ := exists_int_coords_of_isQuaternarySeq hab.2.1
  have hnorm := normSq_sum_add_of_isLegendrePair (by omega) hab
  rw [hSa, hSb, normSq_int_add_mul_I, normSq_int_add_mul_I] at hnorm
  have hsum_sq : (p₁ ^ 2 + q₁ ^ 2) + (p₂ ^ 2 + q₂ ^ 2) = 2 := by exact_mod_cast hnorm
  have hpos₁ : 1 ≤ p₁ ^ 2 + q₁ ^ 2 := by
    by_contra hlt
    have hzero₁ : p₁ ^ 2 + q₁ ^ 2 = 0 := by nlinarith [sq_nonneg p₁, sq_nonneg q₁]
    obtain ⟨hp₀, hq₀⟩ := eq_zero_of_sq_add_sq_eq_zero hzero₁
    rw [hp₀, hq₀, hr] at hpar₁; push_cast at hpar₁; omega
  have hpos₂ : 1 ≤ p₂ ^ 2 + q₂ ^ 2 := by
    by_contra hlt
    have hzero₂ : p₂ ^ 2 + q₂ ^ 2 = 0 := by nlinarith [sq_nonneg p₂, sq_nonneg q₂]
    obtain ⟨hp₀, hq₀⟩ := eq_zero_of_sq_add_sq_eq_zero hzero₂
    rw [hp₀, hq₀, hr] at hpar₂; push_cast at hpar₂; omega
  have hsq₁ : p₁ ^ 2 + q₁ ^ 2 = 1 := by omega
  have hsq₂ : p₂ ^ 2 + q₂ ^ 2 = 1 := by omega
  obtain ⟨c₁, hc₁, hmul₁⟩ := exists_phase_mul_eq_one_of_sq_add_sq_eq_one hsq₁
  obtain ⟨c₂, hc₂, hmul₂⟩ := exists_phase_mul_eq_one_of_sq_add_sq_eq_one hsq₂
  exact ⟨c₁, hc₁, c₂, hc₂, by rw [← Finset.mul_sum, hSa, hmul₁],
    by rw [← Finset.mul_sum, hSb, hmul₂]⟩

end NormSumObstructions

/-! ### 5. Gray Map and Krone–Sarwate Correlation Identity -/

section GrayMap

/-- The **inverse Gray map** $\mathscr{G}(w, x)_k = \frac{1 + i}{2} w_k + \frac{1 - i}{2} x_k$
combining two sequences `w x : Fin N → ℂ` into a single complex sequence. -/
noncomputable def grayPairSeq {N : ℕ} (w x : Fin N → ℂ) : Fin N → ℂ :=
  fun k ↦ ((1 + Complex.I) / 2) * w k + ((1 - Complex.I) / 2) * x k

theorem grayPairSeq_def {N : ℕ} (w x : Fin N → ℂ) :
    grayPairSeq w x = fun k ↦ ((1 + Complex.I) / 2) * w k + ((1 - Complex.I) / 2) * x k := rfl

@[simp, grind =]
theorem grayPairSeq_apply {N : ℕ} (w x : Fin N → ℂ) (k : Fin N) :
    grayPairSeq w x k = ((1 + Complex.I) / 2) * w k + ((1 - Complex.I) / 2) * x k := rfl

/-- Applying `Combinatorics.grayPairSeq` to an identical pair `(w, w)` recovers `w`. -/
@[simp, grind =]
theorem grayPairSeq_self {N : ℕ} (w : Fin N → ℂ) : grayPairSeq w w = w := by
  ext k; rw [grayPairSeq_apply]; ring

/-- The inverse Gray map sends any pair of binary sequences `(w, x)` to a quaternary sequence. -/
theorem isQuaternarySeq_grayPairSeq {N : ℕ} {w x : Fin N → ℂ}
    (hw : IsBinarySeq w) (hx : IsBinarySeq x) : IsQuaternarySeq (grayPairSeq w x) := by
  intro k; rw [grayPairSeq_apply]
  rcases hw k with hw_k | hw_k <;> rcases hx k with hx_k | hx_k
  · left; rw [hw_k, hx_k]; ring
  · right; left; rw [hw_k, hx_k]; ring
  · right; right; right; rw [hw_k, hx_k]; ring
  · right; right; left; rw [hw_k, hx_k]; ring

/-- Every quaternary sequence `a : Fin N → ℂ` is in the image of `Combinatorics.grayPairSeq` on
pairs of binary sequences. -/
theorem exists_grayPairSeq_eq_of_isQuaternarySeq {N : ℕ} {a : Fin N → ℂ} (ha : IsQuaternarySeq a) :
    ∃ w x : Fin N → ℂ, IsBinarySeq w ∧ IsBinarySeq x ∧ grayPairSeq w x = a := by
  refine ⟨fun k ↦ ((a k).re + (a k).im : ℂ), fun k ↦ ((a k).re - (a k).im : ℂ), ?_, ?_, ?_⟩
  · intro k; rcases ha k with h | h | h | h <;> simp [h]
  · intro k; rcases ha k with h | h | h | h <;> simp [h]
  · ext k; rw [grayPairSeq_apply]
    have hre_im : ((a k).re : ℂ) + ((a k).im : ℂ) * Complex.I = a k := Complex.re_add_im (a k)
    linear_combination hre_im

/-- **Krone–Sarwate correlation identity**: the periodic autocorrelation of `grayPairSeq w x`
decomposes into real autocorrelation and imaginary cross-correlation parts:
$R_{\mathscr{G}(w, x)}(u) = \frac{1}{2}(R_w(u) + R_x(u))
  + \frac{i}{2}(R_{w, x}(u) - R_{x, w}(u))$. -/
theorem periodicAutocorr_grayPairSeq {N : ℕ} (w x : Fin N → ℂ) (u : Fin N) :
    periodicAutocorr (grayPairSeq w x) u =
      (1 / 2 : ℂ) * (periodicAutocorr w u + periodicAutocorr x u) +
        (Complex.I / 2) * (periodicCrossCorr w x u - periodicCrossCorr x w u) := by
  rw [periodicAutocorr_def, grayPairSeq_def, periodicCrossCorr_add_left,
    periodicCrossCorr_add_right, periodicCrossCorr_add_right]
  simp only [periodicCrossCorr_const_mul_left, periodicCrossCorr_const_mul_right,
    periodicAutocorr_def, Complex.star_def, map_div₀, map_add, map_sub, map_one,
    Complex.conj_I, map_ofNat]
  linear_combination
    (-(1 / 4 : ℂ) * (periodicCrossCorr w w u + periodicCrossCorr x x u -
      periodicCrossCorr w x u - periodicCrossCorr x w u)) * Complex.I_sq

private lemma star_periodicCrossCorr_of_isBinarySeq {N : ℕ} {R : Type*} [CommRing R] [StarRing R]
    {a b : Fin N → R} (ha : IsBinarySeq a) (hb : IsBinarySeq b) (u : Fin N) :
    star (periodicCrossCorr a b u) = periodicCrossCorr a b u := by
  rw [periodicCrossCorr_def, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul, star_star, ha.star_eq k, hb.star_eq (k + u), mul_comm]

/-- **Gray-map characterization of quaternary Legendre pairs**: for binary sequences
`w x y z : Fin N → ℂ`, `(grayPairSeq w x, grayPairSeq y z)` is a quaternary Legendre pair if and
only if `(w, x)` and `(y, z)` form an amicable set and
$R_w(u) + R_x(u) + R_y(u) + R_z(u) = -4$ for every nonzero shift `u` (`u.val ≠ 0`). -/
theorem isLegendrePair_grayPairSeq_iff {N : ℕ} {w x y z : Fin N → ℂ}
    (hw : IsBinarySeq w) (hx : IsBinarySeq x) (hy : IsBinarySeq y) (hz : IsBinarySeq z) :
    IsLegendrePair (grayPairSeq w x) (grayPairSeq y z) ↔
      IsAmicableSet w x y z ∧
        ∀ u : Fin N, u.val ≠ 0 →
          periodicAutocorr w u + periodicAutocorr x u +
            periodicAutocorr y u + periodicAutocorr z u = -4 := by
  have hqw : IsQuaternarySeq (grayPairSeq w x) := isQuaternarySeq_grayPairSeq hw hx
  have hqy : IsQuaternarySeq (grayPairSeq y z) := isQuaternarySeq_grayPairSeq hy hz
  rw [isLegendrePair_iff, isAmicableSet_iff]
  refine ⟨fun ⟨_, _, hcorr⟩ ↦ ?_, fun ⟨⟨_, _, _, _, hamic⟩, hsum⟩ ↦ ⟨hqw, hqy, fun u hu ↦ ?_⟩⟩
  · have hboth : ∀ u : Fin N, u.val ≠ 0 →
        periodicCrossCorr w x u + periodicCrossCorr y z u =
          periodicCrossCorr x w u + periodicCrossCorr z y u ∧
        periodicAutocorr w u + periodicAutocorr x u +
          periodicAutocorr y u + periodicAutocorr z u = -4 := by
      intro u hu
      have hEq := hcorr u hu
      rw [periodicAutocorr_grayPairSeq, periodicAutocorr_grayPairSeq] at hEq
      simp only [periodicAutocorr_def] at hEq
      have hConj := congrArg star hEq
      simp only [star_add, star_sub, star_mul, star_div₀, star_one, star_neg, star_ofNat,
        star_periodicCrossCorr_of_isBinarySeq hw hw u,
        star_periodicCrossCorr_of_isBinarySeq hx hx u,
        star_periodicCrossCorr_of_isBinarySeq hy hy u,
        star_periodicCrossCorr_of_isBinarySeq hz hz u,
        star_periodicCrossCorr_of_isBinarySeq hw hx u,
        star_periodicCrossCorr_of_isBinarySeq hx hw u,
        star_periodicCrossCorr_of_isBinarySeq hy hz u,
        star_periodicCrossCorr_of_isBinarySeq hz hy u] at hConj
      have hstarI : star (Complex.I : ℂ) = -Complex.I := by simp
      rw [hstarI] at hConj
      have hImMul : Complex.I * ((periodicCrossCorr w x u - periodicCrossCorr x w u) +
          (periodicCrossCorr y z u - periodicCrossCorr z y u)) = 0 := by
        linear_combination hEq - hConj
      have hImZero : (periodicCrossCorr w x u - periodicCrossCorr x w u) +
          (periodicCrossCorr y z u - periodicCrossCorr z y u) = 0 :=
        (mul_eq_zero.mp hImMul).resolve_left Complex.I_ne_zero
      refine ⟨by linear_combination hImZero, ?_⟩
      simp only [periodicAutocorr_def]
      linear_combination hEq + hConj
    exact ⟨⟨hw, hx, hy, hz, fun u hu ↦ (hboth u hu).1⟩, fun u hu ↦ (hboth u hu).2⟩
  · rw [periodicAutocorr_grayPairSeq, periodicAutocorr_grayPairSeq]
    have hdiff : (periodicCrossCorr w x u - periodicCrossCorr x w u) +
        (periodicCrossCorr y z u - periodicCrossCorr z y u) = 0 := by
      linear_combination hamic u hu
    linear_combination (1 / 2 : ℂ) * hsum u hu + (Complex.I / 2) * hdiff

end GrayMap

/-! ### 6. Computable `GaussianInt` and `ℤ` Bridges -/

section ComputableBridges

variable {N : ℕ}

/-- Computable quaternary predicate on `Fin N → GaussianInt`: every entry lies in
`{1, ⟨0, 1⟩, -1, ⟨0, -1⟩}`. -/
def IsGaussianQuaternarySeq (a : Fin N → GaussianInt) : Prop :=
  ∀ k, a k = 1 ∨ a k = ⟨0, 1⟩ ∨ a k = -1 ∨ a k = ⟨0, -1⟩

theorem isGaussianQuaternarySeq_def (a : Fin N → GaussianInt) :
    IsGaussianQuaternarySeq a = (∀ k, a k = 1 ∨ a k = ⟨0, 1⟩ ∨ a k = -1 ∨ a k = ⟨0, -1⟩) := rfl

@[simp, grind =]
theorem isGaussianQuaternarySeq_iff {a : Fin N → GaussianInt} :
    IsGaussianQuaternarySeq a ↔ ∀ k, a k = 1 ∨ a k = ⟨0, 1⟩ ∨ a k = -1 ∨ a k = ⟨0, -1⟩ := Iff.rfl

/-- Decidability of `Combinatorics.IsGaussianQuaternarySeq`. -/
instance instDecidableIsGaussianQuaternarySeq (a : Fin N → GaussianInt) :
    Decidable (IsGaussianQuaternarySeq a) :=
  inferInstanceAs (Decidable (∀ k, a k = 1 ∨ a k = ⟨0, 1⟩ ∨ a k = -1 ∨ a k = ⟨0, -1⟩))

/-- `GaussianInt.toComplex` intertwines `Combinatorics.IsGaussianQuaternarySeq` and
`Combinatorics.IsQuaternarySeq`. -/
theorem isQuaternarySeq_comp_gaussianIntToComplex {N : ℕ} (a : Fin N → GaussianInt) :
    IsQuaternarySeq (GaussianInt.toComplex ∘ a) ↔ IsGaussianQuaternarySeq a := by
  rw [isQuaternarySeq_iff, isGaussianQuaternarySeq_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [Function.comp_apply]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (GaussianInt.toComplex_injective (by simpa using h))
    · exact Or.inr (Or.inl (GaussianInt.toComplex_injective
        (by simpa [GaussianInt.toComplex_def'] using h)))
    · exact Or.inr (Or.inr (Or.inl (GaussianInt.toComplex_injective (by simpa using h))))
    · exact Or.inr (Or.inr (Or.inr (GaussianInt.toComplex_injective
        (by simpa [GaussianInt.toComplex_def'] using h))))
  · rintro (h | h | h | h) <;> rw [h]
    · exact Or.inl (map_one GaussianInt.toComplex)
    · exact Or.inr (Or.inl (by simp [GaussianInt.toComplex_def']))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp [GaussianInt.toComplex_def'])))

/-- Computable `GaussianInt` characterization of `Combinatorics.IsLegendrePair`, enabling finite
Legendre pair verification via `decide`. -/
theorem isLegendrePair_comp_gaussianIntToComplex {N : ℕ} (a b : Fin N → GaussianInt) :
    IsLegendrePair (GaussianInt.toComplex ∘ a) (GaussianInt.toComplex ∘ b) ↔
      IsGaussianQuaternarySeq a ∧ IsGaussianQuaternarySeq b ∧
        ∀ u : Fin N, u.val ≠ 0 → periodicAutocorr a u + periodicAutocorr b u = -2 := by
  rw [isLegendrePair_iff, isQuaternarySeq_comp_gaussianIntToComplex,
    isQuaternarySeq_comp_gaussianIntToComplex]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun u ↦ imp_congr_right
    fun _ ↦ ?_
  rw [periodicAutocorr_comp_gaussianIntToComplex, periodicAutocorr_comp_gaussianIntToComplex,
    ← map_add]
  have hneg2 : (-2 : ℂ) = GaussianInt.toComplex (-2) := by simp [map_ofNat]
  rw [hneg2, GaussianInt.toComplex_injective.eq_iff]

/-- Integer cast preserves and reflects `Combinatorics.IsBinarySeq` into any characteristic-zero
ring. -/
theorem isBinarySeq_comp_intCast {ι R : Type*} [AddGroupWithOne R] [CharZero R] (a : ι → ℤ) :
    IsBinarySeq ((Int.cast : ℤ → R) ∘ a) ↔ IsBinarySeq a := by
  rw [isBinarySeq_iff, isBinarySeq_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [Function.comp_apply]
  refine or_congr ?_ ?_
  · rw [← Int.cast_one, Int.cast_inj]
  · rw [show (-1 : R) = ((-1 : ℤ) : R) by simp, Int.cast_inj]

/-- Integer cast preserves and reflects `Combinatorics.IsComplementaryPair` into any
characteristic-zero `StarRing`. -/
theorem isComplementaryPair_comp_intCast {N : ℕ} {R : Type*} [Ring R] [StarRing R] [CharZero R]
    (a b : Fin N → ℤ) :
    IsComplementaryPair ((Int.cast : ℤ → R) ∘ a) ((Int.cast : ℤ → R) ∘ b) ↔
      IsComplementaryPair a b := by
  rw [isComplementaryPair_iff, isComplementaryPair_iff]
  refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  rw [periodicAutocorr_comp_intCast, periodicAutocorr_comp_intCast, ← Int.cast_add,
    Int.cast_eq_zero]

/-- Integer cast preserves and reflects `Combinatorics.IsAmicableSet` into any characteristic-zero
`StarRing`. -/
theorem isAmicableSet_comp_intCast {N : ℕ} {R : Type*} [Ring R] [StarRing R] [CharZero R]
    (w x y z : Fin N → ℤ) :
    IsAmicableSet ((Int.cast : ℤ → R) ∘ w) ((Int.cast : ℤ → R) ∘ x)
        ((Int.cast : ℤ → R) ∘ y) ((Int.cast : ℤ → R) ∘ z) ↔
      IsAmicableSet w x y z := by
  rw [isAmicableSet_iff, isAmicableSet_iff, isBinarySeq_comp_intCast, isBinarySeq_comp_intCast,
    isBinarySeq_comp_intCast, isBinarySeq_comp_intCast]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  simp only [periodicCrossCorr_comp_intCast, ← Int.cast_add, Int.cast_inj]

end ComputableBridges

/-! ### 7. Kotsireas–Winterhof Conjecture -/

section Conjecture

/-- The **Kotsireas–Winterhof conjecture**: for every integer `1 ≤ N`, there exists a quaternary
Legendre pair of even length `2 * N`. -/
def KotsireasWinterhofConjecture : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ a b : Fin (2 * N) → ℂ, IsLegendrePair a b

theorem kotsireasWinterhofConjecture_def :
    KotsireasWinterhofConjecture =
      (∀ N : ℕ, 1 ≤ N → ∃ a b : Fin (2 * N) → ℂ, IsLegendrePair a b) := rfl

@[simp, grind =]
theorem kotsireasWinterhofConjecture_iff :
    KotsireasWinterhofConjecture ↔
      ∀ N : ℕ, 1 ≤ N → ∃ a b : Fin (2 * N) → ℂ, IsLegendrePair a b := Iff.rfl

end Conjecture

/-! ### 8. `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Explicit quaternary Legendre pair of even length `2`, witnessed by `a = (i, -1)` and
`b = (-1, 1)` (the `N = 1` base case of `Combinatorics.KotsireasWinterhofConjecture`). -/
theorem exists_isLegendrePair_two : ∃ a b : Fin 2 → ℂ, IsLegendrePair a b :=
  ⟨GaussianInt.toComplex ∘ ![⟨0, 1⟩, -1], GaussianInt.toComplex ∘ ![-1, 1],
    (isLegendrePair_comp_gaussianIntToComplex ![⟨0, 1⟩, -1] ![-1, 1]).mpr (by decide)⟩

/-- Hypothesis sharpness for binary vs. quaternary alphabets at even length `2`: no binary Legendre
pair of length `2` exists. -/
theorem not_exists_isLegendrePair_isBinarySeq_two :
    ¬ ∃ a b : Fin 2 → ℂ, IsBinarySeq a ∧ IsBinarySeq b ∧ IsLegendrePair a b := by
  rintro ⟨a, b, ha, hb, hab⟩
  have hodd : Odd 2 := odd_of_isLegendrePair_of_isBinarySeq (by omega) ha hb hab
  revert hodd; decide

end Witnesses

end Combinatorics
