module

public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.Artinian.StronglyPiRegular

import Mathlib.Algebra.Ring.ULift

/-!
# One-Sided Drazin Inverses, One-Sided $\pi$-Regularity, and Azumaya's Equivalence

Algebraic theory of left and right Drazin inverses, left and right group inverses, one-sided
Drazin indices and spectra, elementwise one-sided $\pi$-regularity and strong $\pi$-regularity
in semirings and rings (Drazin 1958, Azumaya 1954, Kaplansky 1950, Berkani 2022,
Ren--Jiang 2024), together with Azumaya's six-way equivalence for rings of bounded nilpotency
index and unilateral shift separation witnesses on $\mathrm{End}_{\mathbb{Z}}(\mathbb{N} \to
\mathbb{Z})$.

## Main declarations

* `GeneralizedInverse.IsLeftRegularElem`, `GeneralizedInverse.IsRightRegularElem`,
  `GeneralizedInverse.IsLeftPiRegularElem`, `GeneralizedInverse.IsRightPiRegularElem`,
  `GeneralizedInverse.IsPiRegularElem`, `GeneralizedInverse.IsLeftStronglyPiRegularElem`,
  `GeneralizedInverse.IsRightStronglyPiRegularElem`, `GeneralizedInverse.IsStronglyPiRegularElem`,
  and bridges to `IsLeftStronglyPiRegular`, `IsRightStronglyPiRegular`,
  and `IsStronglyPiRegular`.
* `GeneralizedInverse.IsLeftDrazinInverseOf`, `GeneralizedInverse.IsRightDrazinInverseOf`,
  `GeneralizedInverse.IsLeftDrazinInvertible`, `GeneralizedInverse.IsRightDrazinInvertible`,
  `GeneralizedInverse.leftDrazinIndex`, `GeneralizedInverse.rightDrazinIndex`,
  `GeneralizedInverse.IsLeftGroupInvertible`, `GeneralizedInverse.IsRightGroupInvertible`,
  `GeneralizedInverse.leftDrazinSpectrum`, `GeneralizedInverse.rightDrazinSpectrum`,
  `GeneralizedInverse.HasBoundedNilpotency`.
* `GeneralizedInverse.isLeftDrazinInverseOf_pow_succ_mul`,
  `GeneralizedInverse.isRightDrazinInverseOf_pow_succ_mul`,
  `GeneralizedInverse.isLeftDrazinInvertible_iff_isLeftStronglyPiRegularElem`,
  `GeneralizedInverse.isRightDrazinInvertible_iff_isRightStronglyPiRegularElem`,
  `GeneralizedInverse.isStronglyPiRegularElem_iff_isDrazinInvertible`.
* `GeneralizedInverse.IsLeftDrazinInverseOf.eq_of_isRightDrazinInverseOf`,
  `GeneralizedInverse.isLeftDrazinInvertible_and_isRightDrazinInvertible_iff`,
  `IsDrazinInvertible.leftDrazinIndex_eq_rightDrazinIndex`.
* `GeneralizedInverse.HasBoundedNilpotency.piRegular_tfae` (Azumaya's theorem for rings of
  bounded nilpotency index) and unilateral shift witnesses `GeneralizedInverse.natSeqLeftShift`,
  `GeneralizedInverse.natSeqRightShift`.

## References

* Kai Yan, *On the spectral identities and fundamental properties of one-sided Drazin inverses
  in Banach algebras*, arXiv:2504.18995 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace GeneralizedInverse

section OneSidedRegularity

variable {S : Type*} [Semiring S]

/-- An element $a \in S$ is *left regular* if $x a^2 = a$ for some $x \in S$. -/
def IsLeftRegularElem (a : S) : Prop := ∃ x : S, x * a ^ 2 = a

/-- Definitional unfolding of `IsLeftRegularElem`. -/
@[simp, grind =] theorem isLeftRegularElem_iff {a : S} :
    IsLeftRegularElem a ↔ ∃ x : S, x * a ^ 2 = a := Iff.rfl

/-- An element $a \in S$ is *right regular* if $a^2 x = a$ for some $x \in S$. -/
def IsRightRegularElem (a : S) : Prop := ∃ x : S, a ^ 2 * x = a

/-- Definitional unfolding of `IsRightRegularElem`. -/
@[simp, grind =] theorem isRightRegularElem_iff {a : S} :
    IsRightRegularElem a ↔ ∃ x : S, a ^ 2 * x = a := Iff.rfl

/-- An element $a \in S$ is *left $\pi$-regular* if $x a^{n+1} = a^n$ for some $x \in S$ and
$n \ge 1$. -/
def IsLeftPiRegularElem (a : S) : Prop :=
  ∃ (x : S) (n : ℕ), 1 ≤ n ∧ x * a ^ (n + 1) = a ^ n

/-- Definitional unfolding of `IsLeftPiRegularElem`. -/
@[simp, grind =] theorem isLeftPiRegularElem_iff {a : S} :
    IsLeftPiRegularElem a ↔ ∃ (x : S) (n : ℕ), 1 ≤ n ∧ x * a ^ (n + 1) = a ^ n := Iff.rfl

/-- An element $a \in S$ is *right $\pi$-regular* if $a^{n+1} x = a^n$ for some $x \in S$ and
$n \ge 1$. -/
def IsRightPiRegularElem (a : S) : Prop :=
  ∃ (x : S) (n : ℕ), 1 ≤ n ∧ a ^ (n + 1) * x = a ^ n

/-- Definitional unfolding of `IsRightPiRegularElem`. -/
@[simp, grind =] theorem isRightPiRegularElem_iff {a : S} :
    IsRightPiRegularElem a ↔ ∃ (x : S) (n : ℕ), 1 ≤ n ∧ a ^ (n + 1) * x = a ^ n := Iff.rfl

/-- An element $a \in S$ is *$\pi$-regular* if $a^n x a^n = a^n$ for some $x \in S$ and
$n \ge 1$. -/
def IsPiRegularElem (a : S) : Prop :=
  ∃ (x : S) (n : ℕ), 1 ≤ n ∧ a ^ n * x * a ^ n = a ^ n

/-- Definitional unfolding of `IsPiRegularElem`. -/
@[simp, grind =] theorem isPiRegularElem_iff {a : S} :
    IsPiRegularElem a ↔ ∃ (x : S) (n : ℕ), 1 ≤ n ∧ a ^ n * x * a ^ n = a ^ n := Iff.rfl

/-- An element $a \in S$ is *left strongly $\pi$-regular* if there exist $x \in S$ and
$p \in \mathbb{N}$ such that $a x a = x a^2$ and $x a^{p+1} = a^p$. -/
def IsLeftStronglyPiRegularElem (a : S) : Prop :=
  ∃ (x : S) (p : ℕ), a * x * a = x * a ^ 2 ∧ x * a ^ (p + 1) = a ^ p

/-- Definitional unfolding of `IsLeftStronglyPiRegularElem`. -/
@[simp, grind =] theorem isLeftStronglyPiRegularElem_iff {a : S} :
    IsLeftStronglyPiRegularElem a ↔
      ∃ (x : S) (p : ℕ), a * x * a = x * a ^ 2 ∧ x * a ^ (p + 1) = a ^ p := Iff.rfl

/-- An element $a \in S$ is *right strongly $\pi$-regular* if there exist $y \in S$ and
$q \in \mathbb{N}$ such that $a y a = a^2 y$ and $a^{q+1} y = a^q$. -/
def IsRightStronglyPiRegularElem (a : S) : Prop :=
  ∃ (y : S) (q : ℕ), a * y * a = a ^ 2 * y ∧ a ^ (q + 1) * y = a ^ q

/-- Definitional unfolding of `IsRightStronglyPiRegularElem`. -/
@[simp, grind =] theorem isRightStronglyPiRegularElem_iff {a : S} :
    IsRightStronglyPiRegularElem a ↔
      ∃ (y : S) (q : ℕ), a * y * a = a ^ 2 * y ∧ a ^ (q + 1) * y = a ^ q := Iff.rfl

/-- An element $a \in S$ is *strongly $\pi$-regular* if it stabilizes on both sides: there exist
$x, y \in S$ and $p, q \in \mathbb{N}$ with $x a^{p+1} = a^p$ and $a^{q+1} y = a^q$. -/
def IsStronglyPiRegularElem (a : S) : Prop :=
  (∃ (x : S) (p : ℕ), x * a ^ (p + 1) = a ^ p) ∧
    (∃ (y : S) (q : ℕ), a ^ (q + 1) * y = a ^ q)

/-- Definitional unfolding of `IsStronglyPiRegularElem`. -/
@[simp, grind =] theorem isStronglyPiRegularElem_iff {a : S} :
    IsStronglyPiRegularElem a ↔
      (∃ (x : S) (p : ℕ), x * a ^ (p + 1) = a ^ p) ∧
        (∃ (y : S) (q : ℕ), a ^ (q + 1) * y = a ^ q) := Iff.rfl

/-- Every left regular element is left $\pi$-regular at exponent $1$. -/
theorem IsLeftRegularElem.isLeftPiRegularElem {a : S} (h : IsLeftRegularElem a) :
    IsLeftPiRegularElem a := by
  rcases h with ⟨x, hx⟩; exact ⟨x, 1, le_rfl, by simpa using hx⟩

/-- Every right regular element is right $\pi$-regular at exponent $1$. -/
theorem IsRightRegularElem.isRightPiRegularElem {a : S} (h : IsRightRegularElem a) :
    IsRightPiRegularElem a := by
  rcases h with ⟨x, hx⟩; exact ⟨x, 1, le_rfl, by simpa using hx⟩

/-- Every left strongly $\pi$-regular element is left $\pi$-regular. -/
theorem IsLeftStronglyPiRegularElem.isLeftPiRegularElem {a : S}
    (h : IsLeftStronglyPiRegularElem a) : IsLeftPiRegularElem a := by
  rcases h with ⟨x, p, _, hx⟩
  refine ⟨x, p + 1, Nat.succ_pos p, ?_⟩
  rw [pow_succ a (p + 1), ← mul_assoc, hx, ← pow_succ a p]

/-- Every right strongly $\pi$-regular element is right $\pi$-regular. -/
theorem IsRightStronglyPiRegularElem.isRightPiRegularElem {a : S}
    (h : IsRightStronglyPiRegularElem a) : IsRightPiRegularElem a := by
  rcases h with ⟨y, q, _, hy⟩
  refine ⟨y, q + 1, Nat.succ_pos q, ?_⟩
  rw [pow_succ' a (q + 1), mul_assoc, hy, ← pow_succ' a q]

/-- Every strongly $\pi$-regular element is left $\pi$-regular. -/
theorem IsStronglyPiRegularElem.isLeftPiRegularElem {a : S} (h : IsStronglyPiRegularElem a) :
    IsLeftPiRegularElem a := by
  rcases h.1 with ⟨x, p, hx⟩
  refine ⟨x, p + 1, Nat.succ_pos p, ?_⟩
  rw [pow_succ a (p + 1), ← mul_assoc, hx, ← pow_succ a p]

/-- Every strongly $\pi$-regular element is right $\pi$-regular. -/
theorem IsStronglyPiRegularElem.isRightPiRegularElem {a : S} (h : IsStronglyPiRegularElem a) :
    IsRightPiRegularElem a := by
  rcases h.2 with ⟨y, q, hy⟩
  refine ⟨y, q + 1, Nat.succ_pos q, ?_⟩
  rw [pow_succ' a (q + 1), mul_assoc, hy, ← pow_succ' a q]

/-- Every strongly $\pi$-regular element in a semiring is $\pi$-regular. -/
theorem IsStronglyPiRegularElem.isPiRegularElem {a : S} (h : IsStronglyPiRegularElem a) :
    IsPiRegularElem a := by
  rcases h with ⟨⟨x, p, hx⟩, ⟨y, q, hy⟩⟩
  set n := max p q + 1
  have hyn : a ^ n = x * a ^ (n + 1) := by
    have hpow : a ^ (n + 1) = a ^ (p + 1) * a ^ (n - p) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc, hx, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hxn : a ^ n = a ^ (n + 1) * y := by
    have hpow : a ^ (n + 1) = a ^ (n - q) * a ^ (q + 1) := by rw [← pow_add]; congr 1; omega
    rw [hpow, mul_assoc, hy, ← pow_add, Nat.sub_add_cancel (by omega)]
  set c := a ^ n * y ^ (n + 1)
  have hc : Commute a c := commute_pow_mul_pow_succ_of_pow_eq hxn hyn
  have hca : a ^ n = c * a ^ (n + 1) := pow_eq_pow_mul_pow_succ_mul_pow_succ_of_pow_eq hxn hyn
  refine ⟨c ^ n, n, by omega, ?_⟩
  calc a ^ n * c ^ n * a ^ n = c ^ n * (a ^ n * a ^ n) := by
        rw [(hc.pow_pow n n).eq, mul_assoc]
    _ = c ^ n * a ^ (n + n) := by rw [← pow_add]
    _ = a ^ n := (pow_eq_pow_mul_pow_add hca n).symm

/-- A semiring is left strongly $\pi$-regular iff every element is left $\pi$-regular. -/
theorem isLeftStronglyPiRegular_iff_forall_isLeftPiRegularElem :
    IsLeftStronglyPiRegular S ↔ ∀ a : S, IsLeftPiRegularElem a := by
  rw [isLeftStronglyPiRegular_iff]
  exact ⟨fun h a ↦ let ⟨n, hn, b, hb⟩ := h a; ⟨b, n, hn, hb.symm⟩,
    fun h a ↦ let ⟨x, n, hn, hx⟩ := h a; ⟨n, hn, x, hx.symm⟩⟩

/-- A semiring is right strongly $\pi$-regular iff every element is right $\pi$-regular. -/
theorem isRightStronglyPiRegular_iff_forall_isRightPiRegularElem :
    IsRightStronglyPiRegular S ↔ ∀ a : S, IsRightPiRegularElem a := by
  rw [isRightStronglyPiRegular_iff]
  exact ⟨fun h a ↦ let ⟨n, hn, b, hb⟩ := h a; ⟨b, n, hn, hb.symm⟩,
    fun h a ↦ let ⟨x, n, hn, hx⟩ := h a; ⟨n, hn, x, hx.symm⟩⟩

/-- A semiring is strongly $\pi$-regular iff every element is strongly $\pi$-regular. -/
theorem isStronglyPiRegular_iff_forall_isStronglyPiRegularElem :
    IsStronglyPiRegular S ↔ ∀ a : S, IsStronglyPiRegularElem a := by
  refine ⟨fun _ a ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, _, c, _, ha⟩ := IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ a
    obtain ⟨m, _, d, _, hb⟩ := IsStronglyPiRegular.exists_commute_pow_eq_pow_succ_mul a
    exact ⟨⟨c, n, ha.symm⟩, ⟨d, m, hb.symm⟩⟩
  · have hL : IsLeftStronglyPiRegular S :=
      isLeftStronglyPiRegular_iff_forall_isLeftPiRegularElem.mpr
        fun a ↦ (h a).isLeftPiRegularElem
    have hR : IsRightStronglyPiRegular S :=
      isRightStronglyPiRegular_iff_forall_isRightPiRegularElem.mpr
        fun a ↦ (h a).isRightPiRegularElem
    exact IsStronglyPiRegular.of_isLeftStronglyPiRegular_of_isRightStronglyPiRegular

end OneSidedRegularity

section OneSidedDrazinDefs

variable {S : Type*} [Semiring S]

/-- An element $x \in S$ is a *left Drazin inverse* of $a \in S$ of index $j \in \mathbb{N}$ if
$a x a = x a^2$, $x^2 a = x$, and $x a^{j+1} = a^j$. -/
def IsLeftDrazinInverseOf (a x : S) (j : ℕ) : Prop :=
  a * x * a = x * a ^ 2 ∧ x ^ 2 * a = x ∧ x * a ^ (j + 1) = a ^ j

/-- Definitional unfolding of `IsLeftDrazinInverseOf`. -/
@[simp, grind =] theorem isLeftDrazinInverseOf_iff {a x : S} {j : ℕ} :
    IsLeftDrazinInverseOf a x j ↔
      a * x * a = x * a ^ 2 ∧ x ^ 2 * a = x ∧ x * a ^ (j + 1) = a ^ j := Iff.rfl

/-- An element $y \in S$ is a *right Drazin inverse* of $a \in S$ of index $j \in \mathbb{N}$ if
$a y a = a^2 y$, $a y^2 = y$, and $a^{j+1} y = a^j$. -/
def IsRightDrazinInverseOf (a y : S) (j : ℕ) : Prop :=
  a * y * a = a ^ 2 * y ∧ a * y ^ 2 = y ∧ a ^ (j + 1) * y = a ^ j

/-- Definitional unfolding of `IsRightDrazinInverseOf`. -/
@[simp, grind =] theorem isRightDrazinInverseOf_iff {a y : S} {j : ℕ} :
    IsRightDrazinInverseOf a y j ↔
      a * y * a = a ^ 2 * y ∧ a * y ^ 2 = y ∧ a ^ (j + 1) * y = a ^ j := Iff.rfl

/-- Monotonicity of `IsLeftDrazinInverseOf` in the index $j \le k$. -/
theorem IsLeftDrazinInverseOf.mono {a x : S} {j k : ℕ}
    (h : IsLeftDrazinInverseOf a x j) (hjk : j ≤ k) : IsLeftDrazinInverseOf a x k := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hpow : a ^ (k + 1) = a ^ (j + 1) * a ^ (k - j) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← mul_assoc, h.2.2, ← pow_add, Nat.add_sub_of_le hjk]

/-- Monotonicity of `IsRightDrazinInverseOf` in the index $j \le k$. -/
theorem IsRightDrazinInverseOf.mono {a y : S} {j k : ℕ}
    (h : IsRightDrazinInverseOf a y j) (hjk : j ≤ k) : IsRightDrazinInverseOf a y k := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hpow : a ^ (k + 1) = a ^ (k - j) * a ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, mul_assoc, h.2.2, ← pow_add, Nat.sub_add_cancel hjk]

/-- Duality between `IsLeftDrazinInverseOf` on `Sᵐᵒᵖ` and `IsRightDrazinInverseOf` on `S`. -/
theorem isLeftDrazinInverseOf_mulOpposite_iff {a y : S} {j : ℕ} :
    IsLeftDrazinInverseOf (MulOpposite.op a) (MulOpposite.op y) j ↔
      IsRightDrazinInverseOf a y j := by
  simp only [isLeftDrazinInverseOf_iff, isRightDrazinInverseOf_iff, ← MulOpposite.op_pow,
    ← MulOpposite.op_mul, MulOpposite.op_inj, mul_assoc]

/-- Duality between `IsRightDrazinInverseOf` on `Sᵐᵒᵖ` and `IsLeftDrazinInverseOf` on `S`. -/
theorem isRightDrazinInverseOf_mulOpposite_iff {a x : S} {j : ℕ} :
    IsRightDrazinInverseOf (MulOpposite.op a) (MulOpposite.op x) j ↔
      IsLeftDrazinInverseOf a x j := by
  simp only [isLeftDrazinInverseOf_iff, isRightDrazinInverseOf_iff, ← MulOpposite.op_pow,
    ← MulOpposite.op_mul, MulOpposite.op_inj, mul_assoc]

/-- An element $a \in S$ is *left Drazin invertible* if it admits a left Drazin inverse. -/
def IsLeftDrazinInvertible (a : S) : Prop := ∃ (x : S) (j : ℕ), IsLeftDrazinInverseOf a x j

/-- Definitional unfolding of `IsLeftDrazinInvertible`. -/
@[simp, grind =] theorem isLeftDrazinInvertible_iff {a : S} :
    IsLeftDrazinInvertible a ↔ ∃ (x : S) (j : ℕ), IsLeftDrazinInverseOf a x j := Iff.rfl

/-- An element $a \in S$ is *right Drazin invertible* if it admits a right Drazin inverse. -/
def IsRightDrazinInvertible (a : S) : Prop := ∃ (y : S) (j : ℕ), IsRightDrazinInverseOf a y j

/-- Definitional unfolding of `IsRightDrazinInvertible`. -/
@[simp, grind =] theorem isRightDrazinInvertible_iff {a : S} :
    IsRightDrazinInvertible a ↔ ∃ (y : S) (j : ℕ), IsRightDrazinInverseOf a y j := Iff.rfl

/-- `MulOpposite.op a` is left Drazin invertible iff `a` is right Drazin invertible. -/
theorem isLeftDrazinInvertible_mulOpposite_iff {a : S} :
    IsLeftDrazinInvertible (MulOpposite.op a) ↔ IsRightDrazinInvertible a :=
  ⟨fun ⟨y, j, hy⟩ ↦ ⟨MulOpposite.unop y, j,
    isLeftDrazinInverseOf_mulOpposite_iff.mp (by simpa using hy)⟩,
   fun ⟨y, j, hy⟩ ↦ ⟨MulOpposite.op y, j, isLeftDrazinInverseOf_mulOpposite_iff.mpr hy⟩⟩

/-- `MulOpposite.op a` is right Drazin invertible iff `a` is left Drazin invertible. -/
theorem isRightDrazinInvertible_mulOpposite_iff {a : S} :
    IsRightDrazinInvertible (MulOpposite.op a) ↔ IsLeftDrazinInvertible a :=
  ⟨fun ⟨x, j, hx⟩ ↦ ⟨MulOpposite.unop x, j,
    isRightDrazinInverseOf_mulOpposite_iff.mp (by simpa using hx)⟩,
   fun ⟨x, j, hx⟩ ↦ ⟨MulOpposite.op x, j, isRightDrazinInverseOf_mulOpposite_iff.mpr hx⟩⟩

/-- The *left Drazin index* of $a \in S$: the minimal $j \in \mathbb{N}$ for which $a$ admits a
left Drazin inverse of index $j$, and $0$ if $a$ is not left Drazin invertible. -/
@[expose] noncomputable def leftDrazinIndex (a : S) : ℕ := by
  classical exact if h : ∃ j : ℕ, ∃ x : S, IsLeftDrazinInverseOf a x j then Nat.find h else 0

/-- Definitional unfolding of `leftDrazinIndex`. -/
theorem leftDrazinIndex_def (a : S) :
    leftDrazinIndex a = (by classical exact
      if h : ∃ j : ℕ, ∃ x : S, IsLeftDrazinInverseOf a x j then Nat.find h else 0) := rfl

/-- Every left Drazin-invertible $a \in S$ admits a left Drazin inverse of index
`leftDrazinIndex a`. -/
theorem IsLeftDrazinInvertible.exists_isLeftDrazinInverseOf_leftDrazinIndex {a : S}
    (ha : IsLeftDrazinInvertible a) :
    ∃ x : S, IsLeftDrazinInverseOf a x (leftDrazinIndex a) := by
  classical
  have hex : ∃ j : ℕ, ∃ x : S, IsLeftDrazinInverseOf a x j := let ⟨x, j, h⟩ := ha; ⟨j, x, h⟩
  simp only [leftDrazinIndex, hex, ↓reduceDIte]; exact Nat.find_spec hex

/-- Minimality of `leftDrazinIndex`: `IsLeftDrazinInverseOf a x j` implies
`leftDrazinIndex a ≤ j`. -/
theorem IsLeftDrazinInverseOf.leftDrazinIndex_le {a x : S} {j : ℕ}
    (h : IsLeftDrazinInverseOf a x j) : leftDrazinIndex a ≤ j := by
  classical
  have hex : ∃ m : ℕ, ∃ z : S, IsLeftDrazinInverseOf a z m := ⟨j, x, h⟩
  simp only [leftDrazinIndex, hex, ↓reduceDIte]; exact Nat.find_min' hex ⟨x, h⟩

/-- When $a$ is not left Drazin invertible, `leftDrazinIndex a = 0`. -/
theorem leftDrazinIndex_eq_zero_of_not_isLeftDrazinInvertible {a : S}
    (ha : ¬ IsLeftDrazinInvertible a) : leftDrazinIndex a = 0 := by
  have hex : ¬ ∃ j : ℕ, ∃ x : S, IsLeftDrazinInverseOf a x j := fun ⟨j, x, h⟩ ↦ ha ⟨x, j, h⟩
  simp only [leftDrazinIndex, hex, ↓reduceDIte]

/-- The *right Drazin index* of $a \in S$: the minimal $j \in \mathbb{N}$ for which $a$ admits a
right Drazin inverse of index $j$, and $0$ if $a$ is not right Drazin invertible. -/
@[expose] noncomputable def rightDrazinIndex (a : S) : ℕ := by
  classical exact if h : ∃ j : ℕ, ∃ y : S, IsRightDrazinInverseOf a y j then Nat.find h else 0

/-- Definitional unfolding of `rightDrazinIndex`. -/
theorem rightDrazinIndex_def (a : S) :
    rightDrazinIndex a = (by classical exact
      if h : ∃ j : ℕ, ∃ y : S, IsRightDrazinInverseOf a y j then Nat.find h else 0) := rfl

/-- Every right Drazin-invertible $a \in S$ admits a right Drazin inverse of index
`rightDrazinIndex a`. -/
theorem IsRightDrazinInvertible.exists_isRightDrazinInverseOf_rightDrazinIndex {a : S}
    (ha : IsRightDrazinInvertible a) :
    ∃ y : S, IsRightDrazinInverseOf a y (rightDrazinIndex a) := by
  classical
  have hex : ∃ j : ℕ, ∃ y : S, IsRightDrazinInverseOf a y j := let ⟨y, j, h⟩ := ha; ⟨j, y, h⟩
  simp only [rightDrazinIndex, hex, ↓reduceDIte]; exact Nat.find_spec hex

/-- Minimality of `rightDrazinIndex`: `IsRightDrazinInverseOf a y j` implies
`rightDrazinIndex a ≤ j`. -/
theorem IsRightDrazinInverseOf.rightDrazinIndex_le {a y : S} {j : ℕ}
    (h : IsRightDrazinInverseOf a y j) : rightDrazinIndex a ≤ j := by
  classical
  have hex : ∃ m : ℕ, ∃ z : S, IsRightDrazinInverseOf a z m := ⟨j, y, h⟩
  simp only [rightDrazinIndex, hex, ↓reduceDIte]; exact Nat.find_min' hex ⟨y, h⟩

/-- When $a$ is not right Drazin invertible, `rightDrazinIndex a = 0`. -/
theorem rightDrazinIndex_eq_zero_of_not_isRightDrazinInvertible {a : S}
    (ha : ¬ IsRightDrazinInvertible a) : rightDrazinIndex a = 0 := by
  have hex : ¬ ∃ j : ℕ, ∃ y : S, IsRightDrazinInverseOf a y j := fun ⟨j, y, h⟩ ↦ ha ⟨y, j, h⟩
  simp only [rightDrazinIndex, hex, ↓reduceDIte]

/-- An element $a \in S$ is *left group invertible* if it admits a left Drazin inverse of
index $1$. -/
def IsLeftGroupInvertible (a : S) : Prop := ∃ x : S, IsLeftDrazinInverseOf a x 1

/-- Definitional unfolding of `IsLeftGroupInvertible`. -/
@[simp, grind =] theorem isLeftGroupInvertible_iff {a : S} :
    IsLeftGroupInvertible a ↔ ∃ x : S, IsLeftDrazinInverseOf a x 1 := Iff.rfl

/-- Every left group-invertible element is left Drazin invertible. -/
theorem IsLeftGroupInvertible.isLeftDrazinInvertible {a : S} (h : IsLeftGroupInvertible a) :
    IsLeftDrazinInvertible a := let ⟨x, hx⟩ := h; ⟨x, 1, hx⟩

/-- An element $a \in S$ is *right group invertible* if it admits a right Drazin inverse of
index $1$. -/
def IsRightGroupInvertible (a : S) : Prop := ∃ y : S, IsRightDrazinInverseOf a y 1

/-- Definitional unfolding of `IsRightGroupInvertible`. -/
@[simp, grind =] theorem isRightGroupInvertible_iff {a : S} :
    IsRightGroupInvertible a ↔ ∃ y : S, IsRightDrazinInverseOf a y 1 := Iff.rfl

/-- Every right group-invertible element is right Drazin invertible. -/
theorem IsRightGroupInvertible.isRightDrazinInvertible {a : S} (h : IsRightGroupInvertible a) :
    IsRightDrazinInvertible a := let ⟨y, hy⟩ := h; ⟨y, 1, hy⟩

end OneSidedDrazinDefs

/-- A semiring $S$ has *bounded nilpotency index* if there exists $N \ge 1$ such that $x^N = 0$
for every nilpotent $x \in S$. -/
def HasBoundedNilpotency (S : Type*) [Semiring S] : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ x : S, IsNilpotent x → x ^ N = 0

/-- Definitional unfolding of `HasBoundedNilpotency`. -/
@[simp, grind =] theorem hasBoundedNilpotency_iff (S : Type*) [Semiring S] :
    HasBoundedNilpotency S ↔ ∃ N : ℕ, 1 ≤ N ∧ ∀ x : S, IsNilpotent x → x ^ N = 0 :=
  Iff.rfl

section OneSidedSpectrum

variable {R : Type*} [Ring R]

/-- The *left Drazin spectrum* of $a \in R$ over $\mathbb{k}$: scalars $\mu \in \mathbb{k}$
such that $\mu \cdot 1 - a$ is not left Drazin invertible. -/
@[expose] def leftDrazinSpectrum (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 R] (a : R) : Set 𝕜 :=
  {μ | ¬ IsLeftDrazinInvertible (algebraMap 𝕜 R μ - a)}

/-- Definitional unfolding of `leftDrazinSpectrum`. -/
theorem leftDrazinSpectrum_def (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 R] (a : R) :
    leftDrazinSpectrum 𝕜 a = {μ | ¬ IsLeftDrazinInvertible (algebraMap 𝕜 R μ - a)} := rfl

/-- Membership characterization for `leftDrazinSpectrum`. -/
@[simp, grind =] theorem mem_leftDrazinSpectrum_iff {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]
    {a : R} {μ : 𝕜} :
    μ ∈ leftDrazinSpectrum 𝕜 a ↔ ¬ IsLeftDrazinInvertible (algebraMap 𝕜 R μ - a) := Iff.rfl

/-- The *right Drazin spectrum* of $a \in R$ over $\mathbb{k}$: scalars $\mu \in \mathbb{k}$
such that $\mu \cdot 1 - a$ is not right Drazin invertible. -/
@[expose] def rightDrazinSpectrum (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 R] (a : R) : Set 𝕜 :=
  {μ | ¬ IsRightDrazinInvertible (algebraMap 𝕜 R μ - a)}

/-- Definitional unfolding of `rightDrazinSpectrum`. -/
theorem rightDrazinSpectrum_def (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 R] (a : R) :
    rightDrazinSpectrum 𝕜 a = {μ | ¬ IsRightDrazinInvertible (algebraMap 𝕜 R μ - a)} := rfl

/-- Membership characterization for `rightDrazinSpectrum`. -/
@[simp, grind =] theorem mem_rightDrazinSpectrum_iff {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]
    {a : R} {μ : 𝕜} :
    μ ∈ rightDrazinSpectrum 𝕜 a ↔ ¬ IsRightDrazinInvertible (algebraMap 𝕜 R μ - a) := Iff.rfl

end OneSidedSpectrum

section ConstructionAndCoincidence

variable {S : Type*} [Semiring S]

private lemma mul_pow_succ_mul_pow_succ_of_mul_self_eq {a x : S}
    (h1 : a * x * a = x * a ^ 2) :
    ∀ k : ℕ, a * x ^ (k + 1) * a ^ (k + 1) = x ^ (k + 1) * a ^ (k + 2)
  | 0 => by simpa using h1
  | k + 1 => by
    have ih := mul_pow_succ_mul_pow_succ_of_mul_self_eq h1 k
    calc a * x ^ (k + 2) * a ^ (k + 2)
        = (a * x) * (x ^ (k + 1) * a ^ (k + 2)) := by
          rw [pow_succ' x (k + 1)]; simp only [mul_assoc]
      _ = (a * x) * (a * x ^ (k + 1) * a ^ (k + 1)) := by rw [← ih]
      _ = (a * x * a) * (x ^ (k + 1) * a ^ (k + 1)) := by simp only [mul_assoc]
      _ = (x * a ^ 2) * (x ^ (k + 1) * a ^ (k + 1)) := by rw [h1]
      _ = x * (a * (a * x ^ (k + 1) * a ^ (k + 1))) := by rw [sq]; simp only [mul_assoc]
      _ = x * (a * (x ^ (k + 1) * a ^ (k + 2))) := by rw [ih]
      _ = x * ((a * x ^ (k + 1) * a ^ (k + 1)) * a) := by
          rw [pow_succ a (k + 1)]; simp only [mul_assoc]
      _ = x * ((x ^ (k + 1) * a ^ (k + 2)) * a) := by rw [ih]
      _ = x ^ (k + 2) * a ^ (k + 3) := by
          rw [pow_succ' x (k + 1), pow_succ a (k + 2)]; simp only [mul_assoc]

private lemma pow_mul_pow_succ_mul_pow_succ_of_mul_self_eq {a x : S}
    (h1 : a * x * a = x * a ^ 2) (p : ℕ) :
    ∀ m : ℕ, a ^ m * x ^ (p + 1) * a ^ (p + 1) = x ^ (p + 1) * a ^ (p + 1 + m)
  | 0 => by simp
  | m + 1 => by
    have ih := pow_mul_pow_succ_mul_pow_succ_of_mul_self_eq h1 p m
    calc a ^ (m + 1) * x ^ (p + 1) * a ^ (p + 1)
        = a ^ m * (a * x ^ (p + 1) * a ^ (p + 1)) := by
          rw [pow_succ a m]; simp only [mul_assoc]
      _ = a ^ m * (x ^ (p + 1) * a ^ (p + 2)) := by
          rw [mul_pow_succ_mul_pow_succ_of_mul_self_eq h1 p]
      _ = (a ^ m * x ^ (p + 1) * a ^ (p + 1)) * a := by
          rw [pow_succ a (p + 1)]; simp only [mul_assoc]
      _ = x ^ (p + 1) * a ^ (p + 1 + (m + 1)) := by
          rw [ih, ← Nat.add_assoc, pow_succ a (p + 1 + m), mul_assoc]

private lemma pow_succ_mul_pow_add_of_mul_pow_succ {a x : S} {p : ℕ}
    (h2 : x * a ^ (p + 1) = a ^ p) :
    ∀ k : ℕ, 1 ≤ k → x ^ (k + 1) * a ^ (p + k) = x * a ^ p
  | 0, hk => by omega
  | 1, _ => by
    calc x ^ 2 * a ^ (p + 1) = x * (x * a ^ (p + 1)) := by rw [sq, mul_assoc]
      _ = x * a ^ p := by rw [h2]
  | k + 2, _ => by
    have ih := pow_succ_mul_pow_add_of_mul_pow_succ h2 (k + 1) (by omega)
    have hpow : a ^ (p + (k + 2)) = a ^ (p + (k + 1)) * a := by
      rw [show p + (k + 2) = (p + (k + 1)) + 1 by omega, pow_succ]
    calc x ^ (k + 3) * a ^ (p + (k + 2))
        = x * (x ^ (k + 2) * a ^ (p + (k + 1))) * a := by
          rw [pow_succ' x (k + 2), hpow]; simp only [mul_assoc]
      _ = x * (x * a ^ p) * a := by rw [ih]
      _ = x ^ 2 * a ^ (p + 1) := by
          rw [sq, pow_succ a p]; simp only [mul_assoc]
      _ = x * a ^ p := by rw [sq, mul_assoc, h2]

private lemma pow_succ_mul_pow_two_mul_succ_of_mul_pow_succ {a x : S} {p : ℕ}
    (h2 : x * a ^ (p + 1) = a ^ p) :
    x ^ (p + 1) * a ^ (2 * p + 1) = a ^ p := by
  rcases p with _ | m
  · simpa using h2
  · have h := pow_succ_mul_pow_add_of_mul_pow_succ h2 (m + 1) (by omega)
    calc x ^ (m + 2) * a ^ (2 * (m + 1) + 1)
        = (x ^ (m + 2) * a ^ ((m + 1) + (m + 1))) * a := by
          rw [show 2 * (m + 1) + 1 = (m + 1) + (m + 1) + 1 by omega, pow_succ a]
          simp only [mul_assoc]
      _ = x * a ^ (m + 2) := by
          rw [h, mul_assoc, ← pow_succ a (m + 1)]
      _ = a ^ (m + 1) := h2

/-- Explicit construction of a left Drazin inverse from left strong $\pi$-regularity: if
$a x a = x a^2$ and $x a^{p+1} = a^p$ in a semiring $S$, then $x^{p+1} a^p$ is a left Drazin
inverse of $a$ of index $p$. -/
theorem isLeftDrazinInverseOf_pow_succ_mul {a x : S} {p : ℕ}
    (h1 : a * x * a = x * a ^ 2) (h2 : x * a ^ (p + 1) = a ^ p) :
    IsLeftDrazinInverseOf a (x ^ (p + 1) * a ^ p) p := by
  refine ⟨?_, ?_, ?_⟩
  · calc a * (x ^ (p + 1) * a ^ p) * a
        = a * x ^ (p + 1) * a ^ (p + 1) := by rw [pow_succ a p]; simp only [mul_assoc]
      _ = x ^ (p + 1) * a ^ (p + 2) := mul_pow_succ_mul_pow_succ_of_mul_self_eq h1 p
      _ = (x ^ (p + 1) * a ^ p) * a ^ 2 := by rw [pow_add a p 2]; simp only [mul_assoc]
  · have hmul := pow_mul_pow_succ_mul_pow_succ_of_mul_self_eq h1 p p
    calc (x ^ (p + 1) * a ^ p) ^ 2 * a
        = x ^ (p + 1) * (a ^ p * x ^ (p + 1) * a ^ (p + 1)) := by
          rw [sq, pow_succ a p]; simp only [mul_assoc]
      _ = x ^ (p + 1) * (x ^ (p + 1) * a ^ (2 * p + 1)) := by rw [hmul, two_mul, add_right_comm]
      _ = x ^ (p + 1) * a ^ p := by rw [pow_succ_mul_pow_two_mul_succ_of_mul_pow_succ h2]
  · calc (x ^ (p + 1) * a ^ p) * a ^ (p + 1)
        = x ^ (p + 1) * a ^ (2 * p + 1) := by
          rw [mul_assoc, ← pow_add, show p + (p + 1) = 2 * p + 1 by omega]
      _ = a ^ p := pow_succ_mul_pow_two_mul_succ_of_mul_pow_succ h2

/-- Explicit construction of a right Drazin inverse from right strong $\pi$-regularity: if
$a y a = a^2 y$ and $a^{q+1} y = a^q$ in a semiring $S$, then $a^q y^{q+1}$ is a right Drazin
inverse of $a$ of index $q$. -/
theorem isRightDrazinInverseOf_pow_succ_mul {a y : S} {q : ℕ}
    (h1 : a * y * a = a ^ 2 * y) (h2 : a ^ (q + 1) * y = a ^ q) :
    IsRightDrazinInverseOf a (a ^ q * y ^ (q + 1)) q := by
  have hop := isLeftDrazinInverseOf_pow_succ_mul
    (a := MulOpposite.op a) (x := MulOpposite.op y) (p := q)
    (MulOpposite.unop_injective (by simpa [sq, mul_assoc] using h1))
    (MulOpposite.unop_injective (by simpa [MulOpposite.unop_pow] using h2))
  exact isLeftDrazinInverseOf_mulOpposite_iff.mp
    (by simpa [MulOpposite.op_pow, MulOpposite.op_mul] using hop)

/-- An element of a semiring is left Drazin invertible iff it is left strongly $\pi$-regular. -/
theorem isLeftDrazinInvertible_iff_isLeftStronglyPiRegularElem {a : S} :
    IsLeftDrazinInvertible a ↔ IsLeftStronglyPiRegularElem a :=
  ⟨fun ⟨x, j, h⟩ ↦ ⟨x, j, h.1, h.2.2⟩,
   fun ⟨x, p, h1, h2⟩ ↦ ⟨x ^ (p + 1) * a ^ p, p, isLeftDrazinInverseOf_pow_succ_mul h1 h2⟩⟩

/-- An element of a semiring is right Drazin invertible iff it is right strongly $\pi$-regular. -/
theorem isRightDrazinInvertible_iff_isRightStronglyPiRegularElem {a : S} :
    IsRightDrazinInvertible a ↔ IsRightStronglyPiRegularElem a :=
  ⟨fun ⟨y, j, h⟩ ↦ ⟨y, j, h.1, h.2.2⟩,
   fun ⟨y, q, h1, h2⟩ ↦ ⟨a ^ q * y ^ (q + 1), q, isRightDrazinInverseOf_pow_succ_mul h1 h2⟩⟩

end ConstructionAndCoincidence

end GeneralizedInverse

section UpstreamDrazinInvertible

open GeneralizedInverse

variable {S : Type*} [Semiring S]

/-- Every Drazin-invertible element is left Drazin invertible. -/
theorem IsDrazinInvertible.isLeftDrazinInvertible {a : S} (ha : IsDrazinInvertible a) :
    IsLeftDrazinInvertible a := by
  rcases ha with ⟨x, k, hx⟩
  refine ⟨x, k, ?_, ?_, hx.mul_pow_succ_eq_pow le_rfl⟩
  · rw [hx.1.eq, mul_assoc, ← sq]
  · rw [sq, mul_assoc, hx.1.symm.eq, ← mul_assoc, hx.2.1]

/-- Every Drazin-invertible element is right Drazin invertible. -/
theorem IsDrazinInvertible.isRightDrazinInvertible {a : S} (ha : IsDrazinInvertible a) :
    IsRightDrazinInvertible a := by
  rcases ha with ⟨x, k, hx⟩
  refine ⟨x, k, ?_, ?_, hx.pow_succ_mul_eq_pow le_rfl⟩
  · rw [mul_assoc a x a, hx.1.symm.eq, ← mul_assoc, ← sq]
  · rw [sq, ← mul_assoc, hx.1.eq, hx.2.1]

end UpstreamDrazinInvertible

namespace GeneralizedInverse

section CoincidenceAndDrazin

variable {S : Type*} [Semiring S]

private lemma pow_succ_mul_pow_of_sq_mul_eq {a x : S} (hx : x ^ 2 * a = x) :
    ∀ n : ℕ, x ^ (n + 1) * a ^ n = x
  | 0 => by simp
  | n + 1 => by
    calc x ^ (n + 2) * a ^ (n + 1)
        = x ^ n * (x ^ 2 * a) * a ^ n := by
          rw [pow_add x n 2, pow_succ' a n]; simp only [mul_assoc]
      _ = x ^ (n + 1) * a ^ n := by rw [hx, ← pow_succ x n]
      _ = x := pow_succ_mul_pow_of_sq_mul_eq hx n

private lemma pow_mul_pow_succ_of_mul_sq_eq {a y : S} (hy : a * y ^ 2 = y) :
    ∀ n : ℕ, a ^ n * y ^ (n + 1) = y
  | 0 => by simp
  | n + 1 => by
    calc a ^ (n + 1) * y ^ (n + 2)
        = (a ^ n * a) * (y ^ 2 * y ^ n) := by
          rw [pow_succ a n, sq y, pow_succ' y (n + 1), pow_succ' y n]; simp only [mul_assoc]
      _ = a ^ n * (a * y ^ 2) * y ^ n := by simp only [mul_assoc]
      _ = a ^ n * y ^ (n + 1) := by rw [mul_assoc (a ^ n) (a * y ^ 2), hy, ← pow_succ' y n]
      _ = y := pow_mul_pow_succ_of_mul_sq_eq hy n

/-- **Uniqueness across left and right Drazin inverses**: if $x$ is a left Drazin inverse of $a$
and $y$ is a right Drazin inverse of $a$, then $x = y$. -/
theorem IsLeftDrazinInverseOf.eq_of_isRightDrazinInverseOf {a x y : S} {j k : ℕ}
    (hx : IsLeftDrazinInverseOf a x j) (hy : IsRightDrazinInverseOf a y k) : x = y := by
  set n := max j k
  have hxn : x * a ^ (n + 1) = a ^ n := (hx.mono (le_max_left j k)).2.2
  have hyn : a ^ (n + 1) * y = a ^ n := (hy.mono (le_max_right j k)).2.2
  have hx_eq : x = x * a * y := by
    calc x = x ^ (n + 1) * a ^ n := (pow_succ_mul_pow_of_sq_mul_eq hx.2.1 n).symm
      _ = x ^ (n + 1) * (a ^ (n + 1) * y) := by rw [hyn]
      _ = (x ^ (n + 1) * a ^ n) * a * y := by rw [pow_succ a n]; simp only [mul_assoc]
      _ = x * a * y := by rw [pow_succ_mul_pow_of_sq_mul_eq hx.2.1 n]
  have hy_eq : y = x * a * y := by
    calc y = a ^ n * y ^ (n + 1) := (pow_mul_pow_succ_of_mul_sq_eq hy.2.1 n).symm
      _ = (x * a ^ (n + 1)) * y ^ (n + 1) := by rw [hxn]
      _ = x * a * (a ^ n * y ^ (n + 1)) := by rw [pow_succ' a n]; simp only [mul_assoc]
      _ = x * a * y := by rw [pow_mul_pow_succ_of_mul_sq_eq hy.2.1 n]
  exact hx_eq.trans hy_eq.symm

private lemma isDrazinInverseOf_of_left_of_right {a x y : S} {j k : ℕ}
    (hx : IsLeftDrazinInverseOf a x j) (hy : IsRightDrazinInverseOf a y k) :
    IsDrazinInverseOf a x j := by
  obtain rfl := hx.eq_of_isRightDrazinInverseOf hy
  have hc : Commute a x := by
    rw [Commute, SemiconjBy]
    calc a * x = a * (x ^ 2 * a) := by rw [hx.2.1]
      _ = (a * x ^ 2) * a := by rw [mul_assoc]
      _ = x * a := by rw [hy.2.1]
  refine isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hc, ?_, ?_⟩
  · calc x * a * x = x * (a * x) := mul_assoc _ _ _
      _ = x * (x * a) := by rw [hc.eq]
      _ = x ^ 2 * a := by rw [sq, mul_assoc]
      _ = x := hx.2.1
  · rw [(hc.pow_left (j + 1)).eq, hx.2.2]

/-- **Two-sided coincidence of one-sided Drazin invertibility**: an element $a$ of a semiring is
Drazin invertible iff it is both left Drazin invertible and right Drazin invertible. -/
theorem isLeftDrazinInvertible_and_isRightDrazinInvertible_iff {a : S} :
    IsLeftDrazinInvertible a ∧ IsRightDrazinInvertible a ↔ IsDrazinInvertible a :=
  ⟨fun ⟨⟨x, j, hx⟩, ⟨_, _, hy⟩⟩ ↦ ⟨x, j, isDrazinInverseOf_of_left_of_right hx hy⟩,
   fun ha ↦ ⟨ha.isLeftDrazinInvertible, ha.isRightDrazinInvertible⟩⟩

private lemma mul_pow_succ_mono {a x : S} {p n : ℕ}
    (hx : x * a ^ (p + 1) = a ^ p) (hpn : p ≤ n) : x * a ^ (n + 1) = a ^ n := by
  have hpow : a ^ (n + 1) = a ^ (p + 1) * a ^ (n - p) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← mul_assoc, hx, ← pow_add, Nat.add_sub_of_le hpn]

private lemma pow_succ_mul_mono {a y : S} {q n : ℕ}
    (hy : a ^ (q + 1) * y = a ^ q) (hqn : q ≤ n) : a ^ (n + 1) * y = a ^ n := by
  have hpow : a ^ (n + 1) = a ^ (n - q) * a ^ (q + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, mul_assoc, hy, ← pow_add, Nat.sub_add_cancel hqn]

/-- **Drazin's strong $\pi$-regularity theorem** (Drazin 1958, Theorem 4): an element of a ring
is strongly $\pi$-regular iff it is Drazin invertible. -/
theorem isStronglyPiRegularElem_iff_isDrazinInvertible {R : Type*} [Ring R] (a : R) :
    IsStronglyPiRegularElem a ↔ IsDrazinInvertible a := by
  refine ⟨fun ⟨⟨x, p, hx⟩, ⟨y, q, hy⟩⟩ ↦ ?_,
    fun ⟨x, k, hx⟩ ↦ ⟨⟨x, k, hx.mul_pow_succ_eq_pow le_rfl⟩, ⟨x, k, hx.pow_succ_mul_eq_pow le_rfl⟩⟩⟩
  set n := max p q + 1
  have hyn : a ^ n = x * a ^ (n + 1) := (mul_pow_succ_mono hx (by omega)).symm
  have hxn : a ^ n = a ^ (n + 1) * y := (pow_succ_mul_mono hy (by omega)).symm
  set c := a ^ n * y ^ (n + 1)
  have hc : Commute a c := commute_pow_mul_pow_succ_of_pow_eq hxn hyn
  have hca : a ^ n = c * a ^ (n + 1) := pow_eq_pow_mul_pow_succ_mul_pow_succ_of_pow_eq hxn hyn
  set d := c ^ (n + 1) * a ^ n
  have hcd : Commute a d := (hc.pow_right (n + 1)).mul_right ((Commute.refl a).pow_right n)
  have hpow : a ^ (n + 1) * d = a ^ n := by
    calc a ^ (n + 1) * (c ^ (n + 1) * a ^ n)
        = c ^ (n + 1) * a ^ (n + (n + 1)) := by
          rw [← mul_assoc, (hc.pow_pow (n + 1) (n + 1)).eq, mul_assoc, ← pow_add,
            Nat.add_comm (n + 1) n]
      _ = a ^ n := (pow_eq_pow_mul_pow_add hca (n + 1)).symm
  refine ⟨d, n, isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hcd, ?_, hpow⟩⟩
  calc d * a * d = (c ^ (n + 1) * a ^ (n + 1)) * d := by
        rw [mul_assoc (c ^ (n + 1)) (a ^ n) a, ← pow_succ a n]
    _ = d := by rw [mul_assoc, hpow]

end CoincidenceAndDrazin

section AzumayaBoundedNilpotency

variable {R : Type*} [Ring R]

private def azumayaChainProd (z : ℕ → R) : ℕ → R
  | 0 => 1
  | k + 1 => z k * azumayaChainProd z k

private lemma add_pow_succ_of_mul_eq_zero_of_sq_eq_zero {A B : R}
    (hAB : A * B = 0) (hBB : B * B = 0) :
    ∀ d : ℕ, (A + B) ^ (d + 1) = A ^ (d + 1) + B * A ^ d
  | 0 => by simp
  | d + 1 => by
    have ih := add_pow_succ_of_mul_eq_zero_of_sq_eq_zero hAB hBB d
    have hAdB : A ^ (d + 1) * B = 0 := by
      rw [pow_succ A d, mul_assoc, hAB, mul_zero]
    have hBAdB : B * A ^ d * B = 0 := by
      rcases d with _ | d'
      · simpa using hBB
      · rw [pow_succ A d', ← mul_assoc B (A ^ d') A, mul_assoc (B * A ^ d') A B, hAB, mul_zero]
    calc (A + B) ^ (d + 2)
        = (A + B) ^ (d + 1) * (A + B) := pow_succ (A + B) (d + 1)
      _ = (A ^ (d + 1) + B * A ^ d) * (A + B) := by rw [ih]
      _ = (A ^ (d + 1) * A + A ^ (d + 1) * B) + (B * A ^ d * A + B * A ^ d * B) := by
          rw [add_mul, mul_add, mul_add]
      _ = A ^ (d + 2) + B * A ^ (d + 1) := by
          rw [hAdB, hBAdB, add_zero, add_zero, ← pow_succ A (d + 1), mul_assoc B (A ^ d) A,
            ← pow_succ A d]

private lemma nilpotent_and_pow_of_pairwise_zero {z : ℕ → R}
    (hz : ∀ i j : ℕ, i ≤ j → z i * z j = 0) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, z i) ^ (k + 1) = 0 ∧
      (∑ i ∈ Finset.range k, z i) ^ k = azumayaChainProd z k
  | 0 => by simp [azumayaChainProd]
  | k + 1 => by
    obtain ⟨ih_nil, ih_pow⟩ := nilpotent_and_pow_of_pairwise_zero hz k
    set S_k := ∑ i ∈ Finset.range k, z i
    have hSz : S_k * z k = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi ↦ hz i k (by simp only [Finset.mem_range] at hi; omega)
    have hzz : z k * z k = 0 := hz k k le_rfl
    have hsum : ∑ i ∈ Finset.range (k + 1), z i = S_k + z k := Finset.sum_range_succ z k
    refine ⟨?_, ?_⟩
    · rw [hsum, add_pow_succ_of_mul_eq_zero_of_sq_eq_zero hSz hzz (k + 1),
        pow_succ S_k (k + 1), ih_nil, zero_mul, mul_zero, add_zero]
    · rw [hsum, add_pow_succ_of_mul_eq_zero_of_sq_eq_zero hSz hzz k, ih_nil, ih_pow, zero_add,
        azumayaChainProd]

private lemma forall_isRightPiRegularElem_of_forall_isPiRegularElem
    (hN : HasBoundedNilpotency R) (hPi : ∀ b : R, IsPiRegularElem b) (a : R) :
    IsRightPiRegularElem a := by
  rcases hN with ⟨N, hN1, hNil⟩
  by_contra hNotR
  have hNotR' : ∀ (y : R) (m : ℕ), 1 ≤ m → a ^ (m + 1) * y ≠ a ^ m :=
    fun y m hm h ↦ hNotR ⟨y, m, hm, h⟩
  have hstep : ∀ k : ℕ, ∃ (s : ℕ) (z : ℕ → R),
      (k = 0 → s = 0) ∧ (1 ≤ k → 1 ≤ s) ∧
      (∀ i < k, ∃ (m_i : ℕ) (u_i : R), m_i ≤ s ∧ u_i * a ^ m_i = 0 ∧ z i = a ^ m_i * u_i) ∧
      (∀ i j : ℕ, i ≤ j → j < k → z i * z j = 0) ∧
      (∀ r : ℕ, ∃ y : R,
        a ^ (r + s) - a ^ r * azumayaChainProd z k = a ^ (r + s + 1) * y) := by
    intro k
    induction k with
    | zero =>
      exact ⟨0, fun _ ↦ 0, fun _ ↦ rfl, by omega, fun _ hi ↦ by omega,
        fun _ _ _ hj ↦ by omega, fun r ↦ ⟨0, by simp [azumayaChainProd]⟩⟩
    | succ k ih =>
      obtain ⟨s_k, z_k, hs0, hs1, hfact, horth, hinv⟩ := ih
      obtain ⟨x', r', hr', hx'⟩ := hPi (a ^ (s_k + 1))
      set m' := (s_k + 1) * r'
      have hm'_ge : s_k + 1 ≤ m' := Nat.le_mul_of_pos_right (s_k + 1) (by omega)
      have hxm' : a ^ m' * x' * a ^ m' = a ^ m' := by
        rw [pow_mul a (s_k + 1) r']; exact hx'
      set u' := 1 - a ^ m' * x'
      set z' := a ^ m' * u'
      have hu'_zero : u' * a ^ m' = 0 := by
        dsimp [u']; rw [sub_mul, one_mul, hxm', sub_self]
      set z_next : ℕ → R := fun i ↦ if i < k then z_k i else z'
      have hz_prev : ∀ i < k, z_next i = z_k i := fun i hi ↦ ite_eq_left_iff.mpr (by omega)
      have hz_cur : z_next k = z' := ite_eq_right_iff.mpr (by omega)
      have hw_eq : azumayaChainProd z_next k = azumayaChainProd z_k k := by
        have hrec : ∀ d ≤ k, azumayaChainProd z_next d = azumayaChainProd z_k d := by
          intro d hd
          induction d with
          | zero => rfl
          | succ d ihd =>
            simp only [azumayaChainProd, hz_prev d (by omega), ihd (by omega)]
        exact hrec k le_rfl
      refine ⟨s_k + m', z_next, fun h ↦ by omega, fun _ ↦ by omega, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · obtain ⟨m_i, u_i, hmi_le, hui_zero, hzi⟩ := hfact i hik
          exact ⟨m_i, u_i, by omega, hui_zero, (hz_prev i hik).trans hzi⟩
        · exact ⟨m', u', Nat.le_add_left m' s_k, hu'_zero, hz_cur⟩
      · intro i j hij hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · rw [hz_prev i (lt_of_le_of_lt hij hjk), hz_prev j hjk]
          exact horth i j hij hjk
        · rw [hz_cur]
          rcases lt_or_eq_of_le hij with hik | rfl
          · obtain ⟨m_i, u_i, hmi_le, hui_zero, hzi⟩ := hfact i hik
            rw [hz_prev i hik, hzi]
            have hpow : a ^ m' = a ^ m_i * a ^ (m' - m_i) := by
              rw [← pow_add]; congr 1; omega
            dsimp [z']
            rw [hpow]; simp only [mul_assoc]
            rw [← mul_assoc u_i (a ^ m_i), hui_zero, zero_mul, mul_zero]
          · rw [hz_cur]
            dsimp [z']
            simp only [mul_assoc]
            rw [← mul_assoc u' (a ^ m'), hu'_zero, zero_mul, mul_zero]
      · intro r
        obtain ⟨y₁, hy₁⟩ := hinv (r + m')
        have hstep_rec : azumayaChainProd z_next (k + 1) = z' * azumayaChainProd z_k k := by
          simp only [azumayaChainProd, hz_cur, hw_eq]
        rw [hstep_rec]
        have hrz' : a ^ r * z' = a ^ (r + m') - a ^ (r + 2 * m') * x' := by
          dsimp [z', u']
          rw [← mul_assoc, mul_sub, mul_one, ← pow_add, ← mul_assoc, ← mul_assoc, ← pow_add]
          congr 3; ring
        refine ⟨y₁ + a ^ (m' - s_k - 1) * x' * azumayaChainProd z_k k, ?_⟩
        have h1 : a ^ (r + (s_k + m')) - a ^ r * (z' * azumayaChainProd z_k k) =
            (a ^ ((r + m') + s_k) - a ^ (r + m') * azumayaChainProd z_k k) +
              a ^ (r + 2 * m') * x' * azumayaChainProd z_k k := by
          rw [← mul_assoc (a ^ r) z' (azumayaChainProd z_k k), hrz', sub_mul]
          have hexp : r + (s_k + m') = (r + m') + s_k := by omega
          rw [hexp, sub_sub_eq_add_sub, add_sub_right_comm]
        have h2 : a ^ ((r + m') + s_k) - a ^ (r + m') * azumayaChainProd z_k k =
            a ^ (r + (s_k + m') + 1) * y₁ := by
          rw [hy₁]; congr 2; omega
        have h3 : a ^ (r + 2 * m') * x' * azumayaChainProd z_k k =
            a ^ (r + (s_k + m') + 1) * (a ^ (m' - s_k - 1) * x' * azumayaChainProd z_k k) := by
          have hexp : r + 2 * m' = (r + (s_k + m') + 1) + (m' - s_k - 1) := by omega
          rw [hexp, pow_add]; simp only [mul_assoc]
        rw [h1, h2, h3, ← mul_add]
  obtain ⟨s_N, z_N, _, hsN1, _, horthN, hinvN⟩ := hstep N
  set z_pad : ℕ → R := fun i ↦ if i < N then z_N i else 0
  have horth_pad : ∀ i j : ℕ, i ≤ j → z_pad i * z_pad j = 0 := by
    intro i j hij
    by_cases hj : j < N
    · have hi : i < N := lt_of_le_of_lt hij hj
      have hzi : z_pad i = z_N i := ite_eq_left_iff.mpr (by omega)
      have hzj : z_pad j = z_N j := ite_eq_left_iff.mpr (by omega)
      rw [hzi, hzj]; exact horthN i j hij hj
    · have hzj : z_pad j = 0 := ite_eq_right_iff.mpr (by omega)
      rw [hzj, mul_zero]
  obtain ⟨hsum_nil, hsum_pow⟩ := nilpotent_and_pow_of_pairwise_zero horth_pad N
  have hsum_eq : ∑ i ∈ Finset.range N, z_pad i = ∑ i ∈ Finset.range N, z_N i :=
    Finset.sum_congr rfl fun i hi ↦
      ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hi; omega)
  have hw_eq : azumayaChainProd z_pad N = azumayaChainProd z_N N := by
    have hrec : ∀ k ≤ N, azumayaChainProd z_pad k = azumayaChainProd z_N k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ d ihd =>
        have hzd : z_pad d = z_N d := ite_eq_left_iff.mpr (by omega)
        simp only [azumayaChainProd, hzd, ihd (by omega)]
    exact hrec N le_rfl
  have hnil_N : (∑ i ∈ Finset.range N, z_N i) ^ N = 0 :=
    hNil _ ⟨N + 1, hsum_eq ▸ hsum_nil⟩
  have hw_zero : azumayaChainProd z_N N = 0 := by
    rw [← hw_eq, ← hsum_pow, hsum_eq, hnil_N]
  obtain ⟨y, hy⟩ := hinvN 0
  rw [zero_add, pow_zero, one_mul, hw_zero, sub_zero] at hy
  exact hNotR' y s_N (hsN1 hN1) hy.symm

private lemma hasBoundedNilpotency_mulOpposite (hN : HasBoundedNilpotency R) :
    HasBoundedNilpotency Rᵐᵒᵖ := by
  rcases hN with ⟨N, hN1, hNil⟩
  refine ⟨N, hN1, fun x ⟨k, hk⟩ ↦ ?_⟩
  have hk' : IsNilpotent (MulOpposite.unop x) :=
    ⟨k, MulOpposite.op_injective (by simpa [MulOpposite.op_pow] using hk)⟩
  exact MulOpposite.unop_injective (by simpa [MulOpposite.unop_pow] using hNil _ hk')

private lemma isPiRegularElem_mulOpposite_iff {a : R} :
    IsPiRegularElem (MulOpposite.op a) ↔ IsPiRegularElem a := by
  simp only [isPiRegularElem_iff]
  refine ⟨fun ⟨x, n, hn, hx⟩ ↦ ⟨MulOpposite.unop x, n, hn, ?_⟩,
    fun ⟨x, n, hn, hx⟩ ↦ ⟨MulOpposite.op x, n, hn, ?_⟩⟩
  · have h := congrArg MulOpposite.unop hx
    simpa [MulOpposite.unop_pow, mul_assoc] using h
  · exact MulOpposite.unop_injective (by simpa [MulOpposite.unop_pow, mul_assoc] using hx)

private lemma isRightPiRegularElem_mulOpposite_iff {a : R} :
    IsRightPiRegularElem (MulOpposite.op a) ↔ IsLeftPiRegularElem a := by
  simp only [isLeftPiRegularElem_iff, isRightPiRegularElem_iff]
  refine ⟨fun ⟨x, n, hn, hx⟩ ↦ ⟨MulOpposite.unop x, n, hn, ?_⟩,
    fun ⟨x, n, hn, hx⟩ ↦ ⟨MulOpposite.op x, n, hn, ?_⟩⟩
  · simpa [MulOpposite.unop_pow] using congrArg MulOpposite.unop hx
  · exact MulOpposite.unop_injective (by simpa [MulOpposite.unop_pow] using hx)

/-- **Azumaya's six-way equivalence** (Azumaya 1954, Theorem 5): in any associative unital ring
$R$ of bounded nilpotency index, the following six conditions are equivalent:
1. every element of $R$ is $\pi$-regular;
2. every element of $R$ is right $\pi$-regular;
3. every element of $R$ is left $\pi$-regular;
4. every element of $R$ is strongly $\pi$-regular;
5. every element of $R$ is right strongly $\pi$-regular;
6. every element of $R$ is left strongly $\pi$-regular. -/
theorem HasBoundedNilpotency.piRegular_tfae (hN : HasBoundedNilpotency R) :
    List.TFAE
      [∀ a : R, IsPiRegularElem a,
       ∀ a : R, IsRightPiRegularElem a,
       ∀ a : R, IsLeftPiRegularElem a,
       ∀ a : R, IsStronglyPiRegularElem a,
       ∀ a : R, IsRightStronglyPiRegularElem a,
       ∀ a : R, IsLeftStronglyPiRegularElem a] := by
  tfae_have 1 → 2 := fun hPi a ↦ forall_isRightPiRegularElem_of_forall_isPiRegularElem hN hPi a
  tfae_have 1 → 3 := fun hPi a ↦ isRightPiRegularElem_mulOpposite_iff.mp
    (forall_isRightPiRegularElem_of_forall_isPiRegularElem
      (hasBoundedNilpotency_mulOpposite hN)
      (fun b ↦ isPiRegularElem_mulOpposite_iff.mpr (hPi (MulOpposite.unop b)))
      (MulOpposite.op a))
  tfae_have 2 → 4 := fun hR ↦
    isStronglyPiRegular_iff_forall_isStronglyPiRegularElem.mp
      (isRightStronglyPiRegular_iff_forall_isRightPiRegularElem.mpr hR).isStronglyPiRegular
  tfae_have 3 → 4 := fun hL ↦
    isStronglyPiRegular_iff_forall_isStronglyPiRegularElem.mp
      (isLeftStronglyPiRegular_iff_forall_isLeftPiRegularElem.mpr hL).isStronglyPiRegular
  tfae_have 4 → 1 := fun hS a ↦ (hS a).isPiRegularElem
  tfae_have 4 → 5 := fun hS a ↦ by
    have hd : IsDrazinInvertible a := (isStronglyPiRegularElem_iff_isDrazinInvertible a).mp (hS a)
    exact isRightDrazinInvertible_iff_isRightStronglyPiRegularElem.mp hd.isRightDrazinInvertible
  tfae_have 5 → 6 := fun hRS a ↦ by
    have hR : IsRightStronglyPiRegular R :=
      isRightStronglyPiRegular_iff_forall_isRightPiRegularElem.mpr
        fun b ↦ (hRS b).isRightPiRegularElem
    have hS : IsStronglyPiRegular R := hR.isStronglyPiRegular
    have hd : IsDrazinInvertible a :=
      (isStronglyPiRegularElem_iff_isDrazinInvertible a).mp
        (isStronglyPiRegular_iff_forall_isStronglyPiRegularElem.mp hS a)
    exact isLeftDrazinInvertible_iff_isLeftStronglyPiRegularElem.mp hd.isLeftDrazinInvertible
  tfae_have 6 → 3 := fun hLS a ↦ (hLS a).isLeftPiRegularElem
  tfae_finish

end AzumayaBoundedNilpotency

section SpecialElementsAndWitnesses

section Semiring

variable {S : Type*} [Semiring S]

/-- $1$ is its own left Drazin inverse of index $0$. -/
theorem isLeftDrazinInverseOf_one : IsLeftDrazinInverseOf (1 : S) 1 0 := by simp

/-- $1$ is its own right Drazin inverse of index $0$. -/
theorem isRightDrazinInverseOf_one : IsRightDrazinInverseOf (1 : S) 1 0 := by simp

/-- $1$ is left group invertible. -/
theorem isLeftGroupInvertible_one : IsLeftGroupInvertible (1 : S) :=
  ⟨1, isLeftDrazinInverseOf_one.mono (Nat.zero_le 1)⟩

/-- $1$ is right group invertible. -/
theorem isRightGroupInvertible_one : IsRightGroupInvertible (1 : S) :=
  ⟨1, isRightDrazinInverseOf_one.mono (Nat.zero_le 1)⟩

/-- $1$ is left Drazin invertible. -/
theorem isLeftDrazinInvertible_one : IsLeftDrazinInvertible (1 : S) :=
  ⟨1, 0, isLeftDrazinInverseOf_one⟩

/-- $1$ is right Drazin invertible. -/
theorem isRightDrazinInvertible_one : IsRightDrazinInvertible (1 : S) :=
  ⟨1, 0, isRightDrazinInverseOf_one⟩

/-- `leftDrazinIndex 1 = 0`. -/
@[simp, grind =] theorem leftDrazinIndex_one : leftDrazinIndex (1 : S) = 0 :=
  Nat.eq_zero_of_le_zero isLeftDrazinInverseOf_one.leftDrazinIndex_le

/-- `rightDrazinIndex 1 = 0`. -/
@[simp, grind =] theorem rightDrazinIndex_one : rightDrazinIndex (1 : S) = 0 :=
  Nat.eq_zero_of_le_zero isRightDrazinInverseOf_one.rightDrazinIndex_le

/-- $0$ is its own left Drazin inverse of index $1$. -/
theorem isLeftDrazinInverseOf_zero : IsLeftDrazinInverseOf (0 : S) 0 1 := by simp

/-- $0$ is its own right Drazin inverse of index $1$. -/
theorem isRightDrazinInverseOf_zero : IsRightDrazinInverseOf (0 : S) 0 1 := by simp

/-- $0$ is left group invertible. -/
theorem isLeftGroupInvertible_zero : IsLeftGroupInvertible (0 : S) :=
  ⟨0, isLeftDrazinInverseOf_zero⟩

/-- $0$ is right group invertible. -/
theorem isRightGroupInvertible_zero : IsRightGroupInvertible (0 : S) :=
  ⟨0, isRightDrazinInverseOf_zero⟩

/-- $0$ is left Drazin invertible. -/
theorem isLeftDrazinInvertible_zero : IsLeftDrazinInvertible (0 : S) :=
  isLeftGroupInvertible_zero.isLeftDrazinInvertible

/-- $0$ is right Drazin invertible. -/
theorem isRightDrazinInvertible_zero : IsRightDrazinInvertible (0 : S) :=
  isRightGroupInvertible_zero.isRightDrazinInvertible

end Semiring

section SpectrumInclusions

/-- Over a ring algebra, the left Drazin spectrum is contained in the Drazin spectrum. -/
theorem leftDrazinSpectrum_subset_drazinSpectrum (𝕜 R : Type*) [CommSemiring 𝕜] [Ring R]
    [Algebra 𝕜 R] (a : R) :
    leftDrazinSpectrum 𝕜 a ⊆ drazinSpectrum 𝕜 a := by
  intro μ hμ hd
  have hneg : IsDrazinInvertible (algebraMap 𝕜 R μ - a) := by
    rcases hd with ⟨x, k, hx⟩
    have hsub : algebraMap 𝕜 R μ - a = -(a - algebraMap 𝕜 R μ) := (neg_sub _ _).symm
    rw [hsub]
    refine ⟨-x, k, hx.1.neg_left.neg_right, ?_, ?_⟩
    · calc (-x) * (-(a - algebraMap 𝕜 R μ)) * (-x)
          = -(x * (a - algebraMap 𝕜 R μ) * x) := by simp only [neg_mul, mul_neg, neg_neg]
        _ = -x := by rw [hx.2.1]
    · rw [neg_pow]
      calc (-1 : R) ^ k * (a - algebraMap 𝕜 R μ) ^ k * -x * -(a - algebraMap 𝕜 R μ)
          = (-1 : R) ^ k * ((a - algebraMap 𝕜 R μ) ^ k * x * (a - algebraMap 𝕜 R μ)) := by
            simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = (-1 : R) ^ k * (a - algebraMap 𝕜 R μ) ^ k := by rw [hx.2.2]
  exact hμ hneg.isLeftDrazinInvertible

/-- Over a ring algebra, the right Drazin spectrum is contained in the Drazin spectrum. -/
theorem rightDrazinSpectrum_subset_drazinSpectrum (𝕜 R : Type*) [CommSemiring 𝕜] [Ring R]
    [Algebra 𝕜 R] (a : R) :
    rightDrazinSpectrum 𝕜 a ⊆ drazinSpectrum 𝕜 a := by
  intro μ hμ hd
  have hneg : IsDrazinInvertible (algebraMap 𝕜 R μ - a) := by
    rcases hd with ⟨x, k, hx⟩
    have hsub : algebraMap 𝕜 R μ - a = -(a - algebraMap 𝕜 R μ) := (neg_sub _ _).symm
    rw [hsub]
    refine ⟨-x, k, hx.1.neg_left.neg_right, ?_, ?_⟩
    · calc (-x) * (-(a - algebraMap 𝕜 R μ)) * (-x)
          = -(x * (a - algebraMap 𝕜 R μ) * x) := by simp only [neg_mul, mul_neg, neg_neg]
        _ = -x := by rw [hx.2.1]
    · rw [neg_pow]
      calc (-1 : R) ^ k * (a - algebraMap 𝕜 R μ) ^ k * -x * -(a - algebraMap 𝕜 R μ)
          = (-1 : R) ^ k * ((a - algebraMap 𝕜 R μ) ^ k * x * (a - algebraMap 𝕜 R μ)) := by
            simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = (-1 : R) ^ k * (a - algebraMap 𝕜 R μ) ^ k := by rw [hx.2.2]
  exact hμ hneg.isRightDrazinInvertible

end SpectrumInclusions

section UnilateralShiftWitnesses

/-- The unilateral left-shift endomorphism $(L f)(n) = f(n + 1)$ on $\mathbb{N} \to \mathbb{Z}$. -/
@[expose] def natSeqLeftShift : Module.End ℤ (ℕ → ℤ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `GeneralizedInverse.natSeqLeftShift`. -/
@[simp, grind =] theorem natSeqLeftShift_apply (f : ℕ → ℤ) (n : ℕ) :
    natSeqLeftShift f n = f (n + 1) := rfl

/-- The unilateral right-shift endomorphism $(R f)(0) = 0$, $(R f)(n + 1) = f(n)$ on
$\mathbb{N} \to \mathbb{Z}$. -/
@[expose] def natSeqRightShift : Module.End ℤ (ℕ → ℤ) where
  toFun f
    | 0 => 0
    | n + 1 => f n
  map_add' f g := by ext (_ | n) <;> rfl
  map_smul' c f := by ext (_ | n) <;> simp [Pi.smul_apply]

/-- Evaluation of `GeneralizedInverse.natSeqRightShift` at $0$. -/
@[simp, grind =] theorem natSeqRightShift_apply_zero (f : ℕ → ℤ) :
    natSeqRightShift f 0 = 0 := rfl

/-- Evaluation of `GeneralizedInverse.natSeqRightShift` at $n + 1$. -/
@[simp, grind =] theorem natSeqRightShift_apply_succ (f : ℕ → ℤ) (n : ℕ) :
    natSeqRightShift f (n + 1) = f n := rfl

/-- $L R = 1$ in $\mathrm{End}_{\mathbb{Z}}(\mathbb{N} \to \mathbb{Z})$. -/
@[simp] theorem natSeqLeftShift_mul_natSeqRightShift :
    natSeqLeftShift * natSeqRightShift = 1 := by
  ext f n; rfl

/-- $R L \ne 1$ in $\mathrm{End}_{\mathbb{Z}}(\mathbb{N} \to \mathbb{Z})$. -/
theorem natSeqRightShift_mul_natSeqLeftShift_ne_one :
    natSeqRightShift * natSeqLeftShift ≠ 1 := by
  intro h
  have h0 := congrFun (LinearMap.congr_fun h (fun _ ↦ 1)) 0
  simp at h0

private lemma natSeqLeftShift_pow_mul_rightShift_pow :
    ∀ k : ℕ, natSeqLeftShift ^ k * natSeqRightShift ^ k = 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ natSeqLeftShift k, pow_succ' natSeqRightShift k, ← mul_assoc,
      mul_assoc (natSeqLeftShift ^ k), natSeqLeftShift_mul_natSeqRightShift, mul_one,
      natSeqLeftShift_pow_mul_rightShift_pow k]

/-- `natSeqRightShift` is a right Drazin inverse of `natSeqLeftShift` of index $1$. -/
theorem isRightDrazinInverseOf_natSeqLeftShift :
    IsRightDrazinInverseOf natSeqLeftShift natSeqRightShift 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [natSeqLeftShift_mul_natSeqRightShift, one_mul, sq, mul_assoc,
      natSeqLeftShift_mul_natSeqRightShift, mul_one]
  · rw [sq, ← mul_assoc, natSeqLeftShift_mul_natSeqRightShift, one_mul]
  · rw [sq, mul_assoc, natSeqLeftShift_mul_natSeqRightShift, mul_one, pow_one]

/-- `natSeqLeftShift` is right group invertible. -/
theorem isRightGroupInvertible_natSeqLeftShift : IsRightGroupInvertible natSeqLeftShift :=
  ⟨natSeqRightShift, isRightDrazinInverseOf_natSeqLeftShift⟩

/-- `natSeqLeftShift` is right Drazin invertible. -/
theorem isRightDrazinInvertible_natSeqLeftShift : IsRightDrazinInvertible natSeqLeftShift :=
  isRightGroupInvertible_natSeqLeftShift.isRightDrazinInvertible

/-- `natSeqLeftShift` is not left $\pi$-regular. -/
theorem not_isLeftPiRegularElem_natSeqLeftShift : ¬ IsLeftPiRegularElem natSeqLeftShift := by
  rintro ⟨x, n, hn, hx⟩
  have h1 : x * natSeqLeftShift = 1 := by
    calc x * natSeqLeftShift
        = (x * natSeqLeftShift ^ (n + 1)) * natSeqRightShift ^ n := by
          rw [pow_succ' natSeqLeftShift n, ← mul_assoc, mul_assoc (x * natSeqLeftShift),
            natSeqLeftShift_pow_mul_rightShift_pow n, mul_one]
      _ = natSeqLeftShift ^ n * natSeqRightShift ^ n := by rw [hx]
      _ = 1 := natSeqLeftShift_pow_mul_rightShift_pow n
  have hxR : x = natSeqRightShift := by
    calc x = x * (natSeqLeftShift * natSeqRightShift) := by
          rw [natSeqLeftShift_mul_natSeqRightShift, mul_one]
      _ = (x * natSeqLeftShift) * natSeqRightShift := (mul_assoc _ _ _).symm
      _ = natSeqRightShift := by rw [h1, one_mul]
  exact natSeqRightShift_mul_natSeqLeftShift_ne_one (hxR ▸ h1)

/-- `natSeqLeftShift` is not left Drazin invertible. -/
theorem not_isLeftDrazinInvertible_natSeqLeftShift : ¬ IsLeftDrazinInvertible natSeqLeftShift :=
  fun h ↦ not_isLeftPiRegularElem_natSeqLeftShift
    (isLeftDrazinInvertible_iff_isLeftStronglyPiRegularElem.mp h).isLeftPiRegularElem

/-- `natSeqLeftShift` is a left Drazin inverse of `natSeqRightShift` of index $1$. -/
theorem isLeftDrazinInverseOf_natSeqRightShift :
    IsLeftDrazinInverseOf natSeqRightShift natSeqLeftShift 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc natSeqRightShift, natSeqLeftShift_mul_natSeqRightShift, mul_one,
      sq, ← mul_assoc, natSeqLeftShift_mul_natSeqRightShift, one_mul]
  · rw [sq, mul_assoc, natSeqLeftShift_mul_natSeqRightShift, mul_one]
  · rw [sq, ← mul_assoc, natSeqLeftShift_mul_natSeqRightShift, one_mul, pow_one]

/-- `natSeqRightShift` is left group invertible. -/
theorem isLeftGroupInvertible_natSeqRightShift : IsLeftGroupInvertible natSeqRightShift :=
  ⟨natSeqLeftShift, isLeftDrazinInverseOf_natSeqRightShift⟩

/-- `natSeqRightShift` is left Drazin invertible. -/
theorem isLeftDrazinInvertible_natSeqRightShift : IsLeftDrazinInvertible natSeqRightShift :=
  isLeftGroupInvertible_natSeqRightShift.isLeftDrazinInvertible

/-- `natSeqRightShift` is not right $\pi$-regular. -/
theorem not_isRightPiRegularElem_natSeqRightShift : ¬ IsRightPiRegularElem natSeqRightShift := by
  rintro ⟨y, n, hn, hy⟩
  have h1 : natSeqRightShift * y = 1 := by
    calc natSeqRightShift * y
        = natSeqLeftShift ^ n * (natSeqRightShift ^ (n + 1) * y) := by
          rw [pow_succ natSeqRightShift n, ← mul_assoc, ← mul_assoc,
            natSeqLeftShift_pow_mul_rightShift_pow n, one_mul]
      _ = natSeqLeftShift ^ n * natSeqRightShift ^ n := by rw [hy]
      _ = 1 := natSeqLeftShift_pow_mul_rightShift_pow n
  have hyL : y = natSeqLeftShift := by
    calc y = (natSeqLeftShift * natSeqRightShift) * y := by
          rw [natSeqLeftShift_mul_natSeqRightShift, one_mul]
      _ = natSeqLeftShift * (natSeqRightShift * y) := mul_assoc _ _ _
      _ = natSeqLeftShift := by rw [h1, mul_one]
  exact natSeqRightShift_mul_natSeqLeftShift_ne_one (hyL ▸ h1)

/-- `natSeqRightShift` is not right Drazin invertible. -/
theorem not_isRightDrazinInvertible_natSeqRightShift :
    ¬ IsRightDrazinInvertible natSeqRightShift :=
  fun h ↦ not_isRightPiRegularElem_natSeqRightShift
    (isRightDrazinInvertible_iff_isRightStronglyPiRegularElem.mp h).isRightPiRegularElem

private lemma isLeftDrazinInverseOf_ringEquiv {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (e : R₁ ≃+* R₂) {a x : R₁} {j : ℕ} (h : IsLeftDrazinInverseOf a x j) :
    IsLeftDrazinInverseOf (e a) (e x) j := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_mul, map_pow] using congrArg e h.1
  · simpa only [map_mul, map_pow] using congrArg e h.2.1
  · simpa only [map_mul, map_pow] using congrArg e h.2.2

private lemma isRightDrazinInverseOf_ringEquiv {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (e : R₁ ≃+* R₂) {a y : R₁} {j : ℕ} (h : IsRightDrazinInverseOf a y j) :
    IsRightDrazinInverseOf (e a) (e y) j := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_mul, map_pow] using congrArg e h.1
  · simpa only [map_mul, map_pow] using congrArg e h.2.1
  · simpa only [map_mul, map_pow] using congrArg e h.2.2

universe u in
/-- Separation witness: left Drazin invertibility does not imply right Drazin invertibility. -/
theorem exists_isLeftDrazinInvertible_not_isRightDrazinInvertible :
    ∃ (R : Type u) (_ : Ring R) (a : R),
      IsLeftDrazinInvertible a ∧ ¬ IsRightDrazinInvertible a := by
  refine ⟨ULift.{u} (Module.End ℤ (ℕ → ℤ)), inferInstance, ULift.up natSeqRightShift, ?_, ?_⟩
  · obtain ⟨x, j, hx⟩ := isLeftDrazinInvertible_natSeqRightShift
    exact ⟨ULift.up x, j, isLeftDrazinInverseOf_ringEquiv (ULift.ringEquiv.symm) hx⟩
  · rintro ⟨y, j, hy⟩
    exact not_isRightDrazinInvertible_natSeqRightShift
      ⟨y.down, j, isRightDrazinInverseOf_ringEquiv ULift.ringEquiv hy⟩

universe u in
/-- Separation witness: right Drazin invertibility does not imply left Drazin invertibility. -/
theorem exists_isRightDrazinInvertible_not_isLeftDrazinInvertible :
    ∃ (R : Type u) (_ : Ring R) (a : R),
      IsRightDrazinInvertible a ∧ ¬ IsLeftDrazinInvertible a := by
  refine ⟨ULift.{u} (Module.End ℤ (ℕ → ℤ)), inferInstance, ULift.up natSeqLeftShift, ?_, ?_⟩
  · obtain ⟨y, j, hy⟩ := isRightDrazinInvertible_natSeqLeftShift
    exact ⟨ULift.up y, j, isRightDrazinInverseOf_ringEquiv (ULift.ringEquiv.symm) hy⟩
  · rintro ⟨x, j, hx⟩
    exact not_isLeftDrazinInvertible_natSeqLeftShift
      ⟨x.down, j, isLeftDrazinInverseOf_ringEquiv ULift.ringEquiv hx⟩

end UnilateralShiftWitnesses

end SpecialElementsAndWitnesses

end GeneralizedInverse

section UpstreamDotMethods

open GeneralizedInverse

section SemiringDotMethods

variable {S : Type*} [Semiring S]

/-- For a Drazin-invertible element $a \in S$, `leftDrazinIndex a = drazinIndex a`. -/
theorem IsDrazinInvertible.leftDrazinIndex_eq_drazinIndex {a : S} (ha : IsDrazinInvertible a) :
    leftDrazinIndex a = drazinIndex a := by
  rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨d, hd⟩
  rcases ha.isLeftDrazinInvertible.exists_isLeftDrazinInverseOf_leftDrazinIndex with ⟨x, hx⟩
  rcases ha.isRightDrazinInvertible.exists_isRightDrazinInverseOf_rightDrazinIndex with ⟨_, hy⟩
  have hdL : IsLeftDrazinInverseOf a d (drazinIndex a) :=
    ⟨by rw [hd.1.eq, mul_assoc, ← sq],
     by rw [sq, mul_assoc, hd.1.symm.eq, ← mul_assoc, hd.2.1], hd.mul_pow_succ_eq_pow le_rfl⟩
  exact le_antisymm hdL.leftDrazinIndex_le (isDrazinInverseOf_of_left_of_right hx hy).drazinIndex_le

/-- For a Drazin-invertible element $a \in S$, `rightDrazinIndex a = drazinIndex a`. -/
theorem IsDrazinInvertible.rightDrazinIndex_eq_drazinIndex {a : S} (ha : IsDrazinInvertible a) :
    rightDrazinIndex a = drazinIndex a := by
  rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨d, hd⟩
  rcases ha.isLeftDrazinInvertible.exists_isLeftDrazinInverseOf_leftDrazinIndex with ⟨x, hx⟩
  rcases ha.isRightDrazinInvertible.exists_isRightDrazinInverseOf_rightDrazinIndex with ⟨y, hy⟩
  have hdR : IsRightDrazinInverseOf a d (drazinIndex a) :=
    ⟨by rw [mul_assoc a d a, hd.1.symm.eq, ← mul_assoc, ← sq],
     by rw [sq, ← mul_assoc, hd.1.eq, hd.2.1], hd.pow_succ_mul_eq_pow le_rfl⟩
  have hyD : IsDrazinInverseOf a y (rightDrazinIndex a) := by
    have hxy := hx.eq_of_isRightDrazinInverseOf hy
    have hd' := isDrazinInverseOf_of_left_of_right hx hy
    exact isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨hxy ▸ hd'.1, hxy ▸ hd'.2.1, hy.2.2⟩
  exact le_antisymm hdR.rightDrazinIndex_le hyD.drazinIndex_le

/-- For a Drazin-invertible element $a \in S$, `leftDrazinIndex a = rightDrazinIndex a`. -/
theorem IsDrazinInvertible.leftDrazinIndex_eq_rightDrazinIndex {a : S} (ha : IsDrazinInvertible a) :
    leftDrazinIndex a = rightDrazinIndex a :=
  ha.leftDrazinIndex_eq_drazinIndex.trans ha.rightDrazinIndex_eq_drazinIndex.symm

/-- Every unit $u \in S^\times$ has $u^{-1}$ as a left Drazin inverse of index $0$. -/
theorem Units.isLeftDrazinInverseOf_inv (u : Sˣ) :
    IsLeftDrazinInverseOf (u : S) (↑u⁻¹ : S) 0 :=
  ⟨by simp [sq], by simp [sq], by simp⟩

/-- Every unit $u \in S^\times$ has $u^{-1}$ as a right Drazin inverse of index $0$. -/
theorem Units.isRightDrazinInverseOf_inv (u : Sˣ) :
    IsRightDrazinInverseOf (u : S) (↑u⁻¹ : S) 0 :=
  ⟨by simp [sq], by simp [sq], by simp⟩

/-- Every unit in $S$ is left Drazin invertible. -/
theorem IsUnit.isLeftDrazinInvertible {a : S} (ha : IsUnit a) : IsLeftDrazinInvertible a :=
  ha.isDrazinInvertible.isLeftDrazinInvertible

/-- Every unit in $S$ is right Drazin invertible. -/
theorem IsUnit.isRightDrazinInvertible {a : S} (ha : IsUnit a) : IsRightDrazinInvertible a :=
  ha.isDrazinInvertible.isRightDrazinInvertible

/-- Every idempotent in $S$ is left group invertible. -/
theorem IsIdempotentElem.isLeftGroupInvertible {p : S} (hp : IsIdempotentElem p) :
    IsLeftGroupInvertible p := ⟨p, by simp [sq, hp.eq]⟩

/-- Every idempotent in $S$ is right group invertible. -/
theorem IsIdempotentElem.isRightGroupInvertible {p : S} (hp : IsIdempotentElem p) :
    IsRightGroupInvertible p := ⟨p, by simp [sq, hp.eq]⟩

/-- Every nilpotent element of $S$ is left Drazin invertible. -/
theorem IsNilpotent.isLeftDrazinInvertible {a : S} (ha : IsNilpotent a) :
    IsLeftDrazinInvertible a := ha.isDrazinInvertible.isLeftDrazinInvertible

/-- Every nilpotent element of $S$ is right Drazin invertible. -/
theorem IsNilpotent.isRightDrazinInvertible {a : S} (ha : IsNilpotent a) :
    IsRightDrazinInvertible a := ha.isDrazinInvertible.isRightDrazinInvertible

end SemiringDotMethods

/-- Over a commutative semiring, left Drazin invertibility coincides with Drazin invertibility. -/
theorem CommSemiring.isLeftDrazinInvertible_iff_isDrazinInvertible
    {C : Type*} [CommSemiring C] {a : C} :
    IsLeftDrazinInvertible a ↔ IsDrazinInvertible a := by
  refine ⟨fun ⟨x, j, hx⟩ ↦ ⟨x, j, isDrazinInverseOf_iff_pow_succ_mul.mpr
    ⟨Commute.all a x, ?_, ?_⟩⟩, IsDrazinInvertible.isLeftDrazinInvertible⟩
  · calc x * a * x = x * (a * x) := mul_assoc _ _ _
      _ = x * (x * a) := by rw [mul_comm a x]
      _ = x ^ 2 * a := by rw [sq, mul_assoc]
      _ = x := hx.2.1
  · rw [mul_comm]; exact hx.2.2

/-- Over a commutative semiring, right Drazin invertibility coincides with Drazin invertibility. -/
theorem CommSemiring.isRightDrazinInvertible_iff_isDrazinInvertible
    {C : Type*} [CommSemiring C] {a : C} :
    IsRightDrazinInvertible a ↔ IsDrazinInvertible a := by
  refine ⟨fun ⟨y, j, hy⟩ ↦ ⟨y, j, isDrazinInverseOf_iff_pow_succ_mul.mpr
    ⟨Commute.all a y, ?_, hy.2.2⟩⟩, IsDrazinInvertible.isRightDrazinInvertible⟩
  · calc y * a * y = y * (a * y) := mul_assoc _ _ _
      _ = y * (y * a) := by rw [mul_comm a y]
      _ = y * y * a := (mul_assoc _ _ _).symm
      _ = a * y ^ 2 := by rw [sq, mul_comm (y * y) a]
      _ = y := hy.2.1

/-- Every division ring has bounded nilpotency index $1$. -/
theorem DivisionRing.hasBoundedNilpotency {D : Type*} [DivisionRing D] :
    HasBoundedNilpotency D :=
  ⟨1, le_rfl, fun x hx ↦ by rw [pow_one]; exact hx.eq_zero⟩

/-- $2 \in \mathbb{Z}$ is not left Drazin invertible. -/
theorem Int.not_isLeftDrazinInvertible_two : ¬ IsLeftDrazinInvertible (2 : ℤ) :=
  fun h ↦ Int.not_isDrazinInvertible_two
    (CommSemiring.isLeftDrazinInvertible_iff_isDrazinInvertible.mp h)

/-- $2 \in \mathbb{Z}$ is not right Drazin invertible. -/
theorem Int.not_isRightDrazinInvertible_two : ¬ IsRightDrazinInvertible (2 : ℤ) :=
  fun h ↦ Int.not_isDrazinInvertible_two
    (CommSemiring.isRightDrazinInvertible_iff_isDrazinInvertible.mp h)

end UpstreamDotMethods

end
