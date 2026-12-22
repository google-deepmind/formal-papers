module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Algebraic Drazin and Group Inverses

Algebraic theory of Drazin and group inverses in monoids, monoids with zero, rings, and algebras:
power-absorption identities (`isIdempotentElem_mul_of_mul_self`,
`pow_mul_pow_eq_mul_of_commute_of_mul_self`, `eq_pow_mul_pow_succ_of_commute_of_mul_self`,
`eq_pow_succ_mul_pow_of_commute_of_mul_self`), uniqueness, Drazin's double-commutant theorem,
nilpotent-defect characterizations (`sub_sq_mul_pow_eq_of_commute_of_mul_self`,
`sub_mul_self_pow_eq_of_commute_of_mul_self`), bidual/power/commuting-product laws, functoriality,
the Hartwig--Jiang monoid group-inverse formula, and concrete separation witnesses on $\mathbb{Z}$
and $\mathrm{End}_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z})$.

## Main declarations

* `IsDrazinInverseOf`, `isDrazinInverseOf_iff_pow_succ_mul`, `IsDrazinInvertible`,
  `IsGroupInvertible`, `drazinInverse`, `drazinIndex`, `drazinSpectrum`, `drazinResolventSet`.
* `IsDrazinInverseOf.unique`, `IsDrazinInverseOf.commute_of_commute`,
  `isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero`, `isDrazinInvertible_iff_exists_isNilpotent`,
  `drazinSpectrum_subset_spectrum`.
* `drazinInverse_drazinInverse`, `isDrazinInvertible_pow_iff`, `drazinInverse_pow`,
  `IsDrazinInvertible.mul_of_commute`, `map_drazinInverse_of_bijective`,
  `isDrazinInverseOf_one_of_eq_sq_mul_of_eq_mul_sq`,
  `isGroupInvertible_iff_exists_sq_mul_and_mul_sq`.
* `Int.not_isDrazinInvertible_two`, `intProdNilpotentEnd`, `intProdTransposeEnd`,
  `isDrazinInvertible_intProdNilpotentEnd`, `not_isGroupInvertible_intProdNilpotentEnd`,
  `drazinIndex_intProdNilpotentEnd`.

## References

* Shifang Zhang, Junde Wu, *The Drazin inverse of the linear combinations of two idempotents in
  the Banach algebras*, arXiv:0906.1406 (2009) (source licensed under CC BY 3.0).
-/

@[expose] public section

section Semigroup

variable {A : Type*} [Semigroup A]

/-- If $x a x = x$ in a semigroup $A$, then $a x$ is idempotent. -/
theorem isIdempotentElem_mul_of_mul_self {a x : A} (hxax : x * a * x = x) :
    IsIdempotentElem (a * x) := by
  rw [IsIdempotentElem, mul_assoc a x (a * x), ← mul_assoc x a x, hxax]

end Semigroup

section Monoid

variable {A : Type*} [Monoid A]

/-- An element $x \in A$ is an algebraic *Drazin inverse* of $a \in A$ of index $k \in \mathbb{N}$
if $a x = x a$, $x a x = x$, and $a^k x a = a^k$. -/
def IsDrazinInverseOf (a x : A) (k : ℕ) : Prop :=
  Commute a x ∧ x * a * x = x ∧ a ^ k * x * a = a ^ k

/-- Definitional unfolding of `IsDrazinInverseOf`. -/
@[grind =] theorem isDrazinInverseOf_iff {a x : A} {k : ℕ} :
    IsDrazinInverseOf a x k ↔ Commute a x ∧ x * a * x = x ∧ a ^ k * x * a = a ^ k := Iff.rfl

/-- Any algebraic Drazin inverse $x$ of $a$ commutes with $a$. -/
theorem IsDrazinInverseOf.commute {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    Commute a x := h.1

/-- Any algebraic Drazin inverse $x$ of $a$ satisfies $x a x = x$. -/
theorem IsDrazinInverseOf.mul_self {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    x * a * x = x := h.2.1

/-- Any index-$k$ Drazin inverse $x$ of $a$ satisfies $a^k x a = a^k$. -/
theorem IsDrazinInverseOf.pow_mul_self {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    a ^ k * x * a = a ^ k := h.2.2

/-- An element $a \in A$ is *Drazin invertible* if it admits a Drazin inverse of some index $k$. -/
def IsDrazinInvertible (a : A) : Prop := ∃ x : A, ∃ k : ℕ, IsDrazinInverseOf a x k

/-- Definitional unfolding of `IsDrazinInvertible`. -/
@[grind =] theorem isDrazinInvertible_iff {a : A} :
    IsDrazinInvertible a ↔ ∃ x : A, ∃ k : ℕ, IsDrazinInverseOf a x k := Iff.rfl

/-- An element $a \in A$ is *group invertible* if it admits a Drazin inverse of index $1$. -/
def IsGroupInvertible (a : A) : Prop := ∃ x : A, IsDrazinInverseOf a x 1

/-- Definitional unfolding of `IsGroupInvertible`. -/
@[grind =] theorem isGroupInvertible_iff {a : A} :
    IsGroupInvertible a ↔ ∃ x : A, IsDrazinInverseOf a x 1 := Iff.rfl

/-- Every group-invertible element in a monoid $A$ is Drazin invertible. -/
theorem IsGroupInvertible.isDrazinInvertible {a : A} (h : IsGroupInvertible a) :
    IsDrazinInvertible a := let ⟨x, hx⟩ := h; ⟨x, 1, hx⟩

/-- The *Drazin index* $\mathrm{ind}(a)$ of $a \in A$: the least $k \in \mathbb{N}$ for which $a$
admits a Drazin inverse of index $k$, and $0$ when $a$ is not Drazin invertible. -/
noncomputable def drazinIndex (a : A) : ℕ := by
  classical exact if h : ∃ k : ℕ, ∃ x : A, IsDrazinInverseOf a x k then Nat.find h else 0

/-- Definitional unfolding of `drazinIndex`. -/
theorem drazinIndex_def (a : A) :
    drazinIndex a = (by classical exact
      if h : ∃ k : ℕ, ∃ x : A, IsDrazinInverseOf a x k then Nat.find h else 0) := rfl

/-- If $a x = x a$ and $x a x = x$ in a monoid $A$, then $a^n x^n = a x$ for every $n \ge 1$. -/
theorem pow_mul_pow_eq_mul_of_commute_of_mul_self {a x : A} {n : ℕ}
    (hc : Commute a x) (hxax : x * a * x = x) (hn : 1 ≤ n) : a ^ n * x ^ n = a * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero => simp
  | succ m ih =>
    calc a ^ (m + 2) * x ^ (m + 2) = a * (a ^ (m + 1) * x ^ (m + 1)) * x := by
          rw [pow_succ' a (m + 1), pow_succ x (m + 1)]; simp only [mul_assoc]
      _ = a * (x * a * x) := by
          rw [ih (Nat.succ_le_succ (Nat.zero_le m)), hc.eq, mul_assoc, mul_assoc]
      _ = a * x := by rw [hxax]

/-- If $a x = x a$ and $x a x = x$ in a monoid $A$, then $x = a^n x^{n+1}$ for all $n$. -/
theorem eq_pow_mul_pow_succ_of_commute_of_mul_self {a x : A}
    (hc : Commute a x) (hxax : x * a * x = x) (n : ℕ) : x = a ^ n * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x = a ^ n * ((x * a * x) * x ^ n) := ih.trans (by rw [pow_succ', hxax])
      _ = a ^ (n + 1) * x ^ (n + 2) := by
          rw [hc.symm.eq, pow_succ a n, pow_succ' x (n + 1), pow_succ' x n]; simp only [mul_assoc]

/-- If $a x = x a$ and $x a x = x$ in a monoid $A$, then $x = x^{n+1} a^n$ for all $n$. -/
theorem eq_pow_succ_mul_pow_of_commute_of_mul_self {a x : A}
    (hc : Commute a x) (hxax : x * a * x = x) (n : ℕ) : x = x ^ (n + 1) * a ^ n :=
  (eq_pow_mul_pow_succ_of_commute_of_mul_self hc hxax n).trans (hc.pow_pow n (n + 1)).eq

/-- Monotonicity of `IsDrazinInverseOf` in the index $k \le n$. -/
theorem IsDrazinInverseOf.mono {a x : A} {k n : ℕ}
    (h : IsDrazinInverseOf a x k) (hkn : k ≤ n) : IsDrazinInverseOf a x n :=
  ⟨h.1, h.2.1, by
    rw [← Nat.sub_add_cancel hkn, pow_add, mul_assoc, mul_assoc, ← mul_assoc (a ^ k), h.2.2]⟩

/-- For an index-$k$ Drazin inverse $x$ of $a$ and any $n \ge k$, $a^{n+1} x = a^n$. -/
theorem IsDrazinInverseOf.pow_succ_mul_eq_pow {a x : A} {k n : ℕ}
    (h : IsDrazinInverseOf a x k) (hkn : k ≤ n) : a ^ (n + 1) * x = a ^ n := by
  have hn := h.mono hkn; rw [pow_succ, mul_assoc, hn.1.eq, ← mul_assoc, hn.2.2]

/-- For an index-$k$ Drazin inverse $x$ of $a$ and any $n \ge k$, $x a^{n+1} = a^n$. -/
theorem IsDrazinInverseOf.mul_pow_succ_eq_pow {a x : A} {k n : ℕ}
    (h : IsDrazinInverseOf a x k) (hkn : k ≤ n) : x * a ^ (n + 1) = a ^ n :=
  (h.1.pow_left (n + 1)).symm.eq.trans (h.pow_succ_mul_eq_pow hkn)

/-- Characterization of an index-$k$ Drazin inverse via $a^{k+1} x = a^k$ in a monoid $A$. -/
theorem isDrazinInverseOf_iff_pow_succ_mul {a x : A} {k : ℕ} :
    IsDrazinInverseOf a x k ↔ Commute a x ∧ x * a * x = x ∧ a ^ (k + 1) * x = a ^ k :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.pow_succ_mul_eq_pow le_rfl⟩,
    fun ⟨hc, hxax, hpow⟩ ↦ ⟨hc, hxax, by rw [mul_assoc, hc.symm.eq, ← mul_assoc, ← pow_succ, hpow]⟩⟩

/-- **Uniqueness of the algebraic Drazin inverse**: any two Drazin inverses $x_1, x_2$ of $a$
(possibly of different indices $k_1, k_2$) are equal. -/
theorem IsDrazinInverseOf.unique {a x₁ x₂ : A} {k₁ k₂ : ℕ}
    (h₁ : IsDrazinInverseOf a x₁ k₁) (h₂ : IsDrazinInverseOf a x₂ k₂) : x₁ = x₂ := by
  set n := k₁ + k₂
  have hx₁ : x₁ = x₂ * a * x₁ := by
    calc x₁ = (x₂ * a ^ (n + 1)) * x₁ ^ (n + 1) := by
          rw [h₂.mul_pow_succ_eq_pow (Nat.le_add_left k₂ k₁),
            ← eq_pow_mul_pow_succ_of_commute_of_mul_self h₁.1 h₁.2.1 n]
      _ = x₂ * a * x₁ := by
          rw [pow_succ' a n]; simp only [mul_assoc]
          rw [← eq_pow_mul_pow_succ_of_commute_of_mul_self h₁.1 h₁.2.1 n]
  have hx₂ : x₂ = x₂ * a * x₁ := by
    calc x₂ = x₂ ^ (n + 1) * (a ^ (n + 1) * x₁) := by
          rw [h₁.pow_succ_mul_eq_pow (Nat.le_add_right k₁ k₂),
            ← eq_pow_succ_mul_pow_of_commute_of_mul_self h₂.1 h₂.2.1 n]
      _ = x₂ * a * x₁ := by
          rw [pow_succ a n]; simp only [mul_assoc]
          rw [← mul_assoc (x₂ ^ (n + 1))]
          rw [← eq_pow_succ_mul_pow_of_commute_of_mul_self h₂.1 h₂.2.1 n]
  exact hx₁.trans hx₂.symm

/-- Every Drazin-invertible element $a \in A$ admits a Drazin inverse of index `drazinIndex a`. -/
theorem IsDrazinInvertible.exists_isDrazinInverseOf_drazinIndex {a : A}
    (ha : IsDrazinInvertible a) : ∃ x : A, IsDrazinInverseOf a x (drazinIndex a) := by
  classical
  have hex : ∃ k : ℕ, ∃ x : A, IsDrazinInverseOf a x k := let ⟨x, k, h⟩ := ha; ⟨k, x, h⟩
  simp only [drazinIndex, hex, ↓reduceDIte]; exact Nat.find_spec hex

/-- Minimality of `drazinIndex`: `IsDrazinInverseOf a x k` implies $\mathrm{ind}(a) \le k$. -/
theorem IsDrazinInverseOf.drazinIndex_le {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    drazinIndex a ≤ k := by
  classical
  have hex : ∃ m : ℕ, ∃ y : A, IsDrazinInverseOf a y m := ⟨k, x, h⟩
  simp only [drazinIndex, hex, ↓reduceDIte]; exact Nat.find_min' hex ⟨x, h⟩

/-- When $a$ is not Drazin invertible, `drazinIndex a = 0`. -/
theorem drazinIndex_eq_zero_of_not_isDrazinInvertible {a : A} (ha : ¬ IsDrazinInvertible a) :
    drazinIndex a = 0 := by
  have hex : ¬ ∃ k : ℕ, ∃ x : A, IsDrazinInverseOf a x k := fun ⟨k, x, h⟩ ↦ ha ⟨x, k, h⟩
  simp only [drazinIndex, hex, ↓reduceDIte]

/-- **Drazin's double-commutant theorem**: if $x$ is a Drazin inverse of $a$ and $y$ commutes with
$a$, then $x$ commutes with $y$. -/
theorem IsDrazinInverseOf.commute_of_commute {a x y : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) (hy : Commute a y) : Commute x y := by
  have hak_right : a ^ k = a ^ (2 * k + 1) * x ^ (k + 1) := by
    calc a ^ k = a ^ k * (a ^ (k + 1) * x ^ (k + 1)) := by
          rw [pow_mul_pow_eq_mul_of_commute_of_mul_self h.1 h.2.1 (Nat.succ_pos k), ← mul_assoc,
            ← pow_succ, h.pow_succ_mul_eq_pow le_rfl]
      _ = a ^ (2 * k + 1) * x ^ (k + 1) := by rw [← mul_assoc, ← pow_add, two_mul, add_assoc]
  have hak_left : x ^ (k + 1) * a ^ (2 * k + 1) = a ^ k := by
    rw [two_mul, add_assoc, pow_add a, ← mul_assoc,
      ← eq_pow_succ_mul_pow_of_commute_of_mul_self h.1 h.2.1 k, h.mul_pow_succ_eq_pow le_rfl]
  rw [Commute, SemiconjBy]
  calc x * y = x ^ (k + 1) * (y * (a ^ (2 * k + 1) * x ^ (k + 1))) := by
        rw [← hak_right, ← (hy.pow_left k).eq, ← mul_assoc,
          ← eq_pow_succ_mul_pow_of_commute_of_mul_self h.1 h.2.1 k]
    _ = (x ^ (k + 1) * a ^ (2 * k + 1)) * y * x ^ (k + 1) := by
        rw [← mul_assoc y, (hy.pow_left (2 * k + 1)).symm.eq]; simp only [mul_assoc]
    _ = y * x := by
        rw [hak_left, (hy.pow_left k).eq, mul_assoc,
          ← eq_pow_mul_pow_succ_of_commute_of_mul_self h.1 h.2.1 k]

/-- An element $a \in A$ is a unit if and only if it admits a Drazin inverse of index $0$. -/
theorem isUnit_iff_exists_isDrazinInverseOf_zero {a : A} :
    IsUnit a ↔ ∃ x : A, IsDrazinInverseOf a x 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨↑u⁻¹, Units.commute_coe_inv u, by simp, by simp⟩,
    fun ⟨x, hc, _, h0⟩ ↦ ?_⟩
  rw [pow_zero, one_mul] at h0; exact ⟨⟨a, x, hc.eq.trans h0, h0⟩, rfl⟩

/-- Every unit in a monoid $A$ is Drazin invertible. -/
theorem IsUnit.isDrazinInvertible {a : A} (ha : IsUnit a) : IsDrazinInvertible a :=
  let ⟨x, hx⟩ := isUnit_iff_exists_isDrazinInverseOf_zero.mp ha; ⟨x, 0, hx⟩

/-- For a Drazin-invertible element $a \in A$, $\mathrm{ind}(a) = 0$ iff $a$ is a unit. -/
theorem IsDrazinInvertible.drazinIndex_eq_zero_iff_isUnit {a : A} (ha : IsDrazinInvertible a) :
    drazinIndex a = 0 ↔ IsUnit a :=
  ⟨fun h0 ↦ isUnit_iff_exists_isDrazinInverseOf_zero.mpr
    (h0 ▸ ha.exists_isDrazinInverseOf_drazinIndex),
  fun hu ↦ let ⟨_, hx⟩ := isUnit_iff_exists_isDrazinInverseOf_zero.mp hu
    Nat.eq_zero_of_le_zero hx.drazinIndex_le⟩

/-- For a Drazin-invertible element $a \in A$, $1 \le \mathrm{ind}(a)$ iff $a$ is not a unit. -/
theorem IsDrazinInvertible.one_le_drazinIndex_iff_not_isUnit {a : A} (ha : IsDrazinInvertible a) :
    1 ≤ drazinIndex a ↔ ¬ IsUnit a := by
  rw [Nat.one_le_iff_ne_zero, not_iff_not]; exact ha.drazinIndex_eq_zero_iff_isUnit

/-- Every idempotent $p \in A$ is its own Drazin inverse of index $1$. -/
theorem IsIdempotentElem.isDrazinInverseOf_self {p : A} (hp : IsIdempotentElem p) :
    IsDrazinInverseOf p p 1 :=
  ⟨Commute.refl p, by rw [hp.eq, hp.eq], by rw [pow_one, hp.eq, hp.eq]⟩

/-- Every idempotent $p \in A$ is group invertible. -/
theorem IsIdempotentElem.isGroupInvertible {p : A} (hp : IsIdempotentElem p) :
    IsGroupInvertible p := ⟨p, hp.isDrazinInverseOf_self⟩

/-- Every idempotent $p \in A$ is Drazin invertible. -/
theorem IsIdempotentElem.isDrazinInvertible {p : A} (hp : IsIdempotentElem p) :
    IsDrazinInvertible p := hp.isGroupInvertible.isDrazinInvertible

/-- The identity element $1 \in A$ is its own Drazin inverse of index $0$. -/
theorem isDrazinInverseOf_one : IsDrazinInverseOf (1 : A) 1 0 :=
  ⟨Commute.one_left 1, by simp, by simp⟩

/-- The identity element $1 \in A$ is group invertible. -/
theorem isGroupInvertible_one : IsGroupInvertible (1 : A) := IsIdempotentElem.one.isGroupInvertible

/-- The identity element $1 \in A$ is Drazin invertible. -/
theorem isDrazinInvertible_one : IsDrazinInvertible (1 : A) :=
  IsIdempotentElem.one.isDrazinInvertible

/-- In any monoid $A$, the Drazin index of $1$ is $0$. -/
@[simp, grind =] theorem drazinIndex_one : drazinIndex (1 : A) = 0 :=
  Nat.eq_zero_of_le_zero isDrazinInverseOf_one.drazinIndex_le

/-- Every unit $u \in A^\times$ has algebraic Drazin inverse $u^{-1}$ of index $0$. -/
theorem Units.isDrazinInverseOf_inv (u : Aˣ) :
    IsDrazinInverseOf (u : A) (↑u⁻¹ : A) 0 := ⟨Units.commute_coe_inv u, by simp, by simp⟩

/-- Every unit in a monoid $A$ is group invertible. -/
theorem IsUnit.isGroupInvertible {a : A} (ha : IsUnit a) : IsGroupInvertible a := by
  rcases ha with ⟨u, rfl⟩; exact ⟨↑u⁻¹, u.isDrazinInverseOf_inv.mono (Nat.zero_le 1)⟩

/-- Every unit in a monoid $A$ has Drazin index $0$. -/
theorem IsUnit.drazinIndex_eq_zero {a : A} (ha : IsUnit a) : drazinIndex a = 0 := by
  rcases ha with ⟨u, rfl⟩; exact Nat.eq_zero_of_le_zero u.isDrazinInverseOf_inv.drazinIndex_le

/-- Every unit $u \in A^\times$ in a monoid $A$ has Drazin index $0$. -/
@[simp, grind =] theorem drazinIndex_coe_unit (u : Aˣ) : drazinIndex (u : A) = 0 :=
  u.isUnit.drazinIndex_eq_zero

/-- For any algebraic Drazin inverse $x$ of $a$ in a monoid $A$, $(a^2 x) x = a x$. -/
theorem IsDrazinInverseOf.sq_mul_mul_self {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    a ^ 2 * x * x = a * x := by
  rw [mul_assoc, ← sq, pow_mul_pow_eq_mul_of_commute_of_mul_self h.1 h.2.1 (by omega)]

/-- For any algebraic Drazin inverse $x$ of $a$ in a monoid $A$, $x (a^2 x) = a x$. -/
theorem IsDrazinInverseOf.mul_sq_mul_self {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    x * (a ^ 2 * x) = a * x :=
  ((h.1.symm.pow_right 2).mul_right (Commute.refl x)).eq.trans h.sq_mul_mul_self

/-- For any algebraic Drazin inverse $x$ of $a \in A$, $a^2 x$ is the group inverse of $x$. -/
theorem IsDrazinInverseOf.drazinInverse_self {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    IsDrazinInverseOf x (a ^ 2 * x) 1 := by
  have hc : Commute x (a ^ 2 * x) := (h.1.symm.pow_right 2).mul_right (Commute.refl x)
  refine ⟨hc, ?_, ?_⟩
  · rw [h.sq_mul_mul_self, mul_assoc a x, ← mul_assoc x (a ^ 2) x, (h.1.pow_left 2).symm.eq,
      mul_assoc (a ^ 2), ← sq x, pow_mul_pow_eq_mul_of_commute_of_mul_self h.1 h.2.1 (by omega),
      ← mul_assoc, ← sq]
  · rw [pow_one, hc.eq, mul_assoc (a ^ 2 * x), ← sq x, mul_assoc (a ^ 2), ← pow_succ' x 2]
    exact (eq_pow_mul_pow_succ_of_commute_of_mul_self h.1 h.2.1 2).symm

/-- If $b$ is an index-$r$ Drazin inverse of $a$, then $a^{r+d} b^d = a^r$ for all $d$. -/
theorem IsDrazinInverseOf.pow_add_mul_pow_eq {a b : A} {r : ℕ}
    (h : IsDrazinInverseOf a b r) (d : ℕ) : a ^ (r + d) * b ^ d = a ^ r := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, pow_succ' b, ← mul_assoc, h.pow_succ_mul_eq_pow (Nat.le_add_right r d), ih]

/-- If $b$ is an index-$r$ Drazin inverse of $a$, then $b^d a^{r+d} = a^r$ for all $d$. -/
theorem IsDrazinInverseOf.pow_mul_pow_add_eq {a b : A} {r : ℕ}
    (h : IsDrazinInverseOf a b r) (d : ℕ) : b ^ d * a ^ (r + d) = a ^ r :=
  (h.1.pow_pow (r + d) d).symm.eq.trans (h.pow_add_mul_pow_eq d)

/-- If $b$ is an index-$r$ Drazin inverse of $a$, then $b^k$ is an index-$r$ Drazin inverse of
$a^k$ for all $k \in \mathbb{N}$. -/
theorem IsDrazinInverseOf.pow {a b : A} {r : ℕ} (h : IsDrazinInverseOf a b r) (k : ℕ) :
    IsDrazinInverseOf (a ^ k) (b ^ k) r := by
  rcases k with _ | m
  · simp [isDrazinInverseOf_iff]
  · refine isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨h.1.pow_pow (m + 1) (m + 1), ?_, ?_⟩
    · rw [(h.1.pow_pow (m + 1) (m + 1)).symm.eq,
        pow_mul_pow_eq_mul_of_commute_of_mul_self h.1 h.2.1 (Nat.succ_pos m), pow_succ', h.1.eq,
        ← mul_assoc (b * a), h.2.1, ← pow_succ']
    · rw [← pow_mul, mul_add, mul_one, add_one_mul, add_assoc, pow_add, mul_assoc,
        h.pow_add_mul_pow_eq (m + 1), ← pow_add, ← add_one_mul, pow_mul]

/-- Every power $a^k$ of a Drazin-invertible element $a \in A$ is Drazin invertible. -/
theorem IsDrazinInvertible.pow {a : A} (ha : IsDrazinInvertible a) (k : ℕ) :
    IsDrazinInvertible (a ^ k) := let ⟨b, r, h⟩ := ha; ⟨b ^ k, r, h.pow k⟩

/-- Every power $a^k$ of a group-invertible element $a \in A$ is group invertible. -/
theorem IsGroupInvertible.pow {a : A} (ha : IsGroupInvertible a) (k : ℕ) :
    IsGroupInvertible (a ^ k) := let ⟨b, h⟩ := ha; ⟨b ^ k, h.pow k⟩

/-- If $a^k$ is Drazin invertible for some $k \ge 1$, then $a$ is Drazin invertible. -/
theorem IsDrazinInvertible.of_pow {a : A} {k : ℕ} (hk : 1 ≤ k)
    (hak : IsDrazinInvertible (a ^ k)) : IsDrazinInvertible a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rcases hak with ⟨y, r, hy⟩
  have hcy : Commute a y := (hy.commute_of_commute ((Commute.refl a).pow_left (m + 1))).symm
  refine ⟨a ^ m * y, (m + 1) * r, isDrazinInverseOf_iff_pow_succ_mul.mpr
    ⟨((Commute.refl a).pow_right m).mul_right hcy, ?_, ?_⟩⟩
  · calc (a ^ m * y) * a * (a ^ m * y) = a ^ m * (y * a ^ (m + 1) * y) := by
          rw [pow_succ' a m]; simp only [mul_assoc]
      _ = a ^ m * y := by rw [hy.2.1]
  · have hexp : (m + 1) * r + 1 + m = (m + 1) * (r + 1) := by ring
    rw [← mul_assoc, ← pow_add, hexp, pow_mul, hy.pow_succ_mul_eq_pow le_rfl, ← pow_mul]

/-- For every $k \ge 1$ in a monoid $A$, $a^k$ is Drazin invertible iff $a$ is Drazin invertible. -/
theorem isDrazinInvertible_pow_iff {a : A} {k : ℕ} (hk : 1 ≤ k) :
    IsDrazinInvertible (a ^ k) ↔ IsDrazinInvertible a :=
  ⟨IsDrazinInvertible.of_pow hk, fun ha ↦ ha.pow k⟩

/-- If $x, y$ are Drazin inverses of commuting $a, b$ of indices $k_1, k_2$, then $x y$ is a Drazin
inverse of $a b$ of index $\max(k_1, k_2)$. -/
theorem IsDrazinInverseOf.mul_of_commute {a b x y : A} {k₁ k₂ : ℕ}
    (ha : IsDrazinInverseOf a x k₁) (hb : IsDrazinInverseOf b y k₂) (hab : Commute a b) :
    IsDrazinInverseOf (a * b) (x * y) (max k₁ k₂) := by
  have hxb : Commute x b := ha.commute_of_commute hab
  have hya : Commute y a := hb.commute_of_commute hab.symm
  have hxy : Commute x y := (hb.commute_of_commute hxb.symm).symm
  have ha' := ha.mono (le_max_left k₁ k₂); have hb' := hb.mono (le_max_right k₁ k₂)
  refine ⟨(ha.1.mul_left hxb.symm).mul_right (hya.symm.mul_left hb.1), ?_, ?_⟩
  · calc (x * y) * (a * b) * (x * y) = x * (a * y) * (x * b) * y := by
          simp only [mul_assoc]; rw [← mul_assoc y a, hya.eq, mul_assoc a y, ← mul_assoc b x,
            hxb.symm.eq, mul_assoc x b]
      _ = (x * a * x) * (y * b * y) := by
          simp only [mul_assoc]; rw [← mul_assoc y x, hxy.symm.eq]; simp only [mul_assoc]
      _ = x * y := by rw [ha.2.1, hb.2.1]
  · set m := max k₁ k₂
    calc (a * b) ^ m * (x * y) * (a * b) = a ^ m * (b ^ m * x) * (y * a) * b := by
          rw [hab.mul_pow]; simp only [mul_assoc]
      _ = a ^ m * x * (b ^ m * a) * y * b := by
          rw [(hxb.pow_right m).symm.eq, hya.eq]; simp only [mul_assoc]
      _ = (a * b) ^ m := by
          rw [(hab.pow_right m).symm.eq]; simp only [mul_assoc]
          rw [← mul_assoc (a ^ m), ← mul_assoc (a ^ m * x), ha'.2.2, ← mul_assoc (b ^ m),
            hb'.2.2, hab.mul_pow]

/-- The product of commuting Drazin-invertible elements in a monoid $A$ is Drazin invertible. -/
theorem IsDrazinInvertible.mul_of_commute {a b : A}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) (hab : Commute a b) :
    IsDrazinInvertible (a * b) :=
  let ⟨x, k₁, hx⟩ := ha; let ⟨y, k₂, hy⟩ := hb; ⟨x * y, max k₁ k₂, hx.mul_of_commute hy hab⟩

/-- The product of commuting group-invertible elements in a monoid $A$ is group invertible. -/
theorem IsGroupInvertible.mul_of_commute {a b : A}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hab : Commute a b) :
    IsGroupInvertible (a * b) := by
  rcases ha with ⟨x, hx⟩; rcases hb with ⟨y, hy⟩
  exact ⟨x * y, by simpa using hx.mul_of_commute hy hab⟩

/-- For commuting Drazin-invertible $a, b$, $\mathrm{ind}(a b) \le \max(\mathrm{ind}(a),
\mathrm{ind}(b))$. -/
theorem IsDrazinInvertible.drazinIndex_mul_le_of_commute {a b : A}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) (hab : Commute a b) :
    drazinIndex (a * b) ≤ max (drazinIndex a) (drazinIndex b) := by
  rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
  rcases hb.exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
  exact (hx.mul_of_commute hy hab).drazinIndex_le

/-- **Hartwig--Jiang explicit group inverse construction**: if $a = a^2 u$ and $a = v a^2$ in a
monoid $A$, then $v a u$ is the group inverse (index-$1$ Drazin inverse) of $a$. -/
theorem isDrazinInverseOf_one_of_eq_sq_mul_of_eq_mul_sq {a u v : A}
    (hu : a = a ^ 2 * u) (hv : a = v * a ^ 2) : IsDrazinInverseOf a (v * a * u) 1 := by
  have hvau : v * a = a * u := by
    calc v * a = (v * a ^ 2) * u := by conv_lhs => rw [hu]; rw [← mul_assoc]
      _ = a * u := by rw [← hv]
  have hax : a * (v * a * u) = a * u := by
    calc a * (v * a * u) = (a ^ 2 * u) * u := by rw [hvau, sq]; simp only [mul_assoc]
      _ = a * u := by rw [← hu]
  have hxa : (v * a * u) * a = v * a := by
    calc (v * a * u) * a = v * (v * a ^ 2) := by
          rw [mul_assoc v a u, ← hvau, sq]; simp only [mul_assoc]
      _ = v * a := by rw [← hv]
  refine ⟨hax.trans (hvau.symm.trans hxa.symm), ?_, ?_⟩
  · calc (v * a * u) * a * (v * a * u) = (v * a) * ((a * u) * u) := by rw [hxa, hvau]
      _ = (v * a ^ 2) * u * u := by rw [sq]; simp only [mul_assoc]
      _ = v * a * u := by rw [← hv, ← hvau]
  · rw [pow_one, hax, ← hvau, mul_assoc, ← sq, ← hv]

/-- **Hartwig--Jiang group-inverse characterization (monoid form)**: $a \in A$ is group invertible
iff there exist $u, v \in A$ such that $a = a^2 u$ and $a = v a^2$. -/
theorem isGroupInvertible_iff_exists_sq_mul_and_mul_sq {a : A} :
    IsGroupInvertible a ↔ (∃ u : A, a = a ^ 2 * u) ∧ (∃ v : A, a = v * a ^ 2) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, ?_⟩, ⟨x, ?_⟩⟩,
    fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨v * a * u, isDrazinInverseOf_one_of_eq_sq_mul_of_eq_mul_sq hu hv⟩⟩
  · simpa using (hx.pow_succ_mul_eq_pow le_rfl).symm
  · simpa using (hx.mul_pow_succ_eq_pow le_rfl).symm

end Monoid

section MonoidZero

variable {A : Type*} [Monoid A] [Zero A]

/-- The *Drazin inverse* $a^d$ of $a \in A$ when $a$ is Drazin invertible, and $0$ otherwise. -/
noncomputable def drazinInverse (a : A) : A := by
  classical exact if h : IsDrazinInvertible a then Classical.choose h else 0

/-- Definitional unfolding of `drazinInverse`. -/
theorem drazinInverse_def (a : A) :
    drazinInverse a =
      (by classical exact if h : IsDrazinInvertible a then Classical.choose h else 0) := rfl

/-- Any Drazin inverse $x$ of $a$ equals `drazinInverse a`. -/
theorem IsDrazinInverseOf.eq_drazinInverse {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    x = drazinInverse a := by
  have hd : IsDrazinInvertible a := ⟨x, k, h⟩
  simp only [drazinInverse, hd, ↓reduceDIte]
  rcases Classical.choose_spec hd with ⟨m, hm⟩; exact h.unique hm

/-- If $a$ is Drazin invertible, `drazinInverse a` is an index-`drazinIndex a` Drazin inverse. -/
theorem IsDrazinInvertible.isDrazinInverseOf_drazinInverse {a : A} (ha : IsDrazinInvertible a) :
    IsDrazinInverseOf a (drazinInverse a) (drazinIndex a) := by
  rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩; rwa [← hx.eq_drazinInverse]

/-- When $a$ is Drazin invertible, `drazinInverse a` has index $m$ iff $\mathrm{ind}(a) \le m$. -/
theorem IsDrazinInvertible.isDrazinInverseOf_iff_drazinIndex_le {a : A} {m : ℕ}
    (ha : IsDrazinInvertible a) : IsDrazinInverseOf a (drazinInverse a) m ↔ drazinIndex a ≤ m :=
  ⟨fun h ↦ h.drazinIndex_le, fun hm ↦ ha.isDrazinInverseOf_drazinInverse.mono hm⟩

/-- When $a$ is Drazin invertible, `drazinInverse a` commutes with every $y$ commuting with $a$. -/
theorem IsDrazinInvertible.commute_drazinInverse_of_commute {a y : A}
    (ha : IsDrazinInvertible a) (hy : Commute a y) : Commute (drazinInverse a) y :=
  ha.isDrazinInverseOf_drazinInverse.commute_of_commute hy

/-- When $a$ is not Drazin invertible, `drazinInverse a = 0`. -/
theorem drazinInverse_eq_zero_of_not_isDrazinInvertible {a : A} (ha : ¬ IsDrazinInvertible a) :
    drazinInverse a = 0 := by simp only [drazinInverse, ha, ↓reduceDIte]

/-- For an idempotent $p$ in a monoid equipped with $0$, `drazinInverse p = p`. -/
theorem IsIdempotentElem.drazinInverse_eq_self {p : A} (hp : IsIdempotentElem p) :
    drazinInverse p = p := hp.isDrazinInverseOf_self.eq_drazinInverse.symm

/-- In any monoid equipped with $0$, `drazinInverse 1 = 1`. -/
@[simp, grind =] theorem drazinInverse_one : drazinInverse (1 : A) = 1 :=
  IsIdempotentElem.one.drazinInverse_eq_self

/-- For any unit $u \in A^\times$ in a monoid equipped with $0$, $u^d = u^{-1}$. -/
@[simp, grind =] theorem drazinInverse_coe_unit (u : Aˣ) :
    drazinInverse (u : A) = (↑u⁻¹ : A) := u.isDrazinInverseOf_inv.eq_drazinInverse.symm

/-- For any unit $a$ in a monoid equipped with $0$, `drazinInverse a` equals `(ha.unit⁻¹ : A)`. -/
theorem drazinInverse_of_isUnit {a : A} (ha : IsUnit a) : drazinInverse a = (↑ha.unit⁻¹ : A) := by
  conv_lhs => rw [← ha.unit_spec]; exact drazinInverse_coe_unit ha.unit

/-- For commuting Drazin-invertible elements $a, b$, $(a b)^d = a^d b^d$. -/
theorem IsDrazinInvertible.drazinInverse_mul_of_commute {a b : A}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) (hab : Commute a b) :
    drazinInverse (a * b) = drazinInverse a * drazinInverse b :=
  ((ha.isDrazinInverseOf_drazinInverse.mul_of_commute
    hb.isDrazinInverseOf_drazinInverse hab).eq_drazinInverse).symm

/-- If $a = a^2 u$ and $a = v a^2$ in a monoid with $0$, then `drazinInverse a = v * a * u`. -/
theorem drazinInverse_eq_of_eq_sq_mul_of_eq_mul_sq {a u v : A}
    (hu : a = a ^ 2 * u) (hv : a = v * a ^ 2) : drazinInverse a = v * a * u :=
  (isDrazinInverseOf_one_of_eq_sq_mul_of_eq_mul_sq hu hv).eq_drazinInverse.symm

end MonoidZero

section MonoidWithZero

variable {A : Type*} [MonoidWithZero A]

/-- If $a^k = 0$ in a monoid with zero $A$, then $0$ is an index-$k$ Drazin inverse of $a$. -/
theorem IsDrazinInverseOf.zero_of_pow_eq_zero {a : A} {k : ℕ} (hk : a ^ k = 0) :
    IsDrazinInverseOf a 0 k :=
  ⟨Commute.zero_right a, by simp, by rw [hk, zero_mul, zero_mul]⟩

/-- Every nilpotent element $a$ of a monoid with zero is Drazin invertible. -/
theorem IsNilpotent.isDrazinInvertible {a : A} (ha : IsNilpotent a) : IsDrazinInvertible a :=
  let ⟨k, hk⟩ := ha; ⟨0, k, IsDrazinInverseOf.zero_of_pow_eq_zero hk⟩

/-- The Drazin inverse of any nilpotent element in a monoid with zero is $0$. -/
theorem drazinInverse_of_isNilpotent {a : A} (ha : IsNilpotent a) : drazinInverse a = 0 :=
  let ⟨_, hk⟩ := ha; (IsDrazinInverseOf.zero_of_pow_eq_zero hk).eq_drazinInverse.symm

/-- In any monoid with zero, $0$ is its own Drazin inverse of index $1$. -/
theorem isDrazinInverseOf_zero : IsDrazinInverseOf (0 : A) 0 1 :=
  IsIdempotentElem.zero.isDrazinInverseOf_self

/-- In any monoid with zero, $0$ is group invertible. -/
theorem isGroupInvertible_zero : IsGroupInvertible (0 : A) :=
  IsIdempotentElem.zero.isGroupInvertible

/-- In any monoid with zero, $0$ is Drazin invertible. -/
theorem isDrazinInvertible_zero : IsDrazinInvertible (0 : A) :=
  IsIdempotentElem.zero.isDrazinInvertible

/-- In any monoid with zero, `drazinInverse 0 = 0`. -/
@[simp, grind =] theorem drazinInverse_zero : drazinInverse (0 : A) = 0 :=
  IsIdempotentElem.zero.drazinInverse_eq_self

/-- In any nontrivial monoid with zero, `drazinIndex 0 = 1`. -/
@[simp, grind =] theorem drazinIndex_zero [Nontrivial A] : drazinIndex (0 : A) = 1 :=
  le_antisymm isDrazinInverseOf_zero.drazinIndex_le
    (isDrazinInvertible_zero.one_le_drazinIndex_iff_not_isUnit.mpr not_isUnit_zero)

/-- Unconditional commutation $a a^d = a^d a$ in any monoid with zero. -/
theorem commute_drazinInverse (a : A) : Commute a (drazinInverse a) := by
  by_cases ha : IsDrazinInvertible a
  · exact ha.isDrazinInverseOf_drazinInverse.1
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha]; exact Commute.zero_right a

/-- Unconditional outer-inverse absorption $a^d a a^d = a^d$ in any monoid with zero. -/
@[simp, grind =] theorem drazinInverse_mul_self (a : A) :
    drazinInverse a * a * drazinInverse a = drazinInverse a := by
  by_cases ha : IsDrazinInvertible a
  · exact ha.isDrazinInverseOf_drazinInverse.2.1
  · simp [drazinInverse_eq_zero_of_not_isDrazinInvertible ha]

/-- In any monoid with zero, `drazinInverse a` is unconditionally group invertible. -/
theorem isGroupInvertible_drazinInverse (a : A) : IsGroupInvertible (drazinInverse a) := by
  by_cases ha : IsDrazinInvertible a
  · exact ⟨a ^ 2 * drazinInverse a, ha.isDrazinInverseOf_drazinInverse.drazinInverse_self⟩
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha]; exact isGroupInvertible_zero

/-- In any monoid with zero, `drazinInverse a` is unconditionally Drazin invertible. -/
theorem isDrazinInvertible_drazinInverse (a : A) : IsDrazinInvertible (drazinInverse a) :=
  (isGroupInvertible_drazinInverse a).isDrazinInvertible

/-- Bidual identity for the Drazin inverse in a monoid with zero: $(a^d)^d = a^2 a^d$. -/
@[simp, grind =] theorem drazinInverse_drazinInverse (a : A) :
    drazinInverse (drazinInverse a) = a ^ 2 * drazinInverse a := by
  by_cases ha : IsDrazinInvertible a
  · exact ha.isDrazinInverseOf_drazinInverse.drazinInverse_self.eq_drazinInverse.symm
  · simp [drazinInverse_eq_zero_of_not_isDrazinInvertible ha]

/-- In any monoid with zero, $(a^k)^d = (a^d)^k$ for all $k \in \mathbb{N}$. -/
theorem drazinInverse_pow (a : A) (k : ℕ) : drazinInverse (a ^ k) = (drazinInverse a) ^ k := by
  rcases k with _ | m
  · simp
  · by_cases ha : IsDrazinInvertible a
    · exact ((ha.isDrazinInverseOf_drazinInverse.pow (m + 1)).eq_drazinInverse).symm
    · have hak : ¬ IsDrazinInvertible (a ^ (m + 1)) := fun h ↦ ha (h.of_pow (Nat.succ_pos m))
      rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hak,
        drazinInverse_eq_zero_of_not_isDrazinInvertible ha, zero_pow (Nat.succ_ne_zero m)]

end MonoidWithZero

section MonoidHomFunctoriality

variable {A B F : Type*} [Monoid A] [Monoid B] [FunLike F A B] [MonoidHomClass F A B]

/-- Any monoid homomorphism preserves `IsDrazinInverseOf`. -/
theorem IsDrazinInverseOf.map {a x : A} {k : ℕ} (f : F) (h : IsDrazinInverseOf a x k) :
    IsDrazinInverseOf (f a) (f x) k :=
  ⟨h.1.map f, by rw [← map_mul, ← map_mul, h.2.1], by rw [← map_pow, ← map_mul, ← map_mul, h.2.2]⟩

/-- Every monoid homomorphism preserves `IsDrazinInvertible`. -/
theorem IsDrazinInvertible.map {a : A} (f : F) (ha : IsDrazinInvertible a) :
    IsDrazinInvertible (f a) := let ⟨x, k, h⟩ := ha; ⟨f x, k, h.map f⟩

/-- Every monoid homomorphism preserves `IsGroupInvertible`. -/
theorem IsGroupInvertible.map {a : A} (f : F) (ha : IsGroupInvertible a) :
    IsGroupInvertible (f a) := let ⟨x, h⟩ := ha; ⟨f x, h.map f⟩

/-- Any monoid homomorphism preserves `drazinInverse` on Drazin-invertible elements. -/
theorem IsDrazinInvertible.map_drazinInverse [Zero A] [Zero B] {a : A} (f : F)
    (ha : IsDrazinInvertible a) : f (drazinInverse a) = drazinInverse (f a) :=
  (ha.isDrazinInverseOf_drazinInverse.map f).eq_drazinInverse

/-- Any injective monoid homomorphism reflects and preserves `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_map_iff_of_injective {f : F} {a x : A} {k : ℕ}
    (hf : Function.Injective f) : IsDrazinInverseOf (f a) (f x) k ↔ IsDrazinInverseOf a x k :=
  ⟨fun h ↦ ⟨hf (by rw [map_mul, map_mul]; exact h.1.eq),
    hf (by rw [map_mul, map_mul]; exact h.2.1),
    hf (by rw [map_mul, map_mul, map_pow]; exact h.2.2)⟩, fun h ↦ h.map f⟩

/-- Any bijective monoid homomorphism preserves and reflects `IsDrazinInvertible`. -/
theorem isDrazinInvertible_map_iff_of_bijective {f : F} {a : A} (hf : Function.Bijective f) :
    IsDrazinInvertible (f a) ↔ IsDrazinInvertible a :=
  ⟨fun ⟨y, k, hy⟩ ↦ let ⟨x, hx⟩ := hf.2 y
    ⟨x, k, (isDrazinInverseOf_map_iff_of_injective hf.1).mp (hx ▸ hy)⟩, fun h ↦ h.map f⟩

/-- Any bijective monoid homomorphism preserves `drazinIndex`. -/
theorem drazinIndex_map_of_bijective {f : F} (hf : Function.Bijective f) (a : A) :
    drazinIndex (f a) = drazinIndex a := by
  by_cases ha : IsDrazinInvertible a
  · rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
    rcases (ha.map f).exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
    rcases hf.2 y with ⟨z, rfl⟩
    exact le_antisymm (hx.map f).drazinIndex_le
      ((isDrazinInverseOf_map_iff_of_injective hf.1).mp hy).drazinIndex_le
  · rw [drazinIndex_eq_zero_of_not_isDrazinInvertible ha,
      drazinIndex_eq_zero_of_not_isDrazinInvertible
        (mt (isDrazinInvertible_map_iff_of_bijective hf).mp ha)]

end MonoidHomFunctoriality

section EquivFunctoriality

variable {A B F : Type*}

/-- Any bijective zero-preserving monoid homomorphism commutes with `drazinInverse`. -/
theorem map_drazinInverse_of_bijective [MonoidWithZero A] [MonoidWithZero B]
    [FunLike F A B] [MonoidWithZeroHomClass F A B] {f : F} (hf : Function.Bijective f) (a : A) :
    f (drazinInverse a) = drazinInverse (f a) := by
  by_cases ha : IsDrazinInvertible a
  · exact ha.map_drazinInverse f
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha, map_zero,
      drazinInverse_eq_zero_of_not_isDrazinInvertible
        (mt (isDrazinInvertible_map_iff_of_bijective hf).mp ha)]

/-- Every ring isomorphism preserves and reflects `IsDrazinInvertible`. -/
@[grind =] theorem RingEquiv.isDrazinInvertible_iff [Semiring A] [Semiring B] {a : A}
    (e : A ≃+* B) : IsDrazinInvertible (e a) ↔ IsDrazinInvertible a :=
  isDrazinInvertible_map_iff_of_bijective e.bijective

/-- Every ring isomorphism preserves `drazinIndex`. -/
@[simp, grind =] theorem RingEquiv.drazinIndex_apply [Semiring A] [Semiring B]
    (e : A ≃+* B) (a : A) : drazinIndex (e a) = drazinIndex a :=
  drazinIndex_map_of_bijective e.bijective a

/-- Every ring isomorphism commutes with `drazinInverse`. -/
@[simp, grind =] theorem RingEquiv.map_drazinInverse [Semiring A] [Semiring B]
    (e : A ≃+* B) (a : A) : e (drazinInverse a) = drazinInverse (e a) :=
  map_drazinInverse_of_bijective e.bijective a

/-- Every algebra isomorphism commutes with `drazinInverse`. -/
@[simp, grind =] theorem AlgEquiv.map_drazinInverse {R : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (a : A) :
    e (drazinInverse a) = drazinInverse (e a) :=
  e.toRingEquiv.map_drazinInverse a

end EquivFunctoriality

section RingAndSpectrum

variable {A : Type*} [Ring A]

/-- In a ring $A$, if $a x = x a$ and $x a x = x$, then $(a - a^2 x)^k = a^k - a^k x a$ for
$k \ge 1$. -/
theorem sub_sq_mul_pow_eq_of_commute_of_mul_self {a x : A} {k : ℕ}
    (hc : Commute a x) (hxax : x * a * x = x) (hk : 1 ≤ k) :
    (a - a ^ 2 * x) ^ k = a ^ k - a ^ k * x * a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hp : IsIdempotentElem (1 - a * x) := (isIdempotentElem_mul_of_mul_self hxax).one_sub
  have hcp : Commute a (1 - a * x) :=
    (Commute.one_right a).sub_right ((Commute.refl a).mul_right hc)
  have hdef : a - a ^ 2 * x = a * (1 - a * x) := by rw [mul_sub, mul_one, sq, mul_assoc]
  rw [hdef, hcp.mul_pow, hp.pow_succ_eq, mul_sub, mul_one, ← mul_assoc,
    mul_assoc (a ^ (m + 1)) a x, hc.eq, ← mul_assoc]

/-- In a ring $A$, if $a x = x a$ and $x a x = x$, then
$(a x a - a)^k = (-1)^k (a^k - a^k x a)$ for $k \ge 1$. -/
theorem sub_mul_self_pow_eq_of_commute_of_mul_self {a x : A} {k : ℕ}
    (hc : Commute a x) (hxax : x * a * x = x) (hk : 1 ≤ k) :
    (a * x * a - a) ^ k = (-1 : A) ^ k * (a ^ k - a ^ k * x * a) := by
  have heq : a * x * a - a = -(a - a ^ 2 * x) := by
    rw [neg_sub, sq, mul_assoc, hc.symm.eq, ← mul_assoc]
  rw [heq, neg_eq_neg_one_mul, (Commute.neg_one_left _).mul_pow,
    sub_sq_mul_pow_eq_of_commute_of_mul_self hc hxax hk]

/-- **Nilpotent-defect equivalence for Drazin inverses**: in a unital ring $A$, for $k \ge 1$, $x$
is a Drazin inverse of $a$ of index $k$ iff $a x = x a$, $x a x = x$, and $(a - a^2 x)^k = 0$. -/
theorem isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero {a x : A} {k : ℕ} (hk : 1 ≤ k) :
    IsDrazinInverseOf a x k ↔ Commute a x ∧ x * a * x = x ∧ (a - a ^ 2 * x) ^ k = 0 := by
  refine ⟨fun ⟨hc, hxax, hpow⟩ ↦ ⟨hc, hxax, ?_⟩, fun ⟨hc, hxax, hnil⟩ ↦ ⟨hc, hxax, ?_⟩⟩
  · rw [sub_sq_mul_pow_eq_of_commute_of_mul_self hc hxax hk, hpow, sub_self]
  · rw [sub_sq_mul_pow_eq_of_commute_of_mul_self hc hxax hk, sub_eq_zero] at hnil; exact hnil.symm

/-- If $x$ is a Drazin inverse of $a$ of index $k \ge 1$ in a ring $A$, $(a - a^2 x)^k = 0$. -/
theorem IsDrazinInverseOf.pow_sub_sq_mul_eq_zero {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) (hk : 1 ≤ k) : (a - a ^ 2 * x) ^ k = 0 :=
  ((isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero hk).mp h).2.2

/-- If $x$ is a Drazin inverse of $a$ of index $k \ge 1$ in a ring $A$, $(a x a - a)^k = 0$. -/
theorem IsDrazinInverseOf.mul_self_sub_pow_eq_zero {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) (hk : 1 ≤ k) : (a * x * a - a) ^ k = 0 := by
  rw [sub_mul_self_pow_eq_of_commute_of_mul_self h.1 h.2.1 hk, h.2.2, sub_self, mul_zero]

/-- For any Drazin inverse $x$ of $a$ in a unital ring $A$, the defect $a - a^2 x$ is nilpotent. -/
theorem IsDrazinInverseOf.isNilpotent_sub_sq_mul {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    IsNilpotent (a - a ^ 2 * x) :=
  ⟨k + 1, (h.mono (Nat.le_succ k)).pow_sub_sq_mul_eq_zero (Nat.succ_pos k)⟩

/-- For any Drazin inverse $x$ of $a$ in a unital ring $A$, $a x a - a$ is nilpotent. -/
theorem IsDrazinInverseOf.isNilpotent_mul_self_sub {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    IsNilpotent (a * x * a - a) :=
  ⟨k + 1, (h.mono (Nat.le_succ k)).mul_self_sub_pow_eq_zero (Nat.succ_pos k)⟩

/-- In a unital ring $A$, $a$ is Drazin invertible iff there exist $x \in A$ and $k \in \mathbb{N}$
such that $a x = x a$, $x a x = x$, and $(a - a^2 x)^k = 0$. -/
theorem isDrazinInvertible_iff_exists_pow_sub_sq_mul_eq_zero {a : A} :
    IsDrazinInvertible a ↔
      ∃ x : A, ∃ k : ℕ, Commute a x ∧ x * a * x = x ∧ (a - a ^ 2 * x) ^ k = 0 :=
  ⟨fun ⟨x, k, h⟩ ↦ ⟨x, k + 1, h.1, h.2.1,
    (h.mono (Nat.le_succ k)).pow_sub_sq_mul_eq_zero (Nat.succ_pos k)⟩,
  fun ⟨x, k, hc, hxax, hnil⟩ ↦ ⟨x, k + 1,
    (isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero (Nat.succ_pos k)).mpr
      ⟨hc, hxax, by rw [pow_succ, hnil, zero_mul]⟩⟩⟩

/-- In a unital ring $A$, $a$ is Drazin invertible iff there exists $x \in A$ such that
$a x = x a$, $x a x = x$, and $a - a^2 x$ is nilpotent. -/
theorem isDrazinInvertible_iff_exists_isNilpotent {a : A} :
    IsDrazinInvertible a ↔ ∃ x : A, Commute a x ∧ x * a * x = x ∧ IsNilpotent (a - a ^ 2 * x) := by
  rw [isDrazinInvertible_iff_exists_pow_sub_sq_mul_eq_zero]
  exact ⟨fun ⟨x, k, hc, hxax, hk⟩ ↦ ⟨x, hc, hxax, k, hk⟩,
    fun ⟨x, hc, hxax, k, hk⟩ ↦ ⟨x, k, hc, hxax, hk⟩⟩

/-- If $a$ is a unit in a unital ring $A$, then $a a^d a - a = 0$. -/
theorem IsUnit.mul_drazinInverse_mul_sub_eq_zero {a : A} (ha : IsUnit a) :
    a * drazinInverse a * a - a = 0 := by
  rcases isUnit_iff_exists_isDrazinInverseOf_zero.mp ha with ⟨x, hx⟩
  have h1 : x * a = 1 := by simpa using hx.2.2
  rw [← hx.eq_drazinInverse, mul_assoc, h1, mul_one, sub_self]

/-- For any Drazin-invertible $a \in A$, $(a - a^2 a^d)^{\max(\mathrm{ind}(a), 1)} = 0$. -/
theorem IsDrazinInvertible.sub_sq_mul_drazinInverse_pow_max_drazinIndex_one {a : A}
    (ha : IsDrazinInvertible a) :
    (a - a ^ 2 * drazinInverse a) ^ max (drazinIndex a) 1 = 0 :=
  (ha.isDrazinInverseOf_drazinInverse.mono (le_max_left _ _)).pow_sub_sq_mul_eq_zero
    (le_max_right _ _)

/-- For any Drazin-invertible $a \in A$, $(a a^d a - a)^{\max(\mathrm{ind}(a), 1)} = 0$. -/
theorem IsDrazinInvertible.mul_drazinInverse_mul_sub_pow_max_drazinIndex_one {a : A}
    (ha : IsDrazinInvertible a) :
    (a * drazinInverse a * a - a) ^ max (drazinIndex a) 1 = 0 :=
  (ha.isDrazinInverseOf_drazinInverse.mono (le_max_left _ _)).mul_self_sub_pow_eq_zero
    (le_max_right _ _)

/-- If $a$ is Drazin invertible and not a unit, then $(a a^d a - a)^{\mathrm{ind}(a)} = 0$. -/
theorem IsDrazinInvertible.mul_drazinInverse_mul_sub_pow_drazinIndex {a : A}
    (ha : IsDrazinInvertible a) (hnu : ¬ IsUnit a) :
    (a * drazinInverse a * a - a) ^ drazinIndex a = 0 :=
  ha.isDrazinInverseOf_drazinInverse.mul_self_sub_pow_eq_zero
    (ha.one_le_drazinIndex_iff_not_isUnit.mpr hnu)

/-- The *Drazin spectrum* $\sigma_D(a)$ of $a \in A$ over $\mathbb{k}$: scalars
$\lambda \in \mathbb{k}$ such that $a - \lambda \cdot 1$ is not Drazin invertible. -/
def drazinSpectrum (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] (a : A) : Set 𝕜 :=
  {z : 𝕜 | ¬ IsDrazinInvertible (a - algebraMap 𝕜 A z)}

/-- Definitional unfolding of `drazinSpectrum`. -/
theorem drazinSpectrum_def (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] (a : A) :
    drazinSpectrum 𝕜 a = {z : 𝕜 | ¬ IsDrazinInvertible (a - algebraMap 𝕜 A z)} := rfl

/-- Membership characterization for `drazinSpectrum`. -/
@[simp, grind =] theorem mem_drazinSpectrum_iff {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a : A} {z : 𝕜} :
    z ∈ drazinSpectrum 𝕜 a ↔ ¬ IsDrazinInvertible (a - algebraMap 𝕜 A z) := Iff.rfl

/-- The *Drazin resolvent set* $\rho_D(a)$ of $a \in A$ over $\mathbb{k}$: scalars
$\lambda \in \mathbb{k}$ such that $a - \lambda \cdot 1$ is Drazin invertible. -/
def drazinResolventSet (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] (a : A) : Set 𝕜 :=
  {z : 𝕜 | IsDrazinInvertible (a - algebraMap 𝕜 A z)}

/-- Definitional unfolding of `drazinResolventSet`. -/
theorem drazinResolventSet_def (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] (a : A) :
    drazinResolventSet 𝕜 a = {z : 𝕜 | IsDrazinInvertible (a - algebraMap 𝕜 A z)} := rfl

/-- Membership characterization for `drazinResolventSet`. -/
@[simp, grind =] theorem mem_drazinResolventSet_iff {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a : A} {z : 𝕜} :
    z ∈ drazinResolventSet 𝕜 a ↔ IsDrazinInvertible (a - algebraMap 𝕜 A z) := Iff.rfl

/-- The Drazin resolvent set $\rho_D(a)$ is the complement of the Drazin spectrum $\sigma_D(a)$. -/
theorem drazinResolventSet_eq_compl_drazinSpectrum (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    (a : A) : drazinResolventSet 𝕜 a = (drazinSpectrum 𝕜 a)ᶜ := by ext z; simp

/-- In any unital algebra $A$ over $\mathbb{k}$, $\sigma_D(a) \subseteq \sigma_{\mathbb{k}}(a)$. -/
theorem drazinSpectrum_subset_spectrum (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] (a : A) :
    drazinSpectrum 𝕜 a ⊆ spectrum 𝕜 a := by
  intro z hz hmem
  have hsub : IsUnit (a - algebraMap 𝕜 A z) := by
    rw [← neg_sub]; exact (spectrum.mem_resolventSet_iff.mp hmem).neg
  exact hz hsub.isDrazinInvertible

end RingAndSpectrum

section ConcreteWitnesses

/-- The integer $2 \in \mathbb{Z}$ is not Drazin invertible. -/
theorem Int.not_isDrazinInvertible_two : ¬ IsDrazinInvertible (2 : ℤ) := by
  rintro ⟨x, k, _, _, hpow⟩
  have h2k : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by omega)
  rw [mul_assoc] at hpow
  have hx : x * 2 = 1 := mul_left_cancel₀ h2k (hpow.trans (mul_one _).symm)
  omega

/-- The nilpotent upper-shift endomorphism $N(x, y) = (y, 0)$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def intProdNilpotentEnd : Module.End ℤ (ℤ × ℤ) :=
  LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ

/-- Definitional unfolding of `intProdNilpotentEnd`. -/
theorem intProdNilpotentEnd_def :
    intProdNilpotentEnd = LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ := rfl

/-- Evaluation of `intProdNilpotentEnd` on $(x, y) \in \mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =] theorem intProdNilpotentEnd_apply (p : ℤ × ℤ) :
    intProdNilpotentEnd p = (p.2, 0) := rfl

/-- The lower-shift endomorphism $T(x, y) = (0, x)$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def intProdTransposeEnd : Module.End ℤ (ℤ × ℤ) :=
  LinearMap.inr ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ

/-- Definitional unfolding of `intProdTransposeEnd`. -/
theorem intProdTransposeEnd_def :
    intProdTransposeEnd = LinearMap.inr ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ := rfl

/-- Evaluation of `intProdTransposeEnd` on $(x, y) \in \mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =] theorem intProdTransposeEnd_apply (p : ℤ × ℤ) :
    intProdTransposeEnd p = (0, p.1) := rfl

/-- `intProdNilpotentEnd` is non-zero. -/
theorem intProdNilpotentEnd_ne_zero : intProdNilpotentEnd ≠ 0 := by
  intro h; have h01 := congrArg (fun f : Module.End ℤ (ℤ × ℤ) ↦ (f (0, 1)).1) h; simp at h01

/-- `intProdNilpotentEnd` has square zero. -/
@[simp] theorem intProdNilpotentEnd_sq : intProdNilpotentEnd ^ 2 = 0 := by ext <;> simp [sq]

/-- $0$ is a Drazin inverse of `intProdNilpotentEnd` of index $2$. -/
theorem isDrazinInverseOf_intProdNilpotentEnd_zero :
    IsDrazinInverseOf intProdNilpotentEnd 0 2 :=
  IsDrazinInverseOf.zero_of_pow_eq_zero intProdNilpotentEnd_sq

/-- `intProdNilpotentEnd` is Drazin invertible in
$\mathrm{End}_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z})$. -/
theorem isDrazinInvertible_intProdNilpotentEnd : IsDrazinInvertible intProdNilpotentEnd :=
  ⟨0, 2, isDrazinInverseOf_intProdNilpotentEnd_zero⟩

/-- The canonical Drazin inverse of `intProdNilpotentEnd` is $0$. -/
theorem drazinInverse_intProdNilpotentEnd : drazinInverse intProdNilpotentEnd = 0 :=
  isDrazinInverseOf_intProdNilpotentEnd_zero.eq_drazinInverse.symm

/-- `intProdNilpotentEnd` is not group invertible in
$\mathrm{End}_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z})$. -/
theorem not_isGroupInvertible_intProdNilpotentEnd : ¬ IsGroupInvertible intProdNilpotentEnd := by
  intro h; rcases (isGroupInvertible_iff_exists_sq_mul_and_mul_sq.mp h).1 with ⟨u, hu⟩
  rw [intProdNilpotentEnd_sq, zero_mul] at hu; exact intProdNilpotentEnd_ne_zero hu

/-- `intProdNilpotentEnd` has exact Drazin index $2$. -/
theorem drazinIndex_intProdNilpotentEnd : drazinIndex intProdNilpotentEnd = 2 := by
  refine le_antisymm isDrazinInverseOf_intProdNilpotentEnd_zero.drazinIndex_le ?_
  by_contra! hlt
  exact not_isGroupInvertible_intProdNilpotentEnd ⟨drazinInverse intProdNilpotentEnd,
    isDrazinInvertible_intProdNilpotentEnd.isDrazinInverseOf_drazinInverse.mono
      (Nat.lt_succ_iff.mp hlt)⟩

end ConcreteWitnesses
