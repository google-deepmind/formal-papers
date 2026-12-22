module

public import PaperLib.RingTheory.GeneralizedInverse.Drazin

/-!
# Non-Commuting Power Absorption, Cline's Formula, Split Factors, and Index-Power Equivalence

This module develops four algebraic extensions of `PaperLib.RingTheory.GeneralizedInverse.Drazin`
in monoids and monoids with zero:

1. **Non-commuting power absorption**: if $y$ is an index-$k$ Drazin inverse of $a$ and $x$
   satisfies $a^{k + 1} x = a^k$ (respectively $x a^{k + 1} = a^k$) without assuming $a x = x a$,
   then $y = a^k x^{k + 1}$ (respectively $y = x^{k + 1} a^k$).
2. **Cline's formula and the index gap**: if $y$ is an index-$k$ Drazin inverse of $b a$, then
   $a y^2 b$ is an index-$(k + 1)$ Drazin inverse of $a b$, yielding
   `isDrazinInvertible_mul_comm`, the unconditional monoid-with-zero formula
   $(a b)^d = a ((b a)^d)^2 b$ (`drazinInverse_mul_eq_mul_sq_mul`), and the index gap bound
   $|\mathrm{ind}(a b) - \mathrm{ind}(b a)| \le 1$ (`intAbs_drazinIndex_mul_sub_le_one`).
3. **Split-factor group-invertibility criterion (Cline's theorem)**: when $l f = 1$ and $g r = 1$
   in a monoid, $f g$ is group invertible if and only if $g f$ is a unit, with explicit group
   inverse $f (g f)^{-2} g$ whenever $g f$ is a unit (`drazinInverse_mul_eq_of_isUnit`).
4. **Index-power equivalence and sharp witnesses**: for Drazin-invertible $a$ and $m \ge 1$,
   $a^m$ is group invertible if and only if $\mathrm{ind}(a) \le m$; when moreover $a$ is not a
   unit, $\mathrm{ind}(a) = k$ is characterized as the least $k > 0$ for which $a^k$ is group
   invertible, with unit sharpness on $1 \in \mathbb{Z}$ and non-unit index-$2$ witness
   `intProdNilpotentEnd`.

## Main declarations

* `IsDrazinInverseOf.eq_pow_mul_pow_succ`, `IsDrazinInverseOf.eq_pow_succ_mul_pow`,
  `IsDrazinInvertible.drazinInverse_eq_pow_mul_pow_succ`,
  `IsDrazinInvertible.drazinInverse_eq_pow_succ_mul_pow`.
* `IsDrazinInverseOf.mul_swap`, `Monoid.isDrazinInvertible_mul_comm`,
  `IsDrazinInvertible.drazinInverse_mul`, `Monoid.drazinInverse_mul_eq_mul_sq_mul`,
  `Monoid.drazinIndex_mul_le_succ`, `Monoid.drazinIndex_mul_sub_le_one`,
  `Monoid.neg_one_le_drazinIndex_mul_sub`, `Monoid.intAbs_drazinIndex_mul_sub_le_one`.
* `Monoid.isUnit_mul_of_isGroupInvertible_mul_of_left_inv_of_right_inv`,
  `Monoid.isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv`,
  `Monoid.drazinInverse_mul_eq_of_isUnit`.
* `IsDrazinInvertible.isGroupInvertible_pow_iff`,
  `Monoid.isGroupInvertible_pow_iff_isDrazinInvertible_and_le`,
  `IsDrazinInvertible.drazinIndex_eq_iff_isGroupInvertible_pow`,
  `Monoid.one_isGroupInvertible_pow_one_and_drazinIndex_eq_zero`,
  `Module.End.intProdNilpotentEnd_drazinIndex_pow_witness`.

## References

* Cláudia M. Araújo, Faustino A. Maciala, Pedro Patrício, *On generalized inverses of matrices
  associated with certain graph classes*, arXiv:2510.23529 (2025) (source licensed under CC BY
  4.0).
-/

public section

section NonCommutingPowerMonoid

variable {A : Type*} [Monoid A]

/-- **Non-commuting right power absorption**: if $y$ is an index-$k$ Drazin inverse of $a$ in a
monoid $A$ and $a^{k + 1} x = a^k$ (without assuming $a x = x a$), then $y = a^k x^{k + 1}$. -/
theorem IsDrazinInverseOf.eq_pow_mul_pow_succ {a y x : A} {k : ℕ}
    (h : IsDrazinInverseOf a y k) (ha : a ^ (k + 1) * x = a ^ k) :
    y = a ^ k * x ^ (k + 1) := by
  have hstep : ∀ n : ℕ, a ^ k * x ^ (n + 1) = y * a ^ k * x ^ n := by
    intro n
    calc a ^ k * x ^ (n + 1)
        = (y * a ^ (k + 1)) * (x * x ^ n) := by
          rw [h.mul_pow_succ_eq_pow le_rfl, pow_succ' x n]
      _ = y * (a ^ (k + 1) * x) * x ^ n := by simp only [mul_assoc]
      _ = y * a ^ k * x ^ n := by rw [ha]
  have hind : ∀ n r : ℕ, y ^ r * (a ^ k * x ^ n) = y ^ (r + n) * a ^ k := by
    intro n
    induction n with
    | zero => intro r; simp
    | succ n ih =>
      intro r
      calc y ^ r * (a ^ k * x ^ (n + 1))
          = y ^ r * (y * a ^ k * x ^ n) := by rw [hstep n]
        _ = (y ^ r * y) * (a ^ k * x ^ n) := by simp only [mul_assoc]
        _ = y ^ (r + 1) * (a ^ k * x ^ n) := by rw [← pow_succ]
        _ = y ^ (r + 1 + n) * a ^ k := ih (r + 1)
        _ = y ^ (r + (n + 1)) * a ^ k := by rw [Nat.add_assoc r 1 n, Nat.add_comm 1 n]
  have hmain := hind (k + 1) 0
  rw [pow_zero, one_mul, zero_add] at hmain
  exact (eq_pow_succ_mul_pow_of_commute_of_mul_self h.1 h.2.1 k).trans hmain.symm

/-- **Non-commuting left power absorption**: if $y$ is an index-$k$ Drazin inverse of $a$ in a
monoid $A$ and $x a^{k + 1} = a^k$ (without assuming $a x = x a$), then $y = x^{k + 1} a^k$. -/
theorem IsDrazinInverseOf.eq_pow_succ_mul_pow {a y x : A} {k : ℕ}
    (h : IsDrazinInverseOf a y k) (ha : x * a ^ (k + 1) = a ^ k) :
    y = x ^ (k + 1) * a ^ k := by
  have hstep : ∀ n : ℕ, x ^ (n + 1) * a ^ k = x ^ n * a ^ k * y := by
    intro n
    calc x ^ (n + 1) * a ^ k
        = (x ^ n * x) * (a ^ (k + 1) * y) := by
          rw [pow_succ x n, h.pow_succ_mul_eq_pow le_rfl]
      _ = x ^ n * (x * a ^ (k + 1)) * y := by simp only [mul_assoc]
      _ = x ^ n * a ^ k * y := by rw [ha]
  have hind : ∀ n r : ℕ, (x ^ n * a ^ k) * y ^ r = a ^ k * y ^ (n + r) := by
    intro n
    induction n with
    | zero => intro r; simp
    | succ n ih =>
      intro r
      calc (x ^ (n + 1) * a ^ k) * y ^ r
          = (x ^ n * a ^ k * y) * y ^ r := by rw [hstep n]
        _ = (x ^ n * a ^ k) * (y * y ^ r) := by simp only [mul_assoc]
        _ = (x ^ n * a ^ k) * y ^ (r + 1) := by rw [← pow_succ']
        _ = a ^ k * y ^ (n + (r + 1)) := ih (r + 1)
        _ = a ^ k * y ^ (n + 1 + r) := by rw [Nat.add_assoc n 1 r, Nat.add_comm 1 r]
  have hmain := hind (k + 1) 0
  rw [pow_zero, mul_one, add_zero] at hmain
  exact (eq_pow_mul_pow_succ_of_commute_of_mul_self h.1 h.2.1 k).trans hmain.symm

end NonCommutingPowerMonoid

section NonCommutingPowerMonoidZero

variable {A : Type*} [Monoid A] [Zero A]

/-- If $a$ is Drazin invertible with $\mathrm{ind}(a) \le k$ and $a^{k + 1} x = a^k$ (without
assuming $a x = x a$), then $a^d = a^k x^{k + 1}$. -/
theorem IsDrazinInvertible.drazinInverse_eq_pow_mul_pow_succ {a x : A} {k : ℕ}
    (ha : IsDrazinInvertible a) (hk : drazinIndex a ≤ k) (hx : a ^ (k + 1) * x = a ^ k) :
    drazinInverse a = a ^ k * x ^ (k + 1) :=
  (ha.isDrazinInverseOf_drazinInverse.mono hk).eq_pow_mul_pow_succ hx

/-- If $a$ is Drazin invertible with $\mathrm{ind}(a) \le k$ and $x a^{k + 1} = a^k$ (without
assuming $a x = x a$), then $a^d = x^{k + 1} a^k$. -/
theorem IsDrazinInvertible.drazinInverse_eq_pow_succ_mul_pow {a x : A} {k : ℕ}
    (ha : IsDrazinInvertible a) (hk : drazinIndex a ≤ k) (hx : x * a ^ (k + 1) = a ^ k) :
    drazinInverse a = x ^ (k + 1) * a ^ k :=
  (ha.isDrazinInverseOf_drazinInverse.mono hk).eq_pow_succ_mul_pow hx

end NonCommutingPowerMonoidZero

section ClineMonoid

variable {R : Type*} [Monoid R]

private theorem pow_mul_eq_mul_pow (a b : R) (n : ℕ) : (a * b) ^ n * a = a * (b * a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (a * b) ^ (n + 1) * a = ((a * b) ^ n * a) * (b * a) := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = a * (b * a) ^ (n + 1) := by rw [ih, mul_assoc, ← pow_succ]

/-- **Cline's formula at the index-$k$ relation**: if $y$ is an index-$k$ Drazin inverse of $b a$
in a monoid $R$, then $a y^2 b$ is an index-$(k + 1)$ Drazin inverse of $a b$. -/
theorem IsDrazinInverseOf.mul_swap {a b y : R} {k : ℕ}
    (h : IsDrazinInverseOf (b * a) y k) :
    IsDrazinInverseOf (a * b) (a * y ^ 2 * b) (k + 1) := by
  have hleft : (a * b) * (a * y ^ 2 * b) = a * y * b := by
    calc (a * b) * (a * y ^ 2 * b) = a * (((b * a) * y) * y) * b := by
          rw [sq]; simp only [mul_assoc]
      _ = a * (y * (b * a) * y) * b := by rw [h.1.eq]
      _ = a * y * b := by rw [h.2.1]
  have hright : (a * y ^ 2 * b) * (a * b) = a * y * b := by
    calc (a * y ^ 2 * b) * (a * b) = a * (y * (y * (b * a))) * b := by
          rw [sq]; simp only [mul_assoc]
      _ = a * (y * ((b * a) * y)) * b := by rw [h.1.symm.eq]
      _ = a * (y * (b * a) * y) * b := by simp only [mul_assoc]
      _ = a * y * b := by rw [h.2.1]
  refine isDrazinInverseOf_iff.mpr ⟨hleft.trans hright.symm, ?_, ?_⟩
  · calc (a * y ^ 2 * b) * (a * b) * (a * y ^ 2 * b)
        = (a * y * b) * (a * y ^ 2 * b) := by rw [hright]
      _ = a * ((y * (b * a) * y) * y) * b := by rw [sq]; simp only [mul_assoc]
      _ = a * y ^ 2 * b := by rw [h.2.1, ← sq]
  · calc (a * b) ^ (k + 1) * (a * y ^ 2 * b) * (a * b)
        = ((a * b) ^ k * a * b) * (a * y * b) := by
          rw [mul_assoc, hright, pow_succ]; simp only [mul_assoc]
      _ = a * ((b * a) ^ (k + 1) * y) * b := by
          rw [pow_mul_eq_mul_pow, pow_succ]; simp only [mul_assoc]
      _ = a * (b * a) ^ k * b := by rw [h.pow_succ_mul_eq_pow le_rfl]
      _ = (a * b) ^ (k + 1) := by
          rw [← pow_mul_eq_mul_pow, pow_succ]; simp only [mul_assoc]

namespace Monoid

/-- In any monoid $R$, $a b$ is Drazin invertible if and only if $b a$ is Drazin invertible. -/
theorem isDrazinInvertible_mul_comm {a b : R} :
    IsDrazinInvertible (a * b) ↔ IsDrazinInvertible (b * a) :=
  ⟨fun ⟨y, k, hy⟩ ↦ ⟨b * y ^ 2 * a, k + 1, hy.mul_swap⟩,
    fun ⟨y, k, hy⟩ ↦ ⟨a * y ^ 2 * b, k + 1, hy.mul_swap⟩⟩

/-- **Cline's index bound**: if $b a$ is Drazin invertible in a monoid $R$, then
$\mathrm{ind}(a b) \le \mathrm{ind}(b a) + 1$. -/
theorem drazinIndex_mul_le_succ {a b : R} (h : IsDrazinInvertible (b * a)) :
    drazinIndex (a * b) ≤ drazinIndex (b * a) + 1 := by
  rcases h.exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
  exact hy.mul_swap.drazinIndex_le

/-- Upper signed index gap: if $a b$ is Drazin invertible in a monoid $R$, then
$\mathrm{ind}(a b) - \mathrm{ind}(b a) \le 1$ in $\mathbb{Z}$. -/
theorem drazinIndex_mul_sub_le_one {a b : R} (h : IsDrazinInvertible (a * b)) :
    (drazinIndex (a * b) : ℤ) - drazinIndex (b * a) ≤ 1 := by
  have hle := drazinIndex_mul_le_succ (isDrazinInvertible_mul_comm.mp h)
  omega

/-- Lower signed index gap: if $a b$ is Drazin invertible in a monoid $R$, then
$-1 \le \mathrm{ind}(a b) - \mathrm{ind}(b a)$ in $\mathbb{Z}$. -/
theorem neg_one_le_drazinIndex_mul_sub {a b : R} (h : IsDrazinInvertible (a * b)) :
    -1 ≤ (drazinIndex (a * b) : ℤ) - drazinIndex (b * a) := by
  have hle := drazinIndex_mul_le_succ h
  omega

/-- **Cline's index-gap inequality**: if $a b$ is Drazin invertible in a monoid $R$, then
$|\mathrm{ind}(a b) - \mathrm{ind}(b a)| \le 1$. -/
theorem intAbs_drazinIndex_mul_sub_le_one {a b : R} (h : IsDrazinInvertible (a * b)) :
    Int.natAbs ((drazinIndex (a * b) : ℤ) - drazinIndex (b * a)) ≤ 1 := by
  have h1 := drazinIndex_mul_sub_le_one h
  have h2 := neg_one_le_drazinIndex_mul_sub h
  omega

end Monoid

end ClineMonoid

section ClineMonoidZero

variable {R : Type*} [Monoid R] [Zero R]

/-- **Cline's formula** for Drazin-invertible products: if $b a$ is Drazin invertible in a
monoid $R$ equipped with $0$, then $(a b)^d = a ((b a)^d)^2 b$. -/
theorem IsDrazinInvertible.drazinInverse_mul {a b : R} (h : IsDrazinInvertible (b * a)) :
    drazinInverse (a * b) = a * drazinInverse (b * a) ^ 2 * b :=
  h.isDrazinInverseOf_drazinInverse.mul_swap.eq_drazinInverse.symm

end ClineMonoidZero

namespace Monoid

section ClineMonoidWithZero

variable {R : Type*} [MonoidWithZero R]

/-- **Unconditional Cline formula**: in any monoid with zero $R$ and for all $a, b \in R$,
$(a b)^d = a ((b a)^d)^2 b$. -/
theorem drazinInverse_mul_eq_mul_sq_mul (a b : R) :
    drazinInverse (a * b) = a * drazinInverse (b * a) ^ 2 * b := by
  by_cases h : IsDrazinInvertible (b * a)
  · exact h.drazinInverse_mul
  · have h' : ¬ IsDrazinInvertible (a * b) := mt isDrazinInvertible_mul_comm.mp h
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible h',
      drazinInverse_eq_zero_of_not_isDrazinInvertible h, sq, zero_mul, mul_zero, zero_mul]

end ClineMonoidWithZero

section SplitFactorMonoid

variable {R : Type*} [Monoid R]

/-- **Split-factor unit criterion (forward direction of Cline's theorem)**: in a monoid $R$, if
$l f = 1$, $g r = 1$, and $f g$ is group invertible, then $g f$ is a unit. -/
theorem isUnit_mul_of_isGroupInvertible_mul_of_left_inv_of_right_inv
    {f g l r : R} (hl : l * f = 1) (hr : g * r = 1) (h : IsGroupInvertible (f * g)) :
    IsUnit (g * f) := by
  rcases isGroupInvertible_iff.mp h with ⟨x, hx⟩
  have hx1 : (f * g) ^ 2 * x = f * g := by
    simpa only [pow_one] using hx.pow_succ_mul_eq_pow le_rfl
  have hx2 : x * (f * g) ^ 2 = f * g := by
    simpa only [pow_one] using hx.mul_pow_succ_eq_pow le_rfl
  have hright : (g * f) * (g * x * r) = 1 := by
    calc (g * f) * (g * x * r)
        = (l * f) * (g * f) * (g * x * r) := by rw [hl, one_mul]
      _ = l * ((f * g) ^ 2 * x) * r := by rw [sq]; simp only [mul_assoc]
      _ = (l * f) * (g * r) := by rw [hx1]; simp only [mul_assoc]
      _ = 1 := by rw [hl, hr, one_mul]
  have hleft : (l * x * f) * (g * f) = 1 := by
    calc (l * x * f) * (g * f)
        = (l * x * f) * (g * f) * (g * r) := by rw [hr, mul_one]
      _ = l * (x * (f * g) ^ 2) * r := by rw [sq]; simp only [mul_assoc]
      _ = (l * f) * (g * r) := by rw [hx2]; simp only [mul_assoc]
      _ = 1 := by rw [hl, hr, one_mul]
  have hinv : l * x * f = g * x * r := by
    calc l * x * f = (l * x * f) * ((g * f) * (g * x * r)) := by rw [hright, mul_one]
      _ = g * x * r := by rw [← mul_assoc, hleft, one_mul]
  exact ⟨⟨g * f, l * x * f, by rw [hinv, hright], hleft⟩, rfl⟩

/-- **Cline's split-factor group-invertibility theorem**: if $l f = 1$ and $g r = 1$ in a monoid
$R$, then $f g$ is group invertible if and only if $g f$ is a unit. -/
theorem isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv
    {f g l r : R} (hl : l * f = 1) (hr : g * r = 1) :
    IsGroupInvertible (f * g) ↔ IsUnit (g * f) := by
  refine ⟨isUnit_mul_of_isGroupInvertible_mul_of_left_inv_of_right_inv hl hr, fun ⟨u, hu⟩ ↦ ?_⟩
  exact ⟨f * (↑u⁻¹ : R) ^ 2 * g, (hu ▸ u.isDrazinInverseOf_inv).mul_swap⟩

end SplitFactorMonoid

section SplitFactorMonoidZero

variable {R : Type*} [Monoid R] [Zero R]

/-- **Explicit group inverse in Cline's theorem**: in a monoid $R$ equipped with $0$, whenever
$g f$ is a unit, $f g$ has Drazin (group) inverse $f ((g f)^{-1})^2 g$. -/
theorem drazinInverse_mul_eq_of_isUnit {f g : R} (h : IsUnit (g * f)) :
    drazinInverse (f * g) = f * (↑h.unit⁻¹ : R) ^ 2 * g := by
  have hu : IsDrazinInverseOf (g * f) (↑h.unit⁻¹ : R) 0 := by
    simpa only [IsUnit.unit_spec] using h.unit.isDrazinInverseOf_inv
  exact hu.mul_swap.eq_drazinInverse.symm

end SplitFactorMonoidZero

end Monoid

section IndexPowerEquivalence

variable {R : Type*} [Monoid R]

/-- For a Drazin-invertible element $a$ in a monoid $R$ and $m \ge 1$, $a^m$ is group invertible
if and only if $\mathrm{ind}(a) \le m$. -/
theorem IsDrazinInvertible.isGroupInvertible_pow_iff {a : R}
    (ha : IsDrazinInvertible a) {m : ℕ} (hm : 1 ≤ m) :
    IsGroupInvertible (a ^ m) ↔ drazinIndex a ≤ m := by
  rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
  refine ⟨fun hg ↦ ?_, fun hkm ↦ ?_⟩
  · rcases isGroupInvertible_iff.mp hg with ⟨y, hy⟩
    have hxy : x ^ m = y := (hx.pow m).unique hy
    refine IsDrazinInverseOf.drazinIndex_le ⟨hx.1, hx.2.1, ?_⟩
    calc a ^ m * x * a = a ^ m * (a * x) := by rw [mul_assoc, hx.1.symm.eq]
      _ = (a * x) * a ^ m := (((Commute.refl a).mul_right hx.1).pow_left m).eq
      _ = (a ^ m * x ^ m) * a ^ m := by
          rw [pow_mul_pow_eq_mul_of_commute_of_mul_self hx.1 hx.2.1 hm]
      _ = (a ^ m) ^ 1 * y * (a ^ m) := by rw [pow_one, hxy]
      _ = a ^ m := by simpa only [pow_one] using hy.2.2
  · have hx' := hx.mono hkm
    refine ⟨x ^ m, hx.1.pow_pow m m, (hx'.pow m).2.1, ?_⟩
    rw [pow_one, mul_assoc, (hx'.1.pow_pow m m).symm.eq, ← mul_assoc, ← pow_add,
      hx'.pow_add_mul_pow_eq m]

/-- In a monoid $R$, for every $m \ge 1$, $a^m$ is group invertible if and only if $a$ is Drazin
invertible with $\mathrm{ind}(a) \le m$. -/
theorem Monoid.isGroupInvertible_pow_iff_isDrazinInvertible_and_le {a : R} {m : ℕ} (hm : 1 ≤ m) :
    IsGroupInvertible (a ^ m) ↔ IsDrazinInvertible a ∧ drazinIndex a ≤ m := by
  refine ⟨fun hg ↦ ?_, fun ⟨ha, hle⟩ ↦ (ha.isGroupInvertible_pow_iff hm).mpr hle⟩
  have ha : IsDrazinInvertible a := hg.isDrazinInvertible.of_pow hm
  exact ⟨ha, (ha.isGroupInvertible_pow_iff hm).mp hg⟩

/-- **Index-power characterization for non-units**: if $a \in R$ is Drazin invertible and not a
unit, then $\mathrm{ind}(a) = k$ if and only if $k > 0$, $a^k$ is group invertible, and $a^i$ is
not group invertible for all $0 < i < k$. -/
theorem IsDrazinInvertible.drazinIndex_eq_iff_isGroupInvertible_pow {a : R}
    (ha : IsDrazinInvertible a) (hnu : ¬ IsUnit a) {k : ℕ} :
    drazinIndex a = k ↔
      0 < k ∧ IsGroupInvertible (a ^ k) ∧ ∀ i, 0 < i → i < k → ¬ IsGroupInvertible (a ^ i) := by
  have hpos : 1 ≤ drazinIndex a := ha.one_le_drazinIndex_iff_not_isUnit.mpr hnu
  refine ⟨?_, fun ⟨hkpos, hgk, hmin⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨hpos, (ha.isGroupInvertible_pow_iff hpos).mpr le_rfl, fun i hi hlt hgi ↦ ?_⟩
    have hle := (ha.isGroupInvertible_pow_iff hi).mp hgi
    omega
  · have hle : drazinIndex a ≤ k := (ha.isGroupInvertible_pow_iff hkpos).mp hgk
    refine le_antisymm hle ?_
    by_contra! hlt
    exact hmin (drazinIndex a) hpos hlt ((ha.isGroupInvertible_pow_iff hpos).mpr le_rfl)

end IndexPowerEquivalence

section Witnesses

/-- Sharpness witness for the non-unit hypothesis in the index-power characterization: every
power $(1 : \mathbb{Z})^m$ is group invertible (in particular for $m = 1$, with vacuously no
$0 < i < 1$), yet $\mathrm{ind}(1) = 0 \neq 1$. -/
theorem Monoid.one_isGroupInvertible_pow_one_and_drazinIndex_eq_zero :
    (∀ m : ℕ, IsGroupInvertible ((1 : ℤ) ^ m)) ∧
      drazinIndex (1 : ℤ) = 0 ∧ drazinIndex (1 : ℤ) ≠ 1 := by
  refine ⟨fun m ↦ ?_, drazinIndex_one, ?_⟩
  · rw [one_pow]; exact isGroupInvertible_one
  · rw [drazinIndex_one]; exact zero_ne_one

namespace Module.End

/-- On $\mathbb{Z} \times \mathbb{Z}$, `intProdNilpotentEnd` is not a unit. -/
theorem not_isUnit_intProdNilpotentEnd : ¬ IsUnit intProdNilpotentEnd := by
  intro hu
  have h0 := hu.drazinIndex_eq_zero
  rw [drazinIndex_intProdNilpotentEnd] at h0
  omega

/-- On $\mathbb{Z} \times \mathbb{Z}$, `intProdNilpotentEnd ^ 2` is group invertible. -/
theorem isGroupInvertible_intProdNilpotentEnd_sq :
    IsGroupInvertible (intProdNilpotentEnd ^ 2) := by
  rw [intProdNilpotentEnd_sq]; exact isGroupInvertible_zero

/-- On $\mathbb{Z} \times \mathbb{Z}$, `intProdNilpotentEnd ^ 1` is not group invertible. -/
theorem not_isGroupInvertible_intProdNilpotentEnd_pow_one :
    ¬ IsGroupInvertible (intProdNilpotentEnd ^ 1) := by
  rw [pow_one]; exact not_isGroupInvertible_intProdNilpotentEnd

/-- Positive non-unit index-$2$ witness for the index-power equivalence on
$\mathrm{End}_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z})$. -/
theorem intProdNilpotentEnd_drazinIndex_pow_witness :
    ¬ IsUnit intProdNilpotentEnd ∧ drazinIndex intProdNilpotentEnd = 2 ∧
      IsGroupInvertible (intProdNilpotentEnd ^ 2) ∧
      ¬ IsGroupInvertible (intProdNilpotentEnd ^ 1) :=
  ⟨not_isUnit_intProdNilpotentEnd, drazinIndex_intProdNilpotentEnd,
    isGroupInvertible_intProdNilpotentEnd_sq, not_isGroupInvertible_intProdNilpotentEnd_pow_one⟩

end Module.End

end Witnesses
