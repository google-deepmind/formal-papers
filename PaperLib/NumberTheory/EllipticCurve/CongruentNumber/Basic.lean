module

public import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
public import PaperLib.NumberTheory.Divisor.SquarefreeCore

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Congruent Numbers, Reduced Side Representations, and Euclid $(P, Q)$ Parametrization

Elementary and Diophantine foundations of the congruent number problem:

1. **Rational right triangles and square-free reduction**: `PaperLib.Rat.IsRightTriangleWithArea`
   and `PaperLib.Nat.IsCongruentNumber` formalize positive rational right triangles
   $\alpha^2 + \beta^2 = \gamma^2$ of area $\alpha \beta / 2 = A$, leg distinctness
   $\alpha \neq \beta$ from irrationality of $\sqrt{2}$, homogeneous scaling, and invariance under
   square factors (`PaperLib.Nat.isCongruentNumber_mul_sq_iff`,
   `PaperLib.Nat.isCongruentNumber_sqfreeCore_iff`).
2. **Reduced perpendicular side representations**: `PaperLib.Nat.IsCongruentSideRep` encodes
   reduced rational legs $(\alpha_1 / \alpha_2, \beta_1 / \beta_2)$ of area $N$. For arbitrary
   $N > 0$ we prove $\alpha_2 \mid \beta_1$, $\beta_2 \mid \alpha_1$, $\gcd(\alpha_2, \beta_2) = 1$,
   and the numerator height identity $\max(\alpha_1, \alpha_2, \beta_1, \beta_2) =
   \max(\alpha_1, \beta_1)$. When $N$ is square-free we establish $\gcd(\alpha_1, \beta_1) = 1$,
   opposite parity of $\alpha_1$ and $\beta_1$, and primitivity of
   $(\alpha_1 \beta_2, \alpha_2 \beta_1, C)$.
3. **Euclid $(P, Q)$ parametrization and square-free factor divisibility**:
   `PaperLib.Nat.IsCongruentPQ` and the explicit map `PaperLib.Nat.congruentPQToSide` construct the
   bijection `PaperLib.Nat.congruentOddSideEquivPQ` (and
   `PaperLib.Nat.congruentOrderedRatSidesEquivPQ` on ordered rational legs) for square-free
   $N > 0$, together with the general divisibility
   $P.\mathrm{sqfreeCore} \cdot Q.\mathrm{sqfreeCore} \mid N$ for arbitrary $N > 0$.
4. **Fermat's non-congruence of $1$ and Fermat–Viète doubling**: Fermat's quartic obstruction shows
   that $0$, $1$, and all squares $k^2$ are non-congruent; `PaperLib.Rat.vieteDoubleTriangle`
   preserves area, strictly increases the reduced hypotenuse denominator for square-free $N$, and
   yields infinitely many rational right triangles for every congruent number $N$.

## Main declarations

- `PaperLib.Rat.IsRightTriangleWithArea`, `PaperLib.Nat.IsCongruentNumber`,
  `PaperLib.Nat.isCongruentNumber_mul_sq_iff`, `PaperLib.Nat.isCongruentNumber_sqfreeCore_iff`.
- `PaperLib.Nat.IsCongruentSideRep`, `PaperLib.Nat.isCongruentSideRep_iff_rat`,
  `PaperLib.Rat.IsRightTriangleWithArea.isCongruentSideRep`,
  `PaperLib.Nat.isCongruentNumber_iff_exists_sideRep`,
  `PaperLib.Nat.IsCongruentSideRep.max_all_eq_max_num`,
  `PaperLib.Nat.IsCongruentSideRep.coprime_and_opposite_parity`,
  `PaperLib.Nat.IsCongruentSideRep.exists_isPosPrimitive`.
- `PaperLib.Nat.IsCongruentPQ`, `PaperLib.Nat.congruentPQToSide`, `PaperLib.Nat.congruentSideToPQ`,
  `PaperLib.Nat.IsCongruentPQ.isCongruentSideRep`, `PaperLib.Nat.congruentOddSideEquivPQ`,
  `PaperLib.Nat.congruentOrderedRatSidesEquivPQ`, `PaperLib.Nat.IsCongruentPQ.sqfreeCore_mul_dvd`,
  `PaperLib.Nat.IsCongruentPQ.exists_sqfree_mul_sq_dvd`.
- `PaperLib.Nat.not_isCongruentNumber_zero`, `PaperLib.Nat.not_isCongruentNumber_one`,
  `PaperLib.Nat.not_isCongruentNumber_sq`, `PaperLib.Rat.vieteDoubleTriangle`,
  `PaperLib.Rat.IsRightTriangleWithArea.vieteDouble`,
  `PaperLib.Rat.IsRightTriangleWithArea.den_lt_vieteDouble_den`,
  `PaperLib.Nat.infinite_rightTriangles_of_isCongruentNumber`,
  `PaperLib.Nat.isCongruentNumber_five`, `PaperLib.Nat.isCongruentNumber_six`.

## References

- Neal Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Graduate Texts in
  Mathematics 97, Springer, 1993, ISBN 978-1-4612-6942-7, DOI `10.1007/978-1-4612-0909-6`.
- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics 106,
  Springer, 1986, DOI `10.1007/978-1-4757-1920-8`.
- Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Graduate Texts in Mathematics 84, Springer, 1990, ISBN 0-387-97329-X,
  DOI `10.1007/978-1-4757-2103-4`.
- J. B. Tunnell, *A classical Diophantine problem and modular forms of weight $3/2$*,
  Inventiones Mathematicae 72 (1983), no. 2, 323–334, DOI `10.1007/bf01389327`.
* David Goldberg, *Triangle Sides for Congruent Numbers less than 10,000*, arXiv:2106.07373
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Part 1: Rational Right Triangles and Congruent Numbers -/

namespace Rat

/-- Predicate asserting that rational numbers $\alpha, \beta, \gamma$ form the positive legs and
hypotenuse of a right triangle $\alpha^2 + \beta^2 = \gamma^2$ of area $\alpha \beta / 2 = A$. -/
def IsRightTriangleWithArea (α β γ A : ℚ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < γ ∧ α ^ 2 + β ^ 2 = γ ^ 2 ∧ α * β / 2 = A

/-- Defining formula for `PaperLib.Rat.IsRightTriangleWithArea`. -/
theorem isRightTriangleWithArea_def (α β γ A : ℚ) :
    IsRightTriangleWithArea α β γ A =
      (0 < α ∧ 0 < β ∧ 0 < γ ∧ α ^ 2 + β ^ 2 = γ ^ 2 ∧ α * β / 2 = A) := by
  rfl

@[grind =]
theorem isRightTriangleWithArea_iff {α β γ A : ℚ} :
    IsRightTriangleWithArea α β γ A ↔
      0 < α ∧ 0 < β ∧ 0 < γ ∧ α ^ 2 + β ^ 2 = γ ^ 2 ∧ α * β / 2 = A :=
  Iff.rfl

section BasicTriangle

variable {α β γ A : ℚ}

/-- Positivity of the first leg in `PaperLib.Rat.IsRightTriangleWithArea`. -/
theorem IsRightTriangleWithArea.left_pos (h : IsRightTriangleWithArea α β γ A) : 0 < α := h.1

/-- Positivity of the second leg in `PaperLib.Rat.IsRightTriangleWithArea`. -/
theorem IsRightTriangleWithArea.right_pos (h : IsRightTriangleWithArea α β γ A) : 0 < β := h.2.1

/-- Positivity of the hypotenuse in `PaperLib.Rat.IsRightTriangleWithArea`. -/
theorem IsRightTriangleWithArea.hyp_pos (h : IsRightTriangleWithArea α β γ A) : 0 < γ := h.2.2.1

/-- Pythagorean relation $\alpha^2 + \beta^2 = \gamma^2$ in
`PaperLib.Rat.IsRightTriangleWithArea`. -/
theorem IsRightTriangleWithArea.sq_add_sq (h : IsRightTriangleWithArea α β γ A) :
    α ^ 2 + β ^ 2 = γ ^ 2 := h.2.2.2.1

/-- Area relation $\alpha \beta / 2 = A$ in `PaperLib.Rat.IsRightTriangleWithArea`. -/
theorem IsRightTriangleWithArea.area_eq (h : IsRightTriangleWithArea α β γ A) :
    α * β / 2 = A := h.2.2.2.2

/-- Swapping the two perpendicular legs preserves `PaperLib.Rat.IsRightTriangleWithArea`. -/
theorem IsRightTriangleWithArea.symm (h : IsRightTriangleWithArea α β γ A) :
    IsRightTriangleWithArea β α γ A :=
  ⟨h.right_pos, h.left_pos, h.hyp_pos, by linear_combination h.sq_add_sq,
    by rw [mul_comm]; exact h.area_eq⟩

/-- Leg-swap symmetry equivalence for `PaperLib.Rat.IsRightTriangleWithArea`. -/
theorem isRightTriangleWithArea_comm :
    IsRightTriangleWithArea α β γ A ↔ IsRightTriangleWithArea β α γ A :=
  ⟨IsRightTriangleWithArea.symm, IsRightTriangleWithArea.symm⟩

/-- Every rational right triangle has strictly positive area $0 < A$. -/
theorem IsRightTriangleWithArea.area_pos (h : IsRightTriangleWithArea α β γ A) : 0 < A := by
  rw [← h.area_eq]
  have := h.left_pos; have := h.right_pos; positivity

/-- The two perpendicular legs of a rational right triangle are distinct ($\alpha \neq \beta$). -/
theorem IsRightTriangleWithArea.legs_ne (h : IsRightTriangleWithArea α β γ A) : α ≠ β := by
  rintro rfl
  have hsq : 2 * α ^ 2 = γ ^ 2 := by linear_combination h.sq_add_sq
  have hrat : ((α.num * (γ.den : ℤ)) ^ 2 * 2 : ℚ) = ((γ.num * (α.den : ℤ)) ^ 2 : ℚ) := by
    have hα : (α.num : ℚ) = α * α.den := (Rat.mul_den_eq_num α).symm
    have hγ : (γ.num : ℚ) = γ * γ.den := (Rat.mul_den_eq_num γ).symm
    push_cast; rw [hα, hγ]
    linear_combination (α.den : ℚ) ^ 2 * (γ.den : ℚ) ^ 2 * hsq
  have hint : (α.num * (γ.den : ℤ)) ^ 2 * 2 = (γ.num * (α.den : ℤ)) ^ 2 := by exact_mod_cast hrat
  have hu_ne : α.num * (γ.den : ℤ) ≠ 0 :=
    mul_ne_zero (Rat.num_pos.mpr h.left_pos).ne' (Nat.cast_ne_zero.mpr γ.den_nz)
  exact Int.not_isSquare_two
    (Int.isSquare_of_mul_sq_left hu_ne ⟨γ.num * (α.den : ℤ), by linear_combination hint⟩)

/-- Scaling the sides of a rational right triangle by $k > 0$ scales its area by $k^2$. -/
theorem IsRightTriangleWithArea.scale {k : ℚ} (h : IsRightTriangleWithArea α β γ A) (hk : 0 < k) :
    IsRightTriangleWithArea (k * α) (k * β) (k * γ) (k ^ 2 * A) := by
  have := h.left_pos; have := h.right_pos; have := h.hyp_pos
  exact ⟨by positivity, by positivity, by positivity,
    by linear_combination k ^ 2 * h.sq_add_sq, by linear_combination k ^ 2 * h.area_eq⟩

end BasicTriangle

end Rat

namespace Nat

/-- A natural number $N$ is a congruent number if $N > 0$ and $N$ is the area of a right triangle
with positive rational sides. -/
def IsCongruentNumber (N : ℕ) : Prop :=
  0 < N ∧ ∃ α β γ : ℚ, Rat.IsRightTriangleWithArea α β γ (N : ℚ)

/-- Defining formula for `PaperLib.Nat.IsCongruentNumber`. -/
theorem isCongruentNumber_def (N : ℕ) :
    IsCongruentNumber N = (0 < N ∧ ∃ α β γ : ℚ, Rat.IsRightTriangleWithArea α β γ (N : ℚ)) := by
  rfl

@[grind =]
theorem isCongruentNumber_iff {N : ℕ} :
    IsCongruentNumber N ↔ 0 < N ∧ ∃ α β γ : ℚ, Rat.IsRightTriangleWithArea α β γ (N : ℚ) :=
  Iff.rfl

/-- Every congruent number is strictly positive. -/
theorem IsCongruentNumber.pos {N : ℕ} (h : IsCongruentNumber N) : 0 < N := h.1

/-- Multiplying $N$ by a positive square $k^2$ preserves `PaperLib.Nat.IsCongruentNumber`. -/
theorem isCongruentNumber_mul_sq_iff {N k : ℕ} (hk : 0 < k) :
    IsCongruentNumber (N * k ^ 2) ↔ IsCongruentNumber N := by
  have hk_rat : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  refine ⟨?_, ?_⟩
  · rintro ⟨hNk, α, β, γ, ht⟩
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hNk
    refine ⟨hN, (k : ℚ)⁻¹ * α, (k : ℚ)⁻¹ * β, (k : ℚ)⁻¹ * γ, ?_⟩
    convert ht.scale (inv_pos.mpr hk_rat) using 1
    push_cast; field_simp [hk_rat.ne']
  · rintro ⟨hN, α, β, γ, ht⟩
    refine ⟨Nat.mul_pos hN (pow_pos hk 2), (k : ℚ) * α, (k : ℚ) * β, (k : ℚ) * γ, ?_⟩
    convert ht.scale hk_rat using 1
    push_cast; ring

/-- Left-multiplied square-factor invariance for `PaperLib.Nat.IsCongruentNumber`. -/
theorem isCongruentNumber_sq_mul_iff {N k : ℕ} (hk : 0 < k) :
    IsCongruentNumber (k ^ 2 * N) ↔ IsCongruentNumber N := by
  rw [mul_comm, isCongruentNumber_mul_sq_iff hk]

/-- A positive integer $N$ is congruent if and only if its square-free core `N.sqfreeCore` is
congruent. -/
theorem isCongruentNumber_sqfreeCore_iff {N : ℕ} (hN : 0 < N) :
    IsCongruentNumber (PaperLib.Nat.sqfreeCore N) ↔ IsCongruentNumber N := by
  conv_rhs => rw [← PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore N]
  exact (isCongruentNumber_sq_mul_iff (PaperLib.Nat.sqfreeRoot_pos hN)).symm

end Nat

/-! ### Part 2: Reduced Side Representations and Denominator/Parity Arithmetic -/

private lemma nat_isSquare_of_rat_eq_sq {M : ℕ} {q : ℚ} (hq : (M : ℚ) = q ^ 2) : IsSquare M := by
  have hnum : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have hrat : ((M : ℤ) * (q.den : ℤ) ^ 2 : ℚ) = (q.num ^ 2 : ℚ) := by
    push_cast; rw [hnum, hq]; ring
  have hint : M * q.den ^ 2 = q.num.natAbs ^ 2 := by
    have hz : (M : ℤ) * (q.den : ℤ) ^ 2 = q.num ^ 2 := by exact_mod_cast hrat
    exact_mod_cast hz.trans (Int.natAbs_sq q.num).symm
  have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 * 1 := ⟨M, by linear_combination -hint⟩
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := q.reduced.symm.pow 2 2
  have hden1 : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left hdvd)
  rw [hden1, mul_one] at hint
  exact ⟨q.num.natAbs, by rw [hint, sq]⟩

private lemma rat_natAbs_div_den_of_pos {q : ℚ} (hq : 0 < q) :
    (q.num.natAbs : ℚ) / (q.den : ℚ) = q := by
  have hcast : ((q.num.natAbs : ℤ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
  rw [show (q.num.natAbs : ℚ) = ((q.num.natAbs : ℤ) : ℚ) by simp, hcast, Rat.num_div_den]

private lemma rat_num_den_of_coprime {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).num.natAbs = a ∧ ((a : ℚ) / (b : ℚ)).den = b := by
  have hq : (a : ℚ) / (b : ℚ) = ((a : ℤ) : ℚ) / (b : ℤ) := by simp
  have hb_int : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hcop_int : Int.gcd (a : ℤ) (b : ℤ) = 1 := hcop
  rw [hq]
  exact ⟨by rw [Rat.num_div_eq_of_coprime hb_int hcop_int, Int.natAbs_natCast],
    Int.ofNat.inj (Rat.den_div_eq_of_coprime hb_int hcop_int)⟩

namespace Nat

/-- Reduced positive integer numerator-denominator representation
$(\alpha_1 / \alpha_2, \beta_1 / \beta_2)$ of the perpendicular rational legs of a right triangle
of area $N$. -/
def IsCongruentSideRep (N α₁ α₂ β₁ β₂ : ℕ) : Prop :=
  0 < N ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧
    Nat.Coprime α₁ α₂ ∧ Nat.Coprime β₁ β₂ ∧
    α₁ * β₁ = 2 * N * α₂ * β₂ ∧ IsSquare ((α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2)

/-- Defining formula for `PaperLib.Nat.IsCongruentSideRep`. -/
theorem isCongruentSideRep_def (N α₁ α₂ β₁ β₂ : ℕ) :
    IsCongruentSideRep N α₁ α₂ β₁ β₂ =
      (0 < N ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧
        Nat.Coprime α₁ α₂ ∧ Nat.Coprime β₁ β₂ ∧
        α₁ * β₁ = 2 * N * α₂ * β₂ ∧ IsSquare ((α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2)) := by
  rfl

@[grind =]
theorem isCongruentSideRep_iff {N α₁ α₂ β₁ β₂ : ℕ} :
    IsCongruentSideRep N α₁ α₂ β₁ β₂ ↔
      0 < N ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧
        Nat.Coprime α₁ α₂ ∧ Nat.Coprime β₁ β₂ ∧
        α₁ * β₁ = 2 * N * α₂ * β₂ ∧ IsSquare ((α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2) :=
  Iff.rfl

section SideRepBasic

variable {N α₁ α₂ β₁ β₂ : ℕ}

/-- Positivity $0 < N$ from `PaperLib.Nat.IsCongruentSideRep`. -/
theorem IsCongruentSideRep.area_pos (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) : 0 < N := h.1

/-- Positivity $0 < \alpha_1$ from `PaperLib.Nat.IsCongruentSideRep`. -/
theorem IsCongruentSideRep.num_left_pos (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) : 0 < α₁ := h.2.1

/-- Positivity $0 < \alpha_2$ from `PaperLib.Nat.IsCongruentSideRep`. -/
theorem IsCongruentSideRep.den_left_pos (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) : 0 < α₂ := h.2.2.1

/-- Positivity $0 < \beta_1$ from `PaperLib.Nat.IsCongruentSideRep`. -/
theorem IsCongruentSideRep.num_right_pos (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) : 0 < β₁ :=
  h.2.2.2.1

/-- Positivity $0 < \beta_2$ from `PaperLib.Nat.IsCongruentSideRep`. -/
theorem IsCongruentSideRep.den_right_pos (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) : 0 < β₂ :=
  h.2.2.2.2.1

/-- Reduced-fraction coprimality $\gcd(\alpha_1, \alpha_2) = 1$. -/
theorem IsCongruentSideRep.coprime_left (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    Nat.Coprime α₁ α₂ := h.2.2.2.2.2.1

/-- Reduced-fraction coprimality $\gcd(\beta_1, \beta_2) = 1$. -/
theorem IsCongruentSideRep.coprime_right (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    Nat.Coprime β₁ β₂ := h.2.2.2.2.2.2.1

/-- Area product equation $\alpha_1 \beta_1 = 2 N \alpha_2 \beta_2$. -/
theorem IsCongruentSideRep.mul_num_eq (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    α₁ * β₁ = 2 * N * α₂ * β₂ := h.2.2.2.2.2.2.2.1

/-- Hypotenuse numerator square condition for `PaperLib.Nat.IsCongruentSideRep`. -/
theorem IsCongruentSideRep.isSquare_hyp (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    IsSquare ((α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2) := h.2.2.2.2.2.2.2.2

/-- Swapping $(\alpha_1, \alpha_2)$ and $(\beta_1, \beta_2)$ preserves
`PaperLib.Nat.IsCongruentSideRep`. -/
theorem IsCongruentSideRep.symm (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    IsCongruentSideRep N β₁ β₂ α₁ α₂ :=
  ⟨h.area_pos, h.num_right_pos, h.den_right_pos, h.num_left_pos, h.den_left_pos,
    h.coprime_right, h.coprime_left,
    by rw [mul_comm β₁ α₁, h.mul_num_eq]; ring,
    by rw [mul_comm β₁ α₂, mul_comm β₂ α₁, add_comm]; exact h.isSquare_hyp⟩

/-- Equivalence between `PaperLib.Nat.IsCongruentSideRep` and a rational right triangle of area $N$
with reduced leg fractions $\alpha_1 / \alpha_2$ and $\beta_1 / \beta_2$. -/
theorem isCongruentSideRep_iff_rat :
    IsCongruentSideRep N α₁ α₂ β₁ β₂ ↔
      0 < N ∧ Nat.Coprime α₁ α₂ ∧ Nat.Coprime β₁ β₂ ∧
        ∃ γ : ℚ, Rat.IsRightTriangleWithArea ((α₁ : ℚ) / α₂) ((β₁ : ℚ) / β₂) γ (N : ℚ) := by
  refine ⟨fun h ↦ ⟨h.area_pos, h.coprime_left, h.coprime_right, ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := h.isSquare_hyp
    have hsum_pos : 0 < (α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2 := by
      have := h.num_left_pos; have := h.den_right_pos; positivity
    have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hC; exact hsum_pos.ne' hC
    have hα₂ : (0 : ℚ) < (α₂ : ℚ) := Nat.cast_pos.mpr h.den_left_pos
    have hβ₂ : (0 : ℚ) < (β₂ : ℚ) := Nat.cast_pos.mpr h.den_right_pos
    have hα₁ : (0 : ℚ) < (α₁ : ℚ) := Nat.cast_pos.mpr h.num_left_pos
    have hβ₁ : (0 : ℚ) < (β₁ : ℚ) := Nat.cast_pos.mpr h.num_right_pos
    refine ⟨(C : ℚ) / ((α₂ : ℚ) * β₂), by positivity, by positivity, by positivity, ?_, ?_⟩
    · have hC' : ((α₁ : ℚ) * β₂) ^ 2 + ((α₂ : ℚ) * β₁) ^ 2 = (C : ℚ) ^ 2 := by
        have hnat : (α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2 = C ^ 2 := by rw [hC, sq]
        exact_mod_cast hnat
      field_simp [hα₂.ne', hβ₂.ne']
      linear_combination hC'
    · have hmul' : (α₁ : ℚ) * β₁ = 2 * (N : ℚ) * α₂ * β₂ := by exact_mod_cast h.mul_num_eq
      field_simp [hα₂.ne', hβ₂.ne']
      linear_combination hmul'
  · rintro ⟨hN, hcop1, hcop2, γ, ht⟩
    have hα_pos := ht.left_pos
    have hβ_pos := ht.right_pos
    have hα₁ : 0 < α₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hα_pos
    have hα₂ : 0 < α₂ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hα_pos
    have hβ₁ : 0 < β₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hβ_pos
    have hβ₂ : 0 < β₂ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hβ_pos
    have hα₂_ne : (α₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hα₂.ne'
    have hβ₂_ne : (β₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hβ₂.ne'
    have harea_rat : (α₁ : ℚ) * β₁ = 2 * (N : ℚ) * α₂ * β₂ := by
      have ha := ht.area_eq; field_simp [hα₂_ne, hβ₂_ne] at ha; linear_combination ha
    have harea_nat : α₁ * β₁ = 2 * N * α₂ * β₂ := by exact_mod_cast harea_rat
    have hpyth_rat : (((α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2 : ℕ) : ℚ) = (γ * (α₂ : ℚ) * β₂) ^ 2 := by
      have hp := ht.sq_add_sq; field_simp [hα₂_ne, hβ₂_ne] at hp; push_cast; linear_combination hp
    exact ⟨hN, hα₁, hα₂, hβ₁, hβ₂, hcop1, hcop2, harea_nat,
      nat_isSquare_of_rat_eq_sq hpyth_rat⟩

end SideRepBasic

end Nat

namespace Rat

/-- Any rational right triangle $(\alpha, \beta, \gamma)$ of positive integer area $N$ induces a
reduced side representation via the numerators and denominators of $\alpha$ and $\beta$. -/
theorem IsRightTriangleWithArea.isCongruentSideRep {N : ℕ} {α β γ : ℚ}
    (h : IsRightTriangleWithArea α β γ (N : ℚ)) :
    PaperLib.Nat.IsCongruentSideRep N α.num.natAbs α.den β.num.natAbs β.den := by
  rw [PaperLib.Nat.isCongruentSideRep_iff_rat]
  refine ⟨_root_.Nat.cast_pos.mp h.area_pos, α.reduced, β.reduced, γ, ?_⟩
  rwa [rat_natAbs_div_den_of_pos h.left_pos, rat_natAbs_div_den_of_pos h.right_pos]

end Rat

namespace Nat

/-- A natural number $N$ is congruent if and only if it admits a reduced side representation
`PaperLib.Nat.IsCongruentSideRep N α₁ α₂ β₁ β₂`. -/
theorem isCongruentNumber_iff_exists_sideRep {N : ℕ} :
    IsCongruentNumber N ↔ ∃ α₁ α₂ β₁ β₂ : ℕ, IsCongruentSideRep N α₁ α₂ β₁ β₂ := by
  refine ⟨fun ⟨_, α, β, γ, h⟩ ↦ ⟨α.num.natAbs, α.den, β.num.natAbs, β.den, h.isCongruentSideRep⟩,
    fun ⟨α₁, α₂, β₁, β₂, h⟩ ↦ ?_⟩
  obtain ⟨hN, _, _, γ, ht⟩ := isCongruentSideRep_iff_rat.mp h
  exact ⟨hN, (α₁ : ℚ) / α₂, (β₁ : ℚ) / β₂, γ, ht⟩

section SideRepArithmetic

variable {N α₁ α₂ β₁ β₂ : ℕ}

/-- In any reduced side representation, $\alpha_2$ divides $\beta_1$. -/
theorem IsCongruentSideRep.den_left_dvd_num_right (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    α₂ ∣ β₁ :=
  h.coprime_left.symm.dvd_of_dvd_mul_left ⟨2 * N * β₂, by linear_combination h.mul_num_eq⟩

/-- In any reduced side representation, $\beta_2$ divides $\alpha_1$. -/
theorem IsCongruentSideRep.den_right_dvd_num_left (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    β₂ ∣ α₁ := h.symm.den_left_dvd_num_right

/-- In any reduced side representation, $\alpha_2 \le \beta_1$. -/
theorem IsCongruentSideRep.den_left_le_num_right (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    α₂ ≤ β₁ := Nat.le_of_dvd h.num_right_pos h.den_left_dvd_num_right

/-- In any reduced side representation, $\beta_2 \le \alpha_1$. -/
theorem IsCongruentSideRep.den_right_le_num_left (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    β₂ ≤ α₁ := h.symm.den_left_le_num_right

/-- Reduced-leg height identity: $\max(\max(\alpha_1, \alpha_2), \max(\beta_1, \beta_2)) =
\max(\alpha_1, \beta_1)$. -/
theorem IsCongruentSideRep.max_all_eq_max_num (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    max (max α₁ α₂) (max β₁ β₂) = max α₁ β₁ := by
  have := h.den_left_le_num_right; have := h.den_right_le_num_left; omega

/-- The reduced denominators $\alpha_2$ and $\beta_2$ are always coprime, for arbitrary $N > 0$. -/
theorem IsCongruentSideRep.coprime_den (h : IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    Nat.Coprime α₂ β₂ :=
  h.coprime_right.coprime_dvd_left h.den_left_dvd_num_right

/-- When $N$ is square-free, $\alpha_1$ and $\beta_1$ have opposite parity. -/
theorem IsCongruentSideRep.even_iff_odd_of_squarefree (h : IsCongruentSideRep N α₁ α₂ β₁ β₂)
    (hN : Squarefree N) :
    Even α₁ ↔ Odd β₁ := by
  have hnot_both_odd : ¬ (Odd α₁ ∧ Odd β₁) := fun ⟨ha, hb⟩ ↦
    (Nat.not_odd_iff_even.mpr ⟨N * α₂ * β₂, by linear_combination h.mul_num_eq⟩) (ha.mul hb)
  have hnot_both_even : ¬ (Even α₁ ∧ Even β₁) := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
    have ha₁_eq : α₁ = 2 * a₁ := by omega
    have hb₁_eq : β₁ = 2 * b₁ := by omega
    have hα₂_odd : α₂ % 2 = 1 := by
      by_contra h0
      exact Nat.prime_two.not_dvd_one
        (h.coprime_left ▸ Nat.dvd_gcd ⟨a₁, ha₁_eq⟩ (Nat.dvd_of_mod_eq_zero (by omega)))
    have hβ₂_odd : β₂ % 2 = 1 := by
      by_contra h0
      exact Nat.prime_two.not_dvd_one
        (h.coprime_right ▸ Nat.dvd_gcd ⟨b₁, hb₁_eq⟩ (Nat.dvd_of_mod_eq_zero (by omega)))
    obtain ⟨C, hC⟩ := h.isSquare_hyp
    have hC_even : 2 ∣ C := by
      apply Nat.prime_two.dvd_of_dvd_pow (n := 2)
      refine ⟨2 * ((a₁ * β₂) ^ 2 + (α₂ * b₁) ^ 2), ?_⟩
      rw [sq, ← hC, ha₁_eq, hb₁_eq]; ring
    obtain ⟨c, rfl⟩ := hC_even
    have hpyth4 : (a₁ * β₂) ^ 2 + (α₂ * b₁) ^ 2 = c ^ 2 := by
      rw [ha₁_eq, hb₁_eq] at hC
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by linear_combination hC)
    have h2_ab : 2 ∣ a₁ * b₁ := by
      by_contra hnot2
      have ha₁_odd : a₁ % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one a₁ with h0 | h1
        · exact absurd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) b₁) hnot2
        · exact h1
      have hb₁_odd : b₁ % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one b₁ with h0 | h1
        · exact absurd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) a₁) hnot2
        · exact h1
      have hodd_sq : ∀ x : ℕ, x % 2 = 1 → x ^ 2 % 4 = 1 := fun x hx ↦ by
        obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
        rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega
      have hx1 : (a₁ * β₂) ^ 2 % 4 = 1 := hodd_sq _ (by rw [Nat.mul_mod, ha₁_odd, hβ₂_odd])
      have hx2 : (α₂ * b₁) ^ 2 % 4 = 1 := hodd_sq _ (by rw [Nat.mul_mod, hα₂_odd, hb₁_odd])
      have hm := congrArg (· % 4) hpyth4.symm
      have hc_cases : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
        · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hc0
          left; rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
        · right; exact hodd_sq c hc1
      omega
    obtain ⟨m, hm⟩ := h2_ab
    have h4_dvd : 4 ∣ (α₂ * β₂) * N := by
      refine ⟨m, ?_⟩
      have heq := h.mul_num_eq
      rw [ha₁_eq, hb₁_eq] at heq
      have hmul : 4 * (a₁ * b₁) = 2 * ((α₂ * β₂) * N) := by linear_combination heq
      rw [hm] at hmul
      omega
    have hcop_2 : Nat.Coprime 2 (α₂ * β₂) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ by omega).mul_right
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ by omega)
    have hcop_4 : Nat.Coprime 4 (α₂ * β₂) := by simpa using hcop_2.pow_left 2
    exact Nat.prime_two.not_isUnit (hN 2 (hcop_4.dvd_of_dvd_mul_left h4_dvd))
  rcases Nat.even_or_odd α₁ with ha | ha <;> rcases Nat.even_or_odd β₁ with hb | hb
  · exact absurd ⟨ha, hb⟩ hnot_both_even
  · exact ⟨fun _ ↦ hb, fun _ ↦ ha⟩
  · exact ⟨fun h' ↦ absurd h' (Nat.not_even_iff_odd.mpr ha),
      fun h' ↦ absurd h' (Nat.not_odd_iff_even.mpr hb)⟩
  · exact absurd ⟨ha, hb⟩ hnot_both_odd

/-- When $N$ is square-free, the reduced numerators $\alpha_1$ and $\beta_1$ are coprime. -/
theorem IsCongruentSideRep.coprime_num (h : IsCongruentSideRep N α₁ α₂ β₁ β₂)
    (hN : Squarefree N) :
    Nat.Coprime α₁ β₁ := by
  by_contra hnot
  obtain ⟨p, hp, hpα₁, hpβ₁⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hpβ₁))
      ((h.even_iff_odd_of_squarefree hN).mp (even_iff_two_dvd.mpr hpα₁))
  have hcop_p2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd ↦
    hp_ne_two ((Nat.le_of_dvd (by decide) hd).antisymm hp.two_le)
  have hcop_pα₂ : Nat.Coprime p α₂ :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.not_dvd_one (h.coprime_left ▸ Nat.dvd_gcd hpα₁ hd)
  have hcop_pβ₂ : Nat.Coprime p β₂ :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.not_dvd_one (h.coprime_right ▸ Nat.dvd_gcd hpβ₁ hd)
  have hcop_base := (hcop_p2.mul_right hcop_pα₂).mul_right hcop_pβ₂
  have hdvd_prod : p * p ∣ (2 * α₂ * β₂) * N := by
    rw [show (2 * α₂ * β₂) * N = 2 * N * α₂ * β₂ by ring, ← h.mul_num_eq]
    exact mul_dvd_mul hpα₁ hpβ₁
  exact hp.not_isUnit (hN p ((hcop_base.mul_left hcop_base).dvd_of_dvd_mul_left hdvd_prod))

/-- Combined numerator-coprimality, denominator-coprimality, and opposite-parity theorem for a
square-free congruent number $N$. -/
theorem IsCongruentSideRep.coprime_and_opposite_parity (h : IsCongruentSideRep N α₁ α₂ β₁ β₂)
    (hN : Squarefree N) :
    Nat.Coprime α₁ β₁ ∧ Nat.Coprime α₂ β₂ ∧ (Even α₁ ↔ Odd β₁) :=
  ⟨h.coprime_num hN, h.coprime_den, h.even_iff_odd_of_squarefree hN⟩

/-- When $N$ is square-free, $(\alpha_1 \beta_2, \alpha_2 \beta_1, C)$ forms a positive primitive
Pythagorean triple. -/
theorem IsCongruentSideRep.exists_isPosPrimitive (h : IsCongruentSideRep N α₁ α₂ β₁ β₂)
    (hN : Squarefree N) :
    ∃ C : ℕ, 0 < C ∧ (α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2 = C ^ 2 ∧
      PythagoreanTriple.IsPosPrimitive (α₁ * β₂ : ℤ) (α₂ * β₁ : ℤ) (C : ℤ) := by
  obtain ⟨C, hC⟩ := h.isSquare_hyp
  have hC_sq : (α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2 = C ^ 2 := by rw [hC, sq]
  have hsum_pos : 0 < (α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2 := by
    have := h.num_left_pos; have := h.den_right_pos; positivity
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hC_sq; exact hsum_pos.ne' hC_sq
  have hcop_AB : Nat.Coprime (α₁ * β₂) (α₂ * β₁) :=
    (h.coprime_left.mul_right (h.coprime_num hN)).mul_left
      (h.coprime_den.symm.mul_right h.coprime_right.symm)
  refine ⟨C, hC_pos, hC_sq, PythagoreanTriple.isPosPrimitive_iff.mpr ?_⟩
  refine ⟨?_, mul_pos (Int.natCast_pos.mpr h.num_left_pos) (Int.natCast_pos.mpr h.den_right_pos),
    mul_pos (Int.natCast_pos.mpr h.den_left_pos) (Int.natCast_pos.mpr h.num_right_pos),
    Int.natCast_pos.mpr hC_pos, ?_⟩
  · change (α₁ * β₂ : ℤ) * (α₁ * β₂ : ℤ) + (α₂ * β₁ : ℤ) * (α₂ * β₁ : ℤ) = (C : ℤ) * (C : ℤ)
    have hcast : ((α₁ * β₂ : ℕ) : ℤ) ^ 2 + ((α₂ * β₁ : ℕ) : ℤ) ^ 2 = (C : ℤ) ^ 2 := by
      exact_mod_cast hC_sq
    push_cast at hcast; linear_combination hcast
  · have hgcd : Int.gcd ((α₁ * β₂ : ℕ) : ℤ) ((α₂ * β₁ : ℕ) : ℤ) = 1 := hcop_AB
    simpa only [Nat.cast_mul] using hgcd

end SideRepArithmetic

/-! ### Part 3: Euclid $(P, Q)$ Parametrization and Square-Free Factor Divisibility -/

/-- Euclid parameter predicate for a congruent number $N$: coprime integers $P > Q > 0$ of opposite
parity such that $P Q (P^2 - Q^2) = N D^2$ for some positive integer $D$. -/
def IsCongruentPQ (N P Q : ℕ) : Prop :=
  0 < N ∧ 0 < Q ∧ Q < P ∧ Nat.Coprime P Q ∧ (Even P ↔ Odd Q) ∧
    ∃ D : ℕ, 0 < D ∧ P * Q * (P ^ 2 - Q ^ 2) = N * D ^ 2

/-- Defining formula for `PaperLib.Nat.IsCongruentPQ`. -/
theorem isCongruentPQ_def (N P Q : ℕ) :
    IsCongruentPQ N P Q =
      (0 < N ∧ 0 < Q ∧ Q < P ∧ Nat.Coprime P Q ∧ (Even P ↔ Odd Q) ∧
        ∃ D : ℕ, 0 < D ∧ P * Q * (P ^ 2 - Q ^ 2) = N * D ^ 2) := by
  rfl

@[grind =]
theorem isCongruentPQ_iff {N P Q : ℕ} :
    IsCongruentPQ N P Q ↔
      0 < N ∧ 0 < Q ∧ Q < P ∧ Nat.Coprime P Q ∧ (Even P ↔ Odd Q) ∧
        ∃ D : ℕ, 0 < D ∧ P * Q * (P ^ 2 - Q ^ 2) = N * D ^ 2 :=
  Iff.rfl

/-- Explicit computable map recovering the reduced perpendicular side representation
$(\alpha_1, \alpha_2, \beta_1, \beta_2)$ with odd $\alpha_1$ from Euclid parameters $(P, Q)$. -/
def congruentPQToSide (N P Q : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let A := P ^ 2 - Q ^ 2
  let B := 2 * P * Q
  let D := Nat.sqrt (A * B / (2 * N))
  let d₁ := Nat.gcd A D
  let d₂ := Nat.gcd B D
  (A / d₁, D / d₁, B / d₂, D / d₂)

/-- Defining formula for `PaperLib.Nat.congruentPQToSide`. -/
theorem congruentPQToSide_def (N P Q : ℕ) :
    congruentPQToSide N P Q =
      let A := P ^ 2 - Q ^ 2
      let B := 2 * P * Q
      let D := Nat.sqrt (A * B / (2 * N))
      let d₁ := Nat.gcd A D
      let d₂ := Nat.gcd B D
      (A / d₁, D / d₁, B / d₂, D / d₂) := by
  rfl

/-- Explicit computable map recovering Euclid parameters $(P, Q)$ from a reduced side
representation $(\alpha_1, \alpha_2, \beta_1, \beta_2)$ with odd $\alpha_1$. -/
def congruentSideToPQ (α₁ α₂ β₁ β₂ : ℕ) : ℕ × ℕ :=
  let A := α₁ * β₂
  let B := α₂ * β₁
  let C := Nat.sqrt (A ^ 2 + B ^ 2)
  (Nat.sqrt ((C + A) / 2), Nat.sqrt ((C - A) / 2))

/-- Defining formula for `PaperLib.Nat.congruentSideToPQ`. -/
theorem congruentSideToPQ_def (α₁ α₂ β₁ β₂ : ℕ) :
    congruentSideToPQ α₁ α₂ β₁ β₂ =
      let A := α₁ * β₂
      let B := α₂ * β₁
      let C := Nat.sqrt (A ^ 2 + B ^ 2)
      (Nat.sqrt ((C + A) / 2), Nat.sqrt ((C - A) / 2)) := by
  rfl

private lemma gcd_mul_gcd_eq_of_coprime_of_dvd {A B D : ℕ} (hcop : Nat.Coprime A B)
    (hdvd : D ∣ A * B) :
    Nat.gcd A D * Nat.gcd B D = D := by
  set d₁ := Nat.gcd A D
  set d₂ := Nat.gcd B D
  have hcop_d : Nat.Coprime d₁ d₂ :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left A D)).coprime_dvd_right (Nat.gcd_dvd_left B D)
  have hle : d₁ * d₂ ∣ D :=
    hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right A D) (Nat.gcd_dvd_right B D)
  have hge : D ∣ d₁ * d₂ := by
    have h1 : D ∣ d₁ * B := by
      rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd hdvd (dvd_mul_right D B)
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h1 (dvd_mul_left D d₁)
  exact Nat.dvd_antisymm hle hge

private lemma coprime_div_gcd_of_pos {a b : ℕ} (hg : 0 < Nat.gcd a b) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_of_mul_eq_mul_right hg
  rw [← Nat.gcd_mul_right, one_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
    Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]

/-- Every valid Euclid parameter pair `IsCongruentPQ N P Q` maps under `congruentPQToSide N P Q`
to a reduced side representation with odd $\alpha_1$ recovering $A = P^2 - Q^2$, $B = 2 P Q$, and
$(\alpha_2 \beta_2)^2 N = P Q (P^2 - Q^2)$. -/
theorem IsCongruentPQ.isCongruentSideRep {N P Q : ℕ} (hpq : IsCongruentPQ N P Q) :
    let s := congruentPQToSide N P Q
    IsCongruentSideRep N s.1 s.2.1 s.2.2.1 s.2.2.2 ∧
      Odd s.1 ∧
      s.1 * s.2.2.2 = P ^ 2 - Q ^ 2 ∧
      s.2.1 * s.2.2.1 = 2 * P * Q ∧
      (s.2.1 * s.2.2.2) ^ 2 * N = P * Q * (P ^ 2 - Q ^ 2) := by
  obtain ⟨hN, hQ, hQP, hcop, hpar, D₀, hD₀_pos, hPQ_eq⟩ := hpq
  have hP : 0 < P := lt_trans hQ hQP
  set A := P ^ 2 - Q ^ 2
  set B := 2 * P * Q
  have hQ2_lt : Q ^ 2 < P ^ 2 := Nat.pow_lt_pow_left hQP two_ne_zero
  have hA_pos : 0 < A := Nat.sub_pos_of_lt hQ2_lt
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos two_pos hP) hQ
  have hAB_eq : A * B = 2 * N * D₀ ^ 2 := by
    calc A * B = 2 * (P * Q * (P ^ 2 - Q ^ 2)) := by ring
      _ = 2 * (N * D₀ ^ 2) := by rw [hPQ_eq]
      _ = 2 * N * D₀ ^ 2 := by ring
  set D := Nat.sqrt (A * B / (2 * N))
  have hD_eq : D = D₀ := by
    change Nat.sqrt (A * B / (2 * N)) = D₀
    rw [hAB_eq, Nat.mul_div_right _ (by positivity), Nat.sqrt_eq']
  have hpar_int : ((P : ℤ) + (Q : ℤ)) % 2 = 1 := by
    rcases Nat.even_or_odd P with ⟨p', hp'⟩ | ⟨p', hp'⟩
    · obtain ⟨q', hq'⟩ := hpar.mp ⟨p', hp'⟩; omega
    · rcases Nat.even_or_odd Q with ⟨q', hq'⟩ | hQo
      · omega
      · exact absurd (hpar.mpr hQo) (Nat.not_even_iff_odd.mpr ⟨p', hp'⟩)
  have hprim : PythagoreanTriple.IsPosPrimitive ((P : ℤ) ^ 2 - (Q : ℤ) ^ 2)
      (2 * (P : ℤ) * (Q : ℤ)) ((P : ℤ) ^ 2 + (Q : ℤ) ^ 2) :=
    PythagoreanTriple.isPosPrimitive_euclid_odd_left (Int.natCast_pos.mpr hQ)
      (Int.ofNat_lt.mpr hQP) hcop hpar_int
  have hA_cast : (A : ℤ) = (P : ℤ) ^ 2 - (Q : ℤ) ^ 2 := by
    change ((P ^ 2 - Q ^ 2 : ℕ) : ℤ) = (P : ℤ) ^ 2 - (Q : ℤ) ^ 2
    rw [Int.ofNat_sub hQ2_lt.le]; push_cast; rfl
  have hB_cast : (B : ℤ) = 2 * (P : ℤ) * (Q : ℤ) := by push_cast [B]; ring
  have hcop_AB : Nat.Coprime A B := by
    have hg := hprim.gcd_legs; rwa [← hA_cast, ← hB_cast] at hg
  have hD_dvd : D ∣ A * B := ⟨2 * N * D, by rw [hD_eq, hAB_eq]; ring⟩
  set d₁ := Nat.gcd A D
  set d₂ := Nat.gcd B D
  have hd₁d₂ : d₁ * d₂ = D := gcd_mul_gcd_eq_of_coprime_of_dvd hcop_AB hD_dvd
  have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd₁d₂; omega
  have hd₂_pos : 0 < d₂ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd₁d₂; omega
  have hα₂_eq : D / d₁ = d₂ := by rw [← hd₁d₂, Nat.mul_div_right d₂ hd₁_pos]
  have hβ₂_eq : D / d₂ = d₁ := by rw [← hd₁d₂, Nat.mul_div_left d₁ hd₂_pos]
  have hα₁_mul : A / d₁ * d₁ = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A D)
  have hβ₁_mul : B / d₂ * d₂ = B := Nat.div_mul_cancel (Nat.gcd_dvd_left B D)
  have hα₁_pos : 0 < A / d₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hα₁_mul; omega
  have hβ₁_pos : 0 < B / d₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hβ₁_mul; omega
  have hA_odd : Odd A := by
    have hadd_A : A + Q ^ 2 = P ^ 2 := Nat.sub_add_cancel hQ2_lt.le
    rcases Nat.even_or_odd A with hAe | hAo
    · exfalso
      rcases Nat.even_or_odd P with hPe | hPo
      · have hQo : Odd Q := hpar.mp hPe
        have hP2_odd : Odd (P ^ 2) := hadd_A ▸ hAe.add_odd hQo.pow
        obtain ⟨k, rfl⟩ := hPe
        exact (Nat.not_odd_iff_even.mpr ⟨2 * k ^ 2, by ring⟩) hP2_odd
      · have hQe : Even Q := by
          rcases Nat.even_or_odd Q with hQe | hQo
          · exact hQe
          · exact absurd (hpar.mpr hQo) (Nat.not_even_iff_odd.mpr hPo)
        obtain ⟨k, rfl⟩ := hQe
        have hP2_even : Even (P ^ 2) := hadd_A ▸ hAe.add ⟨2 * k ^ 2, by ring⟩
        exact (Nat.not_even_iff_odd.mpr hPo.pow) hP2_even
    · exact hAo
  have hα₁_odd : Odd (A / d₁) := (Nat.odd_mul.mp (hα₁_mul.symm ▸ hA_odd)).1
  have hprod_num : A / d₁ * (B / d₂) = 2 * N * (D / d₁) * (D / d₂) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hd₁_pos hd₂_pos)
    calc A / d₁ * (B / d₂) * (d₁ * d₂)
        = (A / d₁ * d₁) * (B / d₂ * d₂) := by ring
      _ = A * B := by rw [hα₁_mul, hβ₁_mul]
      _ = 2 * N * D ^ 2 := by rw [hD_eq, hAB_eq]
      _ = 2 * N * d₂ * d₁ * (d₁ * d₂) := by rw [← hd₁d₂]; ring
      _ = 2 * N * (D / d₁) * (D / d₂) * (d₁ * d₂) := by rw [hα₂_eq, hβ₂_eq]
  have hsq_hyp : IsSquare ((A / d₁ * (D / d₂)) ^ 2 + (D / d₁ * (B / d₂)) ^ 2) := by
    rw [hβ₂_eq, hα₂_eq, hα₁_mul, mul_comm d₂, hβ₁_mul]
    refine ⟨P ^ 2 + Q ^ 2, ?_⟩
    have hz : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 = ((P ^ 2 + Q ^ 2 : ℕ) : ℤ) ^ 2 := by
      rw [hA_cast, hB_cast]; push_cast; ring
    have hn : A ^ 2 + B ^ 2 = (P ^ 2 + Q ^ 2) ^ 2 := by exact_mod_cast hz
    rw [hn, sq]
  dsimp only [congruentPQToSide]
  refine ⟨⟨hN, hα₁_pos, hα₂_eq ▸ hd₂_pos, hβ₁_pos, hβ₂_eq ▸ hd₁_pos,
    coprime_div_gcd_of_pos hd₁_pos, coprime_div_gcd_of_pos hd₂_pos, hprod_num, hsq_hyp⟩,
    hα₁_odd, ?_, ?_, ?_⟩
  · rw [hβ₂_eq, hα₁_mul]
  · rw [hα₂_eq, mul_comm d₂, hβ₁_mul]
  · rw [hα₂_eq, hβ₂_eq, mul_comm d₂ d₁, hd₁d₂, hD_eq, mul_comm (D₀ ^ 2) N, ← hPQ_eq]

/-- Any valid Euclid parameter pair `IsCongruentPQ N P Q` witnesses that $N$ is a congruent
number. -/
theorem IsCongruentPQ.isCongruentNumber {N P Q : ℕ} (hpq : IsCongruentPQ N P Q) :
    IsCongruentNumber N :=
  isCongruentNumber_iff_exists_sideRep.mpr ⟨_, _, _, _, hpq.isCongruentSideRep.1⟩

private lemma sideToPQ_spec_of_squarefree {N α₁ α₂ β₁ β₂ : ℕ} (hN : Squarefree N)
    (hs : IsCongruentSideRep N α₁ α₂ β₁ β₂) (hodd : Odd α₁) :
    let pq := congruentSideToPQ α₁ α₂ β₁ β₂
    IsCongruentPQ N pq.1 pq.2 ∧
      pq.1 ^ 2 - pq.2 ^ 2 = α₁ * β₂ ∧
      2 * pq.1 * pq.2 = α₂ * β₁ := by
  have heven_β₁ : Even β₁ := by
    rcases Nat.even_or_odd β₁ with hb | hb
    · exact hb
    · exact absurd ((hs.even_iff_odd_of_squarefree hN).mpr hb) (Nat.not_even_iff_odd.mpr hodd)
  have hodd_β₂ : Odd β₂ := by
    rcases Nat.even_or_odd β₂ with hb₂ | hb₂
    · exact absurd (Nat.dvd_gcd (even_iff_two_dvd.mp heven_β₁) (even_iff_two_dvd.mp hb₂))
        (by rw [hs.coprime_right.gcd_eq_one]; decide)
    · exact hb₂
  have hodd_A : ((α₁ : ℤ) * (β₂ : ℤ)) % 2 = 1 := by
    have hA : (α₁ * β₂) % 2 = 1 := Nat.odd_iff.mp (hodd.mul hodd_β₂)
    have hcast : ((α₁ * β₂ : ℕ) : ℤ) % 2 = 1 := by omega
    simpa only [Nat.cast_mul] using hcast
  obtain ⟨C, _, hC_sq, hprim⟩ := hs.exists_isPosPrimitive hN
  obtain ⟨m, n, hn_pos, hnm, hcop_mn, hpar_mn, hA_eq, hB_eq, hC_eq⟩ :=
    hprim.exists_euclid_of_odd_left hodd_A
  have hm_pos : 0 < m := lt_trans hn_pos hnm
  set P := m.toNat
  set Q := n.toNat
  have hm_cast : (P : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
  have hn_cast : (Q : ℤ) = n := Int.toNat_of_nonneg hn_pos.le
  have hQ_pos : 0 < Q := by omega
  have hQP : Q < P := by omega
  have hQ2_le : Q ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hQP.le 2
  have hA_nat : P ^ 2 - Q ^ 2 = α₁ * β₂ := by
    have hz : ((P ^ 2 - Q ^ 2 : ℕ) : ℤ) = ((α₁ * β₂ : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hQ2_le]; push_cast; rw [hm_cast, hn_cast, ← hA_eq]
    exact_mod_cast hz
  have hB_nat : 2 * P * Q = α₂ * β₁ := by
    have hz : ((2 * P * Q : ℕ) : ℤ) = ((α₂ * β₁ : ℕ) : ℤ) := by
      push_cast; rw [hm_cast, hn_cast, ← hB_eq]
    exact_mod_cast hz
  have hC_nat : P ^ 2 + Q ^ 2 = C := by
    have hz : ((P ^ 2 + Q ^ 2 : ℕ) : ℤ) = (C : ℤ) := by
      push_cast; rw [hm_cast, hn_cast, hC_eq]
    exact_mod_cast hz
  have hsqrt_C : Nat.sqrt ((α₁ * β₂) ^ 2 + (α₂ * β₁) ^ 2) = P ^ 2 + Q ^ 2 := by
    rw [hC_sq, Nat.sqrt_eq', hC_nat]
  have hP_eval : (congruentSideToPQ α₁ α₂ β₁ β₂).1 = P := by
    dsimp only [congruentSideToPQ]
    rw [hsqrt_C, ← hA_nat,
      show (P ^ 2 + Q ^ 2 + (P ^ 2 - Q ^ 2)) / 2 = P ^ 2 by omega, Nat.sqrt_eq']
  have hQ_eval : (congruentSideToPQ α₁ α₂ β₁ β₂).2 = Q := by
    dsimp only [congruentSideToPQ]
    rw [hsqrt_C, ← hA_nat,
      show (P ^ 2 + Q ^ 2 - (P ^ 2 - Q ^ 2)) / 2 = Q ^ 2 by omega, Nat.sqrt_eq']
  have hcop_PQ : Nat.Coprime P Q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rwa [← Int.gcd_natCast_natCast, hm_cast, hn_cast]
  have hpar_PQ : Even P ↔ Odd Q := by
    have hsum : (P + Q) % 2 = 1 := by omega
    rcases Nat.even_or_odd P with hPe | hPo <;> rcases Nat.even_or_odd Q with hQe | hQo
    · obtain ⟨a, ha⟩ := hPe; obtain ⟨b, hb⟩ := hQe; omega
    · exact ⟨fun _ ↦ hQo, fun _ ↦ hPe⟩
    · exact ⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hPo),
        fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hQe)⟩
    · obtain ⟨a, ha⟩ := hPo; obtain ⟨b, hb⟩ := hQo; omega
  have hD_eq : P * Q * (P ^ 2 - Q ^ 2) = N * (α₂ * β₂) ^ 2 := by
    have h2 : 2 * (P * Q * (P ^ 2 - Q ^ 2)) = 2 * (N * (α₂ * β₂) ^ 2) := by
      calc 2 * (P * Q * (P ^ 2 - Q ^ 2))
          = (2 * P * Q) * (P ^ 2 - Q ^ 2) := by ring
        _ = (α₂ * β₁) * (α₁ * β₂) := by rw [hB_nat, hA_nat]
        _ = (α₁ * β₁) * (α₂ * β₂) := by ring
        _ = (2 * N * α₂ * β₂) * (α₂ * β₂) := by rw [hs.mul_num_eq]
        _ = 2 * (N * (α₂ * β₂) ^ 2) := by ring
    omega
  dsimp only
  rw [hP_eval, hQ_eval]
  exact ⟨⟨hs.area_pos, hQ_pos, hQP, hcop_PQ, hpar_PQ,
    α₂ * β₂, Nat.mul_pos hs.den_left_pos hs.den_right_pos, hD_eq⟩, hA_nat, hB_nat⟩

/-- Explicit bijection for square-free $N > 0$ between reduced side representations
$(\alpha_1, \alpha_2, \beta_1, \beta_2)$ with odd $\alpha_1$ and Euclid parameter pairs $(P, Q)$
satisfying `PaperLib.Nat.IsCongruentPQ N P Q`. -/
def congruentOddSideEquivPQ {N : ℕ} (hN : Squarefree N) (hpos : 0 < N) :
    { s : ℕ × ℕ × ℕ × ℕ // IsCongruentSideRep N s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ Odd s.1 } ≃
      { pq : ℕ × ℕ // IsCongruentPQ N pq.1 pq.2 } where
  toFun s :=
    ⟨congruentSideToPQ s.val.1 s.val.2.1 s.val.2.2.1 s.val.2.2.2,
      (sideToPQ_spec_of_squarefree hN s.property.1 s.property.2).1⟩
  invFun pq :=
    ⟨congruentPQToSide N pq.val.1 pq.val.2,
      pq.property.isCongruentSideRep.1, pq.property.isCongruentSideRep.2.1⟩
  left_inv := by
    rintro ⟨⟨α₁, α₂, β₁, β₂⟩, hs, hodd⟩
    obtain ⟨_, hA, hB⟩ := sideToPQ_spec_of_squarefree hN hs hodd
    apply Subtype.ext
    dsimp only [congruentPQToSide]
    rw [hA, hB]
    have hD : Nat.sqrt (α₁ * β₂ * (α₂ * β₁) / (2 * N)) = α₂ * β₂ := by
      have hmul : α₁ * β₂ * (α₂ * β₁) = 2 * N * (α₂ * β₂) ^ 2 := by
        calc α₁ * β₂ * (α₂ * β₁) = (α₁ * β₁) * (α₂ * β₂) := by ring
          _ = (2 * N * α₂ * β₂) * (α₂ * β₂) := by rw [hs.mul_num_eq]
          _ = 2 * N * (α₂ * β₂) ^ 2 := by ring
      rw [hmul, Nat.mul_div_right _ (by positivity), Nat.sqrt_eq']
    rw [hD]
    have hd₁ : Nat.gcd (α₁ * β₂) (α₂ * β₂) = β₂ := by
      rw [Nat.gcd_mul_right, hs.coprime_left.gcd_eq_one, one_mul]
    have hd₂ : Nat.gcd (α₂ * β₁) (α₂ * β₂) = α₂ := by
      rw [Nat.gcd_mul_left, hs.coprime_right.gcd_eq_one, mul_one]
    rw [hd₁, hd₂, Nat.mul_div_cancel _ hs.den_right_pos, Nat.mul_div_cancel _ hs.den_right_pos,
      Nat.mul_div_cancel_left _ hs.den_left_pos, Nat.mul_div_cancel_left _ hs.den_left_pos]
  right_inv := by
    rintro ⟨⟨P, Q⟩, hpq⟩
    have hrep := hpq.isCongruentSideRep
    have hQ2_le : Q ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hpq.2.2.1.le 2
    apply Subtype.ext
    dsimp only [congruentSideToPQ]
    rw [hrep.2.2.1, hrep.2.2.2.1]
    have hsq : (P ^ 2 - Q ^ 2) ^ 2 + (2 * P * Q) ^ 2 = (P ^ 2 + Q ^ 2) ^ 2 := by
      have hz : (((P ^ 2 - Q ^ 2) ^ 2 + (2 * P * Q) ^ 2 : ℕ) : ℤ) =
          (((P ^ 2 + Q ^ 2) ^ 2 : ℕ) : ℤ) := by
        push_cast [Int.ofNat_sub hQ2_le]; ring
      exact_mod_cast hz
    rw [hsq, Nat.sqrt_eq']
    ext <;> dsimp only
    · rw [show (P ^ 2 + Q ^ 2 + (P ^ 2 - Q ^ 2)) / 2 = P ^ 2 by omega, Nat.sqrt_eq']
    · rw [show (P ^ 2 + Q ^ 2 - (P ^ 2 - Q ^ 2)) / 2 = Q ^ 2 by omega, Nat.sqrt_eq']

@[simp]
theorem congruentOddSideEquivPQ_apply {N : ℕ} (hN : Squarefree N) (hpos : 0 < N)
    (s : { s : ℕ × ℕ × ℕ × ℕ // IsCongruentSideRep N s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ Odd s.1 }) :
    ((congruentOddSideEquivPQ hN hpos s : { pq : ℕ × ℕ // IsCongruentPQ N pq.1 pq.2 }) : ℕ × ℕ) =
      congruentSideToPQ s.val.1 s.val.2.1 s.val.2.2.1 s.val.2.2.2 := by
  rfl

@[simp]
theorem congruentOddSideEquivPQ_symm_apply {N : ℕ} (hN : Squarefree N) (hpos : 0 < N)
    (pq : { pq : ℕ × ℕ // IsCongruentPQ N pq.1 pq.2 }) :
    (((congruentOddSideEquivPQ hN hpos).symm pq :
        { s : ℕ × ℕ × ℕ × ℕ // IsCongruentSideRep N s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ Odd s.1 }) :
      ℕ × ℕ × ℕ × ℕ) = congruentPQToSide N pq.val.1 pq.val.2 := by
  rfl

/-- Forward Euclid characterization of `PaperLib.Nat.congruentOddSideEquivPQ`: $(P, Q)$ satisfies
$P^2 - Q^2 = \alpha_1 \beta_2$ and $2 P Q = \alpha_2 \beta_1$. -/
theorem congruentOddSideEquivPQ_spec {N : ℕ} (hN : Squarefree N) (hpos : 0 < N)
    (s : { s : ℕ × ℕ × ℕ × ℕ // IsCongruentSideRep N s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ Odd s.1 }) :
    (congruentOddSideEquivPQ hN hpos s).val.1 ^ 2 -
        (congruentOddSideEquivPQ hN hpos s).val.2 ^ 2 = s.val.1 * s.val.2.2.2 ∧
      2 * (congruentOddSideEquivPQ hN hpos s).val.1 *
        (congruentOddSideEquivPQ hN hpos s).val.2 = s.val.2.1 * s.val.2.2.1 := by
  have h := sideToPQ_spec_of_squarefree hN s.property.1 s.property.2
  exact ⟨h.2.1, h.2.2⟩

private def orderedRatSidesEquivOddSide {N : ℕ} (hN : Squarefree N) :
    { ab : ℚ × ℚ // ab.1 < ab.2 ∧ ∃ γ : ℚ, Rat.IsRightTriangleWithArea ab.1 ab.2 γ (N : ℚ) } ≃
      { s : ℕ × ℕ × ℕ × ℕ // IsCongruentSideRep N s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ Odd s.1 } where
  toFun ab :=
    if hpar : ab.val.1.num.natAbs % 2 = 1 then
      ⟨(ab.val.1.num.natAbs, ab.val.1.den, ab.val.2.num.natAbs, ab.val.2.den),
        let ⟨_, ht⟩ := ab.property.2
        ⟨ht.isCongruentSideRep, Nat.odd_iff.mpr hpar⟩⟩
    else
      ⟨(ab.val.2.num.natAbs, ab.val.2.den, ab.val.1.num.natAbs, ab.val.1.den),
        let ⟨_, ht⟩ := ab.property.2
        have hs := ht.isCongruentSideRep
        ⟨hs.symm, (hs.even_iff_odd_of_squarefree hN).mp (Nat.even_iff.mpr (by omega))⟩⟩
  invFun s :=
    let u : ℚ := (s.val.1 : ℚ) / s.val.2.1
    let v : ℚ := (s.val.2.2.1 : ℚ) / s.val.2.2.2
    if huv : u < v then
      ⟨(u, v), huv, (isCongruentSideRep_iff_rat.mp s.property.1).2.2.2⟩
    else
      ⟨(v, u),
        let ⟨γ, ht⟩ := (isCongruentSideRep_iff_rat.mp s.property.1).2.2.2
        ⟨lt_of_le_of_ne (not_lt.mp huv) ht.legs_ne.symm, γ, ht.symm⟩⟩
  left_inv := by
    rintro ⟨⟨α, β⟩, hlt, γ, ht⟩
    have hlt' : α < β := hlt
    have hα_eq : (α.num.natAbs : ℚ) / α.den = α := rat_natAbs_div_den_of_pos ht.left_pos
    have hβ_eq : (β.num.natAbs : ℚ) / β.den = β := rat_natAbs_div_den_of_pos ht.right_pos
    apply Subtype.ext
    dsimp only
    split_ifs with hpar h1 h2
    · exact Prod.ext hα_eq hβ_eq
    · exfalso; dsimp only at h1; rw [hα_eq, hβ_eq] at h1; exact h1 hlt'
    · exfalso; dsimp only at h2; rw [hβ_eq, hα_eq] at h2; linarith
    · exact Prod.ext hα_eq hβ_eq
  right_inv := by
    rintro ⟨⟨α₁, α₂, β₁, β₂⟩, hs, hodd⟩
    obtain ⟨hu_num, hu_den⟩ := rat_num_den_of_coprime hs.den_left_pos hs.coprime_left
    obtain ⟨hv_num, hv_den⟩ := rat_num_den_of_coprime hs.den_right_pos hs.coprime_right
    have hodd_mod : α₁ % 2 = 1 := Nat.odd_iff.mp hodd
    have heven_β₁ : β₁ % 2 = 0 := by
      rcases Nat.even_or_odd β₁ with hb | hb
      · exact Nat.even_iff.mp hb
      · exact absurd ((hs.even_iff_odd_of_squarefree hN).mpr hb) (Nat.not_even_iff_odd.mpr hodd)
    apply Subtype.ext
    dsimp only
    split_ifs with huv h1 h2
    · simp only [hu_num, hu_den, hv_num, hv_den]
    · exfalso; dsimp only at hu_num h1; rw [hu_num] at h1; exact h1 hodd_mod
    · exfalso; dsimp only at hv_num h2; rw [hv_num] at h2; omega
    · simp only [hu_num, hu_den, hv_num, hv_den]

/-- Equivalence for square-free $N > 0$ between ordered rational leg pairs $(\alpha, \beta)$
($\alpha < \beta$) of right triangles of area $N$ and Euclid parameter pairs $(P, Q)$ satisfying
`PaperLib.Nat.IsCongruentPQ N P Q`. -/
def congruentOrderedRatSidesEquivPQ {N : ℕ} (hN : Squarefree N) (hpos : 0 < N) :
    { ab : ℚ × ℚ // ab.1 < ab.2 ∧ ∃ γ : ℚ, Rat.IsRightTriangleWithArea ab.1 ab.2 γ (N : ℚ) } ≃
      { pq : ℕ × ℕ // IsCongruentPQ N pq.1 pq.2 } :=
  (orderedRatSidesEquivOddSide hN).trans (congruentOddSideEquivPQ hN hpos)

@[simp]
theorem congruentOrderedRatSidesEquivPQ_apply {N : ℕ} (hN : Squarefree N) (hpos : 0 < N)
    (ab : { ab : ℚ × ℚ //
      ab.1 < ab.2 ∧ ∃ γ : ℚ, Rat.IsRightTriangleWithArea ab.1 ab.2 γ (N : ℚ) }) :
    ((congruentOrderedRatSidesEquivPQ hN hpos ab :
        { pq : ℕ × ℕ // IsCongruentPQ N pq.1 pq.2 }) : ℕ × ℕ) =
      if ab.val.1.num.natAbs % 2 = 1 then
        congruentSideToPQ ab.val.1.num.natAbs ab.val.1.den ab.val.2.num.natAbs ab.val.2.den
      else
        congruentSideToPQ ab.val.2.num.natAbs ab.val.2.den ab.val.1.num.natAbs ab.val.1.den := by
  simp only [congruentOrderedRatSidesEquivPQ, Equiv.trans_apply, congruentOddSideEquivPQ_apply,
    orderedRatSidesEquivOddSide, Equiv.coe_fn_mk]
  split_ifs <;> rfl

@[simp]
theorem congruentOrderedRatSidesEquivPQ_symm_apply {N : ℕ} (hN : Squarefree N) (hpos : 0 < N)
    (pq : { pq : ℕ × ℕ // IsCongruentPQ N pq.1 pq.2 }) :
    (((congruentOrderedRatSidesEquivPQ hN hpos).symm pq :
        { ab : ℚ × ℚ //
          ab.1 < ab.2 ∧ ∃ γ : ℚ, Rat.IsRightTriangleWithArea ab.1 ab.2 γ (N : ℚ) }) : ℚ × ℚ) =
      let s := congruentPQToSide N pq.val.1 pq.val.2
      (min ((s.1 : ℚ) / s.2.1) ((s.2.2.1 : ℚ) / s.2.2.2),
        max ((s.1 : ℚ) / s.2.1) ((s.2.2.1 : ℚ) / s.2.2.2)) := by
  simp only [congruentOrderedRatSidesEquivPQ, Equiv.symm_trans_apply, orderedRatSidesEquivOddSide,
    Equiv.coe_fn_symm_mk, congruentOddSideEquivPQ_symm_apply]
  split_ifs with hlt
  · exact Prod.ext (min_eq_left hlt.le).symm (max_eq_right hlt.le).symm
  · exact Prod.ext (min_eq_right (not_lt.mp hlt)).symm (max_eq_left (not_lt.mp hlt)).symm

/-- For square-free $N$, $N$ is a congruent number if and only if there exist Euclid parameters
$(P, Q)$ satisfying `PaperLib.Nat.IsCongruentPQ N P Q`. -/
theorem isCongruentNumber_iff_exists_pq {N : ℕ} (hN : Squarefree N) :
    IsCongruentNumber N ↔ ∃ P Q : ℕ, IsCongruentPQ N P Q := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hpq⟩ ↦ hpq.isCongruentNumber⟩
  obtain ⟨α₁, α₂, β₁, β₂, hs⟩ := isCongruentNumber_iff_exists_sideRep.mp h
  rcases Nat.even_or_odd α₁ with ha | ha
  · have hb : Odd β₁ := (hs.even_iff_odd_of_squarefree hN).mp ha
    let pq := congruentOddSideEquivPQ hN h.pos ⟨(β₁, β₂, α₁, α₂), hs.symm, hb⟩
    exact ⟨pq.val.1, pq.val.2, pq.property⟩
  · let pq := congruentOddSideEquivPQ hN h.pos ⟨(α₁, α₂, β₁, β₂), hs, ha⟩
    exact ⟨pq.val.1, pq.val.2, pq.property⟩

private lemma sqfreeCore_dvd_of_coprime_mul_eq_mul_sq {X Y N D : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hN : 0 < N) (hD : 0 < D)
    (hcop : Nat.Coprime X Y) (heq : X * Y = N * D ^ 2) :
    PaperLib.Nat.sqfreeCore X ∣ N := by
  have hcore_sq := PaperLib.Nat.squarefree_sqfreeCore X
  have hfac_X := PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore X
  have hroot_pos := PaperLib.Nat.sqfreeRoot_pos hX
  rw [← Nat.factorization_le_iff_dvd hcore_sq.ne_zero hN.ne']
  intro p
  have hle1 : (PaperLib.Nat.sqfreeCore X).factorization p ≤ 1 :=
    hcore_sq.natFactorization_le_one p
  rcases Nat.eq_zero_or_pos ((PaperLib.Nat.sqfreeCore X).factorization p) with h0 | hpos_p
  · omega
  · have hp1 : (PaperLib.Nat.sqfreeCore X).factorization p = 1 := by omega
    have hp_prime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpos_p.ne')
    have hp_core : p ∣ PaperLib.Nat.sqfreeCore X :=
      (hp_prime.dvd_iff_one_le_factorization hcore_sq.ne_zero).mpr hp1.ge
    have hp_X : p ∣ X :=
      dvd_trans hp_core ⟨PaperLib.Nat.sqfreeRoot X ^ 2, by linear_combination -hfac_X⟩
    have hp_not_Y : ¬ (p ∣ Y) := fun hpY ↦
      hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_X hpY)
    have hY_fac : Y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_not_Y
    have hX_fac : X.factorization p = 2 * (PaperLib.Nat.sqfreeRoot X).factorization p + 1 := by
      conv_lhs => rw [← hfac_X]
      rw [Nat.factorization_mul (pow_ne_zero 2 hroot_pos.ne') hcore_sq.ne_zero,
        FunLike.coe_add, Pi.add_apply, Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, hp1]
    have hprod_fac := congrArg (fun m ↦ m.factorization p) heq
    rw [Nat.factorization_mul hX.ne' hY.ne',
      Nat.factorization_mul hN.ne' (pow_ne_zero 2 hD.ne'),
      FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
      Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hX_fac, hY_fac] at hprod_fac
    omega

/-- **Square-free factor divisibility for Euclid parameters**: for any $N > 0$ (not necessarily
square-free) and any $(P, Q)$ satisfying `PaperLib.Nat.IsCongruentPQ N P Q`, the square-free cores
of $P$ and $Q$ are coprime and their product divides $N$. -/
theorem IsCongruentPQ.sqfreeCore_mul_dvd {N P Q : ℕ} (hpq : IsCongruentPQ N P Q) :
    P = PaperLib.Nat.sqfreeCore P * PaperLib.Nat.sqfreeRoot P ^ 2 ∧
      Q = PaperLib.Nat.sqfreeCore Q * PaperLib.Nat.sqfreeRoot Q ^ 2 ∧
      Squarefree (PaperLib.Nat.sqfreeCore P) ∧
      Squarefree (PaperLib.Nat.sqfreeCore Q) ∧
      PaperLib.Nat.sqfreeCore P * PaperLib.Nat.sqfreeCore Q ∣ N := by
  obtain ⟨hN, hQ, hQP, hcop, _, D, hD, heq⟩ := hpq
  have hP : 0 < P := lt_trans hQ hQP
  have hQ2_lt : Q ^ 2 < P ^ 2 := Nat.pow_lt_pow_left hQP two_ne_zero
  have hsub_pos : 0 < P ^ 2 - Q ^ 2 := Nat.sub_pos_of_lt hQ2_lt
  have hadd : P ^ 2 - Q ^ 2 + Q ^ 2 = P ^ 2 := Nat.sub_add_cancel hQ2_lt.le
  have hcop_P_sub : Nat.Coprime P (P ^ 2 - Q ^ 2) := by
    by_contra hnot
    obtain ⟨p, hp, hpP, hpSub⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hpQ2 : p ∣ Q ^ 2 := by
      have hpP2 : p ∣ P ^ 2 := dvd_pow hpP two_ne_zero
      rwa [← hadd, Nat.dvd_add_right hpSub] at hpP2
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpP (hp.dvd_of_dvd_pow hpQ2))
  have hcop_Q_sub : Nat.Coprime Q (P ^ 2 - Q ^ 2) := by
    by_contra hnot
    obtain ⟨p, hp, hpQ, hpSub⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hpP2 : p ∣ P ^ 2 := hadd ▸ dvd_add hpSub (dvd_pow hpQ two_ne_zero)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpP2) hpQ)
  have hP_dvd : PaperLib.Nat.sqfreeCore P ∣ N :=
    sqfreeCore_dvd_of_coprime_mul_eq_mul_sq hP (Nat.mul_pos hQ hsub_pos) hN hD
      (hcop.mul_right hcop_P_sub) (by linear_combination heq)
  have hQ_dvd : PaperLib.Nat.sqfreeCore Q ∣ N :=
    sqfreeCore_dvd_of_coprime_mul_eq_mul_sq hQ (Nat.mul_pos hP hsub_pos) hN hD
      (hcop.symm.mul_right hcop_Q_sub) (by linear_combination heq)
  have hP_fac : P = PaperLib.Nat.sqfreeCore P * PaperLib.Nat.sqfreeRoot P ^ 2 := by
    rw [mul_comm, PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore]
  have hQ_fac : Q = PaperLib.Nat.sqfreeCore Q * PaperLib.Nat.sqfreeRoot Q ^ 2 := by
    rw [mul_comm, PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore]
  have hcop_cores : Nat.Coprime (PaperLib.Nat.sqfreeCore P) (PaperLib.Nat.sqfreeCore Q) :=
    (hcop.coprime_dvd_left ⟨PaperLib.Nat.sqfreeRoot P ^ 2, hP_fac⟩).coprime_dvd_right
      ⟨PaperLib.Nat.sqfreeRoot Q ^ 2, hQ_fac⟩
  exact ⟨hP_fac, hQ_fac, PaperLib.Nat.squarefree_sqfreeCore P,
    PaperLib.Nat.squarefree_sqfreeCore Q,
    hcop_cores.mul_dvd_of_dvd_of_dvd hP_dvd hQ_dvd⟩

/-- Existential decomposition of Euclid parameters $(P, Q)$ as $P = P_0 P_1^2$ and $Q = Q_0 Q_1^2$
with $P_0, Q_0$ square-free and $P_0 Q_0 \mid N$. -/
theorem IsCongruentPQ.exists_sqfree_mul_sq_dvd {N P Q : ℕ} (hpq : IsCongruentPQ N P Q) :
    ∃ P₀ P₁ Q₀ Q₁ : ℕ,
      Squarefree P₀ ∧ Squarefree Q₀ ∧ P = P₀ * P₁ ^ 2 ∧ Q = Q₀ * Q₁ ^ 2 ∧ P₀ * Q₀ ∣ N := by
  obtain ⟨hP, hQ, hsP, hsQ, hdvd⟩ := hpq.sqfreeCore_mul_dvd
  exact ⟨PaperLib.Nat.sqfreeCore P, PaperLib.Nat.sqfreeRoot P,
    PaperLib.Nat.sqfreeCore Q, PaperLib.Nat.sqfreeRoot Q, hsP, hsQ, hP, hQ, hdvd⟩

end Nat

/-! ### Part 4: Fermat's Non-Congruence of $1$, Fermat–Viète Doubling, and Infinitude -/

namespace Nat

/-- $0$ is not a congruent number. -/
theorem not_isCongruentNumber_zero : ¬ IsCongruentNumber 0 := fun h ↦
  Nat.lt_irrefl 0 h.pos

/-- **Fermat's theorem**: $1$ is not a congruent number. -/
theorem not_isCongruentNumber_one : ¬ IsCongruentNumber 1 := by
  intro h1
  obtain ⟨P, Q, hpq⟩ := (isCongruentNumber_iff_exists_pq squarefree_one).mp h1
  obtain ⟨hP_fac, hQ_fac, _, _, hdvd1⟩ := hpq.sqfreeCore_mul_dvd
  obtain ⟨_, hQ_pos, hQP, _, _, D, _, heq⟩ := hpq
  have hP_pos : 0 < P := lt_trans hQ_pos hQP
  have hcore_eq_one : PaperLib.Nat.sqfreeCore P * PaperLib.Nat.sqfreeCore Q = 1 :=
    Nat.eq_one_of_dvd_one hdvd1
  have hP0 : PaperLib.Nat.sqfreeCore P = 1 := Nat.eq_one_of_mul_eq_one_right hcore_eq_one
  have hQ0 : PaperLib.Nat.sqfreeCore Q = 1 := Nat.eq_one_of_mul_eq_one_left hcore_eq_one
  set p₁ := PaperLib.Nat.sqfreeRoot P
  set q₁ := PaperLib.Nat.sqfreeRoot Q
  have hP_sq : P = p₁ ^ 2 := by rw [hP_fac, hP0, one_mul]
  have hQ_sq : Q = q₁ ^ 2 := by rw [hQ_fac, hQ0, one_mul]
  have hp₁_pos : 0 < p₁ := PaperLib.Nat.sqfreeRoot_pos hP_pos
  have hq₁_pos : 0 < q₁ := PaperLib.Nat.sqfreeRoot_pos hQ_pos
  have hQ2_lt : Q ^ 2 < P ^ 2 := Nat.pow_lt_pow_left hQP two_ne_zero
  have hz_eq : ((p₁ : ℤ) * (q₁ : ℤ)) ^ 2 * ((p₁ : ℤ) ^ 4 - (q₁ : ℤ) ^ 4) = (D : ℤ) ^ 2 := by
    have hnat : P * Q * (P ^ 2 - Q ^ 2) = D ^ 2 := by simpa using heq
    have hc : ((P * Q * (P ^ 2 - Q ^ 2) : ℕ) : ℤ) = ((D ^ 2 : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Int.ofNat_sub hQ2_lt.le, hP_sq, hQ_sq] at hc
    push_cast at hc
    linear_combination hc
  have hpq_ne : (p₁ : ℤ) * (q₁ : ℤ) ≠ 0 :=
    mul_ne_zero (Int.natCast_pos.mpr hp₁_pos).ne' (Int.natCast_pos.mpr hq₁_pos).ne'
  have hsq_mul : IsSquare (((p₁ : ℤ) * (q₁ : ℤ)) ^ 2 * ((p₁ : ℤ) ^ 4 - (q₁ : ℤ) ^ 4)) :=
    ⟨(D : ℤ), by linear_combination hz_eq⟩
  obtain ⟨z, hz⟩ := Int.isSquare_of_mul_sq_left hpq_ne hsq_mul
  have hz_sq : (p₁ : ℤ) ^ 4 - (q₁ : ℤ) ^ 4 = z ^ 2 := by rw [hz, sq]
  have hz_ne : z ≠ 0 := by
    rintro rfl
    have hlt_nat : q₁ ^ 4 < p₁ ^ 4 := by
      calc q₁ ^ 4 = Q ^ 2 := by rw [hQ_sq]; ring
        _ < P ^ 2 := hQ2_lt
        _ = p₁ ^ 4 := by rw [hP_sq]; ring
    linarith [show (q₁ : ℤ) ^ 4 < (p₁ : ℤ) ^ 4 by exact_mod_cast hlt_nat]
  exact Int.not_pow_four_sub_pow_four_eq_sq
    (Int.natCast_pos.mpr hp₁_pos).ne' (Int.natCast_pos.mpr hq₁_pos).ne' hz_ne hz_sq

/-- No perfect square $k^2$ is a congruent number. -/
theorem not_isCongruentNumber_sq (k : ℕ) : ¬ IsCongruentNumber (k ^ 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [zero_pow two_ne_zero]
    exact not_isCongruentNumber_zero
  · rw [show k ^ 2 = 1 * k ^ 2 from (one_mul _).symm,
      isCongruentNumber_mul_sq_iff (Nat.pos_of_ne_zero hk)]
    exact not_isCongruentNumber_one

end Nat

namespace Rat

/-- Fermat–Viète doubling map sending a rational right triangle $(\alpha, \beta, \gamma)$ to a new
rational right triangle of the same area. -/
def vieteDoubleTriangle (α β γ : ℚ) : ℚ × ℚ × ℚ :=
  (|β ^ 2 - α ^ 2| / (2 * γ),
    2 * α * β * γ / |β ^ 2 - α ^ 2|,
    (γ ^ 4 + 4 * α ^ 2 * β ^ 2) / (2 * γ * |β ^ 2 - α ^ 2|))

/-- Defining formula for `PaperLib.Rat.vieteDoubleTriangle`. -/
theorem vieteDoubleTriangle_def (α β γ : ℚ) :
    vieteDoubleTriangle α β γ =
      (|β ^ 2 - α ^ 2| / (2 * γ),
        2 * α * β * γ / |β ^ 2 - α ^ 2|,
        (γ ^ 4 + 4 * α ^ 2 * β ^ 2) / (2 * γ * |β ^ 2 - α ^ 2|)) := by
  rfl

@[simp, grind =]
theorem vieteDoubleTriangle_fst (α β γ : ℚ) :
    (vieteDoubleTriangle α β γ).1 = |β ^ 2 - α ^ 2| / (2 * γ) := by
  rfl

@[simp, grind =]
theorem vieteDoubleTriangle_snd_fst (α β γ : ℚ) :
    (vieteDoubleTriangle α β γ).2.1 = 2 * α * β * γ / |β ^ 2 - α ^ 2| := by
  rfl

@[simp, grind =]
theorem vieteDoubleTriangle_snd_snd (α β γ : ℚ) :
    (vieteDoubleTriangle α β γ).2.2 =
      (γ ^ 4 + 4 * α ^ 2 * β ^ 2) / (2 * γ * |β ^ 2 - α ^ 2|) := by
  rfl

/-- Fermat–Viète doubling sends any rational right triangle $(\alpha, \beta, \gamma)$ of area $A$
to another rational right triangle of the same area $A$. -/
theorem IsRightTriangleWithArea.vieteDouble {α β γ A : ℚ}
    (h : IsRightTriangleWithArea α β γ A) :
    IsRightTriangleWithArea (vieteDoubleTriangle α β γ).1
      (vieteDoubleTriangle α β γ).2.1 (vieteDoubleTriangle α β γ).2.2 A := by
  have hα := h.left_pos; have hβ := h.right_pos; have hγ := h.hyp_pos
  have hdiff_ne : β ^ 2 - α ^ 2 ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (show (β - α) * (β + α) = 0 by linear_combination h0) with hsub | hadd
    · exact h.legs_ne (sub_eq_zero.mp hsub).symm
    · linarith
  have habs_pos : 0 < |β ^ 2 - α ^ 2| := abs_pos.mpr hdiff_ne
  rw [vieteDoubleTriangle_fst, vieteDoubleTriangle_snd_fst, vieteDoubleTriangle_snd_snd]
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_⟩
  · field_simp [hγ.ne', habs_pos.ne']
    rw [show |β ^ 2 - α ^ 2| ^ 4 = (|β ^ 2 - α ^ 2| ^ 2) ^ 2 by ring, sq_abs,
      show γ ^ 4 = (γ ^ 2) ^ 2 by ring, ← h.sq_add_sq]
    ring
  · field_simp [hγ.ne', habs_pos.ne']
    linear_combination 2 * h.area_eq

private lemma vieteDouble_hyp_coprime {A B C D : ℤ}
    (hprim : PythagoreanTriple.IsPosPrimitive A B C) (hD_dvd_AB : D ∣ A * B) :
    Int.gcd (C ^ 4 + 4 * A ^ 2 * B ^ 2) (2 * D * C * |B ^ 2 - A ^ 2|) = 1 := by
  set U : ℤ := C ^ 4 + 4 * A ^ 2 * B ^ 2
  set V : ℤ := 2 * D * C * |B ^ 2 - A ^ 2|
  by_contra hnot
  obtain ⟨p, hp, hpU_nat, hpV_nat⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hpU : (p : ℤ) ∣ U := Int.natCast_dvd.mpr hpU_nat
  have hpV : (p : ℤ) ∣ V := Int.natCast_dvd.mpr hpV_nat
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    have hC_odd := hprim.odd_hypotenuse
    have hC2 : C ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hC_odd]; decide
    have hC4 : C ^ 4 % 2 = 1 := by
      rw [show C ^ 4 = C ^ 2 * C ^ 2 by ring, Int.mul_emod, hC2]; decide
    have h4 : (4 * A ^ 2 * B ^ 2) % 2 = 0 := by
      rw [show 4 * A ^ 2 * B ^ 2 = 2 * (2 * A ^ 2 * B ^ 2) by ring, Int.mul_emod_right]
    have hU_mod : U % 2 = 1 := by dsimp [U]; rw [Int.add_emod, hC4, h4]; decide
    obtain ⟨k, hk⟩ := hpU; omega
  have hnot_p2 : ¬ ((p : ℤ) ∣ 2) := fun hd ↦
    hp_ne_two ((Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hd)).antisymm hp.two_le)
  have hnot_pAB : ¬ ((p : ℤ) ∣ A * B) := by
    intro hpAB
    have hpC4 : (p : ℤ) ∣ C ^ 4 := by
      rw [show C ^ 4 = U - 4 * (A * B) ^ 2 by dsimp [U]; ring]
      exact dvd_sub hpU ((hpAB.pow two_ne_zero).mul_left 4)
    have hpC : (p : ℤ) ∣ C := hp_int.dvd_of_dvd_pow hpC4
    rcases hp_int.dvd_or_dvd hpAB with hpA | hpB
    · exact hp.not_dvd_one (hprim.coprime_xz ▸
        Nat.dvd_gcd (Int.natCast_dvd.mp hpA) (Int.natCast_dvd.mp hpC))
    · exact hp.not_dvd_one (hprim.coprime_yz ▸
        Nat.dvd_gcd (Int.natCast_dvd.mp hpB) (Int.natCast_dvd.mp hpC))
  have hnot_pD : ¬ ((p : ℤ) ∣ D) := fun hpD ↦ hnot_pAB (dvd_trans hpD hD_dvd_AB)
  have hnot_pC : ¬ ((p : ℤ) ∣ C) := by
    intro hpC
    have hp4AB : (p : ℤ) ∣ 4 * (A * B) ^ 2 := by
      rw [show 4 * (A * B) ^ 2 = U - C ^ 4 by dsimp [U]; ring]
      exact dvd_sub hpU (hpC.pow (by decide))
    rcases hp_int.dvd_or_dvd hp4AB with hp4 | hpAB2
    · exact hnot_p2 (hp_int.dvd_of_dvd_pow (by simpa using hp4 : (p : ℤ) ∣ 2 ^ 2))
    · exact hnot_pAB (hp_int.dvd_of_dvd_pow hpAB2)
  have hp_abs : (p : ℤ) ∣ |B ^ 2 - A ^ 2| := by
    rcases hp_int.dvd_or_dvd hpV with hp2DC | hpabs
    · rcases hp_int.dvd_or_dvd hp2DC with hp2D | hpC
      · rcases hp_int.dvd_or_dvd hp2D with hp2 | hpD
        · exact absurd hp2 hnot_p2
        · exact absurd hpD hnot_pD
      · exact absurd hpC hnot_pC
    · exact hpabs
  have hp_diff : (p : ℤ) ∣ B ^ 2 - A ^ 2 := by
    rcases abs_choice (B ^ 2 - A ^ 2) with hab | hab <;> rw [hab] at hp_abs
    · exact hp_abs
    · exact dvd_neg.mp hp_abs
  have hU_eq : U = (A ^ 2 + B ^ 2) ^ 2 + 4 * A ^ 2 * B ^ 2 := by
    dsimp only [U]; rw [show C ^ 4 = (C ^ 2) ^ 2 by ring, ← hprim.sq_add_sq]
  have hp8A4 : (p : ℤ) ∣ (2 : ℤ) ^ 3 * A ^ 4 := by
    rw [show (2 : ℤ) ^ 3 * A ^ 4 = U - (B ^ 2 - A ^ 2) * (B ^ 2 + 7 * A ^ 2) by rw [hU_eq]; ring]
    exact dvd_sub hpU (hp_diff.mul_right _)
  have hp8B4 : (p : ℤ) ∣ (2 : ℤ) ^ 3 * B ^ 4 := by
    rw [show (2 : ℤ) ^ 3 * B ^ 4 = U + (B ^ 2 - A ^ 2) * (A ^ 2 + 7 * B ^ 2) by rw [hU_eq]; ring]
    exact dvd_add hpU (hp_diff.mul_right _)
  have hpA : (p : ℤ) ∣ A :=
    (hp_int.dvd_or_dvd hp8A4).elim (fun h8 ↦ absurd (hp_int.dvd_of_dvd_pow h8) hnot_p2)
      hp_int.dvd_of_dvd_pow
  have hpB : (p : ℤ) ∣ B :=
    (hp_int.dvd_or_dvd hp8B4).elim (fun h8 ↦ absurd (hp_int.dvd_of_dvd_pow h8) hnot_p2)
      hp_int.dvd_of_dvd_pow
  exact hp.not_dvd_one (hprim.gcd_legs ▸
    Nat.dvd_gcd (Int.natCast_dvd.mp hpA) (Int.natCast_dvd.mp hpB))

/-- For a square-free integer $N$, Fermat–Viète doubling strictly increases the reduced
denominator of the hypotenuse: $\gamma.\mathrm{den} < \gamma'.\mathrm{den}$. -/
theorem IsRightTriangleWithArea.den_lt_vieteDouble_den {N : ℕ} {α β γ : ℚ}
    (h : IsRightTriangleWithArea α β γ (N : ℚ)) (hN : Squarefree N) :
    γ.den < (vieteDoubleTriangle α β γ).2.2.den := by
  have hs := h.isCongruentSideRep
  set α₁ := α.num.natAbs; set α₂ := α.den; set β₁ := β.num.natAbs; set β₂ := β.den
  obtain ⟨C, hC_pos, _, hprim_raw⟩ := hs.exists_isPosPrimitive hN
  set A : ℤ := (α₁ : ℤ) * (β₂ : ℤ)
  set B : ℤ := (α₂ : ℤ) * (β₁ : ℤ)
  set D : ℕ := α₂ * β₂
  have hprim : PythagoreanTriple.IsPosPrimitive A B (C : ℤ) := hprim_raw
  have hD_pos : 0 < D := Nat.mul_pos hs.den_left_pos hs.den_right_pos
  have hα₂_ne : (α₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.den_left_pos.ne'
  have hβ₂_ne : (β₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.den_right_pos.ne'
  have hα_eq : α = (A : ℚ) / (D : ℚ) := by
    rw [← rat_natAbs_div_den_of_pos h.left_pos]
    change (α₁ : ℚ) / (α₂ : ℚ) = (A : ℚ) / (D : ℚ)
    push_cast [A, D]; field_simp [hα₂_ne, hβ₂_ne]
  have hβ_eq : β = (B : ℚ) / (D : ℚ) := by
    rw [← rat_natAbs_div_den_of_pos h.right_pos]
    change (β₁ : ℚ) / (β₂ : ℚ) = (B : ℚ) / (D : ℚ)
    push_cast [B, D]; field_simp [hα₂_ne, hβ₂_ne]
  have hC_rat_sq : γ ^ 2 = ((C : ℚ) / (D : ℚ)) ^ 2 := by
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    rw [← h.sq_add_sq, hα_eq, hβ_eq]; field_simp [hD_ne]
    exact_mod_cast hprim.sq_add_sq
  have hγ_eq : γ = (C : ℚ) / (D : ℚ) := by
    have : (0 : ℚ) < (C : ℚ) / (D : ℚ) := by positivity
    nlinarith [h.hyp_pos, sq_nonneg (γ - (C : ℚ) / (D : ℚ))]
  have hcop_CD : Nat.Coprime C D := by
    have hcop_Cα₂ : Nat.Coprime C α₂ := by
      have hg : Nat.Coprime (α₂ * β₁) C := by
        rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast]
        simpa [B] using hprim.coprime_yz
      exact (hg.coprime_dvd_left (dvd_mul_right α₂ β₁)).symm
    have hcop_Cβ₂ : Nat.Coprime C β₂ := by
      have hg : Nat.Coprime (α₁ * β₂) C := by
        rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast]
        simpa [A] using hprim.coprime_xz
      exact (hg.coprime_dvd_left (dvd_mul_left β₂ α₁)).symm
    exact hcop_Cα₂.mul_right hcop_Cβ₂
  have hγ_den : γ.den = D := hγ_eq ▸ (rat_num_den_of_coprime hD_pos hcop_CD).2
  set U : ℤ := (C : ℤ) ^ 4 + 4 * A ^ 2 * B ^ 2
  set V : ℤ := 2 * (D : ℤ) * (C : ℤ) * |B ^ 2 - A ^ 2|
  have hBA_ne : B ^ 2 - A ^ 2 ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (show (B - A) * (B + A) = 0 by linear_combination h0) with hsub | hadd
    · exact hprim.legs_ne (sub_eq_zero.mp hsub).symm
    · have := hprim.pos_left; have := hprim.pos_right; linarith
  have habs_pos : 0 < |B ^ 2 - A ^ 2| := abs_pos.mpr hBA_ne
  have hV_pos : 0 < V := by
    have : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD_pos
    have : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr hC_pos
    positivity
  have hγ'_eq : (vieteDoubleTriangle α β γ).2.2 = (U : ℚ) / (V : ℚ) := by
    rw [vieteDoubleTriangle_snd_snd, hα_eq, hβ_eq, hγ_eq]
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hC_ne : (C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
    have habs_eq : |(B : ℚ) ^ 2 / (D : ℚ) ^ 2 - (A : ℚ) ^ 2 / (D : ℚ) ^ 2| =
        (|B ^ 2 - A ^ 2| : ℤ) / (D : ℚ) ^ 2 := by
      rw [← sub_div, abs_div, abs_of_pos (a := (D : ℚ) ^ 2) (by positivity)]
      push_cast; rfl
    rw [show ((B : ℚ) / (D : ℚ)) ^ 2 = (B : ℚ) ^ 2 / (D : ℚ) ^ 2 by ring,
      show ((A : ℚ) / (D : ℚ)) ^ 2 = (A : ℚ) ^ 2 / (D : ℚ) ^ 2 by ring, habs_eq]
    have habs_q_ne : ((|B ^ 2 - A ^ 2| : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr habs_pos.ne'
    push_cast [U, V]; field_simp [hD_ne, hC_ne, habs_q_ne]
  have hgcd_UV : Int.gcd U V = 1 :=
    vieteDouble_hyp_coprime hprim ⟨(α₁ : ℤ) * (β₁ : ℤ), by push_cast [A, B, D]; ring⟩
  have hγ'_den : ((vieteDoubleTriangle α β γ).2.2.den : ℤ) = V := by
    rw [hγ'_eq]; exact Rat.den_div_eq_of_coprime hV_pos hgcd_UV
  have hlt_int : (γ.den : ℤ) < ((vieteDoubleTriangle α β γ).2.2.den : ℤ) := by
    rw [hγ_den, hγ'_den]
    have hC_z : (1 : ℤ) ≤ (C : ℤ) := by omega
    have habs_z : (1 : ℤ) ≤ |B ^ 2 - A ^ 2| := by omega
    have hprod_ge : (1 : ℤ) ≤ (C : ℤ) * |B ^ 2 - A ^ 2| :=
      one_le_mul_of_one_le_of_one_le hC_z habs_z
    dsimp only [V]
    nlinarith [show (1 : ℤ) ≤ (D : ℤ) by omega, hprod_ge]
  exact Int.ofNat_lt.mp hlt_int

end Rat

namespace Nat

/-- Every congruent number $N$ is the area of infinitely many rational right triangles. -/
theorem infinite_rightTriangles_of_isCongruentNumber {N : ℕ} (hN : IsCongruentNumber N) :
    { t : ℚ × ℚ × ℚ | Rat.IsRightTriangleWithArea t.1 t.2.1 t.2.2 (N : ℚ) }.Infinite := by
  set N₀ := PaperLib.Nat.sqfreeCore N
  set k := PaperLib.Nat.sqfreeRoot N
  have hN₀_sq : Squarefree N₀ := PaperLib.Nat.squarefree_sqfreeCore N
  have hk_pos : 0 < k := PaperLib.Nat.sqfreeRoot_pos hN.pos
  have hk_eq : k ^ 2 * N₀ = N := PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore N
  obtain ⟨_, α₀, β₀, γ₀, ht₀⟩ := (isCongruentNumber_sqfreeCore_iff hN.pos).mpr hN
  let iter : ℕ → ℚ × ℚ × ℚ :=
    Nat.rec (α₀, β₀, γ₀) (fun _ t ↦ Rat.vieteDoubleTriangle t.1 t.2.1 t.2.2)
  have hiter_tri : ∀ n : ℕ,
      Rat.IsRightTriangleWithArea (iter n).1 (iter n).2.1 (iter n).2.2 (N₀ : ℚ) := fun n ↦ by
    induction n with
    | zero => exact ht₀
    | succ n ih => exact ih.vieteDouble
  have hstrict : StrictMono (fun n : ℕ ↦ (iter n).2.2.den) :=
    strictMono_nat_of_lt_succ fun n ↦ (hiter_tri n).den_lt_vieteDouble_den hN₀_sq
  have hiter_inj : Function.Injective iter := fun _ _ hmn ↦
    hstrict.injective (congrArg (fun t : ℚ × ℚ × ℚ ↦ t.2.2.den) hmn)
  let scaleMap : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ :=
    fun t ↦ ((k : ℚ) * t.1, (k : ℚ) * t.2.1, (k : ℚ) * t.2.2)
  have hk_rat : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk_pos
  have hscale_inj : Function.Injective scaleMap := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ heq
    simp only [scaleMap, Prod.mk.injEq] at heq
    exact Prod.ext (mul_left_cancel₀ hk_rat.ne' heq.1)
      (Prod.ext (mul_left_cancel₀ hk_rat.ne' heq.2.1) (mul_left_cancel₀ hk_rat.ne' heq.2.2))
  refine Set.infinite_of_injective_forall_mem (hscale_inj.comp hiter_inj) fun n ↦ ?_
  simp only [Set.mem_ofPred_eq, Function.comp_apply, scaleMap]
  convert (hiter_tri n).scale hk_rat using 1
  have hcast : ((k ^ 2 * N₀ : ℕ) : ℚ) = (N : ℚ) := by exact_mod_cast hk_eq
  push_cast at hcast; exact hcast.symm

/-- Benchmark witness: $5$ is a congruent number, witnessed by $(3/2, 20/3, 41/6)$. -/
theorem isCongruentNumber_five : IsCongruentNumber 5 :=
  ⟨by decide, 3 / 2, 20 / 3, 41 / 6, by rw [Rat.isRightTriangleWithArea_iff]; norm_num⟩

/-- Benchmark witness: $6$ is a congruent number, witnessed by $(3, 4, 5)$. -/
theorem isCongruentNumber_six : IsCongruentNumber 6 :=
  ⟨by decide, 3, 4, 5, by rw [Rat.isRightTriangleWithArea_iff]; norm_num⟩

end Nat

end PaperLib

end
