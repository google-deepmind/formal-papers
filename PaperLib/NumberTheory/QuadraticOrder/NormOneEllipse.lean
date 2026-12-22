module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Rational Points on the Norm-One Ellipse and Normalized Pell Triples

This module establishes the foundational correspondence between the multiplicative group of
rational points on the generalized Pell ellipse $x^2 + D y^2 = 1$, i.e.,
`unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)`, and normalized positive integer solutions to
$x^2 + D y^2 = z^2$ (and normalized Pythagorean triples when $D = 1$).

## Main declarations

* `QuadraticAlgebra.mem_unitary_neg_natCast_iff`: characterizes elements of
  `unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)` by $z_{\mathrm{re}}^2 + D z_{\mathrm{im}}^2 = 1$.
* `QuadraticAlgebra.omegaUnitary`: the imaginary unit $i \in G_1(\mathbb{Q})$.
* `QuadraticAlgebra.reducedDenom`, `QuadraticAlgebra.reducedRe`, `QuadraticAlgebra.reducedIm`:
  canonical reduced integer coordinates $(a, b, c) \in \mathbb{Z} \times \mathbb{Z} \times
  \mathbb{N}$ of $z = (a + b\sqrt{-D})/c$ with $c > 0$ and $\gcd(|a|, |b|, c) = 1$.
* `QuadraticAlgebra.IsNormalizedPellSolution`, `QuadraticAlgebra.normalizedPellSolutions`:
  predicate and finset for positive coprime solutions $(a, b, c)$ to $a^2 + D b^2 = c^2$.
* `QuadraticAlgebra.IsNormalizedPythagTriple`, `QuadraticAlgebra.normalizedPythagTriples`:
  predicate and finset for normalized Pythagorean triples ($D = 1$ with $a \le b$).
* `QuadraticAlgebra.ofPellSolution`, `QuadraticAlgebra.pellTripleOfNormOne`,
  `QuadraticAlgebra.pythagTripleOfNormOne`: maps between the norm-one group and normalized triples.
* `QuadraticAlgebra.equivNormalizedPellSolutionsOfDenom`,
  `QuadraticAlgebra.equivNormalizedPythagTriplesOfDenom`: explicit bijections between positive
  representatives and normalized solutions of denominator $c$.

## References

* Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, Sagnik Mukherjee, *Class Numbers and
  Pell's Equation $x^2 + 105y^2 = z^2$*, arXiv:2203.16709 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace QuadraticAlgebra

/-! ### Unitary norm-one group of `ℚ(√(-D))` -/

section UnitaryBasics

variable {D : ℕ}

/-- The norm on `QuadraticAlgebra ℚ (-(D : ℚ)) 0` is `z.re ^ 2 + D * z.im ^ 2`. -/
@[scoped simp]
theorem norm_neg_natCast (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) :
    z.norm = z.re ^ 2 + (D : ℚ) * z.im ^ 2 := by
  rw [norm_def]; ring

/-- An element of `QuadraticAlgebra ℚ (-(D : ℚ)) 0` belongs to `unitary` iff
`z.re ^ 2 + D * z.im ^ 2 = 1`. -/
@[scoped simp]
theorem mem_unitary_neg_natCast_iff {z : QuadraticAlgebra ℚ (-(D : ℚ)) 0} :
    z ∈ unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) ↔
      z.re ^ 2 + (D : ℚ) * z.im ^ 2 = 1 := by
  rw [← norm_eq_one_iff_mem_unitary, norm_neg_natCast]

/-- Every element of `unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)` satisfies
`z.re ^ 2 + D * z.im ^ 2 = 1`. -/
theorem re_sq_add_mul_im_sq_eq_one (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0).re ^ 2 +
      (D : ℚ) * (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0).im ^ 2 = 1 :=
  mem_unitary_neg_natCast_iff.mp z.prop

private theorem coe_unitary_inv {a : ℚ} (z : unitary (QuadraticAlgebra ℚ a 0)) :
    ((z⁻¹ : unitary (QuadraticAlgebra ℚ a 0)) : QuadraticAlgebra ℚ a 0) =
      star (z : QuadraticAlgebra ℚ a 0) :=
  rfl

@[scoped simp]
theorem re_unitary_inv {a : ℚ} (z : unitary (QuadraticAlgebra ℚ a 0)) :
    ((z⁻¹ : unitary (QuadraticAlgebra ℚ a 0)) : QuadraticAlgebra ℚ a 0).re =
      (z : QuadraticAlgebra ℚ a 0).re := by simp [coe_unitary_inv]

@[scoped simp]
theorem im_unitary_inv {a : ℚ} (z : unitary (QuadraticAlgebra ℚ a 0)) :
    ((z⁻¹ : unitary (QuadraticAlgebra ℚ a 0)) : QuadraticAlgebra ℚ a 0).im =
      -(z : QuadraticAlgebra ℚ a 0).im := by simp [coe_unitary_inv]

@[scoped simp]
theorem re_unitary_neg {a : ℚ} (z : unitary (QuadraticAlgebra ℚ a 0)) :
    ((-z : unitary (QuadraticAlgebra ℚ a 0)) : QuadraticAlgebra ℚ a 0).re =
      -(z : QuadraticAlgebra ℚ a 0).re := by simp [Unitary.coe_neg]

@[scoped simp]
theorem im_unitary_neg {a : ℚ} (z : unitary (QuadraticAlgebra ℚ a 0)) :
    ((-z : unitary (QuadraticAlgebra ℚ a 0)) : QuadraticAlgebra ℚ a 0).im =
      -(z : QuadraticAlgebra ℚ a 0).im := by simp [Unitary.coe_neg]

@[scoped simp]
theorem im_unitary_star {a : ℚ} (z : unitary (QuadraticAlgebra ℚ a 0)) :
    ((star z : unitary (QuadraticAlgebra ℚ a 0)) : QuadraticAlgebra ℚ a 0).im =
      -(z : QuadraticAlgebra ℚ a 0).im := by simp

/-- The imaginary unit `i = ⟨0, 1⟩` as an element of `unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)`. -/
def omegaUnitary : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) :=
  ⟨ω, by rw [Unitary.mem_iff]; constructor <;> ext <;> simp⟩

@[simp] theorem coe_omegaUnitary : (omegaUnitary : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ω := rfl

@[simp] theorem omegaUnitary_sq : omegaUnitary ^ 2 = -1 := by ext <;> simp [sq]

@[simp]
theorem omegaUnitary_pow_four : omegaUnitary ^ 4 = 1 := by
  have h4 : omegaUnitary ^ 4 = (omegaUnitary ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4, omegaUnitary_sq, neg_one_sq]

@[simp] theorem star_omegaUnitary : star omegaUnitary = -omegaUnitary := by ext <;> simp

@[simp]
theorem inv_omegaUnitary : omegaUnitary⁻¹ = -omegaUnitary := by
  rw [← Unitary.star_eq_inv, star_omegaUnitary]

end UnitaryBasics

/-! ### Canonical reduced coordinates -/

section ReducedCoords

variable {a : ℚ}

/-- The canonical positive common denominator `lcm z.re.den z.im.den` of
`z : QuadraticAlgebra ℚ a 0`. -/
def reducedDenom (z : QuadraticAlgebra ℚ a 0) : ℕ := Nat.lcm z.re.den z.im.den

/-- Definitional formula for `QuadraticAlgebra.reducedDenom`. -/
theorem reducedDenom_def (z : QuadraticAlgebra ℚ a 0) :
    reducedDenom z = Nat.lcm z.re.den z.im.den := rfl

/-- The canonical reduced real numerator `z.re.num * (reducedDenom z / z.re.den)`. -/
def reducedRe (z : QuadraticAlgebra ℚ a 0) : ℤ :=
  z.re.num * (reducedDenom z / z.re.den : ℕ)

/-- Definitional formula for `QuadraticAlgebra.reducedRe`. -/
theorem reducedRe_def (z : QuadraticAlgebra ℚ a 0) :
    reducedRe z = z.re.num * (reducedDenom z / z.re.den : ℕ) := rfl

/-- The canonical reduced imaginary numerator `z.im.num * (reducedDenom z / z.im.den)`. -/
def reducedIm (z : QuadraticAlgebra ℚ a 0) : ℤ :=
  z.im.num * (reducedDenom z / z.im.den : ℕ)

/-- Definitional formula for `QuadraticAlgebra.reducedIm`. -/
theorem reducedIm_def (z : QuadraticAlgebra ℚ a 0) :
    reducedIm z = z.im.num * (reducedDenom z / z.im.den : ℕ) := rfl

/-- The canonical reduced denominator is always strictly positive. -/
theorem reducedDenom_pos (z : QuadraticAlgebra ℚ a 0) : 0 < reducedDenom z :=
  Nat.lcm_pos z.re.pos z.im.pos

/-- The canonical reduced denominator is always nonzero. -/
theorem reducedDenom_ne_zero (z : QuadraticAlgebra ℚ a 0) : reducedDenom z ≠ 0 :=
  (reducedDenom_pos z).ne'

/-- Recovering `z.re` as `reducedRe z / reducedDenom z`. -/
theorem reducedRe_div_reducedDenom (z : QuadraticAlgebra ℚ a 0) :
    (reducedRe z : ℚ) / (reducedDenom z : ℚ) = z.re := by
  have hd : z.re.den ∣ reducedDenom z := Nat.dvd_lcm_left z.re.den z.im.den
  have hdiv : ((reducedDenom z / z.re.den : ℕ) : ℚ) * (z.re.den : ℚ) = (reducedDenom z : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hq0 : ((reducedDenom z / z.re.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.div_pos (Nat.le_of_dvd (reducedDenom_pos z) hd) z.re.pos).ne'
  rw [reducedRe_def, Int.cast_mul, Int.cast_natCast, ← hdiv, mul_comm _ (z.re.den : ℚ),
    mul_div_mul_right _ _ hq0, Rat.num_div_den]

/-- Recovering `z.im` as `reducedIm z / reducedDenom z`. -/
theorem reducedIm_div_reducedDenom (z : QuadraticAlgebra ℚ a 0) :
    (reducedIm z : ℚ) / (reducedDenom z : ℚ) = z.im := by
  have hd : z.im.den ∣ reducedDenom z := Nat.dvd_lcm_right z.re.den z.im.den
  have hdiv : ((reducedDenom z / z.im.den : ℕ) : ℚ) * (z.im.den : ℚ) = (reducedDenom z : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hq0 : ((reducedDenom z / z.im.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.div_pos (Nat.le_of_dvd (reducedDenom_pos z) hd) z.im.pos).ne'
  rw [reducedIm_def, Int.cast_mul, Int.cast_natCast, ← hdiv, mul_comm _ (z.im.den : ℚ),
    mul_div_mul_right _ _ hq0, Rat.num_div_den]

/-- Every element `z : QuadraticAlgebra ℚ a 0` equals
`⟨reducedRe z / reducedDenom z, reducedIm z / reducedDenom z⟩`. -/
theorem eq_mk_reduced (z : QuadraticAlgebra ℚ a 0) :
    z = ⟨(reducedRe z : ℚ) / (reducedDenom z : ℚ),
      (reducedIm z : ℚ) / (reducedDenom z : ℚ)⟩ := by
  ext
  · exact (reducedRe_div_reducedDenom z).symm
  · exact (reducedIm_div_reducedDenom z).symm

private theorem dvd_div_of_dvd_div {c g r : ℕ} (hg : 0 < g) (hr : r ∣ c) (hgd : g ∣ c / r) :
    r ∣ c / g := by
  obtain ⟨k, hk⟩ := hgd
  have hmul : c = g * (k * r) := by
    calc c = (c / r) * r := (Nat.div_mul_cancel hr).symm
      _ = g * (k * r) := by rw [hk, mul_assoc]
  exact ⟨k, by rw [hmul, Nat.mul_div_right _ hg, mul_comm]⟩

private theorem coprime_lcm_div (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    Nat.Coprime (Nat.lcm r s / r) (Nat.lcm r s / s) := by
  set c := Nat.lcm r s
  set g := Nat.gcd (c / r) (c / s)
  have hcpos : 0 < c := Nat.lcm_pos hr hs
  have hgd : g ∣ c := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd (Nat.dvd_lcm_left r s))
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgd hcpos
  have hc_dvd : c ∣ c / g := Nat.lcm_dvd
    (dvd_div_of_dvd_div hgpos (Nat.dvd_lcm_left r s) (Nat.gcd_dvd_left _ _))
    (dvd_div_of_dvd_div hgpos (Nat.dvd_lcm_right r s) (Nat.gcd_dvd_right _ _))
  have hle : c ≤ c / g := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hcpos hgd) hgpos) hc_dvd
  by_contra hne
  have hg2 : 2 ≤ g := by omega
  have hlt : c / g < c := Nat.div_lt_self hcpos hg2
  omega

private theorem absurd_prime_dvd_rat_pair {p c : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (hc2 : q₂.den ∣ c) (hcop : Nat.Coprime (c / q₁.den) (c / q₂.den))
    (h1 : p ∣ q₁.num.natAbs * (c / q₁.den))
    (h2 : p ∣ q₂.num.natAbs * (c / q₂.den))
    (hpc : p ∣ c) (hpden : p ∣ q₁.den) : False := by
  have hnot_num : ¬ p ∣ q₁.num.natAbs := fun hnum ↦
    hp.not_dvd_one (q₁.reduced ▸ Nat.dvd_gcd hnum hpden)
  have hp_div1 : p ∣ c / q₁.den := (hp.dvd_mul.mp h1).resolve_left hnot_num
  have hnot_div2 : ¬ p ∣ c / q₂.den := fun hdiv2 ↦
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_div1 hdiv2)
  have hp_num2 : p ∣ q₂.num.natAbs := (hp.dvd_mul.mp h2).resolve_right hnot_div2
  have hp_den2 : p ∣ q₂.den := by
    have hmul : p ∣ q₂.den * (c / q₂.den) := (Nat.mul_div_cancel' hc2).symm ▸ hpc
    exact (hp.dvd_mul.mp hmul).resolve_right hnot_div2
  exact hp.not_dvd_one (q₂.reduced ▸ Nat.dvd_gcd hp_num2 hp_den2)

/-- The reduced triple `(reducedRe z, reducedIm z, reducedDenom z)` has trivial common gcd. -/
theorem gcd_reduced_eq_one (z : QuadraticAlgebra ℚ a 0) :
    Nat.gcd (reducedRe z).natAbs (Nat.gcd (reducedIm z).natAbs (reducedDenom z)) = 1 := by
  set c := reducedDenom z
  set g := Nat.gcd (reducedRe z).natAbs (Nat.gcd (reducedIm z).natAbs c)
  have hcop_div : Nat.Coprime (c / z.re.den) (c / z.im.den) :=
    coprime_lcm_div z.re.den z.im.den z.re.pos z.im.pos
  by_contra hg1
  have hgpos : 0 < g := Nat.pos_of_ne_zero fun h ↦ by
    have h1 := Nat.gcd_dvd_right (reducedRe z).natAbs (Nat.gcd (reducedIm z).natAbs c)
    change g ∣ Nat.gcd (reducedIm z).natAbs c at h1
    rw [h, zero_dvd_iff, Nat.gcd_eq_zero_iff] at h1
    exact reducedDenom_ne_zero z h1.2
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpa : p ∣ z.re.num.natAbs * (c / z.re.den) := by
    have h' := dvd_trans hpg
      (Nat.gcd_dvd_left (reducedRe z).natAbs (Nat.gcd (reducedIm z).natAbs c))
    rwa [reducedRe_def, Int.natAbs_mul, Int.natAbs_natCast] at h'
  have hpb : p ∣ z.im.num.natAbs * (c / z.im.den) := by
    have h' := dvd_trans hpg (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    rwa [reducedIm_def, Int.natAbs_mul, Int.natAbs_natCast] at h'
  have hpc : p ∣ c := dvd_trans hpg (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hc_re : z.re.den ∣ c := Nat.dvd_lcm_left z.re.den z.im.den
  have hc_im : z.im.den ∣ c := Nat.dvd_lcm_right z.re.den z.im.den
  have hmul_re : p ∣ z.re.den * (c / z.re.den) := (Nat.mul_div_cancel' hc_re).symm ▸ hpc
  rcases hp.dvd_mul.mp hmul_re with hre | hdiv_re
  · exact absurd_prime_dvd_rat_pair hp hc_im hcop_div hpa hpb hpc hre
  · have hnot_im : ¬ p ∣ c / z.im.den := fun h2 ↦
      hp.not_dvd_one (hcop_div ▸ Nat.dvd_gcd hdiv_re h2)
    have hmul_im : p ∣ z.im.den * (c / z.im.den) := (Nat.mul_div_cancel' hc_im).symm ▸ hpc
    have him := (hp.dvd_mul.mp hmul_im).resolve_right hnot_im
    exact absurd_prime_dvd_rat_pair hp hc_re hcop_div.symm hpb hpa hpc him

private theorem dvd_of_cross_mul_gcd {x₁ y₁ x₂ y₂ : ℤ} {c₁ c₂ : ℕ}
    (hgcd : Nat.gcd x₁.natAbs (Nat.gcd y₁.natAbs c₁) = 1)
    (hx : x₁ * (c₂ : ℤ) = x₂ * (c₁ : ℤ)) (hy : y₁ * (c₂ : ℤ) = y₂ * (c₁ : ℤ)) :
    c₁ ∣ c₂ := by
  have hx' : x₁.natAbs * c₂ = x₂.natAbs * c₁ := by
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hx
  have hy' : y₁.natAbs * c₂ = y₂.natAbs * c₁ := by
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hy
  have hdvd : c₁ ∣ Nat.gcd (x₁.natAbs * c₂) (Nat.gcd (y₁.natAbs * c₂) (c₁ * c₂)) :=
    Nat.dvd_gcd ⟨x₂.natAbs, by rw [hx', mul_comm]⟩
      (Nat.dvd_gcd ⟨y₂.natAbs, by rw [hy', mul_comm]⟩ (dvd_mul_right c₁ c₂))
  rwa [Nat.gcd_mul_right, Nat.gcd_mul_right, hgcd, one_mul] at hdvd

/-- Uniqueness of the reduced rational representation of `z : QuadraticAlgebra ℚ a 0`. -/
theorem reduced_unique {z : QuadraticAlgebra ℚ a 0} {x y : ℤ} {c : ℕ}
    (hc : 0 < c) (hgcd : Nat.gcd x.natAbs (Nat.gcd y.natAbs c) = 1)
    (hz : z = ⟨(x : ℚ) / (c : ℚ), (y : ℚ) / (c : ℚ)⟩) :
    reducedDenom z = c ∧ reducedRe z = x ∧ reducedIm z = y := by
  have hcre : (x : ℚ) / (c : ℚ) = (reducedRe z : ℚ) / (reducedDenom z : ℚ) := by
    rw [reducedRe_div_reducedDenom, hz]
  have hcim : (y : ℚ) / (c : ℚ) = (reducedIm z : ℚ) / (reducedDenom z : ℚ) := by
    rw [reducedIm_div_reducedDenom, hz]
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hd0 : (reducedDenom z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (reducedDenom_ne_zero z)
  have hx : x * (reducedDenom z : ℤ) = reducedRe z * (c : ℤ) := by
    exact_mod_cast (div_eq_div_iff hc0 hd0).mp hcre
  have hy : y * (reducedDenom z : ℤ) = reducedIm z * (c : ℤ) := by
    exact_mod_cast (div_eq_div_iff hc0 hd0).mp hcim
  have hce : reducedDenom z = c := Nat.dvd_antisymm
    (dvd_of_cross_mul_gcd (gcd_reduced_eq_one z) hx.symm hy.symm)
    (dvd_of_cross_mul_gcd hgcd hx hy)
  have hcZ : (c : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hc.ne'
  exact ⟨hce, mul_right_cancel₀ hcZ (hce ▸ hx.symm), mul_right_cancel₀ hcZ (hce ▸ hy.symm)⟩

@[simp] theorem reducedDenom_one : reducedDenom (1 : QuadraticAlgebra ℚ a 0) = 1 := by
  simp [reducedDenom_def]

@[simp] theorem reducedRe_one : reducedRe (1 : QuadraticAlgebra ℚ a 0) = 1 := by
  simp [reducedRe_def]

@[simp] theorem reducedIm_one : reducedIm (1 : QuadraticAlgebra ℚ a 0) = 0 := by
  simp [reducedIm_def]

@[simp] theorem reducedDenom_neg (z : QuadraticAlgebra ℚ a 0) :
    reducedDenom (-z) = reducedDenom z := by simp [reducedDenom_def]

@[simp] theorem reducedRe_neg (z : QuadraticAlgebra ℚ a 0) :
    reducedRe (-z) = -reducedRe z := by simp [reducedRe_def]

@[simp] theorem reducedIm_neg (z : QuadraticAlgebra ℚ a 0) :
    reducedIm (-z) = -reducedIm z := by simp [reducedIm_def]

@[simp] theorem reducedDenom_star (z : QuadraticAlgebra ℚ a 0) :
    reducedDenom (star z) = reducedDenom z := by simp [reducedDenom_def]

@[simp] theorem reducedRe_star (z : QuadraticAlgebra ℚ a 0) :
    reducedRe (star z) = reducedRe z := by simp [reducedRe_def]

@[simp] theorem reducedIm_star (z : QuadraticAlgebra ℚ a 0) :
    reducedIm (star z) = -reducedIm z := by simp [reducedIm_def]

@[simp] theorem reducedDenom_omega_mul (z : QuadraticAlgebra ℚ (-1 : ℚ) 0) :
    reducedDenom (ω * z) = reducedDenom z := by simp [reducedDenom_def, Nat.lcm_comm]

@[simp] theorem reducedRe_omega_mul (z : QuadraticAlgebra ℚ (-1 : ℚ) 0) :
    reducedRe (ω * z) = -reducedIm z := by simp [reducedRe_def, reducedIm_def]

@[simp] theorem reducedIm_omega_mul (z : QuadraticAlgebra ℚ (-1 : ℚ) 0) :
    reducedIm (ω * z) = reducedRe z := by simp [reducedRe_def, reducedIm_def]

/-- For `z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)`, the reduced integers satisfy
`(reducedRe z)^2 + D * (reducedIm z)^2 = (reducedDenom z)^2` in `ℤ`. -/
theorem reducedRe_sq_add_mul_reducedIm_sq {D : ℕ}
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ^ 2 +
      (D : ℤ) * reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ^ 2 =
      (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) : ℤ) ^ 2 := by
  set w : QuadraticAlgebra ℚ (-(D : ℚ)) 0 := (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  have hnorm := re_sq_add_mul_im_sq_eq_one z
  rw [← reducedRe_div_reducedDenom w, ← reducedIm_div_reducedDenom w] at hnorm
  have hd0 : (reducedDenom w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (reducedDenom_ne_zero w)
  have hq : (reducedRe w : ℚ) ^ 2 + (D : ℚ) * (reducedIm w : ℚ) ^ 2 =
      (reducedDenom w : ℚ) ^ 2 := by
    field_simp at hnorm; linarith
  exact_mod_cast hq

/-- The natural-number identity `(reducedRe z).natAbs^2 + D * (reducedIm z).natAbs^2 =
(reducedDenom z)^2` for `z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)`. -/
theorem natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq {D : ℕ}
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    (reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs ^ 2 +
      D * (reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs ^ 2 =
      reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ^ 2 := by
  have h := reducedRe_sq_add_mul_reducedIm_sq z
  have h1 : ((reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs : ℤ) ^ 2 +
      (D : ℤ) * ((reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs : ℤ) ^ 2 =
      (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, Int.natAbs_sq]
    exact h
  exact_mod_cast h1

private theorem unitary_eq_of_reduced_eq {a : ℚ} (z : unitary (QuadraticAlgebra ℚ a 0))
    {x y : ℤ} {c : ℕ} (hc : reducedDenom (z : QuadraticAlgebra ℚ a 0) = c)
    (hre : reducedRe (z : QuadraticAlgebra ℚ a 0) = x)
    (him : reducedIm (z : QuadraticAlgebra ℚ a 0) = y)
    (w : unitary (QuadraticAlgebra ℚ a 0))
    (hw : (w : QuadraticAlgebra ℚ a 0) = ⟨(x : ℚ) / c, (y : ℚ) / c⟩) : z = w := by
  apply Subtype.ext; rw [eq_mk_reduced (z : QuadraticAlgebra ℚ a 0), hc, hre, him, hw]

/-- For `1 < D`, `reducedDenom z = 1` iff `z = 1` or `z = -1`. -/
theorem reducedDenom_eq_one_iff_of_one_lt {D : ℕ} (hD : 1 < D)
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro hc
    have hsq := natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq z
    rw [hc, one_pow] at hsq
    have him0 : (reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs = 0 := by
      by_contra hne
      have him2 : 1 ≤ (reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs ^ 2 :=
        Nat.one_le_pow 2 _ (Nat.pos_of_ne_zero hne)
      nlinarith
    have hre1 : (reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs = 1 := by
      simp [him0] at hsq; nlinarith
    have himz := Int.natAbs_eq_zero.mp him0
    rcases Int.natAbs_eq_iff.mp hre1 with hre | hre
    · exact Or.inl (unitary_eq_of_reduced_eq z hc hre himz 1 (by ext <;> simp))
    · exact Or.inr (unitary_eq_of_reduced_eq z hc hre himz (-1) (by ext <;> simp))
  · rintro (rfl | rfl)
    · simp
    · rw [Unitary.coe_neg, reducedDenom_neg, OneMemClass.coe_one, reducedDenom_one]

/-- For `D = 1`, `reducedDenom z = 1` iff `z ∈ {1, -1, omegaUnitary, -omegaUnitary}`. -/
theorem reducedDenom_eq_one_iff_of_one
    (z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    reducedDenom (z : QuadraticAlgebra ℚ (-1 : ℚ) 0) = 1 ↔
      z = 1 ∨ z = -1 ∨ z = omegaUnitary ∨ z = -omegaUnitary := by
  constructor
  · intro hc
    have hsq := natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq (D := 1) z
    rw [hc, one_pow, one_mul] at hsq
    set a := (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
    set b := (reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
    have ha_le : a ≤ 1 := by nlinarith
    have hb_le : b ≤ 1 := by nlinarith
    have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
      interval_cases a <;> interval_cases b <;> omega
    rcases hcases with ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
    · have him0 := Int.natAbs_eq_zero.mp hb0
      rcases Int.natAbs_eq_iff.mp ha1 with hre | hre
      · exact Or.inl (unitary_eq_of_reduced_eq z hc hre him0 1 (by ext <;> simp))
      · exact Or.inr (Or.inl (unitary_eq_of_reduced_eq z hc hre him0 (-1) (by ext <;> simp)))
    · have hre0 := Int.natAbs_eq_zero.mp ha0
      rcases Int.natAbs_eq_iff.mp hb1 with him | him
      · exact Or.inr (Or.inr (Or.inl
          (unitary_eq_of_reduced_eq z hc hre0 him omegaUnitary (by ext <;> simp))))
      · exact Or.inr (Or.inr (Or.inr
          (unitary_eq_of_reduced_eq z hc hre0 him (-omegaUnitary) (by ext <;> simp))))
  · rintro (rfl | rfl | rfl | rfl) <;> simp [reducedDenom_def]

/-- When `¬ IsSquare D`, `reducedRe z` is nonzero for every `z : unitary`. -/
theorem reducedRe_ne_zero_of_not_isSquare {D : ℕ} (hns : ¬ IsSquare D)
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ≠ 0 := by
  intro hre0
  have hsq := natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq z
  have hre_nat : (reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs = 0 :=
    Int.natAbs_eq_zero.mpr hre0
  rw [hre_nat] at hsq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
  have hgcd := gcd_reduced_eq_one (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  rw [hre_nat, Nat.gcd_zero_left] at hgcd
  set b := (reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs
  set c := reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  have hb_dvd : b ∣ c := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨D, by rw [← hsq, mul_comm]⟩
  have hb1 : b = 1 := (Nat.gcd_eq_left hb_dvd).symm.trans hgcd
  rw [hb1, one_pow, mul_one] at hsq
  exact hns ⟨c, by rw [← sq, hsq]⟩

/-- When `D = 1` and `1 < reducedDenom z`, `reducedRe z` is nonzero. -/
theorem reducedRe_ne_zero_of_one_lt_reducedDenom_one
    {z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)}
    (hc : 1 < reducedDenom (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0) ≠ 0 := by
  intro hre0
  have hsq := natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq (D := 1) z
  have hre_nat : (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs = 0 :=
    Int.natAbs_eq_zero.mpr hre0
  rw [hre_nat] at hsq
  have hgcd := gcd_reduced_eq_one (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)
  rw [hre_nat, Nat.gcd_zero_left] at hgcd
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, one_mul] at hsq
  rw [Nat.pow_left_injective two_ne_zero hsq, Nat.gcd_self] at hgcd
  omega

/-- When `1 < reducedDenom z`, `reducedIm z` is nonzero. -/
theorem reducedIm_ne_zero_of_one_lt_reducedDenom {D : ℕ}
    {z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)}
    (hc : 1 < reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ≠ 0 := by
  intro him0
  have hsq := natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq z
  have him_nat : (reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs = 0 :=
    Int.natAbs_eq_zero.mpr him0
  have hgcd := gcd_reduced_eq_one (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  rw [him_nat, Nat.gcd_zero_left] at hgcd
  simp only [him_nat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hsq
  rw [Nat.pow_left_injective two_ne_zero hsq, Nat.gcd_self] at hgcd
  omega

/-- When `D = 1` and `1 < reducedDenom z`, `(reducedRe z).natAbs ≠ (reducedIm z).natAbs`. -/
theorem natAbs_reducedRe_ne_natAbs_reducedIm_of_one_lt
    {z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)}
    (hc : 1 < reducedDenom (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs ≠
      (reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs := by
  intro heq
  have hsq := natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq (D := 1) z
  have hgcd := gcd_reduced_eq_one (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)
  rw [one_mul, ← heq, ← two_mul] at hsq
  change Nat.gcd (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
    (Nat.gcd (reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
      (reducedDenom (z : QuadraticAlgebra ℚ (-1 : ℚ) 0))) = 1 at hgcd
  rw [← heq] at hgcd
  set a := (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
  set c := reducedDenom (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)
  have ha_dvd : a ∣ c := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨2, by rw [← hsq, mul_comm]⟩
  rw [Nat.gcd_comm a c, Nat.gcd_eq_right ha_dvd, Nat.gcd_self] at hgcd
  rw [hgcd, one_pow, mul_one] at hsq
  have hc2 : 2 ≤ c := by omega
  nlinarith

end ReducedCoords

/-! ### Normalized Pell solutions and normalized Pythagorean triples -/

section NormalizedSolutions

/-- A positive integer triple `(a, b, c)` is a normalized solution to `x² + D y² = z²`
if `0 < a`, `0 < b`, `0 < c`, `a ^ 2 + D * b ^ 2 = c ^ 2`, and `Nat.gcd a (Nat.gcd b c) = 1`. -/
def IsNormalizedPellSolution (D a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + D * b ^ 2 = c ^ 2 ∧ Nat.gcd a (Nat.gcd b c) = 1

instance instDecidableIsNormalizedPellSolution (D a b c : ℕ) :
    Decidable (IsNormalizedPellSolution D a b c) :=
  inferInstanceAs (Decidable
    (0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + D * b ^ 2 = c ^ 2 ∧ Nat.gcd a (Nat.gcd b c) = 1))

/-- Characterization of `QuadraticAlgebra.IsNormalizedPellSolution`. -/
@[simp, grind =]
theorem isNormalizedPellSolution_iff {D a b c : ℕ} :
    IsNormalizedPellSolution D a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + D * b ^ 2 = c ^ 2 ∧ Nat.gcd a (Nat.gcd b c) = 1 :=
  Iff.rfl

/-- Under `a ^ 2 + D * b ^ 2 = c ^ 2`, `gcd(a, b, c) = 1` is equivalent to `Nat.Coprime a b`. -/
theorem gcd_eq_one_iff_coprime_of_sq_add_mul_sq {D a b c : ℕ}
    (heq : a ^ 2 + D * b ^ 2 = c ^ 2) :
    Nat.gcd a (Nat.gcd b c) = 1 ↔ Nat.Coprime a b := by
  constructor
  · intro hgcd
    set g := Nat.gcd a b
    have hgc2 : g ^ 2 ∣ c ^ 2 := by
      rw [← heq]
      exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a b) 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a b) 2) D)
    have hgd : g ∣ Nat.gcd a (Nat.gcd b c) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left a b)
        (Nat.dvd_gcd (Nat.gcd_dvd_right a b) ((Nat.pow_dvd_pow_iff two_ne_zero).mp hgc2))
    exact Nat.dvd_one.mp (hgcd ▸ hgd)
  · intro hcop
    have hdvd : Nat.gcd a (Nat.gcd b c) ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    exact Nat.dvd_one.mp (hcop ▸ hdvd)

/-- A normalized Pell solution has `Nat.Coprime a b`. -/
theorem IsNormalizedPellSolution.coprime {D a b c : ℕ}
    (h : IsNormalizedPellSolution D a b c) : Nat.Coprime a b :=
  (gcd_eq_one_iff_coprime_of_sq_add_mul_sq h.2.2.2.1).mp h.2.2.2.2

/-- A normalized Pell solution has `Nat.Coprime b c`. -/
theorem IsNormalizedPellSolution.coprime_right {D a b c : ℕ}
    (h : IsNormalizedPellSolution D a b c) : Nat.Coprime b c := by
  set g := Nat.gcd b c
  have hga2 : g ^ 2 ∣ a ^ 2 := by
    rw [← Nat.sub_eq_of_eq_add h.2.2.2.1.symm]
    exact Nat.dvd_sub (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right b c) 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left b c) 2) D)
  exact Nat.dvd_one.mp (h.coprime ▸
    Nat.dvd_gcd ((Nat.pow_dvd_pow_iff two_ne_zero).mp hga2) (Nat.gcd_dvd_left b c))

/-- When `Squarefree D`, a normalized Pell solution has `Nat.Coprime a c`. -/
theorem IsNormalizedPellSolution.coprime_left_of_squarefree {D a b c : ℕ}
    (hsf : Squarefree D) (h : IsNormalizedPellSolution D a b c) : Nat.Coprime a c := by
  by_contra hnc
  set g := Nat.gcd a c
  have hg0 : g ≠ 0 := fun hz ↦ by
    have hga := Nat.gcd_dvd_left a c
    change g ∣ a at hga
    rw [hz, zero_dvd_iff] at hga
    exact h.1.ne' hga
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left a c)
  have hpc : p ∣ c := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right a c)
  have hpDb2 : p ^ 2 ∣ D * b ^ 2 := by
    rw [← Nat.sub_eq_of_eq_add (h.2.2.2.1.symm.trans (add_comm _ _))]
    exact Nat.dvd_sub (pow_dvd_pow_of_dvd hpc 2) (pow_dvd_pow_of_dvd hpa 2)
  have hpb : p ∣ b := by
    by_contra hpnb
    have hpD : p ^ 2 ∣ D := ((hp.coprime_iff_not_dvd.mpr hpnb).pow 2 2).dvd_of_dvd_mul_right hpDb2
    exact hp.not_isUnit (hsf p (by simpa [sq] using hpD))
  exact hp.not_dvd_one (h.coprime ▸ Nat.dvd_gcd hpa hpb)

/-- For `0 < D`, every normalized Pell solution `(a, b, c)` has `1 < c`. -/
theorem IsNormalizedPellSolution.one_lt_c {D a b c : ℕ} (hD : 0 < D)
    (h : IsNormalizedPellSolution D a b c) : 1 < c := by
  have ha1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a h.1
  have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b h.2.1
  have hc2 : 2 ≤ c ^ 2 := by nlinarith [Nat.mul_le_mul_right (b ^ 2) hD, h.2.2.2.1]
  by_contra hc
  have : c ^ 2 ≤ 1 := (Nat.pow_le_one_iff (by omega)).mpr (by omega)
  omega

/-- The finite set of normalized Pell solutions `(a, b)` for a given `D` and `c`. -/
def normalizedPellSolutions (D c : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 c ×ˢ Finset.Icc 1 c).filter fun p ↦
    p.1 ^ 2 + D * p.2 ^ 2 = c ^ 2 ∧ Nat.gcd p.1 (Nat.gcd p.2 c) = 1

/-- Membership in `QuadraticAlgebra.normalizedPellSolutions` for `0 < D`. -/
@[simp]
theorem mem_normalizedPellSolutions {D c a b : ℕ} (hD : 0 < D) :
    (a, b) ∈ normalizedPellSolutions D c ↔ IsNormalizedPellSolution D a b c := by
  simp only [normalizedPellSolutions, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    isNormalizedPellSolution_iff]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, heq, hgcd⟩; exact ⟨ha1, hb1, by nlinarith, heq, hgcd⟩
  · rintro ⟨ha, hb, hc, heq, hgcd⟩; exact ⟨⟨⟨ha, by nlinarith⟩, ⟨hb, by nlinarith⟩⟩, heq, hgcd⟩

/-- There are no normalized Pell solutions with `c = 1` when `0 < D`. -/
@[simp]
theorem normalizedPellSolutions_one {D : ℕ} (hD : 0 < D) :
    normalizedPellSolutions D 1 = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_normalizedPellSolutions hD, Finset.notMem_empty, iff_false]
  exact fun h ↦ absurd (h.one_lt_c hD) (by omega)

/-- A triple `(a, b, c)` is a normalized Pythagorean triple if it is a normalized Pell solution
for `D = 1` satisfying `a ≤ b`. -/
def IsNormalizedPythagTriple (a b c : ℕ) : Prop :=
  IsNormalizedPellSolution 1 a b c ∧ a ≤ b

instance instDecidableIsNormalizedPythagTriple (a b c : ℕ) :
    Decidable (IsNormalizedPythagTriple a b c) :=
  inferInstanceAs (Decidable (IsNormalizedPellSolution 1 a b c ∧ a ≤ b))

/-- Characterization of `QuadraticAlgebra.IsNormalizedPythagTriple`. -/
@[simp, grind =]
theorem isNormalizedPythagTriple_iff {a b c : ℕ} :
    IsNormalizedPythagTriple a b c ↔ IsNormalizedPellSolution 1 a b c ∧ a ≤ b := Iff.rfl

/-- Every normalized Pythagorean triple `(a, b, c)` satisfies strict inequality `a < b`. -/
theorem IsNormalizedPythagTriple.lt {a b c : ℕ} (h : IsNormalizedPythagTriple a b c) : a < b := by
  refine lt_of_le_of_ne h.2 fun hab ↦ ?_
  have hcop := h.1.coprime
  rw [← hab, Nat.coprime_self] at hcop
  have heq := h.1.2.2.2.1
  rw [← hab, hcop, one_pow, one_mul] at heq
  have hc : c = 0 ∨ c = 1 ∨ c ≥ 2 := by omega
  rcases hc with rfl | rfl | hc2 <;> nlinarith

/-- The finite set of normalized Pythagorean triples `(a, b)` for a given hypotenuse `c`. -/
def normalizedPythagTriples (c : ℕ) : Finset (ℕ × ℕ) :=
  (normalizedPellSolutions 1 c).filter fun p ↦ p.1 ≤ p.2

/-- Membership in `QuadraticAlgebra.normalizedPythagTriples`. -/
@[simp]
theorem mem_normalizedPythagTriples {c a b : ℕ} :
    (a, b) ∈ normalizedPythagTriples c ↔ IsNormalizedPythagTriple a b c := by
  simp [normalizedPythagTriples, mem_normalizedPellSolutions Nat.one_pos,
    isNormalizedPythagTriple_iff]

/-- There are no normalized Pythagorean triples with hypotenuse `c = 1`. -/
@[simp]
theorem normalizedPythagTriples_one : normalizedPythagTriples 1 = ∅ := by
  simp [normalizedPythagTriples]

end NormalizedSolutions

/-! ### Maps between norm-one points and normalized triples -/

section PointTripleMaps

/-- Converts a normalized Pell solution `(a, b, c)` to the point `(a + b √(-D)) / c` in
`unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)`. -/
def ofPellSolution (D a b c : ℕ) (h : IsNormalizedPellSolution D a b c) :
    unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
  ⟨⟨(a : ℚ) / (c : ℚ), (b : ℚ) / (c : ℚ)⟩, by
    rw [mem_unitary_neg_natCast_iff]
    have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.2.2.1.ne'
    have hq : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by exact_mod_cast h.2.2.2.1
    field_simp; linarith⟩

@[simp]
theorem re_ofPellSolution {D a b c : ℕ} (h : IsNormalizedPellSolution D a b c) :
    ((ofPellSolution D a b c h : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
      QuadraticAlgebra ℚ (-(D : ℚ)) 0).re = (a : ℚ) / (c : ℚ) := rfl

@[simp]
theorem im_ofPellSolution {D a b c : ℕ} (h : IsNormalizedPellSolution D a b c) :
    ((ofPellSolution D a b c h : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
      QuadraticAlgebra ℚ (-(D : ℚ)) 0).im = (b : ℚ) / (c : ℚ) := rfl

private theorem reduced_ofPellSolution {D a b c : ℕ} (h : IsNormalizedPellSolution D a b c) :
    reducedDenom (ofPellSolution D a b c h : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c ∧
      reducedRe (ofPellSolution D a b c h : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = a ∧
      reducedIm (ofPellSolution D a b c h : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = b := by
  refine reduced_unique h.2.2.1 ?_ (by ext <;> simp)
  simpa [Int.natAbs_natCast] using h.2.2.2.2

@[simp]
theorem reducedDenom_ofPellSolution {D a b c : ℕ} (h : IsNormalizedPellSolution D a b c) :
    reducedDenom (ofPellSolution D a b c h : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c :=
  (reduced_ofPellSolution h).1

@[simp]
theorem reducedRe_ofPellSolution {D a b c : ℕ} (h : IsNormalizedPellSolution D a b c) :
    reducedRe (ofPellSolution D a b c h : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = a :=
  (reduced_ofPellSolution h).2.1

@[simp]
theorem reducedIm_ofPellSolution {D a b c : ℕ} (h : IsNormalizedPellSolution D a b c) :
    reducedIm (ofPellSolution D a b c h : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = b :=
  (reduced_ofPellSolution h).2.2

/-- The triple projection `pt(z) = (|a|, |b|, c)` for `z = (a + b √(-D)) / c`. -/
def pellTripleOfNormOne {D : ℕ} (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) : ℕ × ℕ × ℕ :=
  ((reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs,
    (reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs,
    reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0))

/-- Definitional formula for `QuadraticAlgebra.pellTripleOfNormOne`. -/
theorem pellTripleOfNormOne_def {D : ℕ} (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    pellTripleOfNormOne z =
      ((reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs,
        (reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs,
        reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) := rfl

@[simp]
theorem pellTripleOfNormOne_ofPellSolution {D a b c : ℕ} (h : IsNormalizedPellSolution D a b c) :
    pellTripleOfNormOne (ofPellSolution D a b c h) = (a, b, c) := by
  simp [pellTripleOfNormOne_def]

/-- Whenever both reduced coordinates of `z` are nonzero, `pellTripleOfNormOne z` is a
normalized Pell solution. -/
theorem isNormalizedPellSolution_pellTripleOfNormOne {D : ℕ}
    {z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)}
    (hre : reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ≠ 0)
    (him : reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ≠ 0) :
    IsNormalizedPellSolution D
      (pellTripleOfNormOne z).1 (pellTripleOfNormOne z).2.1 (pellTripleOfNormOne z).2.2 := by
  rw [pellTripleOfNormOne_def, isNormalizedPellSolution_iff]
  exact ⟨Int.natAbs_pos.mpr hre, Int.natAbs_pos.mpr him,
    reducedDenom_pos _, natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq z, gcd_reduced_eq_one _⟩

/-- The Pythagorean triple projection `pt(z) = (min |a| |b|, max |a| |b|, c)` for `D = 1`. -/
def pythagTripleOfNormOne (z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) : ℕ × ℕ × ℕ :=
  (min (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
      (reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs,
    max (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
      (reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs,
    reducedDenom (z : QuadraticAlgebra ℚ (-1 : ℚ) 0))

/-- Definitional formula for `QuadraticAlgebra.pythagTripleOfNormOne`. -/
theorem pythagTripleOfNormOne_def (z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    pythagTripleOfNormOne z =
      (min (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
          (reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs,
        max (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
          (reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs,
        reducedDenom (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)) := rfl

theorem pythagTripleOfNormOne_ofPellSolution {a b c : ℕ} (h : IsNormalizedPythagTriple a b c) :
    pythagTripleOfNormOne (ofPellSolution 1 a b c h.1) = (a, b, c) := by
  simp [pythagTripleOfNormOne_def, min_eq_left h.2, max_eq_right h.2]

/-- Whenever `1 < reducedDenom z` (for `D = 1`), `pythagTripleOfNormOne z` is a normalized
Pythagorean triple. -/
theorem isNormalizedPythagTriple_pythagTripleOfNormOne
    {z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)}
    (hc : 1 < reducedDenom (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    IsNormalizedPythagTriple
      (pythagTripleOfNormOne z).1 (pythagTripleOfNormOne z).2.1 (pythagTripleOfNormOne z).2.2 := by
  have ha0 : 0 < (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs :=
    Int.natAbs_pos.mpr (reducedRe_ne_zero_of_one_lt_reducedDenom_one hc)
  have hb0 : 0 < (reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs :=
    Int.natAbs_pos.mpr (reducedIm_ne_zero_of_one_lt_reducedDenom (D := 1) hc)
  have hsq := natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq (D := 1) z
  have hgcd := gcd_reduced_eq_one (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)
  rw [pythagTripleOfNormOne_def, isNormalizedPythagTriple_iff, isNormalizedPellSolution_iff]
  dsimp only
  rcases le_total (reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
      (reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact ⟨⟨ha0, hb0, reducedDenom_pos _, hsq, hgcd⟩, hab⟩
  · rw [min_eq_right hba, max_eq_left hba]
    refine ⟨⟨hb0, ha0, reducedDenom_pos _, by linarith, ?_⟩, hba⟩
    rw [← Nat.gcd_assoc, Nat.gcd_comm (reducedRe _).natAbs, Nat.gcd_assoc] at hgcd
    exact hgcd

/-- Explicit bijection between positive norm-one points of denominator `c` and
`normalizedPellSolutions D c`, for `0 < D`. -/
def equivNormalizedPellSolutionsOfDenom {D c : ℕ} (hD : 0 < D) :
    { z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) //
        reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c ∧
        0 < reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ∧
        0 < reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) } ≃
      normalizedPellSolutions D c where
  toFun z := ⟨((reducedRe (z.val : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs,
      (reducedIm (z.val : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs), by
    rw [mem_normalizedPellSolutions hD]
    have hsol := isNormalizedPellSolution_pellTripleOfNormOne z.property.2.1.ne' z.property.2.2.ne'
    simpa [pellTripleOfNormOne_def, z.property.1] using hsol⟩
  invFun p := ⟨ofPellSolution D p.val.1 p.val.2 c ((mem_normalizedPellSolutions hD).mp p.property),
    by
    have hsol := (mem_normalizedPellSolutions hD).mp p.property
    simp [hsol.1, hsol.2.1]⟩
  left_inv z := by
    ext1; apply Subtype.ext
    have hre : ((reducedRe (z.val : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs : ℚ) =
        (reducedRe (z.val : QuadraticAlgebra ℚ (-(D : ℚ)) 0) : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg z.property.2.1.le]
    have him : ((reducedIm (z.val : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs : ℚ) =
        (reducedIm (z.val : QuadraticAlgebra ℚ (-(D : ℚ)) 0) : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg z.property.2.2.le]
    conv_rhs => rw [eq_mk_reduced (z.val : QuadraticAlgebra ℚ (-(D : ℚ)) 0)]
    apply QuadraticAlgebra.ext
    · rw [re_ofPellSolution]; dsimp only; rw [hre, z.property.1]
    · rw [im_ofPellSolution]; dsimp only; rw [him, z.property.1]
  right_inv p := by ext <;> simp

/-- Explicit bijection between second-octant norm-one points of denominator `c` (`0 < x ≤ y`)
and `normalizedPythagTriples c`. -/
def equivNormalizedPythagTriplesOfDenom {c : ℕ} :
    { z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) //
        reducedDenom (z : QuadraticAlgebra ℚ (-1 : ℚ) 0) = c ∧
        0 < reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0) ∧
        reducedRe (z : QuadraticAlgebra ℚ (-1 : ℚ) 0) ≤
          reducedIm (z : QuadraticAlgebra ℚ (-1 : ℚ) 0) } ≃
      normalizedPythagTriples c where
  toFun z := ⟨((reducedRe (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs,
      (reducedIm (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs), by
    rw [mem_normalizedPythagTriples, isNormalizedPythagTriple_iff, isNormalizedPellSolution_iff]
    have hre0 := z.property.2.1
    have him0 : 0 < reducedIm (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0) :=
      lt_of_lt_of_le hre0 z.property.2.2
    have hle : (reducedRe (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs ≤
        (reducedIm (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs := by
      zify; rw [abs_of_pos hre0, abs_of_pos him0]; exact z.property.2.2
    have hc_pos := reducedDenom_pos (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0)
    have hsq := natAbs_reducedRe_sq_add_mul_natAbs_reducedIm_sq (D := 1) z.val
    have hgcd := gcd_reduced_eq_one (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0)
    rw [z.property.1] at hc_pos hsq hgcd
    exact ⟨⟨Int.natAbs_pos.mpr hre0.ne', Int.natAbs_pos.mpr him0.ne', hc_pos, hsq, hgcd⟩, hle⟩⟩
  invFun p := ⟨ofPellSolution 1 p.val.1 p.val.2 c (mem_normalizedPythagTriples.mp p.property).1, by
    have hsol := mem_normalizedPythagTriples.mp p.property
    simp [hsol.1.1, hsol.2]⟩
  left_inv z := by
    ext1; apply Subtype.ext
    have hre : ((reducedRe (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs : ℚ) =
        (reducedRe (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0) : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg z.property.2.1.le]
    have him : ((reducedIm (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs : ℚ) =
        (reducedIm (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0) : ℚ) := by
      rw [← Int.cast_natCast,
        Int.natAbs_of_nonneg (lt_of_lt_of_le z.property.2.1 z.property.2.2).le]
    conv_rhs => rw [eq_mk_reduced (z.val : QuadraticAlgebra ℚ (-1 : ℚ) 0)]
    apply QuadraticAlgebra.ext
    · rw [re_ofPellSolution]; dsimp only; rw [hre, z.property.1]
    · rw [im_ofPellSolution]; dsimp only; rw [him, z.property.1]
  right_inv p := by ext <;> simp

end PointTripleMaps

/-! ### Positive and negative sanity witnesses -/

section Examples

/-- Positive witness: `(3, 4, 5)` is a normalized Pythagorean triple. -/
theorem isNormalizedPythagTriple_three_four_five : IsNormalizedPythagTriple 3 4 5 := by decide

/-- Positive witness: `(4, 1, 11)` is a normalized Pell solution for `D = 105`. -/
theorem isNormalizedPellSolution_105_four_one_eleven :
    IsNormalizedPellSolution 105 4 1 11 := by decide

/-- Negative witness: `(2, 2, 4)` fails normalization for `D = 3`. -/
theorem not_isNormalizedPellSolution_three_two_two_four :
    ¬ IsNormalizedPellSolution 3 2 2 4 := by decide

end Examples

end QuadraticAlgebra
