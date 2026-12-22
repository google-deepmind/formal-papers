module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Group.GeometryOfNumbers

/-!
# Complex Diophantine Approximation in `ℂ` and Planar Rectangle Packing

This module develops Dirichlet/Minkowski-type Diophantine approximation of complex numbers
$\theta \in \mathbb{C} \setminus \mathbb{Q}(i)$ by coprime Gaussian rationals $a / q$
($a, q \in \mathbb{Z}[i]$) via Minkowski's convex body theorem in $\mathbb{R}^4$, together with
elementary planar rectangle packing bounds for separated point sets:

1. **Gaussian rationals (`GaussianInt.IsGaussianRational`)**: membership in $\mathbb{Q}(i)$,
   closure under field operations and complex conjugation, invariance under $\mathbb{Z}[i]$-shifts,
   equivalence with rational real parts on $\mathbb{R} \subseteq \mathbb{C}$, and
   $\sqrt{2} \notin \mathbb{Q}(i)$.
2. **Complex Diophantine approximants (`GaussianInt.IsHurwitzApproximant`) and denominator
   sequences**: coprime approximations $\|\theta - a / q\| \le C \|q\|^{-2}$, monotonicity in $C$,
   the division-free reformulation $\|q \theta - a\| \le C \|q\|^{-1}$, existence of infinitely
   many coprime approximants with constant $C = 1$ for every $\theta \notin \mathbb{Q}(i)$ via
   Minkowski's theorem on the $4$-dimensional Euclidean ball of radius $\sqrt{2}$ (note that
   Hurwitz's sharp theorem over $\mathbb{Q}(i)$ has optimal constant $1 / \sqrt{3}$), and the
   canonical strictly increasing divergent denominator sequence `GaussianInt.hurwitzDenSeq` along
   with positive-exponent powers $k \mapsto \|q_k\|^d$ (and the specialization
   `GaussianInt.hurwitzScaleSeq` at $d = 12$).
3. **Planar rectangle packing (`GaussianInt.card_le_of_linf_separated_rect`,
   `GaussianInt.card_le_of_norm_separated_rect`)**: upper bounds on the cardinality of
   $\ell_\infty$-separated and Euclidean-separated finite subsets of $[x_0, x_0 + \Delta_1] \times
   [y_0, y_0 + \Delta_2] \subseteq \mathbb{C}$.

## Main declarations

- `GaussianInt.IsGaussianRational`, `GaussianInt.isGaussianRational_iff`,
  `GaussianInt.isGaussianRational_gaussianIntCast`, `GaussianInt.isGaussianRational_ratCast`,
  `GaussianInt.isGaussianRational_zero`, `GaussianInt.not_isGaussianRational_add_gaussianInt`,
  `GaussianInt.not_isGaussianRational_sqrt_two`: predicate and API for $\mathbb{Q}(i) \subseteq
  \mathbb{C}$.
- `GaussianInt.IsHurwitzApproximant`, `GaussianInt.isHurwitzApproximant_iff`,
  `GaussianInt.IsHurwitzApproximant.mono`, `GaussianInt.IsHurwitzApproximant.norm_mul_sub_le`:
  coprime Gaussian rational approximation predicate and API.
- `GaussianInt.exists_isHurwitzApproximant_gt`, `GaussianInt.infinite_exists_isHurwitzApproximant`:
  Dirichlet/Minkowski-type complex Diophantine approximation bound with constant $C = 1$ for
  $\theta \notin \mathbb{Q}(i)$.
- `GaussianInt.hurwitzDenSeq`, `GaussianInt.hurwitzNumSeq`,
  `GaussianInt.isHurwitzApproximant_hurwitzSeq`, `GaussianInt.two_le_norm_hurwitzDenSeq`,
  `GaussianInt.strictMono_norm_hurwitzDenSeq`, `GaussianInt.tendsto_norm_hurwitzDenSeq`,
  `GaussianInt.strictMono_norm_hurwitzDenSeq_pow`, `GaussianInt.tendsto_norm_hurwitzDenSeq_pow`,
  `GaussianInt.norm_hurwitzDenSeq_pow_two_mul`, `GaussianInt.hurwitzScaleSeq`,
  `GaussianInt.strictMono_hurwitzScaleSeq`, `GaussianInt.tendsto_hurwitzScaleSeq`: strictly
  increasing divergent sequence of coprime approximants and positive powers $\|q_k\|^d$.
- `GaussianInt.card_le_of_linf_separated_rect`, `GaussianInt.card_le_of_norm_separated_rect`:
  $\ell_\infty$- and Euclidean-separated planar rectangle packing bounds.
-/

public section

namespace GaussianInt

open Filter

/-! ### Gaussian rationals in `ℂ` -/

/-- A complex number $\theta \in \mathbb{C}$ is a *Gaussian rational* ($\theta \in \mathbb{Q}(i)$)
if it can be written as $\theta = a / q$ for Gaussian integers $a, q \in \mathbb{Z}[i]$ with
$q \ne 0$. -/
@[expose] def IsGaussianRational (θ : ℂ) : Prop :=
  ∃ a q : GaussianInt, q ≠ 0 ∧ θ = (a : ℂ) / (q : ℂ)

/-- Characterization of `GaussianInt.IsGaussianRational`. -/
theorem isGaussianRational_iff (θ : ℂ) :
    IsGaussianRational θ ↔ ∃ a q : GaussianInt, q ≠ 0 ∧ θ = (a : ℂ) / (q : ℂ) :=
  Iff.rfl

/-- Division-free characterization of `GaussianInt.IsGaussianRational`. -/
theorem isGaussianRational_iff_mul (θ : ℂ) :
    IsGaussianRational θ ↔ ∃ a q : GaussianInt, q ≠ 0 ∧ (q : ℂ) * θ = (a : ℂ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, q, hq, rfl⟩
    have hqC : (q : ℂ) ≠ 0 := toComplex_eq_zero.not.mpr hq
    exact ⟨a, q, hq, mul_div_cancel₀ _ hqC⟩
  · rintro ⟨a, q, hq, hmul⟩
    have hqC : (q : ℂ) ≠ 0 := toComplex_eq_zero.not.mpr hq
    exact ⟨a, q, hq, (eq_div_iff hqC).mpr (by rw [mul_comm, hmul])⟩

/-- Every Gaussian integer cast to `ℂ` is a Gaussian rational. -/
@[simp]
theorem isGaussianRational_gaussianIntCast (a : GaussianInt) : IsGaussianRational (a : ℂ) :=
  ⟨a, 1, one_ne_zero, by simp [toComplex_one]⟩

/-- Every rational number cast to `ℂ` is a Gaussian rational. -/
@[simp]
theorem isGaussianRational_ratCast (r : ℚ) : IsGaussianRational (r : ℂ) := by
  refine ⟨(r.num : GaussianInt), (r.den : GaussianInt), ?_, ?_⟩
  · exact_mod_cast r.den_nz
  · have hden : ((r.den : GaussianInt) : ℂ) = (r.den : ℂ) := by
      simp
    have hnum : ((r.num : GaussianInt) : ℂ) = (r.num : ℂ) := by
      simp
    rw [hnum, hden, ← Rat.cast_def]

/-- Every integer cast to `ℂ` is a Gaussian rational. -/
@[simp]
theorem isGaussianRational_intCast (n : ℤ) : IsGaussianRational (n : ℂ) := by
  simpa using isGaussianRational_ratCast (n : ℚ)

/-- Every natural number cast to `ℂ` is a Gaussian rational. -/
@[simp]
theorem isGaussianRational_natCast (n : ℕ) : IsGaussianRational (n : ℂ) := by
  simpa using isGaussianRational_ratCast (n : ℚ)

/-- Zero is a Gaussian rational. -/
@[simp]
theorem isGaussianRational_zero : IsGaussianRational 0 := by
  simpa using isGaussianRational_gaussianIntCast 0

/-- One is a Gaussian rational. -/
@[simp]
theorem isGaussianRational_one : IsGaussianRational 1 := by
  simpa using isGaussianRational_gaussianIntCast 1

/-- The imaginary unit `Complex.I` is a Gaussian rational. -/
@[simp]
theorem isGaussianRational_I : IsGaussianRational Complex.I := by
  simpa [toComplex_def] using isGaussianRational_gaussianIntCast ⟨0, 1⟩

/-- Negation preserves `GaussianInt.IsGaussianRational`. -/
theorem IsGaussianRational.neg {θ : ℂ} (h : IsGaussianRational θ) :
    IsGaussianRational (-θ) := by
  obtain ⟨a, q, hq, rfl⟩ := h
  exact ⟨-a, q, hq, by rw [toComplex_neg, neg_div]⟩

/-- A complex number is Gaussian rational if and only if its negation is. -/
@[simp]
theorem isGaussianRational_neg_iff (θ : ℂ) :
    IsGaussianRational (-θ) ↔ IsGaussianRational θ :=
  ⟨fun h ↦ by simpa using h.neg, IsGaussianRational.neg⟩

/-- Addition preserves `GaussianInt.IsGaussianRational`. -/
theorem IsGaussianRational.add {θ₁ θ₂ : ℂ} (h₁ : IsGaussianRational θ₁)
    (h₂ : IsGaussianRational θ₂) : IsGaussianRational (θ₁ + θ₂) := by
  obtain ⟨a₁, q₁, hq₁, rfl⟩ := h₁
  obtain ⟨a₂, q₂, hq₂, rfl⟩ := h₂
  have hq₁C : (q₁ : ℂ) ≠ 0 := toComplex_eq_zero.not.mpr hq₁
  have hq₂C : (q₂ : ℂ) ≠ 0 := toComplex_eq_zero.not.mpr hq₂
  refine ⟨a₁ * q₂ + a₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
  rw [toComplex_add, toComplex_mul, toComplex_mul, toComplex_mul]
  field_simp

/-- Subtraction preserves `GaussianInt.IsGaussianRational`. -/
theorem IsGaussianRational.sub {θ₁ θ₂ : ℂ} (h₁ : IsGaussianRational θ₁)
    (h₂ : IsGaussianRational θ₂) : IsGaussianRational (θ₁ - θ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Multiplication preserves `GaussianInt.IsGaussianRational`. -/
theorem IsGaussianRational.mul {θ₁ θ₂ : ℂ} (h₁ : IsGaussianRational θ₁)
    (h₂ : IsGaussianRational θ₂) : IsGaussianRational (θ₁ * θ₂) := by
  obtain ⟨a₁, q₁, hq₁, rfl⟩ := h₁
  obtain ⟨a₂, q₂, hq₂, rfl⟩ := h₂
  refine ⟨a₁ * a₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
  rw [toComplex_mul, toComplex_mul, div_mul_div_comm]

/-- Multiplicative inversion preserves `GaussianInt.IsGaussianRational`. -/
theorem IsGaussianRational.inv {θ : ℂ} (h : IsGaussianRational θ) :
    IsGaussianRational θ⁻¹ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  · obtain ⟨a, q, _, rfl⟩ := h
    have ha : a ≠ 0 := by
      rintro rfl
      simp [toComplex_zero] at hθ
    exact ⟨q, a, ha, by rw [inv_div]⟩

/-- A complex number is Gaussian rational if and only if its inverse is. -/
@[simp]
theorem isGaussianRational_inv_iff (θ : ℂ) :
    IsGaussianRational θ⁻¹ ↔ IsGaussianRational θ :=
  ⟨fun h ↦ by simpa using h.inv, IsGaussianRational.inv⟩

/-- Division preserves `GaussianInt.IsGaussianRational`. -/
theorem IsGaussianRational.div {θ₁ θ₂ : ℂ} (h₁ : IsGaussianRational θ₁)
    (h₂ : IsGaussianRational θ₂) : IsGaussianRational (θ₁ / θ₂) := by
  rw [div_eq_mul_inv]
  exact h₁.mul h₂.inv

/-- Complex conjugation preserves `GaussianInt.IsGaussianRational`. -/
theorem IsGaussianRational.conj {θ : ℂ} (h : IsGaussianRational θ) :
    IsGaussianRational (starRingEnd ℂ θ) := by
  obtain ⟨a, q, hq, rfl⟩ := h
  refine ⟨star a, star q, star_ne_zero.mpr hq, ?_⟩
  rw [map_div₀, toComplex_star, toComplex_star]

/-- Shifting by a Gaussian integer preserves `GaussianInt.IsGaussianRational`. -/
@[simp]
theorem isGaussianRational_add_gaussianInt_iff (θ : ℂ) (z : GaussianInt) :
    IsGaussianRational (θ + (z : ℂ)) ↔ IsGaussianRational θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add (isGaussianRational_gaussianIntCast z)⟩
  simpa using h.sub (isGaussianRational_gaussianIntCast z)

/-- Shifting a non-Gaussian-rational number by a Gaussian integer stays outside `ℚ(i)`. -/
theorem not_isGaussianRational_add_gaussianInt {θ : ℂ} (hθ : ¬ IsGaussianRational θ)
    (z : GaussianInt) : ¬ IsGaussianRational (θ + (z : ℂ)) :=
  fun h ↦ hθ ((isGaussianRational_add_gaussianInt_iff θ z).mp h)

/-- A real number cast to `ℂ` is a Gaussian rational if and only if it is rational. -/
theorem isGaussianRational_realCast_iff {x : ℝ} :
    IsGaussianRational (x : ℂ) ↔ ¬ Irrational x := by
  refine ⟨fun h hirr ↦ ?_, fun hrat ↦ ?_⟩
  · obtain ⟨a, q, hq, hmul⟩ := (isGaussianRational_iff_mul (x : ℂ)).mp h
    have hmul' : (q.norm : ℂ) * (x : ℂ) = ((a * star q : GaussianInt) : ℂ) := by
      calc (q.norm : ℂ) * (x : ℂ)
          = ((q.norm : GaussianInt) : ℂ) * (x : ℂ) := by rw [map_intCast]
        _ = ((q * star q : GaussianInt) : ℂ) * (x : ℂ) := by rw [Zsqrtd.norm_eq_mul_conj]
        _ = ((star q : GaussianInt) : ℂ) * ((q : ℂ) * (x : ℂ)) := by
            rw [toComplex_mul]; ring
        _ = ((star q : GaussianInt) : ℂ) * (a : ℂ) := by rw [hmul]
        _ = ((a * star q : GaussianInt) : ℂ) := by rw [toComplex_mul]; ring
    have hre : (q.norm : ℝ) * x = ((a * star q).re : ℝ) := by
      have hreC := congrArg Complex.re hmul'
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re,
        ← intCast_re] at hreC
      exact hreC
    have hqn : q.norm ≠ 0 := (norm_pos.mpr hq).ne'
    have hqnR : (q.norm : ℝ) ≠ 0 := by exact_mod_cast hqn
    refine (irrational_iff_ne_rational x).mp hirr (a * star q).re q.norm hqn ?_
    exact (eq_div_iff hqnR).mpr (by rw [mul_comm, hre])
  · obtain ⟨r, rfl⟩ := not_not.mp hrat
    simp

/-- The real number `√2` cast to `ℂ` is not a Gaussian rational. -/
theorem not_isGaussianRational_sqrt_two : ¬ IsGaussianRational ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [isGaussianRational_realCast_iff, not_not]
  exact irrational_sqrt_two

/-- There exists a Gaussian rational number in `ℂ`. -/
theorem exists_isGaussianRational : ∃ θ : ℂ, IsGaussianRational θ :=
  ⟨1, isGaussianRational_one⟩

/-- There exists a complex number outside `ℚ(i)`. -/
theorem exists_not_isGaussianRational : ∃ θ : ℂ, ¬ IsGaussianRational θ :=
  ⟨((Real.sqrt 2 : ℝ) : ℂ), not_isGaussianRational_sqrt_two⟩

/-! ### Hurwitz approximants and Minkowski's complex approximation theorem -/

/-- A pair `(a, q)` of Gaussian integers is a `C`-Hurwitz approximant to `θ : ℂ` if `q ≠ 0`,
`a` and `q` are coprime in `ℤ[i]`, and
`‖θ - (a : ℂ) / (q : ℂ)‖ ≤ C * ‖(q : ℂ)‖ ^ (-2 : ℤ)`. -/
@[expose] def IsHurwitzApproximant (C : ℝ) (θ : ℂ) (a q : GaussianInt) : Prop :=
  q ≠ 0 ∧ IsCoprime a q ∧
    ‖θ - (a : ℂ) / (q : ℂ)‖ ≤ C * ‖(q : ℂ)‖ ^ (-2 : ℤ)

/-- Characterization of `GaussianInt.IsHurwitzApproximant`. -/
theorem isHurwitzApproximant_iff (C : ℝ) (θ : ℂ) (a q : GaussianInt) :
    IsHurwitzApproximant C θ a q ↔ q ≠ 0 ∧ IsCoprime a q ∧
      ‖θ - (a : ℂ) / (q : ℂ)‖ ≤ C * ‖(q : ℂ)‖ ^ (-2 : ℤ) :=
  Iff.rfl

/-- Division-free characterization of `GaussianInt.IsHurwitzApproximant`. -/
theorem isHurwitzApproximant_iff_norm_mul_sub_le {C : ℝ} {θ : ℂ} {a q : GaussianInt} :
    IsHurwitzApproximant C θ a q ↔ q ≠ 0 ∧ IsCoprime a q ∧
      ‖(q : ℂ) * θ - (a : ℂ)‖ ≤ C * ‖(q : ℂ)‖⁻¹ := by
  rw [isHurwitzApproximant_iff]
  refine and_congr_right fun hq ↦ and_congr_right fun _ ↦ ?_
  have hqC : (q : ℂ) ≠ 0 := toComplex_eq_zero.not.mpr hq
  have hqnorm : 0 < ‖(q : ℂ)‖ := norm_pos_iff.mpr hqC
  have hid :
      ‖(q : ℂ) * θ - (a : ℂ)‖ = ‖(q : ℂ)‖ * ‖θ - (a : ℂ) / (q : ℂ)‖ := by
    rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hqC]
  have hzpow : ‖(q : ℂ)‖ * (C * ‖(q : ℂ)‖ ^ (-2 : ℤ)) = C * ‖(q : ℂ)‖⁻¹ := by
    rw [mul_left_comm, ← zpow_one_add₀ hqnorm.ne', show (1 : ℤ) + (-2 : ℤ) = -1 by norm_num,
      zpow_neg_one]
  rw [hid, ← mul_le_mul_iff_right₀ hqnorm, hzpow]

/-- The denominator of a Hurwitz approximant is nonzero. -/
theorem IsHurwitzApproximant.ne_zero {C : ℝ} {θ : ℂ} {a q : GaussianInt}
    (h : IsHurwitzApproximant C θ a q) : q ≠ 0 :=
  h.1

/-- Numerator and denominator of a Hurwitz approximant are coprime in `ℤ[i]`. -/
theorem IsHurwitzApproximant.isCoprime {C : ℝ} {θ : ℂ} {a q : GaussianInt}
    (h : IsHurwitzApproximant C θ a q) : IsCoprime a q :=
  h.2.1

/-- The inequality `‖θ - (a : ℂ) / (q : ℂ)‖ ≤ C * ‖(q : ℂ)‖ ^ (-2 : ℤ)`
of a Hurwitz approximant. -/
theorem IsHurwitzApproximant.norm_sub_div_le {C : ℝ} {θ : ℂ} {a q : GaussianInt}
    (h : IsHurwitzApproximant C θ a q) :
    ‖θ - (a : ℂ) / (q : ℂ)‖ ≤ C * ‖(q : ℂ)‖ ^ (-2 : ℤ) :=
  h.2.2

/-- Division-free form `‖(q : ℂ) * θ - (a : ℂ)‖ ≤ C * ‖(q : ℂ)‖⁻¹`
of a Hurwitz approximant. -/
theorem IsHurwitzApproximant.norm_mul_sub_le {C : ℝ} {θ : ℂ} {a q : GaussianInt}
    (h : IsHurwitzApproximant C θ a q) :
    ‖(q : ℂ) * θ - (a : ℂ)‖ ≤ C * ‖(q : ℂ)‖⁻¹ :=
  (isHurwitzApproximant_iff_norm_mul_sub_le.mp h).2.2

/-- Monotonicity of `GaussianInt.IsHurwitzApproximant` in the constant `C`. -/
theorem IsHurwitzApproximant.mono {C₁ C₂ : ℝ} {θ : ℂ} {a q : GaussianInt}
    (h : IsHurwitzApproximant C₁ θ a q) (hC : C₁ ≤ C₂) :
    IsHurwitzApproximant C₂ θ a q :=
  ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

/-- Only finitely many Gaussian integers lie in any closed disk `‖(q : ℂ)‖ ≤ R`. -/
theorem finite_norm_le (R : ℝ) : {q : GaussianInt | ‖(q : ℂ)‖ ≤ R}.Finite := by
  have hcomp : (Metric.closedBall (0 : ℂ) R)ᶜ ∈ cocompact ℂ :=
    (isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact
  have hcof :
      ((↑) : GaussianInt → ℂ) ⁻¹' (Metric.closedBall (0 : ℂ) R)ᶜ ∈ cofinite :=
    tendsto_toComplex_cofinite_cocompact hcomp
  have hfin : (((↑) : GaussianInt → ℂ) ⁻¹' Metric.closedBall (0 : ℂ) R).Finite := by
    simpa [mem_cofinite] using hcof
  exact hfin.subset fun _ hq ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hq

/-- Coprime reduction in `ℤ[i]`: dividing `(a, q)` with `q ≠ 0` by `gcd a q` preserves the
quotient `(a : ℂ) / (q : ℂ)`, yields a coprime pair `(a', q')`, and does not increase
`‖(q : ℂ)‖` or `‖(q : ℂ) * θ - (a : ℂ)‖`. -/
private lemma exists_coprime_reduction (θ : ℂ) {a q : GaussianInt} (hq : q ≠ 0) :
    ∃ a' q' : GaussianInt, q' ≠ 0 ∧ IsCoprime a' q' ∧
      ‖(q' : ℂ)‖ ≤ ‖(q : ℂ)‖ ∧
      ‖(q' : ℂ) * θ - (a' : ℂ)‖ ≤ ‖(q : ℂ) * θ - (a : ℂ)‖ ∧
      ‖(q' : ℂ)‖ * ‖(q' : ℂ) * θ - (a' : ℂ)‖ ≤
        ‖(q : ℂ)‖ * ‖(q : ℂ) * θ - (a : ℂ)‖ := by
  let g : GaussianInt := EuclideanDomain.gcd a q
  have hga : g ∣ a := EuclideanDomain.gcd_dvd_left a q
  have hgq : g ∣ q := EuclideanDomain.gcd_dvd_right a q
  have hg : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_dvd_iff] at hgq
    exact hq hgq
  let a' : GaussianInt := a / g
  let q' : GaussianInt := q / g
  have ha_eq : g * a' = a := EuclideanDomain.mul_div_cancel' hg hga
  have hq_eq : g * q' = q := EuclideanDomain.mul_div_cancel' hg hgq
  have hq' : q' ≠ 0 := by
    intro hq'0
    apply hq
    rw [← hq_eq, hq'0, mul_zero]
  have hcop : IsCoprime a' q' := by
    refine ⟨EuclideanDomain.gcdA a q, EuclideanDomain.gcdB a q, ?_⟩
    apply mul_left_cancel₀ hg
    calc g * (EuclideanDomain.gcdA a q * a' + EuclideanDomain.gcdB a q * q')
        = (g * a') * EuclideanDomain.gcdA a q + (g * q') * EuclideanDomain.gcdB a q := by ring
      _ = a * EuclideanDomain.gcdA a q + q * EuclideanDomain.gcdB a q := by rw [ha_eq, hq_eq]
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab a q).symm
      _ = g * 1 := (mul_one g).symm
  have hg_norm : (1 : ℝ) ≤ ‖(g : ℂ)‖ := by
    have hgn : (1 : ℤ) ≤ g.norm := norm_pos.mpr hg
    have hgsq : (1 : ℝ) ≤ ‖(g : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← intCast_real_norm]
      exact_mod_cast hgn
    nlinarith [_root_.norm_nonneg (g : ℂ)]
  have hq_norm : ‖(q : ℂ)‖ = ‖(g : ℂ)‖ * ‖(q' : ℂ)‖ := by
    rw [← hq_eq, toComplex_mul, norm_mul]
  have herr_norm :
      ‖(q : ℂ) * θ - (a : ℂ)‖ = ‖(g : ℂ)‖ * ‖(q' : ℂ) * θ - (a' : ℂ)‖ := by
    calc ‖(q : ℂ) * θ - (a : ℂ)‖
        = ‖(g : ℂ) * ((q' : ℂ) * θ - (a' : ℂ))‖ := by
          congr 1
          rw [← hq_eq, ← ha_eq, toComplex_mul, toComplex_mul]
          ring
      _ = ‖(g : ℂ)‖ * ‖(q' : ℂ) * θ - (a' : ℂ)‖ := norm_mul _ _
  refine ⟨a', q', hq', hcop, ?_, ?_, ?_⟩
  · exact hq_norm ▸ le_mul_of_one_le_left (_root_.norm_nonneg _) hg_norm
  · exact herr_norm ▸ le_mul_of_one_le_left (_root_.norm_nonneg _) hg_norm
  · rw [hq_norm, herr_norm]
    have hg_sq : 1 ≤ ‖(g : ℂ)‖ * ‖(g : ℂ)‖ := by nlinarith
    calc ‖(q' : ℂ)‖ * ‖(q' : ℂ) * θ - (a' : ℂ)‖
        ≤ (‖(g : ℂ)‖ * ‖(g : ℂ)‖) *
            (‖(q' : ℂ)‖ * ‖(q' : ℂ) * θ - (a' : ℂ)‖) :=
          le_mul_of_one_le_left (by positivity) hg_sq
      _ = (‖(g : ℂ)‖ * ‖(q' : ℂ)‖) *
          (‖(g : ℂ)‖ * ‖(q' : ℂ) * θ - (a' : ℂ)‖) := by ring

/-- Volume lower bound `2^4 ≤ vol(B₄(0, √2))` in `ℝ⁴`. -/
private lemma volume_closedBall_fin4_sqrt2 :
    (2 : ENNReal) ^ Fintype.card (Fin 4) ≤
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) √2) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by simp
  have hvol := InnerProductSpace.volume_closedBall_of_dim_even (k := 2) hdim 0 √2
  rw [hvol, hdim, show (2 : ℕ) * 2 = 4 from rfl, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2)]
  have hsq2 : √2 ^ 4 = 4 := by
    calc √2 ^ 4 = (√2 ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 4 := by norm_num
  rw [hsq2, ← ENNReal.ofReal_mul (by norm_num)]
  have hpi : (16 : ℝ) ≤ 4 * (Real.pi ^ 2 / (Nat.factorial 2 : ℝ)) := by
    rw [Nat.factorial_two]
    norm_num
    nlinarith [Real.pi_gt_three]
  have h16 : (2 : ENNReal) ^ Fintype.card (Fin 4) = ENNReal.ofReal 16 := by norm_num
  rw [h16]
  exact ENNReal.ofReal_le_ofReal hpi

/-- The involutive shear `(q, a) ↦ (q, q θ - a)` on `ℝ⁴`. -/
private def minkowskiShear (θ : ℂ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v 0, v 1, θ.re * v 0 - θ.im * v 1 - v 2, θ.im * v 0 + θ.re * v 1 - v 3]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma minkowskiShear_apply (θ : ℂ) (v : Fin 4 → ℝ) :
    minkowskiShear θ v =
      ![v 0, v 1, θ.re * v 0 - θ.im * v 1 - v 2, θ.im * v 0 + θ.re * v 1 - v 3] :=
  rfl

private lemma minkowskiShear_involutive (θ : ℂ) : Function.Involutive (minkowskiShear θ) := by
  intro v
  ext i
  fin_cases i <;> simp [minkowskiShear_apply]

private lemma det_minkowskiShear_sq (θ : ℂ) :
    LinearMap.det (minkowskiShear θ) * LinearMap.det (minkowskiShear θ) = 1 := by
  have hcomp : minkowskiShear θ ∘ₗ minkowskiShear θ = LinearMap.id :=
    LinearMap.ext (minkowskiShear_involutive θ)
  have h2 := congrArg LinearMap.det hcomp
  rwa [LinearMap.det_comp, LinearMap.det_id] at h2

/-- Diagonal scaling `(q, a) ↦ (T⁻¹ q, T a)` on `ℝ⁴`. -/
private noncomputable def minkowskiScale (T : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  Matrix.mulVecLin (Matrix.diagonal ![T⁻¹, T⁻¹, T, T])

private lemma minkowskiScale_apply (T : ℝ) (v : Fin 4 → ℝ) (i : Fin 4) :
    minkowskiScale T v i = ![T⁻¹, T⁻¹, T, T] i * v i := by
  rw [minkowskiScale, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]

private lemma det_minkowskiScale (T : ℝ) (hT : T ≠ 0) :
    LinearMap.det (minkowskiScale T) = 1 := by
  rw [minkowskiScale, Matrix.det_mulVecLin, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [hT]

private lemma minkowskiScale_inv_mul {T : ℝ} (hT : T ≠ 0) (v : Fin 4 → ℝ) :
    minkowskiScale T⁻¹ (minkowskiScale T v) = v := by
  ext i
  rw [minkowskiScale_apply, minkowskiScale_apply]
  fin_cases i <;> simp [hT]

private lemma minkowskiScale_mul_inv {T : ℝ} (hT : T ≠ 0) (v : Fin 4 → ℝ) :
    minkowskiScale T (minkowskiScale T⁻¹ v) = v := by
  ext i
  rw [minkowskiScale_apply, minkowskiScale_apply]
  fin_cases i <;> simp [hT]

/-- Combined shear-and-scale linear map `(q, a) ↦ (T⁻¹ q, T (q θ - a))` on `ℝ⁴`. -/
private noncomputable def minkowskiMap (θ : ℂ) (T : ℝ) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  minkowskiScale T ∘ₗ minkowskiShear θ

private lemma det_minkowskiMap_abs (θ : ℂ) {T : ℝ} (hT : T ≠ 0) :
    |LinearMap.det (minkowskiMap θ T)| = 1 := by
  rw [minkowskiMap, LinearMap.det_comp, det_minkowskiScale T hT, one_mul]
  have hsq : |LinearMap.det (minkowskiShear θ)| ^ 2 = 1 := by
    rw [sq_abs, sq]
    exact det_minkowskiShear_sq θ
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp hsq

/-- Closed Euclidean ball of radius `√2` pulled back to `Fin 4 → ℝ`. -/
private noncomputable def minkowskiBall4 : Set (Fin 4 → ℝ) :=
  WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) √2

private lemma mem_minkowskiBall4_iff (v : Fin 4 → ℝ) :
    v ∈ minkowskiBall4 ↔
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 4))‖ ≤ √2 := by
  rw [minkowskiBall4, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]

private lemma neg_mem_minkowskiBall4 {v : Fin 4 → ℝ} (hv : v ∈ minkowskiBall4) :
    -v ∈ minkowskiBall4 := by
  rw [mem_minkowskiBall4_iff] at hv ⊢
  simpa only [WithLp.toLp_neg, norm_neg] using hv

private lemma convex_minkowskiBall4 : Convex ℝ minkowskiBall4 := by
  intro x hx y hy a b ha hb hab
  rw [mem_minkowskiBall4_iff] at hx hy ⊢
  rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) √2
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy) ha hb hab

private lemma isCompact_minkowskiBall4 : IsCompact minkowskiBall4 := by
  have hpre : minkowskiBall4 =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm ⁻¹'
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) √2 := by
    rw [minkowskiBall4, PiLp.coe_symm_continuousLinearEquiv]
  rw [hpre]
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 4 ↦ ℝ)).symm.toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall 0 √2)

private lemma volume_minkowskiBall4 :
    (2 : ENNReal) ^ Fintype.card (Fin 4) ≤ MeasureTheory.volume minkowskiBall4 := by
  have hvol : MeasureTheory.volume minkowskiBall4 =
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) √2) :=
    (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) √2)
      measurableSet_closedBall.nullMeasurableSet
  rw [hvol]
  exact volume_closedBall_fin4_sqrt2

private lemma exists_nonzero_int_vec_minkowski (θ : ℂ) {T : ℝ} (hT : 0 < T) :
    ∃ z : Fin 4 → ℤ, z ≠ 0 ∧
      ‖(WithLp.toLp 2 (minkowskiMap θ T (fun k ↦ (z k : ℝ))) :
        EuclideanSpace ℝ (Fin 4))‖ ≤ √2 := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := minkowskiMap θ T
  let L_inv : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    minkowskiShear θ ∘ₗ minkowskiScale T⁻¹
  let s : Set (Fin 4 → ℝ) := L ⁻¹' minkowskiBall4
  have hs_symm : ∀ v ∈ s, -v ∈ s := fun v hv ↦ by
    simpa only [s, Set.mem_preimage, map_neg] using neg_mem_minkowskiBall4 hv
  have hs_conv : Convex ℝ s := convex_minkowskiBall4.linear_preimage L
  have hs_cpt : IsCompact s := by
    have hL_left : ∀ v : Fin 4 → ℝ, L_inv (L v) = v := fun v ↦ by
      dsimp only [L, L_inv]
      rw [minkowskiMap, LinearMap.comp_apply, LinearMap.comp_apply,
        minkowskiScale_inv_mul hT.ne', minkowskiShear_involutive θ v]
    have hL_right : ∀ v : Fin 4 → ℝ, L (L_inv v) = v := fun v ↦ by
      dsimp only [L, L_inv]
      rw [minkowskiMap, LinearMap.comp_apply, LinearMap.comp_apply,
        minkowskiShear_involutive θ (minkowskiScale T⁻¹ v), minkowskiScale_mul_inv hT.ne']
    have hs_eq : s = L_inv '' minkowskiBall4 := by
      ext v
      refine ⟨fun hv ↦ ⟨L v, hv, hL_left v⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩
      simpa only [s, Set.mem_preimage, hL_right w] using hw
    rw [hs_eq]
    exact isCompact_minkowskiBall4.image (LinearMap.continuous_of_finiteDimensional L_inv)
  have hdet_abs : |LinearMap.det L| = 1 := det_minkowskiMap_abs θ hT.ne'
  have hdet_ne : LinearMap.det L ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet_abs
    norm_num at hdet_abs
  have hs_vol : (2 : ENNReal) ^ Fintype.card (Fin 4) ≤ MeasureTheory.volume s := by
    rw [show s = L ⁻¹' minkowskiBall4 from rfl,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hdet_ne,
      abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_mul]
    exact volume_minkowskiBall4
  obtain ⟨z, hz0, hzs⟩ :=
    MeasureTheory.exists_ne_zero_int_vec_mem_of_two_pow_le_volume hs_symm hs_conv hs_cpt hs_vol
  exact ⟨z, hz0, (mem_minkowskiBall4_iff _).mp hzs⟩

/-- Minkowski lattice-point lemma in `ℝ⁴` for `(q, a) ↦ (T⁻¹ q, T (q θ - a))` inside the
Euclidean ball of radius `√2`. -/
private lemma exists_nonzero_pair_minkowski (θ : ℂ) {T : ℝ} (hT : 0 < T) :
    ∃ a q : GaussianInt, (a ≠ 0 ∨ q ≠ 0) ∧
      T⁻¹ ^ 2 * ‖(q : ℂ)‖ ^ 2 + T ^ 2 * ‖(q : ℂ) * θ - (a : ℂ)‖ ^ 2 ≤ 2 := by
  obtain ⟨z, hz0, hv_ball⟩ := exists_nonzero_int_vec_minkowski θ hT
  let q : GaussianInt := ⟨z 0, z 1⟩
  let a : GaussianInt := ⟨z 2, z 3⟩
  refine ⟨a, q, ?_, ?_⟩
  · by_contra haq
    rw [not_or, not_ne_iff, not_ne_iff] at haq
    apply hz0
    ext i
    fin_cases i
    · exact congrArg Zsqrtd.re haq.2
    · exact congrArg Zsqrtd.im haq.2
    · exact congrArg Zsqrtd.re haq.1
    · exact congrArg Zsqrtd.im haq.1
  · let v : Fin 4 → ℝ := fun k ↦ (z k : ℝ)
    have hv_sq :
        ‖(WithLp.toLp 2 (minkowskiMap θ T v) : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ 2 := by
      calc ‖(WithLp.toLp 2 (minkowskiMap θ T v) : EuclideanSpace ℝ (Fin 4))‖ ^ 2
            ≤ √2 ^ 2 := pow_le_pow_left₀ (_root_.norm_nonneg _) hv_ball 2
        _ = 2 := Real.sq_sqrt (by norm_num)
    have hnorm_e : ‖(WithLp.toLp 2 (minkowskiMap θ T v) : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
        ∑ i : Fin 4, (minkowskiMap θ T v i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    have hL_eval : ∀ i : Fin 4,
        minkowskiMap θ T v i = ![T⁻¹, T⁻¹, T, T] i * minkowskiShear θ v i := fun i ↦ by
      rw [minkowskiMap, LinearMap.comp_apply, minkowskiScale_apply]
    have hL0 : minkowskiMap θ T v 0 = T⁻¹ * v 0 := by
      rw [hL_eval]; simp [minkowskiShear_apply]
    have hL1 : minkowskiMap θ T v 1 = T⁻¹ * v 1 := by
      rw [hL_eval]; simp [minkowskiShear_apply]
    have hL2 : minkowskiMap θ T v 2 = T * (θ.re * v 0 - θ.im * v 1 - v 2) := by
      rw [hL_eval]; simp [minkowskiShear_apply]
    have hL3 : minkowskiMap θ T v 3 = T * (θ.im * v 0 + θ.re * v 1 - v 3) := by
      rw [hL_eval]; simp [minkowskiShear_apply]
    have hq_sq : ‖(q : ℂ)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [q, v, toComplex_def, sq]
    have herr_sq : ‖(q : ℂ) * θ - (a : ℂ)‖ ^ 2 =
        (θ.re * v 0 - θ.im * v 1 - v 2) ^ 2 + (θ.im * v 0 + θ.re * v 1 - v 3) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : ((q : ℂ) * θ - (a : ℂ)).re = θ.re * v 0 - θ.im * v 1 - v 2 := by
        simp [q, a, v, toComplex_def]; ring
      have him : ((q : ℂ) * θ - (a : ℂ)).im = θ.im * v 0 + θ.re * v 1 - v 3 := by
        simp [q, a, v, toComplex_def]; ring
      rw [hre, him, sq, sq]
    rw [hnorm_e, Fin.sum_univ_four, hL0, hL1, hL2, hL3] at hv_sq
    rw [hq_sq, herr_sq]
    calc T⁻¹ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
          T ^ 2 * ((θ.re * v 0 - θ.im * v 1 - v 2) ^ 2 +
            (θ.im * v 0 + θ.re * v 1 - v 3) ^ 2)
        = (T⁻¹ * v 0) ^ 2 + (T⁻¹ * v 1) ^ 2 +
            (T * (θ.re * v 0 - θ.im * v 1 - v 2)) ^ 2 +
            (T * (θ.im * v 0 + θ.re * v 1 - v 3)) ^ 2 := by ring
      _ ≤ 2 := hv_sq

/-- **Dirichlet/Minkowski-type complex Diophantine approximation for `ℂ \ ℚ(i)`**: for every
$\theta \in \mathbb{C} \setminus \mathbb{Q}(i)$ and every $R \in \mathbb{R}$, there exist
coprime Gaussian integers $a, q \in \mathbb{Z}[i]$ with $R < \|q\|$ and
$\|\theta - a / q\| \le \|q\|^{-2}$ (constant $C = 1$; Hurwitz's sharp theorem over
$\mathbb{Q}(i)$ achieves the optimal constant $1 / \sqrt{3}$). -/
theorem exists_isHurwitzApproximant_gt {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (R : ℝ) :
    ∃ a q : GaussianInt, R < ‖(q : ℂ)‖ ∧ IsHurwitzApproximant 1 θ a q := by
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hQ₀_fin : {q₀ : GaussianInt | q₀ ≠ 0 ∧ ‖(q₀ : ℂ)‖ ≤ R₀}.Finite :=
    (finite_norm_le R₀).subset fun _ h ↦ h.2
  have hA₀_fin : {a₀ : GaussianInt | ‖(a₀ : ℂ)‖ ≤ R₀ * ‖θ‖ + 1}.Finite :=
    finite_norm_le (R₀ * ‖θ‖ + 1)
  let P : Finset (GaussianInt × GaussianInt) := hQ₀_fin.toFinset ×ˢ hA₀_fin.toFinset
  let ε : ℝ :=
    if hP : P.Nonempty then min 1 (P.inf' hP fun p ↦ ‖(p.1 : ℂ) * θ - (p.2 : ℂ)‖) else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with hP
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hP).mpr fun p hp ↦ ?_)
      have hp1 : p.1 ≠ 0 := (hQ₀_fin.mem_toFinset.mp (Finset.mem_product.mp hp).1).1
      refine norm_pos_iff.mpr fun h0 ↦ hθ ?_
      exact (isGaussianRational_iff_mul θ).mpr ⟨p.2, p.1, hp1, sub_eq_zero.mp h0⟩
    · exact zero_lt_one
  have hε_le_one : ε ≤ 1 := by
    dsimp [ε]
    split_ifs with hP
    · exact min_le_left _ _
    · exact le_rfl
  have hε_le_mem : ∀ {q₀ a₀ : GaussianInt}, q₀ ≠ 0 →
      ‖(q₀ : ℂ)‖ ≤ R₀ → ‖(q₀ : ℂ) * θ - (a₀ : ℂ)‖ ≤ 1 →
        ε ≤ ‖(q₀ : ℂ) * θ - (a₀ : ℂ)‖ := by
    intro q₀ a₀ hq₀ hq₀R herr₀
    have ha₀R : ‖(a₀ : ℂ)‖ ≤ R₀ * ‖θ‖ + 1 := by
      calc ‖(a₀ : ℂ)‖
          = ‖(q₀ : ℂ) * θ - ((q₀ : ℂ) * θ - (a₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖(q₀ : ℂ) * θ‖ + ‖(q₀ : ℂ) * θ - (a₀ : ℂ)‖ := norm_sub_le _ _
        _ = ‖(q₀ : ℂ)‖ * ‖θ‖ + ‖(q₀ : ℂ) * θ - (a₀ : ℂ)‖ := by
          rw [norm_mul]
        _ ≤ R₀ * ‖θ‖ + 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hq₀R (_root_.norm_nonneg _)) herr₀
    have hmem : (q₀, a₀) ∈ P := Finset.mem_product.mpr
      ⟨hQ₀_fin.mem_toFinset.mpr ⟨hq₀, hq₀R⟩, hA₀_fin.mem_toFinset.mpr ha₀R⟩
    have hP : P.Nonempty := ⟨(q₀, a₀), hmem⟩
    dsimp [ε]
    split_ifs
    exact (min_le_right _ _).trans (Finset.inf'_le _ hmem)
  let T : ℝ := 2 / ε
  have hT_pos : 0 < T := div_pos zero_lt_two hε_pos
  have hsqrt2_lt_two : √2 < 2 := by
    calc √2 < √(2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hstep_lt_ε : √2 / T < ε := by
    have hdiv : √2 / T = √2 * ε / 2 := by
      dsimp [T]
      rw [div_div_eq_mul_div]
    rw [hdiv, div_lt_iff₀ zero_lt_two]
    nlinarith
  have hstep_lt_one : √2 / T < 1 := lt_of_lt_of_le hstep_lt_ε hε_le_one
  obtain ⟨a, q, haq_ne, hmink⟩ := exists_nonzero_pair_minkowski θ hT_pos
  have herr_raw : ‖(q : ℂ) * θ - (a : ℂ)‖ ≤ √2 / T := by
    have hTsq : (T * ‖(q : ℂ) * θ - (a : ℂ)‖) ^ 2 ≤ √2 ^ 2 := by
      have h1 : 0 ≤ T⁻¹ ^ 2 * ‖(q : ℂ)‖ ^ 2 := by positivity
      calc (T * ‖(q : ℂ) * θ - (a : ℂ)‖) ^ 2
          = T ^ 2 * ‖(q : ℂ) * θ - (a : ℂ)‖ ^ 2 := by ring
        _ ≤ T⁻¹ ^ 2 * ‖(q : ℂ)‖ ^ 2 + T ^ 2 * ‖(q : ℂ) * θ - (a : ℂ)‖ ^ 2 :=
          le_add_of_nonneg_left h1
        _ ≤ 2 := hmink
        _ = √2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have hmul : T * ‖(q : ℂ) * θ - (a : ℂ)‖ ≤ √2 :=
      le_of_sq_le_sq hTsq (Real.sqrt_nonneg 2)
    exact (le_div_iff₀ hT_pos).mpr (by rwa [mul_comm])
  have hq_ne : q ≠ 0 := by
    intro hq0
    have ha_ne : a ≠ 0 := haq_ne.resolve_right (not_not.mpr hq0)
    have ha_norm_lt : ‖(a : ℂ)‖ < 1 := by
      have h0 : ‖(q : ℂ) * θ - (a : ℂ)‖ = ‖(a : ℂ)‖ := by
        rw [hq0, toComplex_zero, zero_mul, zero_sub, norm_neg]
      exact h0 ▸ lt_of_le_of_lt herr_raw hstep_lt_one
    have ha_sq : (a.norm : ℝ) < 1 := by
      rw [intCast_real_norm, Complex.normSq_eq_norm_sq]
      nlinarith [_root_.norm_nonneg (a : ℂ)]
    have ha_pos : (1 : ℤ) ≤ a.norm := norm_pos.mpr ha_ne
    linarith [(by exact_mod_cast ha_pos : (1 : ℝ) ≤ (a.norm : ℝ))]
  have hprod_raw : ‖(q : ℂ)‖ * ‖(q : ℂ) * θ - (a : ℂ)‖ ≤ 1 := by
    have hamgm :
        2 * (T⁻¹ * ‖(q : ℂ)‖) * (T * ‖(q : ℂ) * θ - (a : ℂ)‖) ≤
          T⁻¹ ^ 2 * ‖(q : ℂ)‖ ^ 2 + T ^ 2 * ‖(q : ℂ) * θ - (a : ℂ)‖ ^ 2 := by
      nlinarith [sq_nonneg (T⁻¹ * ‖(q : ℂ)‖ - T * ‖(q : ℂ) * θ - (a : ℂ)‖)]
    have h2 : 2 * (‖(q : ℂ)‖ * ‖(q : ℂ) * θ - (a : ℂ)‖) ≤ 2 := by
      calc 2 * (‖(q : ℂ)‖ * ‖(q : ℂ) * θ - (a : ℂ)‖)
          = 2 * (T⁻¹ * ‖(q : ℂ)‖) * (T * ‖(q : ℂ) * θ - (a : ℂ)‖) := by
            field_simp [hT_pos.ne']
        _ ≤ 2 := hamgm.trans hmink
    linarith
  obtain ⟨a', q', hq', hcop', _, herr_le, hprod_le⟩ := exists_coprime_reduction θ hq_ne
  have herr' : ‖(q' : ℂ) * θ - (a' : ℂ)‖ ≤ √2 / T := herr_le.trans herr_raw
  have hprod' : ‖(q' : ℂ)‖ * ‖(q' : ℂ) * θ - (a' : ℂ)‖ ≤ 1 :=
    hprod_le.trans hprod_raw
  have hR₀_lt : R₀ < ‖(q' : ℂ)‖ := by
    by_contra hle
    have hq'R : ‖(q' : ℂ)‖ ≤ R₀ := not_lt.mp hle
    have herr_lt1 : ‖(q' : ℂ) * θ - (a' : ℂ)‖ ≤ 1 := (herr'.trans hstep_lt_one.le)
    have hε_le := hε_le_mem hq' hq'R herr_lt1
    exact absurd (herr'.trans_lt hstep_lt_ε) (not_lt.mpr hε_le)
  have happrox : IsHurwitzApproximant 1 θ a' q' := by
    rw [isHurwitzApproximant_iff_norm_mul_sub_le]
    refine ⟨hq', hcop', ?_⟩
    have hq'C : 0 < ‖(q' : ℂ)‖ := norm_pos_iff.mpr (toComplex_eq_zero.not.mpr hq')
    rw [one_mul, inv_eq_one_div, le_div_iff₀ hq'C]
    rwa [mul_comm]
  exact ⟨a', q', lt_of_le_of_lt (le_max_left R 1) hR₀_lt, happrox⟩

/-- **Infinitude of Hurwitz approximants in `ℂ \ ℚ(i)`**: for every
$\theta \notin \mathbb{Q}(i)$, there are infinitely many denominators $q \in \mathbb{Z}[i]$
admitting a coprime numerator $a \in \mathbb{Z}[i]$ with $\|\theta - a / q\| \le \|q\|^{-2}$. -/
theorem infinite_exists_isHurwitzApproximant {θ : ℂ} (hθ : ¬ IsGaussianRational θ) :
    Set.Infinite {q : GaussianInt | ∃ a : GaussianInt, IsHurwitzApproximant 1 θ a q} := by
  intro hfin
  let R : ℝ := ∑ q ∈ hfin.toFinset, ‖(q : ℂ)‖
  obtain ⟨a, q, hRq, happrox⟩ := exists_isHurwitzApproximant_gt hθ R
  have hmem : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨a, happrox⟩
  have hle : ‖(q : ℂ)‖ ≤ R := Finset.single_le_sum (fun _ _ ↦ _root_.norm_nonneg _) hmem
  exact absurd hRq (not_lt.mpr hle)

/-! ### Hurwitz approximant and scale sequences -/

private noncomputable def hurwitzNext {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (R : ℝ) :
    GaussianInt × GaussianInt :=
  let h := exists_isHurwitzApproximant_gt hθ R
  (h.choose, h.choose_spec.choose)

private lemma hurwitzNext_spec {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (R : ℝ) :
    R < ‖((hurwitzNext hθ R).2 : ℂ)‖ ∧
      IsHurwitzApproximant 1 θ (hurwitzNext hθ R).1 (hurwitzNext hθ R).2 := by
  dsimp [hurwitzNext]
  exact (exists_isHurwitzApproximant_gt hθ R).choose_spec.choose_spec

/-- Recursive sequence of coprime Hurwitz approximants `(aₖ, qₖ)` with `2 < ‖q₀‖` and
`‖qₖ‖ + 1 < ‖qₖ₊₁‖`. -/
private noncomputable def hurwitzPairSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ) :
    ℕ → GaussianInt × GaussianInt
  | 0 => hurwitzNext hθ 2
  | k + 1 => hurwitzNext hθ (‖((hurwitzPairSeq hθ k).2 : ℂ)‖ + 1)

private lemma hurwitzPairSeq_spec {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (k : ℕ) :
    IsHurwitzApproximant 1 θ (hurwitzPairSeq hθ k).1 (hurwitzPairSeq hθ k).2 ∧
      (k + 2 : ℝ) < ‖((hurwitzPairSeq hθ k).2 : ℂ)‖ := by
  induction k with
  | zero =>
    rw [hurwitzPairSeq]
    obtain ⟨hq, ha⟩ := hurwitzNext_spec hθ 2
    exact ⟨ha, by simpa using hq⟩
  | succ k ih =>
    rw [hurwitzPairSeq]
    obtain ⟨hq, ha⟩ := hurwitzNext_spec hθ (‖((hurwitzPairSeq hθ k).2 : ℂ)‖ + 1)
    refine ⟨ha, ?_⟩
    push_cast
    linarith [ih.2]

private lemma hurwitzPairSeq_step {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (k : ℕ) :
    ‖((hurwitzPairSeq hθ k).2 : ℂ)‖ + 1 < ‖((hurwitzPairSeq hθ (k + 1)).2 : ℂ)‖ := by
  rw [hurwitzPairSeq]
  exact (hurwitzNext_spec hθ _).1

/-- Canonical strictly growing sequence of Hurwitz denominators $q_k \in \mathbb{Z}[i]$ for
$\theta \in \mathbb{C} \setminus \mathbb{Q}(i)$. -/
noncomputable def hurwitzDenSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (k : ℕ) :
    GaussianInt :=
  (hurwitzPairSeq hθ k).2

/-- Canonical sequence of coprime Hurwitz numerators $a_k \in \mathbb{Z}[i]$ paired with
`GaussianInt.hurwitzDenSeq hθ k`. -/
noncomputable def hurwitzNumSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (k : ℕ) :
    GaussianInt :=
  (hurwitzPairSeq hθ k).1

/-- The Hurwitz scale sequence $N_k = \|q_k\|^{12}$ used in Diophantine approximation with Gaussian
primes. -/
@[expose] noncomputable def hurwitzScaleSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ)
    (k : ℕ) : ℝ :=
  ‖(hurwitzDenSeq hθ k : ℂ)‖ ^ (12 : ℕ)

/-- Definitional formula for `GaussianInt.hurwitzScaleSeq`. -/
theorem hurwitzScaleSeq_def {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (k : ℕ) :
    hurwitzScaleSeq hθ k = ‖(hurwitzDenSeq hθ k : ℂ)‖ ^ (12 : ℕ) :=
  rfl

/-- `hurwitzScaleSeq hθ k` equals `((hurwitzDenSeq hθ k).norm : ℝ) ^ 6`, showing it is a natural
number power of the algebraic norm of `q_k`. -/
theorem hurwitzScaleSeq_eq_norm_pow_six {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (k : ℕ) :
    hurwitzScaleSeq hθ k = ((hurwitzDenSeq hθ k).norm : ℝ) ^ (6 : ℕ) := by
  rw [hurwitzScaleSeq_def, show (12 : ℕ) = 2 * 6 by norm_num, pow_mul,
    ← Complex.normSq_eq_norm_sq, ← intCast_real_norm]

/-- For every `k : ℕ`, `(hurwitzNumSeq hθ k, hurwitzDenSeq hθ k)` is a `1`-Hurwitz approximant
to `θ`. -/
theorem isHurwitzApproximant_hurwitzSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (k : ℕ) :
    IsHurwitzApproximant 1 θ (hurwitzNumSeq hθ k) (hurwitzDenSeq hθ k) :=
  (hurwitzPairSeq_spec hθ k).1

/-- Every Hurwitz denominator satisfies `2 ≤ ‖(hurwitzDenSeq hθ k : ℂ)‖`. -/
theorem two_le_norm_hurwitzDenSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ) (k : ℕ) :
    (2 : ℝ) ≤ ‖(hurwitzDenSeq hθ k : ℂ)‖ := by
  have hk := (hurwitzPairSeq_spec hθ k).2
  change (k + 2 : ℝ) < ‖(hurwitzDenSeq hθ k : ℂ)‖ at hk
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The norms `k ↦ ‖(hurwitzDenSeq hθ k : ℂ)‖` are strictly increasing. -/
theorem strictMono_norm_hurwitzDenSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ) :
    StrictMono fun k ↦ ‖(hurwitzDenSeq hθ k : ℂ)‖ :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hs := hurwitzPairSeq_step hθ k
    change ‖(hurwitzDenSeq hθ k : ℂ)‖ + 1 < ‖(hurwitzDenSeq hθ (k + 1) : ℂ)‖ at hs
    linarith

/-- The Hurwitz scale sequence `k ↦ hurwitzScaleSeq hθ k` is strictly increasing. -/
theorem strictMono_hurwitzScaleSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ) :
    StrictMono (hurwitzScaleSeq hθ) := fun _ _ hab ↦ by
  rw [hurwitzScaleSeq_def, hurwitzScaleSeq_def]
  exact pow_lt_pow_left₀ (strictMono_norm_hurwitzDenSeq hθ hab)
    (_root_.norm_nonneg _) (by norm_num)

/-- The denominator norms `k ↦ ‖(hurwitzDenSeq hθ k : ℂ)‖` tend to `+∞`. -/
theorem tendsto_norm_hurwitzDenSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ) :
    Tendsto (fun k ↦ ‖(hurwitzDenSeq hθ k : ℂ)‖) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by
    have hk := (hurwitzPairSeq_spec hθ k).2
    change (k + 2 : ℝ) < ‖(hurwitzDenSeq hθ k : ℂ)‖ at hk
    linarith) tendsto_natCast_atTop_atTop

/-- The Hurwitz scale sequence `k ↦ hurwitzScaleSeq hθ k` tends to `+∞`. -/
theorem tendsto_hurwitzScaleSeq {θ : ℂ} (hθ : ¬ IsGaussianRational θ) :
    Tendsto (hurwitzScaleSeq hθ) atTop atTop :=
  ((tendsto_pow_atTop (by norm_num : 12 ≠ 0)).comp (tendsto_norm_hurwitzDenSeq hθ)).congr
    fun k ↦ (hurwitzScaleSeq_def hθ k).symm

/-- Positive non-vacuity witness for `GaussianInt.IsHurwitzApproximant`. -/
theorem exists_isHurwitzApproximant :
    ∃ (C : ℝ) (θ : ℂ) (a q : GaussianInt), IsHurwitzApproximant C θ a q :=
  ⟨1, ((Real.sqrt 2 : ℝ) : ℂ), hurwitzNumSeq not_isGaussianRational_sqrt_two 0,
    hurwitzDenSeq not_isGaussianRational_sqrt_two 0,
    isHurwitzApproximant_hurwitzSeq not_isGaussianRational_sqrt_two 0⟩

/-- Negative non-vacuity witness for `GaussianInt.IsHurwitzApproximant`. -/
theorem exists_not_isHurwitzApproximant :
    ∃ (C : ℝ) (θ : ℂ) (a q : GaussianInt), ¬ IsHurwitzApproximant C θ a q :=
  ⟨1, 0, 0, 0, fun h ↦ h.1 rfl⟩

/-! ### 2D rectangle packing bounds -/

private lemma abs_sub_lt_of_floor_eq {D x₀ x y : ℝ} (hD : 0 < D) (hx : x₀ ≤ x)
    (hy : x₀ ≤ y) (heq : Nat.floor ((x - x₀) / D) = Nat.floor ((y - x₀) / D)) :
    |x - y| < D := by
  have hflx := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) hD.le)
  have hflx' := Nat.lt_floor_add_one ((x - x₀) / D)
  have hfly := Nat.floor_le (div_nonneg (sub_nonneg.mpr hy) hD.le)
  have hfly' := Nat.lt_floor_add_one ((y - x₀) / D)
  have hdiv : |(x - y) / D| < 1 := by
    have hdiff : (x - y) / D = (x - x₀) / D - (y - x₀) / D := by ring
    rw [hdiff, abs_sub_lt_iff]
    constructor <;> linarith [show (Nat.floor ((x - x₀) / D) : ℝ) =
      (Nat.floor ((y - x₀) / D) : ℝ) from congrArg Nat.cast heq]
  rwa [abs_div, abs_of_pos hD, div_lt_one hD] at hdiv

/-- **2D $\ell_\infty$-separated rectangle packing bound**: any finite subset
$S \subseteq \mathbb{C}$ lying in $[x_0, x_0 + \Delta_1] \times [y_0, y_0 + \Delta_2]$ whose
distinct points are separated by at least $D > 0$ in the $\ell_\infty$ metric satisfies
$|S| \le (1 + \Delta_1 / D)(1 + \Delta_2 / D)$. -/
theorem card_le_of_linf_separated_rect {D Δ₁ Δ₂ x₀ y₀ : ℝ}
    (hD : 0 < D) (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) {S : Finset ℂ}
    (hrect : ∀ z ∈ S,
      x₀ ≤ z.re ∧ z.re ≤ x₀ + Δ₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₀ + Δ₂)
    (hsep : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
      D ≤ max |(z₁ - z₂).re| |(z₁ - z₂).im|) :
    (S.card : ℝ) ≤ (1 + Δ₁ / D) * (1 + Δ₂ / D) := by
  let cell : ℂ → ℕ × ℕ :=
    fun z ↦ (Nat.floor ((z.re - x₀) / D), Nat.floor ((z.im - y₀) / D))
  let N₁ : ℕ := Nat.floor (Δ₁ / D)
  let N₂ : ℕ := Nat.floor (Δ₂ / D)
  have hinj : Set.InjOn cell (S : Set ℂ) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hr₁ := hrect z₁ hz₁
    have hr₂ := hrect z₂ hz₂
    have hre_lt : |(z₁ - z₂).re| < D := by
      rw [Complex.sub_re]
      exact abs_sub_lt_of_floor_eq hD hr₁.1 hr₂.1 (congrArg Prod.fst heq)
    have him_lt : |(z₁ - z₂).im| < D := by
      rw [Complex.sub_im]
      exact abs_sub_lt_of_floor_eq hD hr₁.2.2.1 hr₂.2.2.1 (congrArg Prod.snd heq)
    by_contra hne
    exact absurd (hsep z₁ hz₁ z₂ hz₂ hne) (not_le.mpr (max_lt hre_lt him_lt))
  have hsub : S.image cell ⊆ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
    have hr := hrect z hz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, Nat.lt_succ_iff, Nat.lt_succ_iff]
    refine ⟨Nat.floor_mono ?_, Nat.floor_mono ?_⟩
    · exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hr.2.1) hD.le
    · exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hr.2.2.2) hD.le
  have hcard : S.card ≤ (N₁ + 1) * (N₂ + 1) := by
    calc S.card = (S.image cell).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)).card := Finset.card_le_card hsub
      _ = (N₁ + 1) * (N₂ + 1) := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have hcardR : (S.card : ℝ) ≤ ((N₁ : ℝ) + 1) * ((N₂ : ℝ) + 1) := by
    exact_mod_cast hcard
  have hN₁ : (N₁ : ℝ) + 1 ≤ 1 + Δ₁ / D := by
    have := Nat.floor_le (div_nonneg hΔ₁ hD.le)
    linarith
  have hN₂ : (N₂ : ℝ) + 1 ≤ 1 + Δ₂ / D := by
    have := Nat.floor_le (div_nonneg hΔ₂ hD.le)
    linarith
  exact hcardR.trans (mul_le_mul hN₁ hN₂ (by positivity) (by positivity))

/-- **2D Euclidean-separated rectangle packing bound**: any finite subset $S \subseteq \mathbb{C}$
lying in $[x_0, x_0 + \Delta_1] \times [y_0, y_0 + \Delta_2]$ whose distinct points satisfy
$D \le \|z_1 - z_2\|$ for $D > 0$ satisfies $|S| \le 2(1 + \Delta_1 / D)(1 + \Delta_2 / D)$. -/
theorem card_le_of_norm_separated_rect {D Δ₁ Δ₂ x₀ y₀ : ℝ}
    (hD : 0 < D) (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) {S : Finset ℂ}
    (hrect : ∀ z ∈ S,
      x₀ ≤ z.re ∧ z.re ≤ x₀ + Δ₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₀ + Δ₂)
    (hsep : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → D ≤ ‖z₁ - z₂‖) :
    (S.card : ℝ) ≤ 2 * (1 + Δ₁ / D) * (1 + Δ₂ / D) := by
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsep_linf : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
      D / √2 ≤ max |(z₁ - z₂).re| |(z₁ - z₂).im| := by
    intro z₁ hz₁ z₂ hz₂ hne
    set M := max |(z₁ - z₂).re| |(z₁ - z₂).im|
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have hDsq : D ^ 2 ≤ (√2 * M) ^ 2 := by
      calc D ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 :=
            pow_le_pow_left₀ hD.le (hsep z₁ hz₁ z₂ hz₂ hne) 2
        _ = |(z₁ - z₂).re| ^ 2 + |(z₁ - z₂).im| ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, sq_abs, sq_abs]
        _ ≤ M ^ 2 + M ^ 2 :=
          add_le_add (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2)
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2)
        _ = √2 ^ 2 * M ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
        _ = (√2 * M) ^ 2 := by ring
    exact (div_le_iff₀' hsqrt2_pos).mpr
      (le_of_sq_le_sq hDsq (mul_nonneg hsqrt2_pos.le hM_nonneg))
  have hlinf := card_le_of_linf_separated_rect (div_pos hD hsqrt2_pos) hΔ₁ hΔ₂ hrect hsep_linf
  have h1sqrt2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hfac : ∀ {Δ : ℝ}, 0 ≤ Δ → 1 + Δ / (D / √2) ≤ √2 * (1 + Δ / D) := by
    intro Δ hΔ
    rw [div_div_eq_mul_div, mul_comm Δ √2, mul_div_assoc]
    nlinarith [div_nonneg hΔ hD.le]
  have hmul : (1 + Δ₁ / (D / √2)) * (1 + Δ₂ / (D / √2)) ≤
      2 * (1 + Δ₁ / D) * (1 + Δ₂ / D) := by
    calc (1 + Δ₁ / (D / √2)) * (1 + Δ₂ / (D / √2))
        ≤ (√2 * (1 + Δ₁ / D)) * (√2 * (1 + Δ₂ / D)) :=
          mul_le_mul (hfac hΔ₁) (hfac hΔ₂) (by positivity) (by positivity)
      _ = (√2 * √2) * (1 + Δ₁ / D) * (1 + Δ₂ / D) := by ring
      _ = 2 * (1 + Δ₁ / D) * (1 + Δ₂ / D) := by rw [Real.mul_self_sqrt (by norm_num)]
  exact hlinf.trans hmul

end GaussianInt
