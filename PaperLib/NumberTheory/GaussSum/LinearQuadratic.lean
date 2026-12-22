module

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import TauCeti.Data.ZMod.FinEquiv

/-!
# Linear-Quadratic Gauss Sums, Quadratic Phase Inversion, and Smooth Weyl Weights

This module extends `ZMod.quadGaussSum` with residue-class congruence, square-rescaling invariance,
and archimedean norm evaluations modulo odd integers, introduces the linear-quadratic Gauss sum
`GaussSum.linQuadGaussSum`, proves completion of the square and the exact modulus $\sqrt{q}$ modulo
odd integers, establishes $q$-periodicity and discrete Fourier inversion of the quadratic phase
`GaussSum.quadPhase` via `GaussSum.quadPhaseCoeff`, and formalizes smooth Weyl weight profiles
`GaussSum.IsSmoothWeylWeight`, the canonical smooth bump `GaussSum.smoothWeylBump`, and the finite
support, summability, and discrete Fourier decomposition of periodized smooth Weyl--Gauss sums
`GaussSum.periodizedWeylGaussSum`.

## Main declarations

- `ZMod.quadGaussSum_eq_sum_zmod`, `ZMod.quadGaussSum_congr_left`, `ZMod.quadGaussSum_mul_sq`,
  `ZMod.isUnit_two_mul_of_odd_of_coprime`, `ZMod.norm_sq_quadGaussSum_of_odd`,
  `ZMod.norm_quadGaussSum_of_odd`: `ZMod`-indexed summation, modular congruence, square-rescaling
  invariance, and exact norm $\sqrt{q}$ for `ZMod.quadGaussSum`.
- `GaussSum.linQuadGaussSum`, `GaussSum.linQuadGaussSum_eq_sum_range`,
  `GaussSum.linQuadGaussSum_eq_sum_stdAddChar`, `GaussSum.linQuadGaussSum_zero_linear`,
  `GaussSum.exists_linQuadGaussSum_eq_stdAddChar_mul_quadGaussSum`,
  `GaussSum.norm_linQuadGaussSum_of_odd`, `GaussSum.norm_sq_linQuadGaussSum_of_odd`:
  linear-quadratic Gauss sum $G(p_1, p_i, q)$, reduction to `ZMod.quadGaussSum` at $p_i = 0$,
  completing the square modulo odd $q$, and exact norm $\sqrt{q}$.
- `GaussSum.quadPhase`, `GaussSum.quadPhase_periodic`, `GaussSum.quadPhaseCoeff`,
  `GaussSum.quadPhaseCoeff_eq_div_linQuadGaussSum`, `GaussSum.norm_quadPhaseCoeff_of_odd`,
  `GaussSum.sum_range_exp_sub_div_eq_ite`, `GaussSum.sum_quadPhaseCoeff_mul_exp`: $q$-periodic
  quadratic phases, discrete Fourier coefficients, and exact finite Fourier inversion modulo $q$.
- `GaussSum.IsSmoothWeylWeight`, `GaussSum.isSmoothWeylWeight_iff`, `GaussSum.smoothWeylBump`,
  `GaussSum.isSmoothWeylWeight_smoothWeylBump`, `GaussSum.exists_isSmoothWeylWeight`,
  `GaussSum.not_isSmoothWeylWeight_zero`, `GaussSum.exists_not_isSmoothWeylWeight`: smooth Weyl
  weight profiles on $\mathbb{R}$ and nontrivial positive and negative witnesses.
- `GaussSum.periodizedWeylGaussSum`, `GaussSum.support_mul_subset_Icc_of_support_subset_Ioo`,
  `GaussSum.summable_mul_of_support_subset_Ioo`, `GaussSum.periodizedWeylGaussSum_eq_sum_Icc`,
  `GaussSum.summable_periodizedWeylGaussSum`,
  `GaussSum.periodizedWeylGaussSum_eq_sum_quadPhaseCoeff`: periodized smooth Weyl--Gauss sums,
  explicit $[1, \lceil R / D \rceil]$ finite support, unconditional summability, and discrete
  Fourier decomposition.

## References

* Michael T. Lacey, Hamed Mousavi, Yaghoub Rahimi, Manasa N. Vempati, *Density Bounds in Hua's
  Theorem for Prime Squares*, arXiv:2610.22747 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ZMod

open Complex Finset
open scoped Real

/-! ### Extensions of `ZMod.quadGaussSum` -/

/-- For a nonzero modulus $m$, the quadratic Gauss sum `ZMod.quadGaussSum a m` equals the sum over
$x \in \mathbb{Z}/m\mathbb{Z}$ of $e^{2\pi i a x.\mathrm{val}^2 / m}$. -/
theorem quadGaussSum_eq_sum_zmod (a : ℤ) (m : ℕ) [NeZero m] :
    quadGaussSum a m = ∑ x : ZMod m, exp (2 * π * I * a * (x.val : ℂ) ^ 2 / m) := by
  rw [quadGaussSum_eq_sum_stdAddChar]
  refine sum_congr rfl fun x _ ↦ ?_
  have hx : (a : ZMod m) * x ^ 2 = ((a * (x.val : ℤ) ^ 2 : ℤ) : ZMod m) := by simp
  rw [hx, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The quadratic Gauss sum `ZMod.quadGaussSum a m` depends on $a$ only modulo $m$: if
$a_1 \equiv a_2 \pmod{m}$, then `quadGaussSum a₁ m = quadGaussSum a₂ m`. -/
theorem quadGaussSum_congr_left {a₁ a₂ : ℤ} {m : ℕ} (h : a₁ ≡ a₂ [ZMOD m]) :
    quadGaussSum a₁ m = quadGaussSum a₂ m := by
  rcases eq_zero_or_neZero m with rfl | _
  · simp
  · rw [quadGaussSum_eq_sum_stdAddChar, quadGaussSum_eq_sum_stdAddChar,
      (ZMod.intCast_eq_intCast_iff a₁ a₂ m).mpr h]

/-- Multiplying $a$ by $b^2$ for $\gcd(|b|, m) = 1$ leaves the quadratic Gauss sum
`ZMod.quadGaussSum a m` invariant. -/
theorem quadGaussSum_mul_sq (a b : ℤ) {m : ℕ} (hb : b.natAbs.Coprime m) :
    quadGaussSum (a * b ^ 2) m = quadGaussSum a m := by
  rcases eq_zero_or_neZero m with rfl | _
  · simp
  · rw [quadGaussSum_eq_sum_stdAddChar, quadGaussSum_eq_sum_stdAddChar]
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime b.natAbs hb
    have hu : (u : ZMod m) ^ 2 = (b : ZMod m) ^ 2 := by
      have hval : (u : ZMod m) = (b.natAbs : ZMod m) := ZMod.coe_unitOfCoprime b.natAbs hb
      rw [hval, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun x ↦ ?_
    simp only [Units.mulLeft_apply, mul_pow, hu, Int.cast_mul, Int.cast_pow]
    ring_nf

/-- If $q$ is odd and $\gcd(|p_1|, q) = 1$, then $2 p_1$ is a unit in $\mathbb{Z}/q\mathbb{Z}$. -/
theorem isUnit_two_mul_of_odd_of_coprime {p₁ : ℤ} {q : ℕ} (hq : Odd q)
    (hp₁ : Nat.Coprime p₁.natAbs q) :
    IsUnit (2 * (p₁ : ZMod q)) := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  have hunit2 : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hq)
  have hunit1 : IsUnit (p₁ : ZMod q) := by
    have habs : IsUnit (p₁.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime p₁.natAbs q).mpr hp₁
    rcases Int.natAbs_eq p₁ with h | h <;> rw [h]
    · rw [Int.cast_natCast]; exact habs
    · rw [Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff]; exact habs
  exact hunit2.mul hunit1

/-- For any odd natural number $q$ and $p_1 \in \mathbb{Z}$ with $\gcd(|p_1|, q) = 1$, the squared
norm of `ZMod.quadGaussSum p₁ q` equals $q$. -/
theorem norm_sq_quadGaussSum_of_odd {p₁ : ℤ} {q : ℕ} (hq : Odd q)
    (hp₁ : Nat.Coprime p₁.natAbs q) :
    ‖quadGaussSum p₁ q‖ ^ 2 = (q : ℝ) := by
  have hgcd : p₁.gcd q = 1 := by simpa [Int.gcd] using hp₁
  have hconj := conj_mul_quadGaussSum_of_odd hq hgcd
  have hnorm_sq : (‖quadGaussSum p₁ q‖ ^ 2 : ℂ) = (q : ℂ) := by
    rw [← Complex.conj_mul', hconj]
  exact_mod_cast hnorm_sq

/-- For any odd natural number $q$ and $p_1 \in \mathbb{Z}$ with $\gcd(|p_1|, q) = 1$, the pure
quadratic Gauss sum `ZMod.quadGaussSum p₁ q` has complex norm $\sqrt{q}$. -/
theorem norm_quadGaussSum_of_odd {p₁ : ℤ} {q : ℕ} (hq : Odd q)
    (hp₁ : Nat.Coprime p₁.natAbs q) :
    ‖quadGaussSum p₁ q‖ = Real.sqrt (q : ℝ) := by
  have hreal := norm_sq_quadGaussSum_of_odd hq hp₁
  exact ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg q) (norm_nonneg _)).mpr hreal.symm).symm

end ZMod

namespace GaussSum

open Complex Finset
open scoped Real ContDiff

/-! ### Linear-quadratic Gauss sums and completing the square -/

/-- For $p_1, p_i \in \mathbb{Z}$ and $q \in \mathbb{N}$, the linear-quadratic Gauss sum modulo $q$
is $G(p_1, p_i, q) := \sum_{m=1}^q e^{2\pi i (p_i m + p_1 m^2) / q}$. -/
noncomputable def linQuadGaussSum (p₁ pᵢ : ℤ) (q : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 q, exp (2 * π * I * ((pᵢ * (m : ℤ) + p₁ * (m : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ))

/-- Defining finite sum formula for `GaussSum.linQuadGaussSum`. -/
theorem linQuadGaussSum_def (p₁ pᵢ : ℤ) (q : ℕ) :
    linQuadGaussSum p₁ pᵢ q =
      ∑ m ∈ Icc 1 q,
        exp (2 * π * I * ((pᵢ * (m : ℤ) + p₁ * (m : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) :=
  rfl

/-- At modulus $q = 0$, the linear-quadratic Gauss sum `linQuadGaussSum p₁ pᵢ 0` vanishes. -/
@[simp, grind =]
theorem linQuadGaussSum_zero_right (p₁ pᵢ : ℤ) : linQuadGaussSum p₁ pᵢ 0 = 0 := by
  simp [linQuadGaussSum_def]

/-- At vanishing coefficients $p_1 = p_i = 0$, `linQuadGaussSum 0 0 q` equals $q$. -/
@[simp, grind =]
theorem linQuadGaussSum_zero_zero (q : ℕ) : linQuadGaussSum 0 0 q = q := by
  simp [linQuadGaussSum_def]

/-- For every $q \in \mathbb{N}$, the linear-quadratic Gauss sum `linQuadGaussSum p₁ pᵢ q` over
`Finset.Icc 1 q` equals the sum over `Finset.range q`. -/
theorem linQuadGaussSum_eq_sum_range (p₁ pᵢ : ℤ) (q : ℕ) :
    linQuadGaussSum p₁ pᵢ q =
      ∑ m ∈ range q, exp (2 * π * I * ((pᵢ * (m : ℤ) + p₁ * (m : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) := by
  rcases eq_zero_or_neZero q with rfl | _
  · simp
  · have hq : 0 < q := NeZero.pos q
    have hIcc : Icc 1 q = insert q (Ico 1 q) := by
      ext; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have hrange : range q = insert 0 (Ico 1 q) := by
      ext; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [linQuadGaussSum_def, hIcc, hrange, sum_insert (by simp), sum_insert (by simp)]
    congr 1
    rw [← ZMod.stdAddChar_coe (N := q), ← ZMod.stdAddChar_coe (N := q)]
    congr 1
    simp

/-- For a nonzero modulus $q$, `linQuadGaussSum p₁ pᵢ q` equals the sum over
$x \in \mathbb{Z}/q\mathbb{Z}$ of `ZMod.stdAddChar (pᵢ * x + p₁ * x ^ 2)`. -/
theorem linQuadGaussSum_eq_sum_stdAddChar (p₁ pᵢ : ℤ) (q : ℕ) [NeZero q] :
    linQuadGaussSum p₁ pᵢ q =
      ∑ x : ZMod q, ZMod.stdAddChar ((pᵢ : ZMod q) * x + (p₁ : ZMod q) * x ^ 2) := by
  rw [linQuadGaussSum_eq_sum_range, ← ZMod.sum_val_eq_sum_range
    (fun m ↦
      exp (2 * π * I * ((pᵢ * (m : ℤ) + p₁ * (m : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)))]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  rw [← ZMod.stdAddChar_coe (N := q)]
  congr 1
  simp

/-- At modulus $q = 1$, the linear-quadratic Gauss sum `linQuadGaussSum p₁ pᵢ 1` equals $1$. -/
@[simp, grind =]
theorem linQuadGaussSum_one_right (p₁ pᵢ : ℤ) : linQuadGaussSum p₁ pᵢ 1 = 1 := by
  rw [linQuadGaussSum_eq_sum_stdAddChar]
  have h0 (x : ZMod 1) : ZMod.stdAddChar ((pᵢ : ZMod 1) * x + (p₁ : ZMod 1) * x ^ 2) = 1 := by
    rw [Subsingleton.elim ((pᵢ : ZMod 1) * x + (p₁ : ZMod 1) * x ^ 2) 0, AddChar.map_zero_eq_one]
  simp [h0]

/-- At vanishing linear coefficient $p_i = 0$, `linQuadGaussSum p₁ 0 q` reduces to
`ZMod.quadGaussSum p₁ q`. -/
theorem linQuadGaussSum_zero_linear (p₁ : ℤ) (q : ℕ) :
    linQuadGaussSum p₁ 0 q = ZMod.quadGaussSum p₁ q := by
  rcases eq_zero_or_neZero q with rfl | _
  · simp
  · simp [linQuadGaussSum_eq_sum_stdAddChar, ZMod.quadGaussSum_eq_sum_stdAddChar]

/-- **Completing the square modulo an odd integer $q$.** If $q$ is odd and $\gcd(|p_1|, q) = 1$,
then for every $p_i \in \mathbb{Z}$ there exists $s \in \mathbb{Z}/q\mathbb{Z}$ with
$2 p_1 s = p_i$ in $\mathbb{Z}/q\mathbb{Z}$ such that
$G(p_1, p_i, q) = \psi_q(-p_1 s^2)\,G(p_1, q)$. -/
theorem exists_linQuadGaussSum_eq_stdAddChar_mul_quadGaussSum {p₁ : ℤ} (pᵢ : ℤ) {q : ℕ}
    [NeZero q] (hq : Odd q) (hp₁ : Nat.Coprime p₁.natAbs q) :
    ∃ s : ZMod q, 2 * (p₁ : ZMod q) * s = (pᵢ : ZMod q) ∧
      linQuadGaussSum p₁ pᵢ q =
        ZMod.stdAddChar (-((p₁ : ZMod q) * s ^ 2)) * ZMod.quadGaussSum p₁ q := by
  obtain ⟨u, hu⟩ := ZMod.isUnit_two_mul_of_odd_of_coprime hq hp₁
  let s : ZMod q := (↑u⁻¹ : ZMod q) * (pᵢ : ZMod q)
  have hs : 2 * (p₁ : ZMod q) * s = (pᵢ : ZMod q) := by
    dsimp only [s]
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨s, hs, ?_⟩
  rw [linQuadGaussSum_eq_sum_stdAddChar, ZMod.quadGaussSum_eq_sum_stdAddChar, mul_sum]
  have hsq (x : ZMod q) :
      (pᵢ : ZMod q) * x + (p₁ : ZMod q) * x ^ 2 =
        -((p₁ : ZMod q) * s ^ 2) + (p₁ : ZMod q) * (x + s) ^ 2 := by
    rw [← hs]
    ring
  simp_rw [hsq, AddChar.map_add_eq_mul]
  exact Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ ↦ rfl

/-- For any odd natural number $q$ and $p_1, p_i \in \mathbb{Z}$ with $\gcd(|p_1|, q) = 1$, the
linear-quadratic Gauss sum `linQuadGaussSum p₁ pᵢ q` has complex norm $\sqrt{q}$. -/
theorem norm_linQuadGaussSum_of_odd {p₁ : ℤ} (pᵢ : ℤ) {q : ℕ} (hq : Odd q)
    (hp₁ : Nat.Coprime p₁.natAbs q) :
    ‖linQuadGaussSum p₁ pᵢ q‖ = Real.sqrt (q : ℝ) := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  obtain ⟨s, _, hs⟩ := exists_linQuadGaussSum_eq_stdAddChar_mul_quadGaussSum pᵢ hq hp₁
  rw [hs, norm_mul, AddChar.norm_apply, one_mul, ZMod.norm_quadGaussSum_of_odd hq hp₁]

/-- For any odd natural number $q$ and $p_1, p_i \in \mathbb{Z}$ with $\gcd(|p_1|, q) = 1$, the
squared norm of `linQuadGaussSum p₁ pᵢ q` equals $q$. -/
theorem norm_sq_linQuadGaussSum_of_odd {p₁ : ℤ} (pᵢ : ℤ) {q : ℕ} (hq : Odd q)
    (hp₁ : Nat.Coprime p₁.natAbs q) :
    ‖linQuadGaussSum p₁ pᵢ q‖ ^ 2 = (q : ℝ) := by
  rw [norm_linQuadGaussSum_of_odd pᵢ hq hp₁, Real.sq_sqrt (Nat.cast_nonneg q)]

/-! ### Discrete Fourier inversion of quadratic phases -/

/-- The $q$-periodic quadratic phase $g(m) := e^{2\pi i (p_i m + p_1 m^2) / q}$ for
$p_1, p_i, m \in \mathbb{Z}$ and $q \in \mathbb{N}$. -/
noncomputable def quadPhase (p₁ pᵢ : ℤ) (q : ℕ) (m : ℤ) : ℂ :=
  exp (2 * π * I * ((pᵢ * m + p₁ * m ^ 2 : ℤ) : ℂ) / (q : ℂ))

/-- Defining exponential formula for `GaussSum.quadPhase`. -/
theorem quadPhase_def (p₁ pᵢ : ℤ) (q : ℕ) (m : ℤ) :
    quadPhase p₁ pᵢ q m =
      exp (2 * π * I * ((pᵢ * m + p₁ * m ^ 2 : ℤ) : ℂ) / (q : ℂ)) :=
  rfl

/-- At $m = 0$, the quadratic phase `quadPhase p₁ pᵢ q 0` equals $1$. -/
@[simp, grind =]
theorem quadPhase_zero_right (p₁ pᵢ : ℤ) (q : ℕ) : quadPhase p₁ pᵢ q 0 = 1 := by
  simp [quadPhase_def]

/-- At vanishing coefficients $p_1 = p_i = 0$, `quadPhase 0 0 q m` equals $1$. -/
@[simp, grind =]
theorem quadPhase_zero_zero (q : ℕ) (m : ℤ) : quadPhase 0 0 q m = 1 := by
  simp [quadPhase_def]

/-- The quadratic phase `quadPhase p₁ pᵢ q` is periodic with period $q$ on $\mathbb{Z}$. -/
theorem quadPhase_periodic (p₁ pᵢ : ℤ) (q : ℕ) :
    Function.Periodic (quadPhase p₁ pᵢ q) (q : ℤ) := fun m ↦ by
  rcases eq_zero_or_neZero q with rfl | _
  · simp
  · rw [quadPhase_def, quadPhase_def, ← ZMod.stdAddChar_coe (N := q),
      ← ZMod.stdAddChar_coe (N := q)]
    congr 1
    simp

/-- The $l$-th discrete Fourier coefficient of `quadPhase p₁ pᵢ q` on $\mathbb{Z}/q\mathbb{Z}$:
$\widehat{g}(l) := \frac{1}{q} \sum_{r=1}^q g(r)\,e^{-2\pi i l r / q}$. -/
noncomputable def quadPhaseCoeff (p₁ pᵢ : ℤ) (q : ℕ) (l : ℤ) : ℂ :=
  (1 / (q : ℂ)) * ∑ r ∈ Icc 1 q,
    quadPhase p₁ pᵢ q (r : ℤ) * exp (-2 * π * I * (l : ℂ) * (r : ℂ) / (q : ℂ))

/-- Defining finite sum formula for `GaussSum.quadPhaseCoeff`. -/
theorem quadPhaseCoeff_def (p₁ pᵢ : ℤ) (q : ℕ) (l : ℤ) :
    quadPhaseCoeff p₁ pᵢ q l =
      (1 / (q : ℂ)) * ∑ r ∈ Icc 1 q,
        quadPhase p₁ pᵢ q (r : ℤ) * exp (-2 * π * I * (l : ℂ) * (r : ℂ) / (q : ℂ)) :=
  rfl

/-- At modulus $q = 0$, the discrete Fourier coefficient `quadPhaseCoeff p₁ pᵢ 0 l` vanishes. -/
@[simp, grind =]
theorem quadPhaseCoeff_zero_modulus (p₁ pᵢ l : ℤ) : quadPhaseCoeff p₁ pᵢ 0 l = 0 := by
  simp [quadPhaseCoeff_def]

/-- The $l$-th discrete Fourier coefficient `quadPhaseCoeff p₁ pᵢ q l` equals
$\mathrm{linQuadGaussSum}(p_1, p_i - l, q) / q$. -/
theorem quadPhaseCoeff_eq_div_linQuadGaussSum (p₁ pᵢ : ℤ) (q : ℕ) (l : ℤ) :
    quadPhaseCoeff p₁ pᵢ q l = linQuadGaussSum p₁ (pᵢ - l) q / q := by
  rw [quadPhaseCoeff_def, linQuadGaussSum_def, one_div_mul_eq_div]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [quadPhase_def, ← exp_add]
  congr 1
  push_cast
  ring

/-- When $q$ is odd and $\gcd(|p_1|, q) = 1$, every discrete Fourier coefficient
`quadPhaseCoeff p₁ pᵢ q l` has complex norm $1 / \sqrt{q}$. -/
theorem norm_quadPhaseCoeff_of_odd {p₁ : ℤ} (pᵢ : ℤ) {q : ℕ} (hq : Odd q)
    (hp₁ : Nat.Coprime p₁.natAbs q) (l : ℤ) :
    ‖quadPhaseCoeff p₁ pᵢ q l‖ = 1 / Real.sqrt (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  rw [quadPhaseCoeff_eq_div_linQuadGaussSum, norm_div, norm_linQuadGaussSum_of_odd (pᵢ - l) hq hp₁,
    Complex.norm_natCast, div_eq_iff hq_pos.ne', one_div_mul_eq_div,
    eq_div_iff (Real.sqrt_pos.mpr hq_pos).ne', Real.mul_self_sqrt hq_pos.le]

/-- Character orthogonality over $\{0, \dots, q - 1\}$ for shifted exponentials: for $q \ne 0$,
$\sum_{l=0}^{q-1} e^{2\pi i l (m - r) / q}$ equals $q$ when $m \equiv r \pmod{q}$ and $0$
otherwise. -/
theorem sum_range_exp_sub_div_eq_ite {q : ℕ} [NeZero q] (m r : ℤ) :
    (∑ l ∈ range q, exp (2 * π * I * (l : ℂ) * ((m - r : ℤ) : ℂ) / (q : ℂ))) =
      if (m : ZMod q) = (r : ZMod q) then (q : ℂ) else 0 := by
  have hchar : ∑ l ∈ range q, exp (2 * π * I * (l : ℂ) * ((m - r : ℤ) : ℂ) / (q : ℂ)) =
      ∑ x : ZMod q, ZMod.stdAddChar (x * ((m - r : ℤ) : ZMod q)) := by
    rw [← ZMod.sum_val_eq_sum_range
      (fun l ↦ exp (2 * π * I * (l : ℂ) * ((m - r : ℤ) : ℂ) / (q : ℂ)))]
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    have hcast : (x * ((m - r : ℤ) : ZMod q)) =
        (((x.val : ℤ) * (m - r) : ℤ) : ZMod q) := by simp
    rw [hcast, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  rw [hchar, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp [sub_eq_zero, ZMod.card]

/-- **Exact finite Fourier inversion for quadratic phases.** For every $q > 0$ and
$p_1, p_i, m \in \mathbb{Z}$,
$\sum_{l=0}^{q-1} \widehat{g}(l)\,e^{2\pi i l m / q} = g(m)$. -/
theorem sum_quadPhaseCoeff_mul_exp (p₁ pᵢ : ℤ) {q : ℕ} (hq : 0 < q) (m : ℤ) :
    (∑ l ∈ range q,
      quadPhaseCoeff p₁ pᵢ q (l : ℤ) * exp (2 * π * I * (l : ℂ) * (m : ℂ) / (q : ℂ))) =
      quadPhase p₁ pᵢ q m := by
  have : NeZero q := ⟨hq.ne'⟩
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hterm (l : ℕ) :
      quadPhaseCoeff p₁ pᵢ q (l : ℤ) * exp (2 * π * I * (l : ℂ) * (m : ℂ) / (q : ℂ)) =
        (1 / (q : ℂ)) * ∑ r ∈ Icc 1 q, quadPhase p₁ pᵢ q (r : ℤ) *
          exp (2 * π * I * (l : ℂ) * ((m - r : ℤ) : ℂ) / (q : ℂ)) := by
    rw [quadPhaseCoeff_def, mul_assoc, sum_mul]
    refine congr_arg _ (sum_congr rfl fun r _ ↦ ?_)
    rw [mul_assoc, ← exp_add]
    congr 2; push_cast; ring
  simp_rw [hterm]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, sum_range_exp_sub_div_eq_ite, mul_ite, mul_zero]
  let r₀ : ℕ := if (m : ZMod q) = 0 then q else (m : ZMod q).val
  have hr₀_mem : r₀ ∈ Icc 1 q := by
    dsimp only [r₀]; split_ifs with hmod
    · exact mem_Icc.mpr ⟨hq, le_rfl⟩
    · have hv : (m : ZMod q).val ≠ 0 := fun h0 ↦
        hmod (by simpa [h0] using (ZMod.natCast_zmod_val (m : ZMod q)).symm)
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hv, (ZMod.val_lt _).le⟩
  have hr₀_eq : (m : ZMod q) = ((r₀ : ℤ) : ZMod q) := by
    dsimp only [r₀]; split_ifs with hmod <;> simp [hmod]
  rw [sum_eq_single r₀]
  · simp only [hr₀_eq, ↓reduceIte, mul_comm (quadPhase _ _ _ _) (q : ℂ), ← mul_assoc,
      one_div_mul_cancel hq0, one_mul]
    rw [quadPhase_def, quadPhase_def, ← ZMod.stdAddChar_coe (N := q),
      ← ZMod.stdAddChar_coe (N := q)]
    congr 1; simp [hr₀_eq]
  · intro r hr hne; rw [ite_eq_right_iff]; intro heq; exfalso
    rw [hr₀_eq] at heq; rw [mem_Icc] at hr hr₀_mem
    have hmod_eq : r₀ % q = r % q :=
      (ZMod.natCast_eq_natCast_iff' r₀ r q).mp (by simpa using heq)
    by_cases hr₀q : r₀ = q <;> by_cases hrq : r = q
    · exact hne (hrq.trans hr₀q.symm)
    · rw [hr₀q, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    · rw [hrq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq
      exact hne hmod_eq.symm
  · exact fun hnot ↦ absurd hr₀_mem hnot

/-! ### Smooth Weyl weight profiles and periodized Weyl--Gauss sums -/

/-- A function $\psi_0 : \mathbb{R} \to \mathbb{R}$ is a *smooth Weyl weight profile* if it is
$C^\infty$ on $\mathbb{R}$, has open support contained in $(1/2, 1)$, takes values in $[0, 1]$,
and equals $1$ on $[5/8, 7/8]$. -/
def IsSmoothWeylWeight (ψ₀ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ₀ ∧ Function.support ψ₀ ⊆ Set.Ioo (1 / 2 : ℝ) 1 ∧
    (∀ x : ℝ, 0 ≤ ψ₀ x ∧ ψ₀ x ≤ 1) ∧ ∀ x ∈ Set.Icc (5 / 8 : ℝ) (7 / 8 : ℝ), ψ₀ x = 1

/-- Defining equivalence for `GaussSum.IsSmoothWeylWeight`. -/
@[simp, grind =]
theorem isSmoothWeylWeight_iff (ψ₀ : ℝ → ℝ) :
    IsSmoothWeylWeight ψ₀ ↔
      ContDiff ℝ ∞ ψ₀ ∧ Function.support ψ₀ ⊆ Set.Ioo (1 / 2 : ℝ) 1 ∧
        (∀ x : ℝ, 0 ≤ ψ₀ x ∧ ψ₀ x ≤ 1) ∧ ∀ x ∈ Set.Icc (5 / 8 : ℝ) (7 / 8 : ℝ), ψ₀ x = 1 :=
  Iff.rfl

/-- Smoothness projection for `IsSmoothWeylWeight`. -/
theorem IsSmoothWeylWeight.contDiff {ψ₀ : ℝ → ℝ} (h : IsSmoothWeylWeight ψ₀) : ContDiff ℝ ∞ ψ₀ :=
  h.1

/-- Support inclusion projection for `IsSmoothWeylWeight`. -/
theorem IsSmoothWeylWeight.support_subset {ψ₀ : ℝ → ℝ} (h : IsSmoothWeylWeight ψ₀) :
    Function.support ψ₀ ⊆ Set.Ioo (1 / 2 : ℝ) 1 :=
  h.2.1

/-- Pointwise nonnegativity projection for `IsSmoothWeylWeight`. -/
theorem IsSmoothWeylWeight.nonneg {ψ₀ : ℝ → ℝ} (h : IsSmoothWeylWeight ψ₀) (x : ℝ) : 0 ≤ ψ₀ x :=
  (h.2.2.1 x).1

/-- Pointwise upper bound projection for `IsSmoothWeylWeight`. -/
theorem IsSmoothWeylWeight.le_one {ψ₀ : ℝ → ℝ} (h : IsSmoothWeylWeight ψ₀) (x : ℝ) : ψ₀ x ≤ 1 :=
  (h.2.2.1 x).2

/-- Plateau value projection on $[5/8, 7/8]$ for `IsSmoothWeylWeight`. -/
theorem IsSmoothWeylWeight.eq_one_of_mem_Icc {ψ₀ : ℝ → ℝ} (h : IsSmoothWeylWeight ψ₀) {x : ℝ}
    (hx : x ∈ Set.Icc (5 / 8 : ℝ) (7 / 8 : ℝ)) : ψ₀ x = 1 :=
  h.2.2.2 x hx

/-- Canonical smooth Weyl cutoff centered at $3/4$ with inner radius $1/8$ and outer radius $1/4$:
a $C^\infty$ bump function taking values in $[0, 1]$, equal to $1$ on $[5/8, 7/8]$, and supported
in $(1/2, 1)$. -/
noncomputable def smoothWeylBump : ℝ → ℝ :=
  ({ rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num,
     rIn_lt_rOut := by norm_num } : ContDiffBump (3 / 4 : ℝ))

/-- Defining formula for `GaussSum.smoothWeylBump`. -/
theorem smoothWeylBump_def :
    smoothWeylBump =
      (({ rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num,
          rIn_lt_rOut := by norm_num } : ContDiffBump (3 / 4 : ℝ)) : ℝ → ℝ) :=
  rfl

/-- The canonical smooth Weyl cutoff `smoothWeylBump` satisfies `IsSmoothWeylWeight`. -/
theorem isSmoothWeylWeight_smoothWeylBump : IsSmoothWeylWeight smoothWeylBump := by
  let b : ContDiffBump (3 / 4 : ℝ) :=
    { rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  refine ⟨b.contDiff, ?_, fun x ↦ ⟨b.nonneg' x, b.le_one⟩, fun x hx ↦ ?_⟩
  · rw [smoothWeylBump_def, b.support_eq]; intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    exact ⟨by linarith [show b.rOut = 1 / 4 from rfl], by linarith [show b.rOut = 1 / 4 from rfl]⟩
  · apply b.one_of_mem_closedBall; rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    rcases hx with ⟨hx1, hx2⟩
    exact ⟨by linarith [show b.rIn = 1 / 8 from rfl], by linarith [show b.rIn = 1 / 8 from rfl]⟩

/-- The canonical smooth Weyl cutoff `smoothWeylBump` vanishes at $0$. -/
@[simp, grind =]
theorem smoothWeylBump_zero : smoothWeylBump 0 = 0 := by
  by_contra h
  have hmem := isSmoothWeylWeight_smoothWeylBump.support_subset (Function.mem_support.mpr h)
  norm_num at hmem

/-- Positive non-vacuity witness: there exists a function satisfying `IsSmoothWeylWeight`. -/
theorem exists_isSmoothWeylWeight : ∃ ψ₀ : ℝ → ℝ, IsSmoothWeylWeight ψ₀ :=
  ⟨smoothWeylBump, isSmoothWeylWeight_smoothWeylBump⟩

/-- The constant zero function on $\mathbb{R}$ does not satisfy `IsSmoothWeylWeight`. -/
theorem not_isSmoothWeylWeight_zero : ¬IsSmoothWeylWeight (0 : ℝ → ℝ) := fun h ↦ by
  have h1 := h.eq_one_of_mem_Icc (x := 3 / 4) (by norm_num [Set.mem_Icc]); norm_num at h1

/-- Negative non-tautology witness: there exists a function not satisfying `IsSmoothWeylWeight`. -/
theorem exists_not_isSmoothWeylWeight : ∃ ψ₀ : ℝ → ℝ, ¬IsSmoothWeylWeight ψ₀ :=
  ⟨0, not_isSmoothWeylWeight_zero⟩

/-- For a weight profile $\psi_0 : \mathbb{R} \to \mathbb{R}$, scales $D, R \in \mathbb{R}$,
frequency offset $\varepsilon \in \mathbb{R}$, phase coefficients $p_1, p_i \in \mathbb{Z}$, and
modulus $q \in \mathbb{N}$, the periodized smooth Weyl--Gauss sum is
$W(\psi_0, D, R, \varepsilon, p_1, p_i, q) = \sum_{m \in \mathbb{Z}} \psi_0((D/R)m)\,
e^{2\pi i (\varepsilon m + (p_i m + p_1 m^2)/q)}$. -/
noncomputable def periodizedWeylGaussSum (ψ₀ : ℝ → ℝ) (D R ε : ℝ) (p₁ pᵢ : ℤ) (q : ℕ) : ℂ :=
  ∑' m : ℤ, (ψ₀ (D / R * (m : ℝ)) : ℂ) *
    exp (2 * π * I * ((ε : ℂ) * (m : ℂ) + (((pᵢ * m + p₁ * m ^ 2 : ℤ) : ℂ) / (q : ℂ))))

/-- Defining `tsum` formula for `GaussSum.periodizedWeylGaussSum`. -/
theorem periodizedWeylGaussSum_def (ψ₀ : ℝ → ℝ) (D R ε : ℝ) (p₁ pᵢ : ℤ) (q : ℕ) :
    periodizedWeylGaussSum ψ₀ D R ε p₁ pᵢ q =
      ∑' m : ℤ, (ψ₀ (D / R * (m : ℝ)) : ℂ) *
        exp (2 * π * I * ((ε : ℂ) * (m : ℂ) + (((pᵢ * m + p₁ * m ^ 2 : ℤ) : ℂ) / (q : ℂ)))) :=
  rfl

/-- For the identically zero weight profile, `periodizedWeylGaussSum` vanishes. -/
@[simp, grind =]
theorem periodizedWeylGaussSum_zero_left (D R ε : ℝ) (p₁ pᵢ : ℤ) (q : ℕ) :
    periodizedWeylGaussSum 0 D R ε p₁ pᵢ q = 0 := by
  simp [periodizedWeylGaussSum_def]

/-- When $\mathrm{supp}(\psi_0) \subseteq (1/2, 1)$ and $D, R > 0$, any integer sequence weighted
by $\psi_0((D / R) m)$ has support contained in the finite interval $[1, \lceil R / D \rceil]$. -/
theorem support_mul_subset_Icc_of_support_subset_Ioo {ψ₀ : ℝ → ℝ}
    (hsupp : Function.support ψ₀ ⊆ Set.Ioo (1 / 2 : ℝ) 1) {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (f : ℤ → ℂ) :
    Function.support (fun m : ℤ ↦ (ψ₀ (D / R * (m : ℝ)) : ℂ) * f m) ⊆
      (Icc (1 : ℤ) (⌈R / D⌉₊ : ℤ) : Set ℤ) := by
  have hDR : 0 < D / R := div_pos hD hR
  intro m hm
  have hψ : ψ₀ (D / R * (m : ℝ)) ≠ 0 := fun h0 ↦
    hm (by simp [h0])
  rcases hsupp (Function.mem_support.mpr hψ) with ⟨hlo, hhi⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_right (by linarith) hDR.le
  have hm1 : (1 : ℤ) ≤ m := by
    have : (0 : ℤ) < m := Int.cast_pos.mp hm_pos
    omega
  have hm2 : (m : ℝ) < R / D := by
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hR, one_mul, ← lt_div_iff₀' hD] at hhi
  have hm_le : m ≤ (⌈R / D⌉₊ : ℤ) := by
    exact_mod_cast hm2.le.trans (Nat.le_ceil _)
  exact mem_coe.mpr (mem_Icc.mpr ⟨hm1, hm_le⟩)

/-- Any series weighted by $\psi_0((D / R) m)$ with $\mathrm{supp}(\psi_0) \subseteq (1/2, 1)$ and
$D, R > 0$ is unconditionally summable. -/
theorem summable_mul_of_support_subset_Ioo {ψ₀ : ℝ → ℝ}
    (hsupp : Function.support ψ₀ ⊆ Set.Ioo (1 / 2 : ℝ) 1) {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (f : ℤ → ℂ) :
    Summable (fun m : ℤ ↦ (ψ₀ (D / R * (m : ℝ)) : ℂ) * f m) := by
  refine summable_of_ne_finset_zero (s := Icc (1 : ℤ) (⌈R / D⌉₊ : ℤ)) fun _ hm ↦ ?_
  by_contra hne
  exact hm (mem_coe.mp (support_mul_subset_Icc_of_support_subset_Ioo hsupp hD hR f hne))

/-- When $\mathrm{supp}(\psi_0) \subseteq (1/2, 1)$ and $D, R > 0$, `periodizedWeylGaussSum` equals
the finite sum over $1 \le m \le \lceil R / D \rceil$. -/
theorem periodizedWeylGaussSum_eq_sum_Icc {ψ₀ : ℝ → ℝ}
    (hsupp : Function.support ψ₀ ⊆ Set.Ioo (1 / 2 : ℝ) 1) {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (ε : ℝ) (p₁ pᵢ : ℤ) (q : ℕ) :
    periodizedWeylGaussSum ψ₀ D R ε p₁ pᵢ q =
      ∑ m ∈ Icc (1 : ℤ) (⌈R / D⌉₊ : ℤ), (ψ₀ (D / R * (m : ℝ)) : ℂ) *
        exp (2 * π * I * ((ε : ℂ) * (m : ℂ) + (((pᵢ * m + p₁ * m ^ 2 : ℤ) : ℂ) / (q : ℂ)))) := by
  rw [periodizedWeylGaussSum_def]
  refine tsum_eq_sum fun _ hm ↦ ?_
  by_contra hne
  exact hm (mem_coe.mp (support_mul_subset_Icc_of_support_subset_Ioo hsupp hD hR
    (fun k : ℤ ↦ exp (2 * π * I * ((ε : ℂ) * (k : ℂ) + (((pᵢ * k + p₁ * k ^ 2 : ℤ) : ℂ) / q))))
    hne))

/-- When $\mathrm{supp}(\psi_0) \subseteq (1/2, 1)$ and $D, R > 0$, the series defining
`periodizedWeylGaussSum ψ₀ D R ε p₁ pᵢ q` is unconditionally summable. -/
theorem summable_periodizedWeylGaussSum {ψ₀ : ℝ → ℝ}
    (hsupp : Function.support ψ₀ ⊆ Set.Ioo (1 / 2 : ℝ) 1) {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (ε : ℝ) (p₁ pᵢ : ℤ) (q : ℕ) :
    Summable (fun m : ℤ ↦ (ψ₀ (D / R * (m : ℝ)) : ℂ) *
      exp (2 * π * I * ((ε : ℂ) * (m : ℂ) + (((pᵢ * m + p₁ * m ^ 2 : ℤ) : ℂ) / q)))) :=
  summable_mul_of_support_subset_Ioo hsupp hD hR _

/-- **Discrete Fourier decomposition of periodized smooth Weyl--Gauss sums.** When
$\mathrm{supp}(\psi_0) \subseteq (1/2, 1)$, $D, R > 0$, and $q > 0$, expanding the quadratic phase
in its discrete Fourier coefficients `quadPhaseCoeff` expresses `periodizedWeylGaussSum` as a
finite linear combination of linear exponential series over $m \in \mathbb{Z}$. -/
theorem periodizedWeylGaussSum_eq_sum_quadPhaseCoeff {ψ₀ : ℝ → ℝ}
    (hsupp : Function.support ψ₀ ⊆ Set.Ioo (1 / 2 : ℝ) 1) {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (ε : ℝ) (p₁ pᵢ : ℤ) {q : ℕ} (hq : 0 < q) :
    periodizedWeylGaussSum ψ₀ D R ε p₁ pᵢ q =
      ∑ l ∈ range q, quadPhaseCoeff p₁ pᵢ q (l : ℤ) *
        ∑' m : ℤ, (ψ₀ (D / R * (m : ℝ)) : ℂ) *
          exp (2 * π * I * ((ε : ℂ) + (l : ℂ) / (q : ℂ)) * (m : ℂ)) := by
  rw [periodizedWeylGaussSum_def]
  have hterm (m : ℤ) :
      (ψ₀ (D / R * (m : ℝ)) : ℂ) *
        exp (2 * π * I * ((ε : ℂ) * (m : ℂ) + (((pᵢ * m + p₁ * m ^ 2 : ℤ) : ℂ) / (q : ℂ)))) =
      ∑ l ∈ range q, quadPhaseCoeff p₁ pᵢ q (l : ℤ) *
        ((ψ₀ (D / R * (m : ℝ)) : ℂ) *
          exp (2 * π * I * ((ε : ℂ) + (l : ℂ) / (q : ℂ)) * (m : ℂ))) := by
    have hsplit : exp (2 * π * I *
        ((ε : ℂ) * (m : ℂ) + (((pᵢ * m + p₁ * m ^ 2 : ℤ) : ℂ) / (q : ℂ)))) =
        exp (2 * π * I * (ε : ℂ) * (m : ℂ)) * quadPhase p₁ pᵢ q m := by
      rw [quadPhase_def, ← exp_add]
      congr 1
      ring
    rw [hsplit, ← sum_quadPhaseCoeff_mul_exp p₁ pᵢ hq m, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    have hexp : exp (2 * π * I * (ε : ℂ) * (m : ℂ)) *
        exp (2 * π * I * (l : ℂ) * (m : ℂ) / (q : ℂ)) =
        exp (2 * π * I * ((ε : ℂ) + (l : ℂ) / (q : ℂ)) * (m : ℂ)) := by
      rw [← exp_add]
      congr 1
      ring
    linear_combination (ψ₀ (D / R * (m : ℝ)) : ℂ) * quadPhaseCoeff p₁ pᵢ q (l : ℤ) * hexp
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun l _ ↦
    (summable_mul_of_support_subset_Ioo hsupp hD hR _).mul_left _]
  exact sum_congr rfl fun _ _ ↦ tsum_mul_left

end GaussSum
