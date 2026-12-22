module

public import PaperLib.Analysis.SeveralComplexVariables.PolydiscRationalInner.RudinStout
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz

/-!
# Boundary Regularity, Carathéodory--Julia Weights, and Singularities of Polydisc RIFs

This module develops the boundary theory of rational inner functions on the open unit polydisc
`unitPolydisc d ⊆ Fin d → ℂ`:

1. **Carathéodory--Julia boundary derivatives**: `Complex.ratInner`,
   `Complex.caratheodoryJuliaWeight`, the partial and diagonal radial derivative limits
   (`Complex.caratheodoryJulia_partial_eq`, `Complex.caratheodoryJulia_radial_limit`,
   `Complex.caratheodoryJulia_diag_radial_limit`), nonnegativity at every regular boundary point
   (`Complex.caratheodoryJuliaWeight_nonneg`), and strict positivity whenever the coordinate slice
   is nonconstant (`Complex.caratheodoryJulia_radial_pos_of_nonconstant`).
2. **Polydisc boundary singularities**: `Complex.IsPolydiscBoundarySingularity` and
   `Complex.polydiscSingularitySet` (closedness on `polytorus (Fin d)`, regularity off the
   denominator zero locus `Complex.not_isPolydiscBoundarySingularity_of_eval_ne_zero`, detection via
   distinct interior limits `Complex.isPolydiscBoundarySingularity_of_tendsto_ne`, and the exact
   atoral characterization `Complex.isPolydiscBoundarySingularity_ratInner_iff_eval_eq_zero`).
3. **Concrete $d = 1$ and $d = 2$ witnesses**: finite Blaschke factors (`Complex.finiteBlaschke`)
   with empty singularity set and Poisson-kernel Carathéodory--Julia weight, and the bidisc
   rational inner function `Complex.bidiscExampleFun` (`(2 z₀ z₁ - z₀ - z₁)/(2 - z₀ - z₁)`) with
   unique boundary singularity at `(1, 1)`.

## Main declarations

* `Complex.ratInner`, `Complex.caratheodoryJuliaWeight`, `Complex.caratheodoryJulia_partial_eq`,
  `Complex.caratheodoryJulia_radial_limit`, `Complex.caratheodoryJulia_diag_radial_limit`,
  `Complex.caratheodoryJuliaWeight_nonneg`, `Complex.caratheodoryJulia_radial_pos_of_nonconstant`.
* `Complex.isClosed_polytorus`, `Complex.isCompact_polytorus`,
  `Complex.IsPolydiscBoundarySingularity`, `Complex.polydiscSingularitySet`,
  `Complex.isClosed_polydiscSingularitySet`,
  `Complex.not_isPolydiscBoundarySingularity_of_eval_ne_zero`,
  `Complex.isPolydiscBoundarySingularity_of_tendsto_ne`,
  `Complex.isPolydiscBoundarySingularity_ratInner_iff_eval_eq_zero`,
  `Complex.polydiscSingularitySet_ratInner_eq`.
* `Complex.finiteBlaschke`, `Complex.isPolydiscRationalInner_finiteBlaschke`,
  `Complex.polydiscSingularitySet_finiteBlaschke`, `Complex.caratheodoryJuliaWeight_finiteBlaschke`,
  `Complex.bidiscExampleFun`, `Complex.bidiscExampleDenom`,
  `Complex.isStableOnPolydisc_bidiscExampleDenom`, `Complex.isAtoral_bidiscExampleDenom`,
  `Complex.isPolydiscRationalInner_bidiscExampleFun`,
  `Complex.polydiscSingularitySet_bidiscExampleFun`,
  `Complex.one_isPolydiscBoundarySingularity_bidiscExampleFun`.

## References

* Alan Sola, *A note on polydegree $(n,1)$ rational inner functions, slice matrices, and
  singularities*, arXiv:2207.08961 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Carathéodory--Julia boundary theory at regular points -/

section CaratheodoryJulia

open MvPolynomial

/-- The rational inner expression $c z^\alpha \tilde{P}(z) / P(z)$ determined by `(P, c, α)`. -/
noncomputable def ratInner {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (c : ℂ) (α : Fin d → ℕ)
    (z : Fin d → ℂ) : ℂ :=
  c * (∏ i, z i ^ α i) * MvPolynomial.eval z P.reflection / MvPolynomial.eval z P

theorem ratInner_def {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (c : ℂ) (α : Fin d → ℕ)
    (z : Fin d → ℂ) :
    ratInner P c α z =
      c * (∏ i, z i ^ α i) * MvPolynomial.eval z P.reflection / MvPolynomial.eval z P := rfl

@[simp, grind =]
theorem ratInner_apply {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (c : ℂ) (α : Fin d → ℕ)
    (z : Fin d → ℂ) :
    ratInner P c α z =
      c * (∏ i, z i ^ α i) * MvPolynomial.eval z P.reflection / MvPolynomial.eval z P := rfl

/-- The Carathéodory--Julia weight in coordinate `k` at a regular boundary point `ζ ∈ 𝕋^d`. -/
noncomputable def caratheodoryJuliaWeight {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (α : Fin d → ℕ)
    (ζ : Fin d → ℂ) (k : Fin d) : ℝ :=
  (α k + P.degreeOf k : ℝ) -
    2 * (ζ k * MvPolynomial.eval ζ (MvPolynomial.pderiv k P) / MvPolynomial.eval ζ P).re

theorem caratheodoryJuliaWeight_def {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (α : Fin d → ℕ)
    (ζ : Fin d → ℂ) (k : Fin d) :
    caratheodoryJuliaWeight P α ζ k =
      (α k + P.degreeOf k : ℝ) -
        2 * (ζ k * MvPolynomial.eval ζ (MvPolynomial.pderiv k P) / MvPolynomial.eval ζ P).re :=
  rfl

@[simp, grind =]
theorem caratheodoryJuliaWeight_apply {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (α : Fin d → ℕ)
    (ζ : Fin d → ℂ) (k : Fin d) :
    caratheodoryJuliaWeight P α ζ k =
      (α k + P.degreeOf k : ℝ) -
        2 * (ζ k * MvPolynomial.eval ζ (MvPolynomial.pderiv k P) / MvPolynomial.eval ζ P).re :=
  rfl

private lemma eval_mask_id {d : ℕ} (ζ : Fin d → ℂ) (s : Finset (Fin d)) :
    (fun i : Fin d ↦ (if i ∈ s then (1 : ℂ) else 1) * ζ i) = ζ := by ext i; simp

private lemma hasDerivAt_eval_mask {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (ζ : Fin d → ℂ)
    (s : Finset (Fin d)) :
    HasDerivAt (fun w : ℂ ↦ eval (fun i ↦ (if i ∈ s then w else 1) * ζ i) p)
      (∑ k ∈ s, ζ k * eval ζ (pderiv k p)) 1 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [hasDerivAt_const]
  | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib]; exact hp.add hq
  | mul_X p i hp =>
    have hX_deriv : HasDerivAt (fun w : ℂ ↦ (if i ∈ s then w else 1) * ζ i)
        (if i ∈ s then ζ i else 0) 1 := by
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte]
        simpa using (hasDerivAt_id (1 : ℂ)).mul_const (ζ i)
      · simp only [hi, ↓reduceIte, one_mul]
        exact hasDerivAt_const (1 : ℂ) (ζ i)
    have heq : (fun w : ℂ ↦ eval (fun j ↦ (if j ∈ s then w else 1) * ζ j) (p * X i)) =
        fun w : ℂ ↦ eval (fun j ↦ (if j ∈ s then w else 1) * ζ j) p *
          ((if i ∈ s then w else 1) * ζ i) := by
      ext w; simp only [map_mul, eval_X]
    rw [heq]
    have hmul := hp.mul hX_deriv
    rw [eval_mask_id] at hmul
    refine hmul.congr_deriv ?_
    have hite : (∑ k ∈ s, ζ k * eval ζ (pderiv k (X i))) =
        if i ∈ s then ζ i else 0 := by
      have h1 : ∀ k ∈ s, ζ k * eval ζ (pderiv k (X i)) = if k = i then ζ i else 0 :=
        fun k _ ↦ by by_cases hki : k = i <;> simp [pderiv_X, hki]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    simp only [pderiv_mul, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ k ∈ s, ζ k * (eval ζ (pderiv k p) * ζ i)) =
        (∑ k ∈ s, ζ k * eval ζ (pderiv k p)) * ζ i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsecond : (∑ k ∈ s, ζ k * (eval ζ p * eval ζ (pderiv k (X i)))) =
        eval ζ p * ∑ k ∈ s, ζ k * eval ζ (pderiv k (X i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfirst, hsecond, hite]
    by_cases hi : i ∈ s <;> simp [hi, mul_comm]

private lemma sum_coeff_mul_prod_mul_eq_pderiv {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (ζ : Fin d → ℂ) (k : Fin d) :
    (∑ m ∈ p.support, p.coeff m * (∏ i, ζ i ^ m i) * (m k : ℂ)) = ζ k * eval ζ (pderiv k p) := by
  classical
  have h1 := hasDerivAt_eval_mask p ζ {k}
  simp only [Finset.sum_singleton] at h1
  have heq : (fun w : ℂ ↦ eval (fun i ↦ (if i ∈ ({k} : Finset (Fin d)) then w else 1) * ζ i) p) =
      fun w : ℂ ↦ ∑ m ∈ p.support, (p.coeff m * ∏ i, ζ i ^ m i) * w ^ m k := by
    ext w; conv_lhs => rw [p.as_sum]; rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    have hterm : ∀ i : Fin d, ((if i ∈ ({k} : Finset (Fin d)) then w else 1) * ζ i) ^ m i =
        (if i ∈ ({k} : Finset (Fin d)) then w ^ m i else 1) * ζ i ^ m i := fun i ↦ by
      by_cases hik : i = k <;> simp [hik, mul_pow]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_singleton]; ring
  have h2 := HasDerivAt.fun_sum (u := p.support)
    (A := fun m (w : ℂ) ↦ (p.coeff m * ∏ i, ζ i ^ m i) * w ^ m k)
    (A' := fun m ↦ (p.coeff m * ∏ i, ζ i ^ m i) * (m k : ℂ)) (x := (1 : ℂ))
    fun m _ ↦ by
      simpa using ((hasDerivAt_pow (m k) (1 : ℂ)).const_mul (p.coeff m * ∏ i, ζ i ^ m i))
  rw [← heq] at h2
  simpa [mul_assoc] using h2.unique h1

private lemma hasDerivAt_eval_reflection_mask {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    {ζ : Fin d → ℂ} (hζ : ζ ∈ polytorus (Fin d)) (s : Finset (Fin d)) :
    HasDerivAt (fun w : ℂ ↦ eval (fun i ↦ (if i ∈ s then w else 1) * ζ i) p.reflection)
      ((∏ i, ζ i ^ p.degreeOf i) *
        ∑ k ∈ s, ((p.degreeOf k : ℂ) * star (eval ζ p) - star (ζ k * eval ζ (pderiv k p)))) 1 := by
  classical
  have heq : (fun w : ℂ ↦ eval (fun i ↦ (if i ∈ s then w else 1) * ζ i) p.reflection) =
      fun w : ℂ ↦ ∑ m ∈ p.support,
        (star (p.coeff m) * ∏ i, ζ i ^ (p.degreeOf i - m i)) *
          w ^ (∑ k ∈ s, (p.degreeOf k - m k)) := by
    ext w; rw [eval_reflection_eq_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hterm : ∀ i : Fin d, ((if i ∈ s then w else 1) * ζ i) ^ (p.degreeOf i - m i) =
        (if i ∈ s then w ^ (p.degreeOf i - m i) else 1) * ζ i ^ (p.degreeOf i - m i) := fun i ↦ by
      by_cases hi : i ∈ s <;> simp [hi, mul_pow]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_pow_eq_pow_sum]; ring
  rw [heq]
  have hsum := HasDerivAt.fun_sum (u := p.support)
    (A := fun m (w : ℂ) ↦
      (star (p.coeff m) * ∏ i, ζ i ^ (p.degreeOf i - m i)) * w ^ (∑ k ∈ s, (p.degreeOf k - m k)))
    (A' := fun m ↦ (star (p.coeff m) * ∏ i, ζ i ^ (p.degreeOf i - m i)) *
      ((∑ k ∈ s, (p.degreeOf k - m k) : ℕ) : ℂ)) (x := (1 : ℂ))
    fun m _ ↦ by
      simpa using ((hasDerivAt_pow (∑ k ∈ s, (p.degreeOf k - m k)) (1 : ℂ)).const_mul
        (star (p.coeff m) * ∏ i, ζ i ^ (p.degreeOf i - m i)))
  refine hsum.congr_deriv ?_
  have hζ_conj : ∀ i, ζ i * star (ζ i) = 1 := fun i ↦ by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mem_polytorus_iff.mp hζ i, one_pow, Complex.ofReal_one]
  have hm_prod : ∀ m ∈ p.support, (∏ i, ζ i ^ (p.degreeOf i - m i)) =
      (∏ i, ζ i ^ p.degreeOf i) * ∏ i, star (ζ i) ^ m i := fun m hm ↦ by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc ζ i ^ (p.degreeOf i - m i) = ζ i ^ (p.degreeOf i - m i) * (ζ i * star (ζ i)) ^ m i := by
          rw [hζ_conj i, one_pow, mul_one]
      _ = (ζ i ^ (p.degreeOf i - m i) * ζ i ^ m i) * star (ζ i) ^ m i := by rw [mul_pow]; ring
      _ = ζ i ^ p.degreeOf i * star (ζ i) ^ m i := by
          rw [← pow_add, Nat.sub_add_cancel (monomial_le_degreeOf i hm)]
  have hterm : ∀ m ∈ p.support,
      (star (p.coeff m) * ∏ i, ζ i ^ (p.degreeOf i - m i)) *
          ((∑ k ∈ s, (p.degreeOf k - m k) : ℕ) : ℂ) =
        (∏ i, ζ i ^ p.degreeOf i) *
          ∑ k ∈ s, ((p.degreeOf k : ℂ) - (m k : ℂ)) *
            (star (p.coeff m) * ∏ i, star (ζ i) ^ m i) := fun m hm ↦ by
    have hcast : ∀ k ∈ s, ((p.degreeOf k - m k : ℕ) : ℂ) = (p.degreeOf k : ℂ) - (m k : ℂ) :=
      fun k _ ↦ Nat.cast_sub (monomial_le_degreeOf k hm)
    rw [hm_prod m hm, Nat.cast_sum, Finset.sum_congr rfl hcast, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum1 : (∑ m ∈ p.support, star (p.coeff m) * ∏ i, star (ζ i) ^ m i) = star (eval ζ p) := by
    conv_rhs => rw [p.as_sum]; rw [map_sum, star_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, star_mul', star_prod]
      simp_rw [star_pow]
  have hsum2 : (∑ m ∈ p.support, (m k : ℂ) * (star (p.coeff m) * ∏ i, star (ζ i) ^ m i)) =
      star (ζ k * eval ζ (pderiv k p)) := by
    rw [← sum_coeff_mul_prod_mul_eq_pderiv p ζ k, star_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [star_mul', star_mul', star_prod, star_natCast]; simp_rw [star_pow]; ring
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hsum1, hsum2]

private lemma hasDerivAt_ratInner_mask {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (c : ℂ)
    (α : Fin d → ℕ) {ζ : Fin d → ℂ} (hζ : ζ ∈ polytorus (Fin d))
    (hζP : eval ζ P ≠ 0) (s : Finset (Fin d)) :
    HasDerivAt (fun w : ℂ ↦ ratInner P c α (fun i ↦ (if i ∈ s then w else 1) * ζ i))
      ((∑ k ∈ s, (caratheodoryJuliaWeight P α ζ k : ℂ)) * ratInner P c α ζ) 1 := by
  let u : ℂ → Fin d → ℂ := fun w i ↦ (if i ∈ s then w else 1) * ζ i
  have hu1 : u 1 = ζ := eval_mask_id ζ s
  let Z : ℂ → ℂ := fun w ↦ c * (∏ i, u w i ^ α i)
  have hZ_eq : Z = fun w ↦ (c * ∏ i, ζ i ^ α i) * w ^ (∑ k ∈ s, α k) := by
    ext w; dsimp [Z, u]
    have hprod : ∀ i : Fin d, ((if i ∈ s then w else 1) * ζ i) ^ α i =
        (if i ∈ s then w ^ α i else 1) * ζ i ^ α i := fun i ↦ by
      by_cases hi : i ∈ s <;> simp [hi, mul_pow]
    have hite_prod : (∏ i : Fin d, if i ∈ s then w ^ α i else 1) = w ^ (∑ k ∈ s, α k) := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum]
    simp_rw [hprod, Finset.prod_mul_distrib, hite_prod]; ring
  have hZ : HasDerivAt Z ((c * ∏ i, ζ i ^ α i) * ((∑ k ∈ s, α k : ℕ) : ℂ)) 1 := by
    rw [hZ_eq]
    simpa using (hasDerivAt_pow (∑ k ∈ s, α k) (1 : ℂ)).const_mul (c * ∏ i, ζ i ^ α i)
  have hquot := (hZ.mul (hasDerivAt_eval_reflection_mask P hζ s)).div
    (hasDerivAt_eval_mask P ζ s) (by simpa [u, hu1] using hζP)
  refine hquot.congr_deriv ?_
  have hZ1 : Z 1 = c * ∏ i, ζ i ^ α i := by simp [Z, u]
  have hid_eval : (eval fun i ↦ (if i ∈ s then (1 : ℂ) else 1) * ζ i) = eval ζ := by
    rw [eval_mask_id]
  simp only [hid_eval]
  rw [Pi.mul_apply, hZ1, hid_eval, eval_reflection_polytorus P hζ]
  have hP_conj : star (eval ζ P) ≠ 0 := star_ne_zero.mpr hζP
  have hrhs_term : ∀ k ∈ s, (caratheodoryJuliaWeight P α ζ k : ℂ) * ratInner P c α ζ =
      ((c * ∏ i, ζ i ^ α i) * (∏ i, ζ i ^ P.degreeOf i) *
        (((α k + P.degreeOf k : ℂ) * star (eval ζ P) * eval ζ P -
          star (ζ k * eval ζ (pderiv k P)) * eval ζ P -
          (ζ k * eval ζ (pderiv k P)) * star (eval ζ P)))) / (eval ζ P) ^ 2 := fun k _ ↦ by
    have hadd : (ζ k * eval ζ (pderiv k P) / eval ζ P) +
        star (ζ k * eval ζ (pderiv k P) / eval ζ P) =
        ((2 * (ζ k * eval ζ (pderiv k P) / eval ζ P).re : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.add_conj]
    rw [star_div₀] at hadd; push_cast at hadd
    have hwt : (caratheodoryJuliaWeight P α ζ k : ℂ) = (α k + P.degreeOf k : ℂ) -
        star (ζ k * eval ζ (pderiv k P)) / star (eval ζ P) -
        (ζ k * eval ζ (pderiv k P)) / eval ζ P := by
      dsimp only [caratheodoryJuliaWeight]; push_cast; linear_combination hadd
    rw [hwt]; dsimp only [ratInner]; rw [eval_reflection_polytorus P hζ]
    field_simp [hζP, hP_conj]
  rw [Finset.sum_mul, Finset.sum_congr rfl hrhs_term, ← Finset.sum_div, ← Finset.mul_sum]
  congr 1
  simp only [Nat.cast_sum, Finset.mul_sum, add_mul, Finset.sum_mul, mul_sub]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Partial Carathéodory--Julia derivative** at a regular point `ζ ∈ 𝕋^d`. -/
theorem caratheodoryJulia_partial_eq {d : ℕ} {P : MvPolynomial (Fin d) ℂ} {c : ℂ}
    {α : Fin d → ℕ} {ζ : Fin d → ℂ} (hζ : ζ ∈ polytorus (Fin d))
    (hζP : eval ζ P ≠ 0) (k : Fin d) :
    HasDerivAt (fun w : ℂ ↦ ratInner P c α (Function.update ζ k (w * ζ k)))
      ((caratheodoryJuliaWeight P α ζ k : ℂ) * ratInner P c α ζ) 1 := by
  have heq : (fun w : ℂ ↦ ratInner P c α (Function.update ζ k (w * ζ k))) =
      fun w : ℂ ↦ ratInner P c α (fun i ↦ (if i ∈ ({k} : Finset (Fin d)) then w else 1) * ζ i) := by
    ext w; congr 1; ext i; by_cases hik : i = k <;> simp [hik]
  rw [heq]; simpa using hasDerivAt_ratInner_mask P c α hζ hζP {k}

/-- **Coordinate-slice Carathéodory--Julia radial limit** at a regular point `ζ ∈ 𝕋^d`. -/
theorem caratheodoryJulia_radial_limit {d : ℕ} {P : MvPolynomial (Fin d) ℂ} {c : ℂ}
    {α : Fin d → ℕ} {ζ : Fin d → ℂ} (hζ : ζ ∈ polytorus (Fin d))
    (hζP : eval ζ P ≠ 0) (k : Fin d) :
    Tendsto (fun r : ℝ ↦
        (ratInner P c α ζ - ratInner P c α (Function.update ζ k ((r : ℂ) * ζ k))) /
          (1 - (r : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 ((caratheodoryJuliaWeight P α ζ k : ℂ) * ratInner P c α ζ)) := by
  have hd := ((caratheodoryJulia_partial_eq (c := c) (α := α) hζ hζP k).comp_ofReal).tendsto_slope
  refine hd.mono_left (nhdsLT_le_nhdsNE (1 : ℝ)) |>.congr fun r ↦ ?_
  have hinv : ((r : ℂ) - 1)⁻¹ = -(1 - (r : ℂ))⁻¹ := by rw [← neg_sub (1 : ℂ) (r : ℂ), inv_neg]
  rw [slope_def_module, real_smul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    hinv, div_eq_inv_mul]
  simp only [one_mul, Function.update_eq_self]; ring

/-- **Diagonal Carathéodory--Julia radial limit** inside `unitPolydisc d`. -/
theorem caratheodoryJulia_diag_radial_limit {d : ℕ} {P : MvPolynomial (Fin d) ℂ} {c : ℂ}
    {α : Fin d → ℕ} {ζ : Fin d → ℂ} (hζ : ζ ∈ polytorus (Fin d))
    (hζP : eval ζ P ≠ 0) {f : (Fin d → ℂ) → ℂ}
    (hf : ∀ z ∈ unitPolydisc d, f z = ratInner P c α z) :
    Tendsto (fun r : ℝ ↦ (ratInner P c α ζ - f (r • ζ)) / (1 - (r : ℂ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 ((∑ k : Fin d, (caratheodoryJuliaWeight P α ζ k : ℂ)) * ratInner P c α ζ)) := by
  have heq_mask :
      (fun y : ℝ ↦ ratInner P c α (fun i ↦ (if i ∈ Finset.univ then (y : ℂ) else 1) * ζ i)) =
      fun y : ℝ ↦ ratInner P c α (y • ζ) := by ext y; congr 1; ext i; simp [Complex.real_smul]
  have hd := (hasDerivAt_ratInner_mask P c α hζ hζP Finset.univ).comp_ofReal.tendsto_slope
  rw [heq_mask] at hd
  have hd' : Tendsto (fun r : ℝ ↦ (ratInner P c α ζ - ratInner P c α (r • ζ)) / (1 - (r : ℂ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 ((∑ k : Fin d, (caratheodoryJuliaWeight P α ζ k : ℂ)) * ratInner P c α ζ)) := by
    refine (hd.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))).congr fun r ↦ ?_
    have hinv : ((r : ℂ) - 1)⁻¹ = -(1 - (r : ℂ))⁻¹ := by rw [← neg_sub (1 : ℂ) (r : ℂ), inv_neg]
    rw [slope_def_module, real_smul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      hinv, div_eq_inv_mul]
    simp only [one_smul]; ring
  refine hd'.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  rw [hf _ (mem_unitPolydisc_iff.mpr fun i ↦ by
    rw [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, mem_polytorus_iff.mp hζ i, mul_one]; exact hr1)]

private lemma norm_ratInner_polytorus {d : ℕ} {P : MvPolynomial (Fin d) ℂ} (α : Fin d → ℕ)
    {ζ : Fin d → ℂ} (hζ : ζ ∈ polytorus (Fin d)) (hζP : eval ζ P ≠ 0) :
    ‖ratInner P 1 α ζ‖ = 1 := by
  dsimp [ratInner]
  rw [norm_div, norm_mul, norm_mul, norm_one, one_mul, norm_prod,
    norm_eval_reflection_polytorus P hζ, Finset.prod_eq_one fun i _ ↦ by
      rw [norm_pow, mem_polytorus_iff.mp hζ i, one_pow],
    one_mul, div_self (norm_ne_zero_iff.mpr hζP)]

private lemma norm_ratInner_update_le_one {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsStableOnPolydisc) (α : Fin d → ℕ) {ζ : Fin d → ℂ}
    (hζ : ζ ∈ polytorus (Fin d)) (hζP : eval ζ P ≠ 0) (k : Fin d) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖ratInner P 1 α (Function.update ζ k (w * ζ k))‖ ≤ 1 := by
  have hupd_le : ∀ i, ‖Function.update ζ k (w * ζ k) i‖ ≤ 1 := fun i ↦ by
    by_cases hik : i = k
    · subst hik; rw [Function.update_self, norm_mul, mem_polytorus_iff.mp hζ i, mul_one]
      exact hw.le
    · rw [Function.update_of_ne hik, mem_polytorus_iff.mp hζ i]
  dsimp [ratInner]; rw [norm_div, norm_mul, norm_mul, norm_one, one_mul, norm_prod]
  have hprod_le : (∏ i : Fin d, ‖Function.update ζ k (w * ζ k) i ^ α i‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      (fun i _ ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hupd_le i))
  exact (div_le_one (norm_pos_iff.mpr (hP.ne_zero_on_radial_slice hζ hζP k hw))).mpr
    ((mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans
      (by simpa using hP.norm_eval_reflection_le hupd_le))

/-- Nonnegativity of every Carathéodory--Julia weight at a regular boundary point. -/
theorem caratheodoryJuliaWeight_nonneg {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsStableOnPolydisc) (α : Fin d → ℕ) {ζ : Fin d → ℂ}
    (hζ : ζ ∈ polytorus (Fin d)) (hζP : eval ζ P ≠ 0) (k : Fin d) :
    0 ≤ caratheodoryJuliaWeight P α ζ k := by
  let g : ℝ → ℂ := fun r ↦ ratInner P 1 α (Function.update ζ k ((r : ℂ) * ζ k))
  let g1 : ℂ := ratInner P 1 α ζ
  have hg1_norm : ‖g1‖ = 1 := norm_ratInner_polytorus α hζ hζP
  have hg1_ne : g1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hg1_norm]; exact one_ne_zero)
  have htend : Tendsto (fun r : ℝ ↦ (g1 - g r) / ((1 - (r : ℂ)) * g1)) (𝓝[<] 1)
      (𝓝 (caratheodoryJuliaWeight P α ζ k : ℂ)) := by
    have hdiv := (caratheodoryJulia_radial_limit (c := 1) (α := α) hζ hζP k).div_const g1
    rw [mul_div_cancel_right₀ _ hg1_ne] at hdiv
    exact hdiv.congr fun r ↦ by dsimp [g, g1]; rw [div_div]
  have hre_nonneg : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ ((g1 - g r) / ((1 - (r : ℂ)) * g1)).re := by
    intro r ⟨hr0, hr1⟩
    have hq_le : ‖g r / g1‖ ≤ 1 := by
      rw [norm_div, hg1_norm, div_one]
      exact norm_ratInner_update_le_one hP α hζ hζP k
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)
    let q : ℂ := (g1 - g r) / ((1 - (r : ℂ)) * g1)
    have h1r_c : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hr1.ne'
    have hgr_eq : g r / g1 = 1 - (1 - (r : ℂ)) * q := by
      dsimp [q]; field_simp [hg1_ne, h1r_c]; ring
    rw [hgr_eq, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] at hq_le
    rw [show (1 - (1 - (r : ℂ)) * q).re = 1 - (1 - r) * q.re from by simp [Complex.mul_re],
      show (1 - (1 - (r : ℂ)) * q).im = -(1 - r) * q.im from by simp [Complex.mul_im]; ring]
      at hq_le
    nlinarith [sub_pos.mpr hr1, (by positivity : 0 ≤ (1 - r) ^ 2 * (q.re ^ 2 + q.im ^ 2))]
  have hev : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), 0 ≤ ((g1 - g r) / ((1 - (r : ℂ)) * g1)).re := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using hre_nonneg r hr
  simpa using ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp htend) hev

/-- Strict positivity of the Carathéodory--Julia weight when the slice is nonconstant. -/
theorem caratheodoryJulia_radial_pos_of_nonconstant {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsStableOnPolydisc) (α : Fin d → ℕ) {ζ : Fin d → ℂ}
    (hζ : ζ ∈ polytorus (Fin d)) (hζP : eval ζ P ≠ 0) (k : Fin d)
    (hnc : ∃ w ∈ ball (0 : ℂ) 1,
      ratInner P 1 α (Function.update ζ k (w * ζ k)) ≠
        ratInner P 1 α (Function.update ζ k 0)) :
    0 < caratheodoryJuliaWeight P α ζ k := by
  refine lt_of_le_of_ne (caratheodoryJuliaWeight_nonneg hP α hζ hζP k) ?_
  intro hzero
  let g : ℂ → ℂ := fun w ↦ ratInner P 1 α (Function.update ζ k (w * ζ k))
  let g1 : ℂ := ratInner P 1 α ζ
  have hg1_norm : ‖g1‖ = 1 := norm_ratInner_polytorus α hζ hζP
  have hg1_ne : g1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hg1_norm]; exact one_ne_zero)
  let h : ℂ → ℂ := fun w ↦ g w / g1
  have hdiff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := by
    let N : MvPolynomial (Fin d) ℂ := (∏ i, MvPolynomial.X i ^ α i) * P.reflection
    have hupd_diff : Differentiable ℂ (fun w : ℂ ↦ Function.update ζ k (w * ζ k)) :=
      differentiable_pi.mpr fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp [Function.update]
        · simp [Function.update, hik]
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      (((differentiable_eval N).comp hupd_diff).differentiableOn.div
        ((differentiable_eval P).comp hupd_diff).differentiableOn
        fun w hw ↦ hP.ne_zero_on_radial_slice hζ hζP k (mem_ball_zero_iff.mp hw)).congr fun w _ ↦
        by dsimp [g, ratInner, N]; simp only [one_mul, map_mul, map_prod, map_pow, eval_X]
    exact hg_diff.div_const g1
  have hle1 : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1 := fun w hw ↦ by
    dsimp [h]; rw [norm_div, hg1_norm, div_one]
    exact norm_ratInner_update_le_one hP α hζ hζP k (mem_ball_zero_iff.mp hw)
  have ha_lt : ‖h 0‖ < 1 := by
    refine lt_of_le_of_ne (hle1 0 (mem_ball_zero_iff.mpr (by simp))) ?_
    intro h01
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hdiff
      (mem_ball_zero_iff.mpr (by simp))
      (fun w hw ↦ (hle1 w hw).trans_eq h01.symm)
    obtain ⟨w, hw, hwne⟩ := hnc
    have hw_eq : g w / g1 = g 0 / g1 := hconst hw
    rw [div_left_inj₀ hg1_ne] at hw_eq
    exact hwne (by simpa [g] using hw_eq)
  let a : ℂ := h 0
  let F : ℂ → ℂ := fun w ↦ (h w - a) / (1 - star a * h w)
  have hdenom_ne : ∀ {u : ℂ}, ‖u‖ ≤ 1 → 1 - star a * u ≠ 0 := fun {u} hu h0 ↦ by
    have hmul : ‖star a * u‖ < 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_lt (by simpa using ha_lt)
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hmul; exact lt_irrefl _ hmul
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (hdiff.sub_const a).div ((differentiableOn_const 1).sub (hdiff.const_mul (star a)))
      fun w hw ↦ hdenom_ne (hle1 w hw)
  have hmob_le : ∀ {u : ℂ}, ‖u‖ ≤ 1 → ‖(u - a) / (1 - star a * u)‖ ≤ 1 := fun {u} hu ↦ by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hdenom_ne hu)),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have hid : Complex.normSq (1 - star a * u) - Complex.normSq (u - a) =
        (1 - Complex.normSq a) * (1 - Complex.normSq u) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]; ring
    have ha_sq : Complex.normSq a ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a, ha_lt]
    have hu_sq : Complex.normSq u ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u, hu]
    linarith [mul_nonneg (sub_nonneg.mpr ha_sq) (sub_nonneg.mpr hu_sq)]
  have hF0 : F 0 = 0 := by simp [F, a]
  have hF_schwarz : ∀ r ∈ Ioo (0 : ℝ) 1, ‖F r‖ ≤ r := fun r ⟨hr0, hr1⟩ ↦ by
    have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball hF_diff
      (fun w hw ↦ by rw [hF0, mem_closedBall_zero_iff]; exact hmob_le (hle1 w hw))
      (mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1))
    rwa [hF0, dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      div_one, one_mul] at hdist
  have hh1 : h 1 = 1 := by
    have hg1 : g 1 = g1 := by dsimp [g, g1]; simp only [one_mul, Function.update_eq_self]
    dsimp [h]; rw [hg1, div_self hg1_ne]
  have hF1 : ‖F 1‖ = 1 := by
    have ha_ne1 : 1 - (starRingEnd ℂ) a ≠ 0 := by simpa using hdenom_ne (u := 1) (by simp)
    have hstar : star (1 - a) = 1 - starRingEnd ℂ a := by simp
    have hnorm1 : ‖1 - a‖ = ‖1 - (starRingEnd ℂ) a‖ := by rw [← norm_star (1 - a), hstar]
    dsimp [F]; rw [hh1, mul_one, norm_div, hnorm1, div_self (norm_ne_zero_iff.mpr ha_ne1)]
  have hF_deriv1 : HasDerivAt F 0 1 := by
    have hh_deriv1 : HasDerivAt h 0 1 := by
      have hp := (caratheodoryJulia_partial_eq (c := 1) (α := α) hζ hζP k).div_const g1
      rw [← hzero] at hp; simpa [h, g, g1] using hp
    have hden1 : 1 - star a * h 1 ≠ 0 := by
      rw [hh1, mul_one]; simpa using hdenom_ne (u := 1) (by simp)
    convert (hh_deriv1.sub_const a).div
      ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hh_deriv1.const_mul (star a))) hden1 using 1
    simp [hh1]
  have htend_F : Tendsto (fun r : ℝ ↦ ‖(F r - F 1) / ((r : ℂ) - 1)‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hd := hF_deriv1.comp_ofReal.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
    have hslope : ∀ r : ℝ,
        ‖slope (fun t : ℝ ↦ F (t : ℂ)) 1 r‖ = ‖(F r - F 1) / ((r : ℂ) - 1)‖ := fun r ↦ by
      rw [slope_def_module, real_smul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
        div_eq_inv_mul, mul_comm]
    simpa only [hslope, norm_zero] using hd.norm
  have hge1 : ∀ r ∈ Ioo (0 : ℝ) 1, (1 : ℝ) ≤ ‖(F r - F 1) / ((r : ℂ) - 1)‖ := by
    intro r ⟨hr0, hr1⟩
    have hpos : 0 < 1 - r := sub_pos.mpr hr1
    rw [norm_div, show ‖(r : ℂ) - 1‖ = 1 - r by
      rw [norm_sub_rev, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hpos.le]]
    exact (one_le_div hpos).mpr ((by linarith [hF1, hF_schwarz r ⟨hr0, hr1⟩] :
      1 - r ≤ ‖F 1‖ - ‖F r‖).trans (by simpa [norm_sub_rev] using norm_sub_norm_le (F 1) (F r)))
  have hev1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (1 : ℝ) ≤ ‖(F r - F 1) / ((r : ℂ) - 1)‖ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using hge1 r hr
  linarith [ge_of_tendsto htend_F hev1]

end CaratheodoryJulia

/-! ### Polydisc boundary singularities -/

section BoundarySingularities

open MvPolynomial

/-- The polytorus `polytorus ι` is closed in `ι → ℂ`. -/
theorem isClosed_polytorus (ι : Type*) : IsClosed (polytorus ι) := by
  have heq : polytorus ι = Set.univ.pi fun _ : ι ↦ sphere (0 : ℂ) 1 := by
    ext u; simp [mem_polytorus_iff]
  rw [heq]
  exact isClosed_set_pi fun _ _ ↦ isClosed_sphere

/-- The polytorus `polytorus ι` is compact in `ι → ℂ`. -/
theorem isCompact_polytorus (ι : Type*) : IsCompact (polytorus ι) := by
  have heq : polytorus ι = Set.univ.pi fun _ : ι ↦ sphere (0 : ℂ) 1 := by
    ext u; simp [mem_polytorus_iff]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1

/-- A point `ζ : Fin d → ℂ` is a *boundary singularity* of `f : (Fin d → ℂ) → ℂ` on
`unitPolydisc d` if `ζ ∈ polytorus (Fin d)` and `f` admits no holomorphic extension matching `f`
on `U ∩ unitPolydisc d` for any open neighborhood `U` of `ζ`. -/
def IsPolydiscBoundarySingularity {d : ℕ} (f : (Fin d → ℂ) → ℂ) (ζ : Fin d → ℂ) : Prop :=
  ζ ∈ polytorus (Fin d) ∧
    ¬ ∃ U : Set (Fin d → ℂ), IsOpen U ∧ ζ ∈ U ∧ ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ unitPolydisc d)

theorem isPolydiscBoundarySingularity_def {d : ℕ} (f : (Fin d → ℂ) → ℂ) (ζ : Fin d → ℂ) :
    IsPolydiscBoundarySingularity f ζ =
      (ζ ∈ polytorus (Fin d) ∧
        ¬ ∃ U : Set (Fin d → ℂ), IsOpen U ∧ ζ ∈ U ∧ ∃ F : (Fin d → ℂ) → ℂ,
          DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ unitPolydisc d)) := rfl

@[simp, grind =]
theorem isPolydiscBoundarySingularity_iff {d : ℕ} {f : (Fin d → ℂ) → ℂ} {ζ : Fin d → ℂ} :
    IsPolydiscBoundarySingularity f ζ ↔
      (ζ ∈ polytorus (Fin d) ∧
        ¬ ∃ U : Set (Fin d → ℂ), IsOpen U ∧ ζ ∈ U ∧ ∃ F : (Fin d → ℂ) → ℂ,
          DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ unitPolydisc d)) := Iff.rfl

/-- The *boundary singularity set* `{ζ | IsPolydiscBoundarySingularity f ζ} ⊆ polytorus (Fin d)`
of `f : (Fin d → ℂ) → ℂ`. -/
def polydiscSingularitySet {d : ℕ} (f : (Fin d → ℂ) → ℂ) : Set (Fin d → ℂ) :=
  {ζ | IsPolydiscBoundarySingularity f ζ}

theorem polydiscSingularitySet_def {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    polydiscSingularitySet f = {ζ | IsPolydiscBoundarySingularity f ζ} := rfl

@[simp, grind =]
theorem mem_polydiscSingularitySet_iff {d : ℕ} {f : (Fin d → ℂ) → ℂ} {ζ : Fin d → ℂ} :
    ζ ∈ polydiscSingularitySet f ↔ IsPolydiscBoundarySingularity f ζ := Iff.rfl

/-- Every polydisc boundary singularity lies on `polytorus (Fin d)`. -/
theorem polydiscSingularitySet_subset_polytorus {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    polydiscSingularitySet f ⊆ polytorus (Fin d) :=
  fun _ h ↦ h.1

/-- The boundary singularity set `polydiscSingularitySet f` is closed in `Fin d → ℂ`. -/
theorem isClosed_polydiscSingularitySet {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    IsClosed (polydiscSingularitySet f) := by
  have heq : polydiscSingularitySet f =
      polytorus (Fin d) ∩
        (⋃ (U : Set (Fin d → ℂ)) (_ : IsOpen U) (_ : ∃ F : (Fin d → ℂ) → ℂ,
          DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ unitPolydisc d)), U)ᶜ := by
    ext ζ
    simp only [mem_polydiscSingularitySet_iff, isPolydiscBoundarySingularity_iff, mem_inter_iff,
      mem_compl_iff, mem_iUnion]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h ⟨U, hU, ⟨F, hFd, hFe⟩, hζU⟩; exact h ⟨U, hU, hζU, F, hFd, hFe⟩
    · rintro h ⟨U, hU, hζU, F, hFd, hFe⟩; exact h ⟨U, hU, ⟨F, hFd, hFe⟩, hζU⟩
  rw [heq]
  exact (isClosed_polytorus (Fin d)).inter
    (IsOpen.isClosed_compl <| isOpen_iUnion fun _ ↦ isOpen_iUnion fun hU ↦ isOpen_iUnion fun _ ↦ hU)

/-- Boundary singularities depend only on the values of `f` on `unitPolydisc d`. -/
theorem isPolydiscBoundarySingularity_congr {d : ℕ} {f g : (Fin d → ℂ) → ℂ}
    (hfg : EqOn f g (unitPolydisc d)) (ζ : Fin d → ℂ) :
    IsPolydiscBoundarySingularity f ζ ↔ IsPolydiscBoundarySingularity g ζ := by
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor <;> rintro ⟨U, hU, hζU, F, hFd, hFe⟩ <;> refine ⟨U, hU, hζU, F, hFd, fun z hz ↦ ?_⟩
  · exact (hFe hz).trans (hfg hz.2)
  · exact (hFe hz).trans (hfg hz.2).symm

/-- The boundary singularity set depends only on the values of `f` on `unitPolydisc d`. -/
theorem polydiscSingularitySet_congr {d : ℕ} {f g : (Fin d → ℂ) → ℂ}
    (hfg : EqOn f g (unitPolydisc d)) :
    polydiscSingularitySet f = polydiscSingularitySet g := by
  ext ζ; exact isPolydiscBoundarySingularity_congr hfg ζ

/-- Away from the zero locus of the denominator `P`, a rational expression `ratInner P c α` has no
boundary singularities. -/
theorem not_isPolydiscBoundarySingularity_of_eval_ne_zero {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    {c : ℂ} {α : Fin d → ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : ∀ z ∈ unitPolydisc d, f z = ratInner P c α z) {ζ : Fin d → ℂ}
    (hζP : MvPolynomial.eval ζ P ≠ 0) :
    ¬ IsPolydiscBoundarySingularity f ζ := by
  intro hsing
  apply hsing.2
  let Q₀ : MvPolynomial (Fin d) ℂ :=
    MvPolynomial.C c * (∏ i, MvPolynomial.X i ^ α i) * P.reflection
  let U : Set (Fin d → ℂ) := {z | MvPolynomial.eval z P ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (MvPolynomial.continuous_eval P)
  refine ⟨U, hU, hζP, fun z ↦ MvPolynomial.eval z Q₀ / MvPolynomial.eval z P, ?_, ?_⟩
  · simp_rw [div_eq_mul_inv]
    exact (differentiable_eval Q₀).differentiableOn.mul
      ((differentiable_eval P).differentiableOn.inv fun z hz ↦ hz)
  · intro z hz
    rw [hf z hz.2]; dsimp [ratInner, Q₀]; simp

/-- If `f` approaches two distinct limits along two filters inside `unitPolydisc d` converging to
`ζ ∈ polytorus (Fin d)`, then `ζ` is a boundary singularity of `f`. -/
theorem isPolydiscBoundarySingularity_of_tendsto_ne {d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : (Fin d → ℂ) → ℂ} {ζ : Fin d → ℂ} (hζ : ζ ∈ polytorus (Fin d))
    {x₁ x₂ : ι → Fin d → ℂ} (hx₁ : ∀ᶠ i in l, x₁ i ∈ unitPolydisc d)
    (hx₂ : ∀ᶠ i in l, x₂ i ∈ unitPolydisc d)
    (ht₁ : Tendsto x₁ l (𝓝 ζ)) (ht₂ : Tendsto x₂ l (𝓝 ζ))
    {w₁ w₂ : ℂ} (hw₁ : Tendsto (f ∘ x₁) l (𝓝 w₁)) (hw₂ : Tendsto (f ∘ x₂) l (𝓝 w₂))
    (hne : w₁ ≠ w₂) :
    IsPolydiscBoundarySingularity f ζ := by
  refine ⟨hζ, ?_⟩
  rintro ⟨U, hU, hζU, F, hF_diff, hF_eq⟩
  have hF_cont : ContinuousAt F ζ := hF_diff.continuousOn.continuousAt (hU.mem_nhds hζU)
  have hf1 : Tendsto (f ∘ x₁) l (𝓝 (F ζ)) := by
    refine (hF_cont.tendsto.comp ht₁).congr' ?_
    filter_upwards [ht₁.eventually (hU.mem_nhds hζU), hx₁] with i hiU hiD
    exact hF_eq ⟨hiU, hiD⟩
  have hf2 : Tendsto (f ∘ x₂) l (𝓝 (F ζ)) := by
    refine (hF_cont.tendsto.comp ht₂).congr' ?_
    filter_upwards [ht₂.eventually (hU.mem_nhds hζU), hx₂] with i hiU hiD
    exact hF_eq ⟨hiU, hiD⟩
  exact hne ((tendsto_nhds_unique hw₁ hf1).trans (tendsto_nhds_unique hw₂ hf2).symm)

/-- **Atoral boundary-singularity theorem**: for an atoral stable polynomial `P`, the boundary
singularities on `polytorus (Fin d)` of `ratInner P c α` (`‖c‖ = 1`) are precisely the zeros of `P`
on `polytorus (Fin d)`. -/
theorem isPolydiscBoundarySingularity_ratInner_iff_eval_eq_zero {d : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsStableOnPolydisc) (hPat : P.IsAtoral)
    {c : ℂ} (hc : ‖c‖ = 1) (α : Fin d → ℕ) {f : (Fin d → ℂ) → ℂ}
    (hf : ∀ z ∈ unitPolydisc d, f z = ratInner P c α z) {ζ : Fin d → ℂ}
    (hζ : ζ ∈ polytorus (Fin d)) :
    IsPolydiscBoundarySingularity f ζ ↔ MvPolynomial.eval ζ P = 0 := by
  constructor
  · intro hsing
    by_contra hne
    exact not_isPolydiscBoundarySingularity_of_eval_ne_zero hf hne hsing
  · intro hζP
    refine ⟨hζ, ?_⟩
    rintro ⟨U, hU, hζU, F, hF_diff, hF_eq⟩
    obtain ⟨ρ, hρ, hball_sub⟩ := Metric.isOpen_iff.mp hU ζ hζU
    let Q : MvPolynomial (Fin d) ℂ :=
      MvPolynomial.C c * (∏ i, MvPolynomial.X i ^ α i) * P.reflection
    let ε : ℝ := min (1 / 2) (ρ / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hρ)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_lt_ρ : ε < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
    let w₀ : Fin d → ℂ := (1 - ε) • ζ
    have hw₀_ball : w₀ ∈ ball ζ ρ := by
      rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
      intro i
      rw [Pi.sub_apply]
      have hi : w₀ i - ζ i = ((-ε : ℝ) : ℂ) * ζ i := by
        change (1 - ε) • ζ i - ζ i = _
        rw [Complex.real_smul]; push_cast; ring
      rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg hε_pos.le, mem_polytorus_iff.mp hζ i, mul_one]
      exact hε_lt_ρ
    have hw₀_disc : w₀ ∈ unitPolydisc d := mem_unitPolydisc_iff.mpr fun i ↦ by
      change ‖(1 - ε) • ζ i‖ < 1
      rw [Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), mem_polytorus_iff.mp hζ i, mul_one]
      linarith
    let g : (Fin d → ℂ) → ℂ := fun z ↦ MvPolynomial.eval z P * F z - MvPolynomial.eval z Q
    have hg_diff : DifferentiableOn ℂ g (ball ζ ρ) :=
      ((differentiable_eval P).differentiableOn.mul (hF_diff.mono hball_sub)).sub
        (differentiable_eval Q).differentiableOn
    have hg_ev : g =ᶠ[𝓝 w₀] fun _ ↦ 0 := by
      filter_upwards [(isOpen_ball.inter (isOpen_unitPolydisc d)).mem_nhds ⟨hw₀_ball, hw₀_disc⟩]
        with z ⟨hz_ball, hz_disc⟩
      have hFz : F z = ratInner P c α z := (hF_eq ⟨hball_sub hz_ball, hz_disc⟩).trans (hf z hz_disc)
      dsimp [g, Q]
      rw [hFz, ratInner_apply, mul_div_cancel₀ _ (hP z hz_disc)]
      simp [sub_self]
    have hg_all : ∀ z ∈ ball ζ ρ, MvPolynomial.eval z P * F z = MvPolynomial.eval z Q :=
      fun z hz ↦ sub_eq_zero.mp <| forall_eq_of_eventuallyEq_nhds_of_differentiableOn
        isOpen_ball (convex_ball ζ ρ).isPreconnected hg_diff hw₀_ball hg_ev z hz
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    have hPQ : IsRelPrime P Q := isRelPrime_C_mul_prod_X_pow_mul_reflection hP hPat hc_ne α
    obtain ⟨z, hz_ball, hzP, hzQ⟩ := MvPolynomial.exists_eval_eq_zero_eval_ne_zero_of_isRelPrime
      hP.ne_zero hPQ hζP isOpen_ball (mem_ball_self hρ)
    have hmul := hg_all z hz_ball
    rw [hzP, zero_mul] at hmul
    exact hzQ hmul.symm

/-- For an atoral stable polynomial `P` and `‖c‖ = 1`, `polydiscSingularitySet` of `ratInner P c α`
equals `{ζ ∈ polytorus (Fin d) | MvPolynomial.eval ζ P = 0}`. -/
theorem polydiscSingularitySet_ratInner_eq {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsStableOnPolydisc) (hPat : P.IsAtoral) {c : ℂ} (hc : ‖c‖ = 1) (α : Fin d → ℕ)
    {f : (Fin d → ℂ) → ℂ} (hf : ∀ z ∈ unitPolydisc d, f z = ratInner P c α z) :
    polydiscSingularitySet f = {ζ ∈ polytorus (Fin d) | MvPolynomial.eval ζ P = 0} := by
  ext ζ
  simp only [mem_polydiscSingularitySet_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦
    ⟨h.1, (isPolydiscBoundarySingularity_ratInner_iff_eval_eq_zero hP hPat hc α hf h.1).mp h⟩,
    fun ⟨hζ, hζP⟩ ↦
      (isPolydiscBoundarySingularity_ratInner_iff_eval_eq_zero hP hPat hc α hf hζ).mpr hζP⟩

end BoundarySingularities

/-! ### Concrete $d = 1$ and $d = 2$ witnesses -/

section ConcreteWitnesses

open MvPolynomial

/-- The elementary one-variable Blaschke factor $(z_0 - a) / (1 - \bar{a} z_0)$ on `Fin 1 → ℂ`. -/
noncomputable def finiteBlaschke (a : ℂ) (z : Fin 1 → ℂ) : ℂ :=
  (z 0 - a) / (1 - star a * z 0)

theorem finiteBlaschke_def (a : ℂ) (z : Fin 1 → ℂ) :
    finiteBlaschke a z = (z 0 - a) / (1 - star a * z 0) := rfl

@[simp, grind =]
theorem finiteBlaschke_apply (a : ℂ) (z : Fin 1 → ℂ) :
    finiteBlaschke a z = (z 0 - a) / (1 - star a * z 0) := rfl

private lemma finiteBlaschkeDenom_stable {a : ℂ} (ha : ‖a‖ < 1) :
    (1 - MvPolynomial.C (star a) * MvPolynomial.X 0 :
      MvPolynomial (Fin 1) ℂ).IsStableOnPolydisc := by
  intro z hz
  simp only [map_sub, map_one, map_mul, eval_C, eval_X]
  intro h0
  have hmul : ‖star a * z 0‖ < 1 := by
    rw [norm_mul, norm_star]
    calc ‖a‖ * ‖z 0‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left (mem_unitPolydisc_iff.mp hz 0).le
          (norm_nonneg a)
      _ < 1 := by rw [mul_one]; exact ha
  rw [← sub_eq_zero.mp h0, norm_one] at hmul
  exact lt_irrefl _ hmul

private lemma finiteBlaschkeDenom_degreeOf {a : ℂ} (ha0 : a ≠ 0) :
    (1 - MvPolynomial.C (star a) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ).degreeOf 0 = 1 := by
  let P : MvPolynomial (Fin 1) ℂ := 1 - MvPolynomial.C (star a) * MvPolynomial.X 0
  have hle : P.degreeOf 0 ≤ 1 := by
    refine (degreeOf_sub_le 0 _ _).trans (max_le (by simp) ?_)
    exact (degreeOf_mul_le 0 _ _).trans (by simp)
  have hge : 1 ≤ P.degreeOf 0 := by
    have hcoeff : P.coeff (Finsupp.single 0 1) = -star a := by
      rw [show P = 1 - MvPolynomial.C (star a) * MvPolynomial.X 0 from rfl,
        AddMonoidAlgebra.coeff_sub_apply, coeff_one, coeff_C_mul, coeff_X]
      simp
    calc 1 = (Finsupp.single (0 : Fin 1) 1) 0 := by simp
      _ ≤ P.degreeOf 0 := monomial_le_degreeOf 0
        (mem_support_iff.mpr (by rw [hcoeff]; exact neg_ne_zero.mpr (star_ne_zero.mpr ha0)))
  exact le_antisymm hle hge

private lemma finiteBlaschkeDenom_reflection {a : ℂ} (ha0 : a ≠ 0) :
    (1 - MvPolynomial.C (star a) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ).reflection =
      MvPolynomial.X 0 - MvPolynomial.C a := by
  refine eq_of_eval_eq_on_polytorus fun ζ hζ ↦ ?_
  have hdeg :
      (1 - MvPolynomial.C (star a) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ).degreeOf 0 = 1 :=
    finiteBlaschkeDenom_degreeOf ha0
  rw [eval_reflection_polytorus _ hζ]
  simp only [Fin.prod_univ_one, Fin.isValue, hdeg, pow_one, map_sub, map_one, map_mul, eval_C,
    eval_X, star_sub, star_one, star_mul', star_star]
  have hconj : ζ 0 * star (ζ 0) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mem_polytorus_iff.mp hζ 0, one_pow, Complex.ofReal_one]
  calc ζ 0 * (1 - a * star (ζ 0)) = ζ 0 - (ζ 0 * star (ζ 0)) * a := by ring
    _ = ζ 0 - a := by rw [hconj, one_mul]

/-- Every Blaschke factor `finiteBlaschke a` with `‖a‖ < 1` is a rational inner function on
`unitPolydisc 1`. -/
theorem isPolydiscRationalInner_finiteBlaschke {a : ℂ} (ha : ‖a‖ < 1) :
    IsPolydiscRationalInner (finiteBlaschke a) := by
  by_cases ha0 : a = 0
  · subst ha0
    refine rudinStout_iff.mpr ⟨1, 1, fun _ ↦ 1, by simp,
      isStableOnPolydisc_C.mpr one_ne_zero, isAtoral_one, fun z _ ↦ by simp [finiteBlaschke]⟩
  · let P : MvPolynomial (Fin 1) ℂ := 1 - MvPolynomial.C (star a) * MvPolynomial.X 0
    have hP_st : P.IsStableOnPolydisc := finiteBlaschkeDenom_stable ha
    have hP_refl : P.reflection = MvPolynomial.X 0 - MvPolynomial.C a :=
      finiteBlaschkeDenom_reflection ha0
    have hPat : P.IsAtoral := by
      intro d hdP hdPr
      have hbez : d ∣ MvPolynomial.C (1 - star a * a) := by
        have h1 : (MvPolynomial.X 0 - MvPolynomial.C a) * MvPolynomial.C (star a) + P =
            MvPolynomial.C (1 - star a * a) := by
          dsimp [P]; rw [map_sub, map_one, map_mul]; ring
        rw [← h1]
        exact dvd_add (dvd_mul_of_dvd_left (hP_refl ▸ hdPr) _) hdP
      have hne : (1 - star a * a : ℂ) ≠ 0 := by
        intro h0
        have hmul : ‖star a * a‖ < 1 := by
          rw [norm_mul, norm_star]
          nlinarith [norm_nonneg a, ha]
        rw [← sub_eq_zero.mp h0, norm_one] at hmul
        exact lt_irrefl _ hmul
      exact isUnit_of_dvd_unit hbez (hne.isUnit.map MvPolynomial.C)
    refine rudinStout_iff.mpr ⟨P, 1, 0, by simp, hP_st, hPat, fun z _ ↦ ?_⟩
    rw [hP_refl]; simp [finiteBlaschke, P]

/-- Finite Blaschke factors have no singularities on the unit circle. -/
theorem polydiscSingularitySet_finiteBlaschke {a : ℂ} (ha : ‖a‖ < 1) :
    polydiscSingularitySet (finiteBlaschke a) = ∅ := by
  ext ζ; simp only [mem_polydiscSingularitySet_iff, mem_empty_iff_false, iff_false]
  by_cases ha0 : a = 0
  · subst ha0
    exact not_isPolydiscBoundarySingularity_of_eval_ne_zero (P := 1) (c := 1) (α := fun _ ↦ 1)
      (fun z _ ↦ by simp [finiteBlaschke, ratInner]) (by simp)
  · intro hsing
    have hζ0 : ‖ζ 0‖ = 1 := mem_polytorus_iff.mp hsing.1 0
    let P : MvPolynomial (Fin 1) ℂ := 1 - MvPolynomial.C (star a) * MvPolynomial.X 0
    have hζP : eval ζ P ≠ 0 := fun h0 ↦ by
      simp only [P, map_sub, map_one, map_mul, eval_C, eval_X] at h0
      have hmul : ‖star a * ζ 0‖ < 1 := by rw [norm_mul, norm_star, hζ0, mul_one]; exact ha
      rw [← sub_eq_zero.mp h0, norm_one] at hmul
      exact lt_irrefl _ hmul
    exact not_isPolydiscBoundarySingularity_of_eval_ne_zero (P := P) (c := 1) (α := 0)
      (fun z _ ↦ by
        rw [ratInner_apply, finiteBlaschkeDenom_reflection ha0]
        simp [finiteBlaschke, P])
      hζP hsing

/-- For `a ≠ 0` (`‖a‖ < 1`), the Carathéodory--Julia weight of `finiteBlaschke a` equals the planar
Poisson kernel `(1 - ‖a‖ ^ 2) / ‖ζ 0 - a‖ ^ 2`. -/
theorem caratheodoryJuliaWeight_finiteBlaschke {a : ℂ} (ha : ‖a‖ < 1) (ha0 : a ≠ 0)
    {ζ : Fin 1 → ℂ} (hζ : ζ ∈ polytorus (Fin 1)) :
    caratheodoryJuliaWeight
        (1 - MvPolynomial.C (star a) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) 0 ζ 0 =
      (1 - ‖a‖ ^ 2) / ‖ζ 0 - a‖ ^ 2 := by
  let P : MvPolynomial (Fin 1) ℂ := 1 - MvPolynomial.C (star a) * MvPolynomial.X 0
  have hdeg : P.degreeOf 0 = 1 := finiteBlaschkeDenom_degreeOf ha0
  have hpderiv : MvPolynomial.pderiv (0 : Fin 1) P = -MvPolynomial.C (star a) := by
    simp [P]
  have hζ0 : ‖ζ 0‖ = 1 := mem_polytorus_iff.mp hζ 0
  let w : ℂ := star a * ζ 0
  have hw_eq : w = star a * ζ 0 := rfl
  have hw_lt : ‖w‖ < 1 := by rw [hw_eq, norm_mul, norm_star, hζ0, mul_one]; exact ha
  have hden_ne : 1 - w ≠ 0 := fun h0 ↦ by
    rw [← sub_eq_zero.mp h0, norm_one] at hw_lt; exact lt_irrefl _ hw_lt
  have hden_norm : ‖1 - w‖ = ‖ζ 0 - a‖ := by
    have hconj : ζ 0 * star (ζ 0) = 1 := by
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ0, one_pow,
        Complex.ofReal_one]
    have hprod : star (ζ 0) * (ζ 0 - a) = star (1 - w) := by
      rw [hw_eq, star_sub, star_one, star_mul', star_star, mul_sub,
        mul_comm (star (ζ 0)) (ζ 0), hconj]
      ring
    calc ‖1 - w‖ = ‖star (1 - w)‖ := (norm_star (1 - w)).symm
      _ = ‖star (ζ 0) * (ζ 0 - a)‖ := by rw [hprod]
      _ = ‖ζ 0 - a‖ := by rw [norm_mul, norm_star, hζ0, one_mul]
  have hw_sq : ‖w‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [hw_eq, norm_mul, norm_star, hζ0, mul_one]
  have hwt_re : caratheodoryJuliaWeight P 0 ζ 0 =
      1 + 2 * (w / (1 - w)).re := by
    simp only [caratheodoryJuliaWeight_apply, Pi.zero_apply, hdeg, hpderiv, Nat.cast_zero,
      Nat.cast_one, zero_add]
    have hevalP : MvPolynomial.eval ζ P = 1 - w := by simp [P, w]
    have hevalD : ζ 0 * MvPolynomial.eval ζ (-MvPolynomial.C (star a)) = -w := by
      simp [w]; ring
    rw [hevalP, hevalD, neg_div, Complex.neg_re]; ring
  rw [hwt_re, ← hw_sq, ← hden_norm, Complex.div_re, Complex.normSq_eq_norm_sq]
  have hid : (1 - w).re = 1 - w.re := by simp
  have hid_im : (1 - w).im = -w.im := by simp
  have hns : ‖1 - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hid, hid_im]; ring
  have hns_w : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hne_sq : ‖1 - w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_ne)
  rw [hid, hid_im]
  field_simp [hne_sq]
  nlinarith [hns, hns_w]

/-- The bidisc rational inner denominator $2 - z_0 - z_1 \in \mathbb{C}[z_0, z_1]$. -/
noncomputable def bidiscExampleDenom : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C 2 - MvPolynomial.X 0 - MvPolynomial.X 1

theorem bidiscExampleDenom_def :
    bidiscExampleDenom = MvPolynomial.C 2 - MvPolynomial.X 0 - MvPolynomial.X 1 := rfl

/-- The canonical bidisc rational inner function $(2 z_0 z_1 - z_0 - z_1) / (2 - z_0 - z_1)$
with an isolated singularity at `(1, 1)`. -/
noncomputable def bidiscExampleFun (z : Fin 2 → ℂ) : ℂ :=
  (2 * z 0 * z 1 - z 0 - z 1) / (2 - z 0 - z 1)

theorem bidiscExampleFun_def (z : Fin 2 → ℂ) :
    bidiscExampleFun z = (2 * z 0 * z 1 - z 0 - z 1) / (2 - z 0 - z 1) := rfl

@[simp, grind =]
theorem bidiscExampleFun_apply (z : Fin 2 → ℂ) :
    bidiscExampleFun z = (2 * z 0 * z 1 - z 0 - z 1) / (2 - z 0 - z 1) := rfl

/-- `bidiscExampleDenom` is polydisc-stable on `unitPolydisc 2`. -/
theorem isStableOnPolydisc_bidiscExampleDenom : bidiscExampleDenom.IsStableOnPolydisc := by
  intro z hz h0
  simp only [bidiscExampleDenom, map_sub, map_ofNat, eval_X] at h0
  have hz0 : ‖z 0‖ < 1 := mem_unitPolydisc_iff.mp hz 0
  have hz1 : ‖z 1‖ < 1 := mem_unitPolydisc_iff.mp hz 1
  have hsum : z 0 + z 1 = 2 := by linear_combination -h0
  have hnorm : ‖(2 : ℂ)‖ ≤ ‖z 0‖ + ‖z 1‖ := hsum ▸ norm_add_le (z 0) (z 1)
  norm_num at hnorm; linarith

private lemma bidiscExampleDenom_degreeOf (i : Fin 2) : bidiscExampleDenom.degreeOf i = 1 := by
  have hX_le : ∀ j : Fin 2, (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ).degreeOf i ≤ 1 := by
    intro j; rw [degreeOf_X]; split_ifs <;> norm_num
  have hle : bidiscExampleDenom.degreeOf i ≤ 1 :=
    (degreeOf_sub_le i _ _).trans
      (max_le ((degreeOf_sub_le i _ _).trans (max_le (by simp) (hX_le 0))) (hX_le 1))
  have hge : 1 ≤ bidiscExampleDenom.degreeOf i := by
    have hcoeff : bidiscExampleDenom.coeff (Finsupp.single i 1) = -1 := by
      rw [show bidiscExampleDenom = MvPolynomial.C 2 - MvPolynomial.X 0 - MvPolynomial.X 1 from rfl,
        AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_sub_apply, coeff_C, coeff_X,
        coeff_X]
      fin_cases i <;> simp [Finsupp.ext_iff, Fin.forall_fin_two]
    calc 1 = (Finsupp.single i 1) i := by simp
      _ ≤ bidiscExampleDenom.degreeOf i := monomial_le_degreeOf i
        (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
  exact le_antisymm hle hge

/-- The reflection of `bidiscExampleDenom` is $2 z_0 z_1 - z_0 - z_1$. -/
theorem reflection_bidiscExampleDenom :
    bidiscExampleDenom.reflection =
      MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.X 0 - MvPolynomial.X 1 := by
  refine eq_of_eval_eq_on_polytorus fun ζ hζ ↦ ?_
  rw [eval_reflection_polytorus _ hζ]
  simp only [Fin.prod_univ_two, Fin.isValue]
  rw [bidiscExampleDenom_degreeOf 0, bidiscExampleDenom_degreeOf 1, pow_one, pow_one]
  simp only [bidiscExampleDenom, map_sub, map_ofNat, map_mul, eval_X, star_sub, star_ofNat]
  have h0 : ζ 0 * star (ζ 0) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mem_polytorus_iff.mp hζ 0, one_pow, Complex.ofReal_one]
  have h1 : ζ 1 * star (ζ 1) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mem_polytorus_iff.mp hζ 1, one_pow, Complex.ofReal_one]
  calc (ζ 0 * ζ 1) * (2 - star (ζ 0) - star (ζ 1))
      = 2 * ζ 0 * ζ 1 - (ζ 0 * star (ζ 0)) * ζ 1 - (ζ 1 * star (ζ 1)) * ζ 0 := by ring
    _ = 2 * ζ 0 * ζ 1 - ζ 0 - ζ 1 := by rw [h0, h1]; ring

/-- `bidiscExampleDenom` is atoral (`IsRelPrime P P.reflection`). -/
theorem isAtoral_bidiscExampleDenom : bidiscExampleDenom.IsAtoral := by
  intro d hdP hdPr
  rw [reflection_bidiscExampleDenom] at hdPr
  have haxis : ∀ j : Fin 2, d ∣ -MvPolynomial.C 2 * (MvPolynomial.X j - 1) ^ 2 := by
    have hj0 : (MvPolynomial.C 2 * MvPolynomial.X 0 - 1) * bidiscExampleDenom +
        (MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 -
          MvPolynomial.X 0 - MvPolynomial.X 1) =
        -MvPolynomial.C 2 * (MvPolynomial.X 0 - 1) ^ 2 := by
      simp only [bidiscExampleDenom, map_ofNat]; ring
    have hj1 : (MvPolynomial.C 2 * MvPolynomial.X 1 - 1) * bidiscExampleDenom +
        (MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 -
          MvPolynomial.X 0 - MvPolynomial.X 1) =
        -MvPolynomial.C 2 * (MvPolynomial.X 1 - 1) ^ 2 := by
      simp only [bidiscExampleDenom, map_ofNat]; ring
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact hj0 ▸ dvd_add (dvd_mul_of_dvd_right hdP _) hdPr
    · exact hj1 ▸ dvd_add (dvd_mul_of_dvd_right hdP _) hdPr
  have haxis_ne : ∀ j : Fin 2,
      (-MvPolynomial.C 2 * (MvPolynomial.X j - 1) ^ 2 : MvPolynomial (Fin 2) ℂ) ≠ 0 := fun j h0 ↦ by
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℂ))) h0
    simp at hev
  have hdeg_zero : ∀ {i j : Fin 2}, i ≠ j → d.degreeOf i = 0 := fun {i j} hij ↦ by
    obtain ⟨e, he⟩ := haxis j
    have hde : d ≠ 0 ∧ e ≠ 0 := mul_ne_zero_iff.mp (he ▸ haxis_ne j)
    have hsum : d.degreeOf i + e.degreeOf i =
        (-MvPolynomial.C 2 * (MvPolynomial.X j - 1) ^ 2 : MvPolynomial (Fin 2) ℂ).degreeOf i := by
      rw [← degreeOf_mul_eq hde.1 hde.2, ← he]
    have hsub : (MvPolynomial.X j - 1 : MvPolynomial (Fin 2) ℂ).degreeOf i ≤ 0 := by
      rw [← map_one MvPolynomial.C]
      exact (degreeOf_sub_le i _ _).trans (max_le (by rw [degreeOf_X_of_ne hij]) (by simp))
    have hrhs : (-MvPolynomial.C 2 * (MvPolynomial.X j - 1) ^ 2 :
        MvPolynomial (Fin 2) ℂ).degreeOf i = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le i _ _).trans ?_)
      rw [degreeOf_neg, degreeOf_C, zero_add]
      exact (degreeOf_pow_le i _ 2).trans ((Nat.mul_le_mul_left 2 hsub).trans (by norm_num))
    omega
  have hdeg0 : d.degreeOf 0 = 0 := hdeg_zero (by decide : (0 : Fin 2) ≠ 1)
  have hdeg1 : d.degreeOf 1 = 0 := hdeg_zero (by decide : (1 : Fin 2) ≠ 0)
  have hd_supp : d.support ⊆ {0} := fun m hm ↦ Finset.mem_singleton.mpr <| by
    ext i; fin_cases i
    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 0 hm).trans hdeg0.le)
    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 1 hm).trans hdeg1.le)
  have hd_deg : d.totalDegree = 0 := Nat.eq_zero_of_le_zero <|
    d.totalDegree_le_degrees_card.trans (by
      rw [degrees_eq_zero_iff_support_subset_zero.mpr hd_supp, Multiset.card_zero])
  have hd_C := totalDegree_eq_zero_iff_eq_C.mp hd_deg
  have hd_ne : d ≠ 0 := fun h0 ↦ haxis_ne 0 (zero_dvd_iff.mp (h0 ▸ haxis 0))
  have hc0 : d.coeff 0 ≠ 0 := fun h0 ↦ hd_ne (by rw [hd_C, h0, map_zero])
  rw [hd_C]
  exact hc0.isUnit.map MvPolynomial.C

/-- `bidiscExampleFun` is a rational inner function on `unitPolydisc 2`. -/
theorem isPolydiscRationalInner_bidiscExampleFun : IsPolydiscRationalInner bidiscExampleFun :=
  rudinStout_iff.mpr ⟨bidiscExampleDenom, 1, 0, by simp, isStableOnPolydisc_bidiscExampleDenom,
    isAtoral_bidiscExampleDenom, fun z _ ↦ by
      rw [reflection_bidiscExampleDenom]; simp [bidiscExampleFun, bidiscExampleDenom]⟩

/-- The boundary singularity set of `bidiscExampleFun` on `𝕋^2` is the singleton `{(1, 1)}`. -/
theorem polydiscSingularitySet_bidiscExampleFun :
    polydiscSingularitySet bidiscExampleFun = {(fun _ : Fin 2 ↦ (1 : ℂ))} := by
  have heq : polydiscSingularitySet bidiscExampleFun =
      {ζ ∈ polytorus (Fin 2) | MvPolynomial.eval ζ bidiscExampleDenom = 0} :=
    polydiscSingularitySet_ratInner_eq isStableOnPolydisc_bidiscExampleDenom
      isAtoral_bidiscExampleDenom (c := 1) (by simp) 0 fun z _ ↦ by
        rw [ratInner_apply, reflection_bidiscExampleDenom]
        simp [bidiscExampleFun, bidiscExampleDenom]
  rw [heq]
  ext ζ
  simp only [Set.mem_ofPred_eq, mem_singleton_iff, mem_polytorus_iff]
  constructor
  · rintro ⟨hζ, hζ0⟩
    simp only [bidiscExampleDenom, map_sub, map_ofNat, eval_X] at hζ0
    have hsum : ζ 0 + ζ 1 = 2 := by linear_combination -hζ0
    have hre_sum : (ζ 0).re + (ζ 1).re = 2 := by
      have h := congrArg Complex.re hsum
      simpa using h
    have hre0 : (ζ 0).re ≤ 1 := (Complex.re_le_norm (ζ 0)).trans (hζ 0).le
    have hre1 : (ζ 1).re ≤ 1 := (Complex.re_le_norm (ζ 1)).trans (hζ 1).le
    have hre0_eq : (ζ 0).re = 1 := by linarith
    have hre1_eq : (ζ 1).re = 1 := by linarith
    have him0 : (ζ 0).im = 0 := by
      have hsq := Complex.normSq_eq_norm_sq (ζ 0)
      rw [Complex.normSq_apply, hζ 0, one_pow, hre0_eq] at hsq
      nlinarith [sq_nonneg (ζ 0).im]
    have him1 : (ζ 1).im = 0 := by
      have hsq := Complex.normSq_eq_norm_sq (ζ 1)
      rw [Complex.normSq_apply, hζ 1, one_pow, hre1_eq] at hsq
      nlinarith [sq_nonneg (ζ 1).im]
    ext i; fin_cases i <;> exact Complex.ext (by assumption) (by assumption)
  · rintro rfl
    exact ⟨fun _ ↦ by simp, by simp [bidiscExampleDenom]; norm_num⟩

/-- The point `(1, 1) ∈ 𝕋^2` is a boundary singularity of `bidiscExampleFun`. -/
theorem one_isPolydiscBoundarySingularity_bidiscExampleFun :
    IsPolydiscBoundarySingularity bidiscExampleFun (fun _ ↦ 1) := by
  rw [← mem_polydiscSingularitySet_iff, polydiscSingularitySet_bidiscExampleFun]
  rfl

end ConcreteWitnesses

end Complex
