/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure

/-!
# Complex-Valued Negative Definite Functions on Additive Commutative Groups

This module develops complex-valued negative definite functions `ψ : G → ℂ` on an additive
commutative group `G`:

1. **Definition, kernel equivalence, and real bridge**: `Complex.IsNegativeDefiniteFun`, its kernel
   characterization `Complex.isNegativeDefiniteFun_iff_posSemidef` via positive semidefiniteness of
   `(x, y) ↦ ψ x + star (ψ y) - ψ (x - y)`, and `Complex.isNegativeDefiniteFun_ofReal_iff`.
2. **Basic consequences**: origin nonnegativity and reality, conjugate symmetry
   `ψ (-x) = star (ψ x)`, real-part lower bounds `(ψ 0).re ≤ (ψ x).re` and `0 ≤ (ψ x).re`,
   conjugation, and real parts.
3. **Closure and generators**: cone closure, pullbacks, filter limits, `F 0 - F x` from
   `TauCeti.IsPositiveDefiniteSub` via `TauCeti.IsPositiveDefiniteSub.compoundPoisson`, purely
   imaginary homomorphisms `±Complex.I * L x`, and squared norms on real inner-product spaces.
4. **Schoenberg's exponential characterization**: `IsNegativeDefiniteFun ψ` iff `0 ≤ ψ 0` and
   `x ↦ Complex.exp (-(t : ℂ) * ψ x)` is difference-positive-definite for all `t ≥ 0` (or `t > 0`).
5. **Schilling's Cauchy–Schwarz inequalities and continuity**: complex and real-part Cauchy–Schwarz
   bounds, subadditivity of `√(ψ ·).re`, `min` bounds, and `ContinuousAt ψ 0 → Continuous ψ`.
6. **Witnesses and sharpness**: positive, negative, and Schilling sharpness witnesses on `ℝ`.

## Main declarations

* `Complex.IsNegativeDefiniteFun`, `Complex.isNegativeDefiniteFun_def`,
  `Complex.isNegativeDefiniteFun_iff`, `Complex.isNegativeDefiniteFun_iff_posSemidef`,
  `Complex.IsNegativeDefiniteFun.posSemidef`, `Complex.IsNegativeDefiniteFun.of_posSemidef`,
  `Complex.IsNegativeDefiniteFun.sum_nonpos`, `Complex.isNegativeDefiniteFun_ofReal_iff`,
  `Complex.IsNegativeDefiniteFun.map_zero_nonneg`, `Complex.IsNegativeDefiniteFun.map_zero_im`,
  `Complex.IsNegativeDefiniteFun.map_zero_re_nonneg`, `Complex.IsNegativeDefiniteFun.map_neg`,
  `Complex.IsNegativeDefiniteFun.re_nonneg`,
  `Complex.IsNegativeDefiniteFun.half_map_zero_re_le_re`,
  `Complex.IsNegativeDefiniteFun.re_isNegativeDefiniteFun`,
  `Complex.IsNegativeDefiniteFun.re_isConditionallyNegDef`.
* `Complex.isNegativeDefiniteFun_zero`, `Complex.isNegativeDefiniteFun_const`,
  `Complex.IsNegativeDefiniteFun.add`, `Complex.IsNegativeDefiniteFun.smul`,
  `Complex.IsNegativeDefiniteFun.sum`, `Complex.IsNegativeDefiniteFun.conj`,
  `Complex.IsNegativeDefiniteFun.comp_addMonoidHom`, `Complex.IsNegativeDefiniteFun.comp_neg`,
  `Complex.IsNegativeDefiniteFun.comp_smul`, `Complex.IsNegativeDefiniteFun.of_tendsto`,
  `Complex.isNegativeDefiniteFun_const_sub_of_isPositiveDefiniteSub`,
  `Complex.isNegativeDefiniteFun_I_mul_addMonoidHom`,
  `Complex.isNegativeDefiniteFun_neg_I_mul_addMonoidHom`, `Complex.isNegativeDefiniteFun_norm_sq`.
* `Complex.IsNegativeDefiniteFun.isPositiveDefiniteSub_exp_neg_mul`,
  `Complex.isNegativeDefiniteFun_of_isPositiveDefiniteSub_exp_neg_mul`,
  `Complex.schoenberg_isNegativeDefiniteFun_iff`,
  `Complex.IsNegativeDefiniteFun.norm_add_sub_add_le`,
  `Complex.IsNegativeDefiniteFun.norm_add_star_sub_sub_le`,
  `Complex.IsNegativeDefiniteFun.abs_re_add_sub_add_le`,
  `Complex.IsNegativeDefiniteFun.abs_re_add_sub_sub_le`,
  `Complex.IsNegativeDefiniteFun.sqrt_re_add_le`, `Complex.IsNegativeDefiniteFun.sqrt_re_sub_le`,
  `Complex.IsNegativeDefiniteFun.abs_sqrt_re_sub_le`,
  `Complex.IsNegativeDefiniteFun.sq_sqrt_re_sub_le_min_re`,
  `Complex.IsNegativeDefiniteFun.sq_sqrt_re_sub_le_min_re_sub`,
  `Complex.IsNegativeDefiniteFun.continuous_of_continuousAt_zero`.
* `Complex.isNegativeDefiniteFun_neg_I_mul_ofReal`, `Complex.isNegativeDefiniteFun_sq_ofReal`,
  `Complex.not_isNegativeDefiniteFun_neg_one`, `Complex.not_isNegativeDefiniteFun_neg_sq_ofReal`,
  `Complex.not_norm_neg_I_mul_add_sub_sub_le`, `Complex.not_abs_sq_add_sq_sub_add_sq_le`,
  `Complex.sq_ofReal_abs_re_add_sub_add_eq`.

## References

* Vitaly Makogin, Evgeny Spodarev, *A short memory condition for infinitely divisible random
  fields*, arXiv:2407.09205 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix TauCeti
open scoped ComplexOrder Topology InnerProductSpace

namespace Complex

/-! ### Definition and finite-family nonpositivity -/

section Definition

variable {G : Type*} [AddCommGroup G]

/-- A function `ψ : G → ℂ` on an additive commutative group is **negative definite** if `0 ≤ ψ 0`
in `ComplexOrder`, `ψ (-x) = star (ψ x)` for all `x : G`, and every zero-sum Hermitian quadratic
form satisfies `∑ i, ∑ j, c i * star (c j) * ψ (x i - x j) ≤ 0`. -/
def IsNegativeDefiniteFun (ψ : G → ℂ) : Prop :=
  0 ≤ ψ 0 ∧ (∀ x, ψ (-x) = star (ψ x)) ∧
    ∀ (n : ℕ) (x : Fin n → G) (c : Fin n → ℂ),
      ∑ i, c i = 0 → ∑ i, ∑ j, c i * star (c j) * ψ (x i - x j) ≤ 0

/-- Definitional unfolding of `Complex.IsNegativeDefiniteFun`. -/
theorem isNegativeDefiniteFun_def (ψ : G → ℂ) :
    IsNegativeDefiniteFun ψ = (0 ≤ ψ 0 ∧ (∀ x, ψ (-x) = star (ψ x)) ∧
      ∀ (n : ℕ) (x : Fin n → G) (c : Fin n → ℂ),
        ∑ i, c i = 0 → ∑ i, ∑ j, c i * star (c j) * ψ (x i - x j) ≤ 0) := rfl

/-- Characterization of `Complex.IsNegativeDefiniteFun` by its three defining properties. -/
@[grind =]
theorem isNegativeDefiniteFun_iff {ψ : G → ℂ} :
    IsNegativeDefiniteFun ψ ↔ 0 ≤ ψ 0 ∧ (∀ x, ψ (-x) = star (ψ x)) ∧
      ∀ (n : ℕ) (x : Fin n → G) (c : Fin n → ℂ),
        ∑ i, c i = 0 → ∑ i, ∑ j, c i * star (c j) * ψ (x i - x j) ≤ 0 := Iff.rfl

end Definition

namespace IsNegativeDefiniteFun

variable {G : Type*} [AddCommGroup G] {ψ : G → ℂ}

/-- The value of a negative definite function at `0` is real and nonnegative. -/
theorem map_zero_nonneg (hψ : IsNegativeDefiniteFun ψ) : 0 ≤ ψ 0 := hψ.1

/-- The value of a negative definite function at `0` has zero imaginary part. -/
theorem map_zero_im (hψ : IsNegativeDefiniteFun ψ) : (ψ 0).im = 0 :=
  ((Complex.nonneg_iff.mp hψ.map_zero_nonneg).2).symm

/-- The real part of the value of a negative definite function at `0` is nonnegative. -/
theorem map_zero_re_nonneg (hψ : IsNegativeDefiniteFun ψ) : 0 ≤ (ψ 0).re :=
  (Complex.nonneg_iff.mp hψ.map_zero_nonneg).1

/-- The value of a negative definite function at `0` equals `((ψ 0).re : ℂ)`. -/
theorem map_zero_eq_ofReal_re (hψ : IsNegativeDefiniteFun ψ) : ψ 0 = ((ψ 0).re : ℂ) := by
  apply Complex.ext <;> simp [hψ.map_zero_im]

/-- A negative definite function satisfies conjugate symmetry `ψ (-x) = star (ψ x)`. -/
theorem map_neg (hψ : IsNegativeDefiniteFun ψ) (x : G) : ψ (-x) = star (ψ x) := hψ.2.1 x

/-- Zero-sum nonpositivity of a negative definite function over `Fin n`. -/
theorem fin_sum_nonpos (hψ : IsNegativeDefiniteFun ψ) {n : ℕ} (x : Fin n → G) {c : Fin n → ℂ}
    (hc : ∑ i, c i = 0) : ∑ i, ∑ j, c i * star (c j) * ψ (x i - x j) ≤ 0 := hψ.2.2 n x c hc

/-- Zero-sum nonpositivity over an arbitrary finite index type `[Fintype ι]`. -/
theorem sum_nonpos (hψ : IsNegativeDefiniteFun ψ) {ι : Type*} [Fintype ι] (x : ι → G)
    {c : ι → ℂ} (hc : ∑ i, c i = 0) : ∑ i, ∑ j, c i * star (c j) * ψ (x i - x j) ≤ 0 := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have heq : (∑ i, ∑ j, c (e i) * star (c (e j)) * ψ (x (e i) - x (e j))) =
      ∑ i : ι, ∑ j : ι, c i * star (c j) * ψ (x i - x j) := by
    calc (∑ i, ∑ j, c (e i) * star (c (e j)) * ψ (x (e i) - x (e j)))
        = ∑ i, ∑ y : ι, c (e i) * star (c y) * ψ (x (e i) - x y) :=
          Finset.sum_congr rfl fun i _ ↦
            e.sum_comp fun y ↦ c (e i) * star (c y) * ψ (x (e i) - x y)
      _ = ∑ i : ι, ∑ j : ι, c i * star (c j) * ψ (x i - x j) :=
          e.sum_comp fun i ↦ ∑ j : ι, c i * star (c j) * ψ (x i - x j)
  exact heq ▸ hψ.fin_sum_nonpos (fun i ↦ x (e i)) ((e.sum_comp c).trans hc)

end IsNegativeDefiniteFun

/-! ### Positive-semidefinite kernel equivalence and real-valued bridge -/

section KernelAndReal

variable {G : Type*} [AddCommGroup G] {ψ : G → ℂ}

private lemma complex_nonpos_iff {z : ℂ} : z ≤ 0 ↔ z.re ≤ 0 ∧ z.im = 0 := by
  rw [← neg_nonneg, Complex.nonneg_iff]; simp [eq_comm]

private lemma sum_mul_const_right {ι : Type*} [Fintype ι] (f g : ι → ℂ) (a : ℂ) :
    (∑ i, ∑ j, f i * g j * a) = (∑ i, f i) * (∑ j, g j) * a := by
  symm; rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

private lemma sum_mul_sep {ι : Type*} [Fintype ι] (a b f : ι → ℂ) :
    (∑ i, ∑ j, a i * f i * b j) = (∑ i, a i * f i) * ∑ j, b j := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- A negative definite function `ψ : G → ℂ` induces the positive-semidefinite Gromov-type kernel
`(x, y) ↦ ψ x + star (ψ y) - ψ (x - y)`. -/
theorem IsNegativeDefiniteFun.posSemidef (hψ : IsNegativeDefiniteFun ψ) :
    Matrix.PosSemidef (fun x y : G ↦ ψ x + star (ψ y) - ψ (x - y)) := by
  refine posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ v d ↦ ?_⟩
  · have hsub : -(a - b) = b - a := neg_sub a b
    simp only [star_sub, star_add, star_star, ← hψ.map_neg (a - b), hsub]; ring
  · let S : ℂ := ∑ i, star (d i)
    let v' : Option ι → G := fun | none => 0 | some i => v i
    let c' : Option ι → ℂ := fun | none => -S | some i => star (d i)
    have hc' : ∑ p : Option ι, c' p = 0 := by simp [Fintype.sum_option, c', S]
    have hnd := neg_nonneg.mpr (hψ.sum_nonpos v' hc')
    have hS' : star S = ∑ j, d j := by simp [S]
    have h1 (i j : ι) : star (d i) * (ψ (v i) + star (ψ (v j)) - ψ (v i - v j)) * d j =
        star (d i) * ψ (v i) * d j + d j * star (ψ (v j)) * star (d i) -
          star (d i) * d j * ψ (v i - v j) := by ring
    have hlhs : (∑ i, ∑ j, star (d i) * (ψ (v i) + star (ψ (v j)) - ψ (v i - v j)) * d j) =
        star S * (∑ i, star (d i) * ψ (v i)) + S * (∑ j, d j * star (ψ (v j))) -
          ∑ i, ∑ j, star (d i) * d j * ψ (v i - v j) := by
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_mul_sep, ← hS']
      rw [Finset.sum_comm (f := fun i j ↦ d j * star (ψ (v j)) * star (d i)), sum_mul_sep]
      change _ + (∑ j, d j * star (ψ (v j))) * S - _ = _; ring
    have hrhs : (∑ p : Option ι, ∑ q : Option ι, c' p * star (c' q) * ψ (v' p - v' q)) =
        S * star S * ψ 0 - S * (∑ j, d j * star (ψ (v j))) -
          star S * (∑ i, star (d i) * ψ (v i)) +
          ∑ i, ∑ j, star (d i) * d j * ψ (v i - v j) := by
      simp only [Fintype.sum_option, c', v', zero_sub, sub_zero, star_neg, star_star,
        hψ.map_neg, Finset.sum_add_distrib]
      have ha : (∑ j, -S * d j * star (ψ (v j))) = -S * ∑ j, d j * star (ψ (v j)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hb : (∑ i, star (d i) * -star S * ψ (v i)) = -star S * ∑ i, star (d i) * ψ (v i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [ha, hb]; simp; ring
    have hsum_eq : (∑ i, ∑ j, star (d i) * (ψ (v i) + star (ψ (v j)) - ψ (v i - v j)) * d j) =
        S * star S * ψ 0 - ∑ p : Option ι, ∑ q : Option ι,
          c' p * star (c' q) * ψ (v' p - v' q) := by rw [hlhs, hrhs]; ring
    exact hsum_eq ▸ add_nonneg (mul_nonneg (mul_star_self_nonneg S) hψ.map_zero_nonneg) hnd

/-- If `(x, y) ↦ ψ x + star (ψ y) - ψ (x - y)` is positive semidefinite, then `ψ` is negative
definite. -/
theorem IsNegativeDefiniteFun.of_posSemidef
    (hK : Matrix.PosSemidef (fun x y : G ↦ ψ x + star (ψ y) - ψ (x - y))) :
    IsNegativeDefiniteFun ψ := by
  have h0_star : star (ψ 0) = ψ 0 := by
    have hH := hK.isHermitian.apply 0 0
    simp only [sub_self, star_sub, star_add, star_star] at hH
    simpa [add_sub_cancel_left] using hH.symm
  refine ⟨by simpa [sub_self, h0_star] using hK.diag_nonneg (i := 0), fun x ↦ ?_, fun n x c hc ↦ ?_⟩
  · have hH := hK.isHermitian.apply 0 x
    simp only [sub_zero, zero_sub, star_sub, star_add, h0_star] at hH
    have heq : ψ 0 = ψ 0 + star (ψ x) - ψ (-x) := by simpa using hH
    calc ψ (-x) = ψ 0 + star (ψ x) - (ψ 0 + star (ψ x) - ψ (-x)) := by ring
      _ = ψ 0 + star (ψ x) - ψ 0 := by rw [← heq]
      _ = star (ψ x) := by ring
  · have hpos := (posSemidef_iff_finite_sum.{_, _, 0}.mp hK).2 x (fun i ↦ star (c i))
    have hsum_star : ∑ j : Fin n, star (c j) = 0 := by rw [← star_sum, hc, star_zero]
    have hterm (i j : Fin n) : star (star (c i)) *
          (ψ (x i) + star (ψ (x j)) - ψ (x i - x j)) * star (c j) =
        (c i * ψ (x i)) * star (c j) + (star (c j) * star (ψ (x j))) * c i -
          c i * star (c j) * ψ (x i - x j) := by rw [star_star]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_mul_sep] at hpos
    rw [Finset.sum_comm (f := fun i j ↦ star (c j) * star (ψ (x j)) * c i), sum_mul_sep] at hpos
    rw [hc, hsum_star, mul_zero, mul_zero, add_zero, zero_sub, neg_nonneg] at hpos
    exact hpos

/-- Equivalence between `Complex.IsNegativeDefiniteFun ψ` and positive semidefiniteness of
`(x, y) ↦ ψ x + star (ψ y) - ψ (x - y)`. -/
theorem isNegativeDefiniteFun_iff_posSemidef :
    IsNegativeDefiniteFun ψ ↔ Matrix.PosSemidef (fun x y : G ↦ ψ x + star (ψ y) - ψ (x - y)) :=
  ⟨IsNegativeDefiniteFun.posSemidef, IsNegativeDefiniteFun.of_posSemidef⟩

/-- A real-valued function `φ : G → ℝ` lifts to a complex-valued negative definite function if and
only if `0 ≤ φ 0` and `(x, y) ↦ φ (x - y)` is conditionally negative definite. -/
theorem isNegativeDefiniteFun_ofReal_iff {φ : G → ℝ} :
    IsNegativeDefiniteFun (fun x ↦ (φ x : ℂ)) ↔
      0 ≤ φ 0 ∧ IsConditionallyNegDef (fun x y ↦ φ (x - y)) := by
  constructor
  · intro hφ
    refine ⟨by simpa using hφ.map_zero_re_nonneg, isConditionallyNegDef_iff.mpr ⟨fun x y ↦ ?_,
      fun n x c hc ↦ ?_⟩⟩
    · have hneg := hφ.map_neg (x - y)
      rw [neg_sub, RCLike.star_def, Complex.conj_ofReal] at hneg
      exact (Complex.ofReal_injective hneg).symm
    · have hc' : ∑ i : Fin n, (c i : ℂ) = 0 := by norm_cast
      have hre : (∑ i, ∑ j, (c i : ℂ) * star (c j : ℂ) * (φ (x i - x j) : ℂ)).re =
          ∑ i, ∑ j, c i * c j * φ (x i - x j) := by
        simp only [Complex.re_sum, RCLike.star_def, Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by norm_cast
      exact hre ▸ (complex_nonpos_iff.mp (hφ.fin_sum_nonpos x hc')).1
  · rintro ⟨h0, hK⟩
    refine ⟨RCLike.ofReal_nonneg.mpr h0, fun x ↦ ?_, fun n x c hc ↦ ?_⟩
    · dsimp only; have hsym := hK.symm 0 x; simp only [zero_sub, sub_zero] at hsym
      rw [hsym, RCLike.star_def, Complex.conj_ofReal]
    · rw [complex_nonpos_iff]
      let a : Fin n → ℝ := fun i ↦ (c i).re
      let b : Fin n → ℝ := fun i ↦ (c i).im
      have ha : ∑ i, a i = 0 := by simpa [a] using congrArg Complex.re hc
      have hb : ∑ i, b i = 0 := by simpa [b] using congrArg Complex.im hc
      refine ⟨?_, ?_⟩
      · have hre : (∑ i, ∑ j, c i * star (c j) * (φ (x i - x j) : ℂ)).re =
            (∑ i, ∑ j, a i * a j * φ (x i - x j)) + ∑ i, ∑ j, b i * b j * φ (x i - x j) := by
          simp only [Complex.re_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp [RCLike.star_def, a, b]; ring
        exact hre ▸ add_nonpos (hK.fin_sum_nonpos x ha) (hK.fin_sum_nonpos x hb)
      · have him : (∑ i, ∑ j, c i * star (c j) * (φ (x i - x j) : ℂ)).im =
            (∑ i, ∑ j, b i * a j * φ (x i - x j)) - ∑ i, ∑ j, a i * b j * φ (x i - x j) := by
          simp only [Complex.im_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp [RCLike.star_def, a, b]; ring
        rw [him, sub_eq_zero, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [hK.symm (x i) (x j)]; ring

end KernelAndReal

/-! ### Basic consequences, conjugation, and real parts -/

namespace IsNegativeDefiniteFun

variable {G : Type*} [AddCommGroup G] {ψ : G → ℂ}

/-- Pointwise congruence for `Complex.IsNegativeDefiniteFun`. -/
theorem congr {φ : G → ℂ} (hψ : IsNegativeDefiniteFun ψ) (h : ∀ x, ψ x = φ x) :
    IsNegativeDefiniteFun φ := (funext h) ▸ hψ

/-- The real part of a negative definite function is bounded below by its value at `0`. -/
theorem map_zero_re_le_re (hψ : IsNegativeDefiniteFun ψ) (x : G) : (ψ 0).re ≤ (ψ x).re := by
  have hc : ∑ i : Fin 2, (![1, -1] : Fin 2 → ℂ) i = 0 := by simp [Fin.sum_univ_two]
  have hle := complex_nonpos_iff.mp (hψ.fin_sum_nonpos ![x, 0] hc)
  have hre : (∑ i : Fin 2, ∑ j : Fin 2,
      ![1, -1] i * star (![1, -1] j) * ψ (![x, 0] i - ![x, 0] j)).re =
      2 * (ψ 0).re - 2 * (ψ x).re := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_zero,
      zero_sub, hψ.map_neg, star_one, star_neg]
    simp [Complex.add_re, RCLike.star_def]; ring
  linarith [hle.1]

/-- Half the real part at `0` is bounded above by the real part at every group element. -/
theorem half_map_zero_re_le_re (hψ : IsNegativeDefiniteFun ψ) (x : G) :
    (ψ 0).re / 2 ≤ (ψ x).re := by linarith [hψ.map_zero_re_nonneg, hψ.map_zero_re_le_re x]

/-- Every negative definite function has nonnegative real part everywhere on `G`. -/
theorem re_nonneg (hψ : IsNegativeDefiniteFun ψ) (x : G) : 0 ≤ (ψ x).re :=
  hψ.map_zero_re_nonneg.trans (hψ.map_zero_re_le_re x)

/-- Pointwise conjugation preserves negative definiteness. -/
theorem conj (hψ : IsNegativeDefiniteFun ψ) : IsNegativeDefiniteFun (fun x ↦ star (ψ x)) :=
  of_posSemidef <| by
    have heq : (fun x y : G ↦ starRingEnd ℂ (ψ x + star (ψ y) - ψ (x - y))) =
        fun x y : G ↦ star (ψ x) + star (star (ψ y)) - star (ψ (x - y)) := by
      ext x y; simp [RCLike.star_def]
    exact heq ▸ hψ.posSemidef.conj

end IsNegativeDefiniteFun

/-- Pointwise conjugation preserves and reflects negative definiteness. -/
@[simp]
theorem isNegativeDefiniteFun_conj_iff {G : Type*} [AddCommGroup G] {ψ : G → ℂ} :
    IsNegativeDefiniteFun (fun x ↦ starRingEnd ℂ (ψ x)) ↔ IsNegativeDefiniteFun ψ :=
  ⟨fun h ↦ by simpa using h.conj, fun h ↦ by simpa [RCLike.star_def] using h.conj⟩

/-! ### Cone, pullback, and limit closure -/

section Closure

variable {G : Type*} [AddCommGroup G] {ψ φ : G → ℂ}

/-- Every nonnegative real constant (viewed in `ℂ`) is negative definite. -/
theorem isNegativeDefiniteFun_const {c : ℂ} (hc : 0 ≤ c) :
    IsNegativeDefiniteFun (fun _ : G ↦ c) := by
  have him : c.im = 0 := ((Complex.nonneg_iff.mp hc).2).symm
  refine ⟨hc, fun _ ↦ (Complex.conj_eq_iff_im.mpr him).symm, fun n _ a ha ↦ ?_⟩
  dsimp only; rw [sum_mul_const_right a (fun j ↦ star (a j)) c, ha, zero_mul, zero_mul]

/-- The zero function on an additive commutative group is negative definite. -/
theorem isNegativeDefiniteFun_zero : IsNegativeDefiniteFun (fun _ : G ↦ (0 : ℂ)) :=
  isNegativeDefiniteFun_const le_rfl

namespace IsNegativeDefiniteFun

/-- Negative definite functions are closed under pointwise addition. -/
theorem add (hψ : IsNegativeDefiniteFun ψ) (hφ : IsNegativeDefiniteFun φ) :
    IsNegativeDefiniteFun (fun x ↦ ψ x + φ x) := by
  refine ⟨add_nonneg hψ.map_zero_nonneg hφ.map_zero_nonneg, fun x ↦ ?_, fun n x c hc ↦ ?_⟩
  · simp [hψ.map_neg, hφ.map_neg]
  · simp_rw [mul_add, Finset.sum_add_distrib]
    exact add_nonpos (hψ.fin_sum_nonpos x hc) (hφ.fin_sum_nonpos x hc)

/-- Negative definite functions are closed under multiplication by nonnegative complex scalars. -/
theorem const_mul {k : ℂ} (hk : 0 ≤ k) (hψ : IsNegativeDefiniteFun ψ) :
    IsNegativeDefiniteFun (fun x ↦ k * ψ x) := by
  have hkim : k.im = 0 := ((Complex.nonneg_iff.mp hk).2).symm
  refine ⟨mul_nonneg hk hψ.map_zero_nonneg, fun x ↦ ?_, fun n x c hc ↦ ?_⟩
  · dsimp only; rw [hψ.map_neg, star_mul, mul_comm (star (ψ x)), Complex.star_def,
      Complex.conj_eq_iff_im.mpr hkim]
  · have hfactor : (∑ i, ∑ j, c i * star (c j) * (k * ψ (x i - x j))) =
        k * ∑ i, ∑ j, c i * star (c j) * ψ (x i - x j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hfactor ▸ mul_nonpos_of_nonneg_of_nonpos hk (hψ.fin_sum_nonpos x hc)

/-- Negative definite functions are closed under scaling by nonnegative real numbers. -/
theorem smul {r : ℝ} (hr : 0 ≤ r) (hψ : IsNegativeDefiniteFun ψ) :
    IsNegativeDefiniteFun (fun x ↦ r • ψ x) := by
  have heq : (fun x ↦ (r : ℂ) * ψ x) = fun x ↦ r • ψ x := by ext x; rw [Complex.real_smul]
  exact heq ▸ hψ.const_mul (RCLike.ofReal_nonneg.mpr hr)

/-- Negative definite functions are closed under finite sums. -/
theorem sum {ι : Type*} {s : Finset ι} {ψ : ι → G → ℂ}
    (hψ : ∀ i ∈ s, IsNegativeDefiniteFun (ψ i)) :
    IsNegativeDefiniteFun (fun x ↦ ∑ i ∈ s, ψ i x) := by
  classical
  exact (Finset.sum_induction ψ IsNegativeDefiniteFun (fun _ _ hA hB ↦ hA.add hB)
    isNegativeDefiniteFun_zero hψ).congr fun _ ↦ by simp

/-- Taking the real part (lifted to `ℂ`) preserves negative definiteness. -/
theorem re_isNegativeDefiniteFun (hψ : IsNegativeDefiniteFun ψ) :
    IsNegativeDefiniteFun (fun x ↦ ((ψ x).re : ℂ)) := by
  have h2 : (0 : ℝ) ≤ 2⁻¹ := by positivity
  refine ((hψ.add hψ.conj).smul h2).congr fun x ↦ ?_
  apply Complex.ext
  · simp [Complex.real_smul, RCLike.star_def]; ring
  · simp [Complex.real_smul, RCLike.star_def]

/-- The real-part kernel `(x, y) ↦ (ψ (x - y)).re` is conditionally negative definite. -/
theorem re_isConditionallyNegDef (hψ : IsNegativeDefiniteFun ψ) :
    IsConditionallyNegDef (fun x y ↦ (ψ (x - y)).re) :=
  (isNegativeDefiniteFun_ofReal_iff.mp hψ.re_isNegativeDefiniteFun).2

/-- Subtracting `ψ 0` preserves negative definiteness and normalizes the value at `0` to `0`. -/
theorem sub_map_zero (hψ : IsNegativeDefiniteFun ψ) :
    IsNegativeDefiniteFun (fun x ↦ ψ x - ψ 0) := by
  refine ⟨by simp, fun x ↦ ?_, fun n x c hc ↦ ?_⟩
  · dsimp only
    have h0star : star (ψ 0) = ψ 0 := by
      rw [Complex.star_def]; exact Complex.conj_eq_iff_im.mpr hψ.map_zero_im
    rw [hψ.map_neg, star_sub, h0star]
  · simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_const_right, hc, zero_mul, sub_zero]
    exact hψ.fin_sum_nonpos x hc

/-- Negative definiteness is preserved under precomposition with an additive group homomorphism. -/
theorem comp_addMonoidHom {H : Type*} [AddCommGroup H] (hψ : IsNegativeDefiniteFun ψ)
    (f : H →+ G) : IsNegativeDefiniteFun (fun x ↦ ψ (f x)) := by
  refine ⟨by simpa only [map_zero] using hψ.map_zero_nonneg, fun x ↦ ?_, fun n x c hc ↦ ?_⟩
  · dsimp only; rw [_root_.map_neg, hψ.map_neg]
  · simpa only [← map_sub] using hψ.fin_sum_nonpos (fun i ↦ f (x i)) hc

/-- Negative definiteness is preserved under negating the argument. -/
theorem comp_neg (hψ : IsNegativeDefiniteFun ψ) : IsNegativeDefiniteFun (fun x ↦ ψ (-x)) :=
  hψ.comp_addMonoidHom (-AddMonoidHom.id G)

/-- Negative definiteness is preserved under rescaling the argument by a distributive scalar. -/
theorem comp_smul {R : Type*} [DistribSMul R G] (hψ : IsNegativeDefiniteFun ψ) (r : R) :
    IsNegativeDefiniteFun (fun x ↦ ψ (r • x)) :=
  hψ.comp_addMonoidHom (DistribSMul.toAddMonoidHom G r)

/-- Negative definiteness is preserved under pointwise limits along a nontrivial filter. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [NeBot l] {ψ : ι → G → ℂ} {φ : G → ℂ}
    (hψ : ∀ᶠ i in l, IsNegativeDefiniteFun (ψ i))
    (hlim : ∀ x : G, Tendsto (fun i ↦ ψ i x) l (𝓝 (φ x))) : IsNegativeDefiniteFun φ :=
  of_posSemidef <| Matrix.PosSemidef.of_tendsto (hψ.mono fun _ hi ↦ hi.posSemidef) fun x y ↦
    ((hlim x).add ((continuous_star.tendsto _).comp (hlim y))).sub (hlim (x - y))

end IsNegativeDefiniteFun

end Closure

/-! ### Schoenberg's exponential characterization and generators -/

section Schoenberg

variable {G : Type*} [AddCommGroup G] {ψ : G → ℂ}

/-- **Forward direction of Schoenberg's theorem.** If `ψ : G → ℂ` is negative definite and `t ≥ 0`,
then `x ↦ Complex.exp (-(t : ℂ) * ψ x)` is difference-positive-definite. -/
theorem IsNegativeDefiniteFun.isPositiveDefiniteSub_exp_neg_mul (hψ : IsNegativeDefiniteFun ψ)
    {t : ℝ} (ht : 0 ≤ t) : IsPositiveDefiniteSub (fun x ↦ Complex.exp (-(t : ℂ) * ψ x)) := by
  refine IsPositiveDefiniteSub.of_posSemidef ?_
  have ht' : (0 : ℂ) ≤ (t : ℂ) := RCLike.ofReal_nonneg.mpr ht
  have hexpK : Matrix.PosSemidef
      (fun x y : G ↦ Complex.exp ((t : ℂ) * (ψ x + star (ψ y) - ψ (x - y)))) :=
    (hψ.posSemidef.smul ht').complex_exp
  let g : G → ℂ := fun x ↦ Complex.exp (-(t : ℂ) * star (ψ x))
  have hhad := (Matrix.posSemidef_vecMulVec_star_self g).hadamard hexpK
  have heq : Matrix.vecMulVec (star g) g ⊙
      Matrix.of (fun x y : G ↦ Complex.exp ((t : ℂ) * (ψ x + star (ψ y) - ψ (x - y)))) =
      fun x y : G ↦ Complex.exp (-(t : ℂ) * ψ (x - y)) := by
    ext x y
    simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.of_apply,
      g, Complex.star_def, ← Complex.exp_conj]
    simp only [← Complex.exp_add, map_mul, _root_.map_neg, Complex.conj_ofReal, Complex.conj_conj]
    congr 1; ring
  exact heq ▸ hhad

/-- **Reverse direction of Schoenberg's theorem.** If `0 ≤ ψ 0` and
`x ↦ Complex.exp (-(t : ℂ) * ψ x)` is difference-positive-definite for every `t > 0`, then `ψ` is
negative definite. -/
theorem isNegativeDefiniteFun_of_isPositiveDefiniteSub_exp_neg_mul (h0 : 0 ≤ ψ 0)
    (hexp : ∀ t : ℝ, 0 < t → IsPositiveDefiniteSub (fun x ↦ Complex.exp (-(t : ℂ) * ψ x))) :
    IsNegativeDefiniteFun ψ := by
  have htend_slope (w : ℂ) :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (Complex.exp (-(t : ℂ) * w) - 1)) (𝓝[>] 0) (𝓝 (-w)) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) * w) (-w) 0 := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg).mul_const w)
    have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * w)) (-w) 0 := by
      simpa only [Function.comp_def, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
        smul_eq_mul, mul_one] using (Complex.hasDerivAt_exp (-(0 : ℂ) * w)).scomp 0 hlin
    simpa only [zero_add, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero] using
      hd.tendsto_slope_zero_right
  refine ⟨h0, fun x ↦ ?_, fun n x c hc ↦ ?_⟩
  · have hev : (fun t : ℝ ↦ t⁻¹ • (Complex.exp (-(t : ℂ) * ψ (-x)) - 1)) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ t⁻¹ • (Complex.exp (-(t : ℂ) * star (ψ x)) - 1) := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have hconj : starRingEnd ℂ (Complex.exp (-(t : ℂ) * ψ x)) =
          Complex.exp (-(t : ℂ) * star (ψ x)) := by
        rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
      rw [(hexp t ht).map_neg x, hconj]
    exact neg_inj.mp (tendsto_nhds_unique ((htend_slope (ψ (-x))).congr' hev)
      (htend_slope (star (ψ x))))
  · have hzero_sum : ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) = 0 := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j)) =
          ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (1 : ℂ) := by simp
      rw [h1, sum_mul_const_right, hc, zero_mul, zero_mul]
    have hev_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        c i * star (c j) * (t⁻¹ • (Complex.exp (-(t : ℂ) * ψ (x i - x j)) - 1)) := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hpd : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          c i * star (c j) * Complex.exp (-(t : ℂ) * ψ (x i - x j)) := by
        simpa only [RCLike.star_def] using (hexp t ht_pos).sum_nonneg c x
      have heq : t⁻¹ • ((∑ i : Fin n, ∑ j : Fin n,
            c i * star (c j) * Complex.exp (-(t : ℂ) * ψ (x i - x j))) -
            ∑ i : Fin n, ∑ j : Fin n, c i * star (c j)) =
          ∑ i : Fin n, ∑ j : Fin n,
            c i * star (c j) * (t⁻¹ • (Complex.exp (-(t : ℂ) * ψ (x i - x j)) - 1)) := by
        simp_rw [← Finset.sum_sub_distrib, Finset.smul_sum, Complex.real_smul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← heq, hzero_sum, sub_zero, Complex.real_smul]
      exact mul_nonneg (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr ht_pos.le)) hpd
    have hlim : Tendsto (fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
          c i * star (c j) * (t⁻¹ • (Complex.exp (-(t : ℂ) * ψ (x i - x j)) - 1)))
        (𝓝[>] 0) (𝓝 (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (-ψ (x i - x j)))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        tendsto_const_nhds.mul (htend_slope (ψ (x i - x j)))
    have hre_nonneg : 0 ≤ (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (-ψ (x i - x j))).re :=
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
        (hev_nonneg.mono fun _ ht ↦ (Complex.nonneg_iff.mp ht).1)
    have him_zero : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (-ψ (x i - x j))).im = 0 :=
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim)
        (tendsto_const_nhds.congr' (hev_nonneg.mono fun _ ht ↦ (Complex.nonneg_iff.mp ht).2))
    have hneg_sum : -(∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * ψ (x i - x j)) =
        ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (-ψ (x i - x j)) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    exact neg_nonneg.mp (hneg_sum ▸ Complex.nonneg_iff.mpr ⟨hre_nonneg, him_zero.symm⟩)

/-- **Schoenberg's exponential characterization (`List.TFAE`).** -/
theorem schoenberg_isNegativeDefiniteFun_tfae (ψ : G → ℂ) :
    [IsNegativeDefiniteFun ψ,
      0 ≤ ψ 0 ∧ ∀ t : ℝ, 0 ≤ t → IsPositiveDefiniteSub (fun x ↦ Complex.exp (-(t : ℂ) * ψ x)),
      0 ≤ ψ 0 ∧ ∀ t : ℝ, 0 < t →
        IsPositiveDefiniteSub (fun x ↦ Complex.exp (-(t : ℂ) * ψ x))].TFAE := by
  tfae_have 1 → 2 := fun h ↦ ⟨h.map_zero_nonneg, fun _ ht ↦ h.isPositiveDefiniteSub_exp_neg_mul ht⟩
  tfae_have 2 → 3 := fun ⟨h0, h⟩ ↦ ⟨h0, fun t ht ↦ h t ht.le⟩
  tfae_have 3 → 1 := fun ⟨h0, h⟩ ↦ isNegativeDefiniteFun_of_isPositiveDefiniteSub_exp_neg_mul h0 h
  tfae_finish

/-- **Schoenberg's exponential characterization (`0 ≤ t`).** A function `ψ : G → ℂ` is negative
definite if and only if `0 ≤ ψ 0` and `x ↦ Complex.exp (-(t : ℂ) * ψ x)` is
difference-positive-definite for all `t ≥ 0`. -/
theorem schoenberg_isNegativeDefiniteFun_iff {ψ : G → ℂ} :
    IsNegativeDefiniteFun ψ ↔
      0 ≤ ψ 0 ∧ ∀ t : ℝ, 0 ≤ t → IsPositiveDefiniteSub (fun x ↦ Complex.exp (-(t : ℂ) * ψ x)) :=
  (schoenberg_isNegativeDefiniteFun_tfae ψ).out 1 2

/-- **Schoenberg's exponential characterization (`0 < t`).** -/
theorem schoenberg_isNegativeDefiniteFun_iff_pos {ψ : G → ℂ} :
    IsNegativeDefiniteFun ψ ↔
      0 ≤ ψ 0 ∧ ∀ t : ℝ, 0 < t → IsPositiveDefiniteSub (fun x ↦ Complex.exp (-(t : ℂ) * ψ x)) :=
  (schoenberg_isNegativeDefiniteFun_tfae ψ).out 1 3

/-- Contractive positive-definite exponentials: `‖Complex.exp (-(t : ℂ) * ψ x)‖ ≤ 1` for `t ≥ 0`. -/
theorem IsNegativeDefiniteFun.norm_exp_neg_mul_le_one (hψ : IsNegativeDefiniteFun ψ)
    {t : ℝ} (ht : 0 ≤ t) (x : G) : ‖Complex.exp (-(t : ℂ) * ψ x)‖ ≤ 1 := by
  have hbound := (hψ.isPositiveDefiniteSub_exp_neg_mul ht).norm_apply_le_map_zero_re x
  have h0re : (Complex.exp (-(t : ℂ) * ψ 0)).re ≤ 1 := by
    rw [hψ.map_zero_eq_ofReal_re]
    have heq : -(t : ℂ) * ((ψ 0).re : ℂ) = ((-t * (ψ 0).re : ℝ) : ℂ) := by push_cast; ring
    rw [heq, ← Complex.ofReal_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    nlinarith [hψ.map_zero_re_nonneg]
  exact hbound.trans h0re

/-- If `F : G → ℂ` is difference-positive-definite, then `x ↦ F 0 - F x` is negative definite, via
compound-Poisson exponentials and Schoenberg's theorem. -/
theorem isNegativeDefiniteFun_const_sub_of_isPositiveDefiniteSub {F : G → ℂ}
    (hF : IsPositiveDefiniteSub F) : IsNegativeDefiniteFun (fun x ↦ F 0 - F x) := by
  refine isNegativeDefiniteFun_of_isPositiveDefiniteSub_exp_neg_mul (by simp) fun t ht ↦ ?_
  have heq : (fun x ↦ Complex.exp (-(t : ℂ) * (F 0 - F x))) =
      fun x ↦ Complex.exp ((t : ℂ) * (F x - F 0)) := by ext x; congr 1; ring
  exact heq ▸ hF.compoundPoisson ht.le

/-- Any real-valued additive group homomorphism `L : G →+ ℝ` yields the purely imaginary negative
definite function `x ↦ Complex.I * (L x : ℂ)`. -/
theorem isNegativeDefiniteFun_I_mul_addMonoidHom (L : G →+ ℝ) :
    IsNegativeDefiniteFun (fun x ↦ Complex.I * (L x : ℂ)) := by
  refine ⟨by simp, fun x ↦ by simp [map_neg, RCLike.star_def], fun n x c hc ↦ ?_⟩
  have hsum_star : ∑ j : Fin n, star (c j) = 0 := by rw [← star_sum, hc, star_zero]
  have hterm (i j : Fin n) : c i * star (c j) * (Complex.I * (L (x i - x j) : ℂ)) =
      (c i * (Complex.I * (L (x i) : ℂ))) * star (c j) -
        (star (c j) * (Complex.I * (L (x j) : ℂ))) * c i := by
    rw [map_sub, Complex.ofReal_sub]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, sum_mul_sep]
  rw [Finset.sum_comm (f := fun i j ↦ star (c j) * (Complex.I * (L (x j) : ℂ)) * c i),
    sum_mul_sep, hc, hsum_star, mul_zero, mul_zero, sub_self]

/-- Any real-valued additive group homomorphism `L : G →+ ℝ` yields the purely imaginary negative
definite function `x ↦ -(Complex.I * (L x : ℂ))`. -/
theorem isNegativeDefiniteFun_neg_I_mul_addMonoidHom (L : G →+ ℝ) :
    IsNegativeDefiniteFun (fun x ↦ -(Complex.I * (L x : ℂ))) := by
  simpa only [AddMonoidHom.neg_apply, Complex.ofReal_neg, mul_neg] using
    isNegativeDefiniteFun_I_mul_addMonoidHom (-L)

/-- On any real inner-product space `V`, `x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)` is negative definite. -/
theorem isNegativeDefiniteFun_norm_sq {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] : IsNegativeDefiniteFun (fun x : V ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) :=
  isNegativeDefiniteFun_ofReal_iff.mpr ⟨by simp, isConditionallyNegDef_norm_sub_sq⟩

end Schoenberg

/-! ### Schilling's Cauchy–Schwarz inequalities and continuity -/

section Schilling

variable {G : Type*} [AddCommGroup G] {ψ : G → ℂ}

/-- **Schilling's Cauchy–Schwarz inequality (sum form).** For any negative definite `ψ : G → ℂ`,
`‖ψ x + ψ y - ψ (x + y)‖ ≤ 2 * √(ψ x).re * √(ψ y).re`. -/
theorem IsNegativeDefiniteFun.norm_add_sub_add_le (hψ : IsNegativeDefiniteFun ψ) (x y : G) :
    ‖ψ x + ψ y - ψ (x + y)‖ ≤ 2 * √(ψ x).re * √(ψ y).re := by
  have hx := hψ.re_nonneg x
  have hy := hψ.re_nonneg y
  have hcs := hψ.posSemidef.normSq_le x (-y)
  have hdiag_x : (ψ x + star (ψ x) - ψ (x - x)).re ≤ 2 * (ψ x).re := by
    simp [Complex.conj_re]; linarith [hψ.map_zero_re_nonneg]
  have hdiag_y : (ψ (-y) + star (ψ (-y)) - ψ (-y - -y)).re ≤ 2 * (ψ y).re := by
    rw [hψ.map_neg y]; simp [Complex.conj_re]; linarith [hψ.map_zero_re_nonneg]
  have hdiag_y_nonneg : 0 ≤ (ψ (-y) + star (ψ (-y)) - ψ (-y - -y)).re :=
    (Complex.nonneg_iff.mp (hψ.posSemidef.diag_nonneg (i := -y))).1
  have hxy : ψ x + star (ψ (-y)) - ψ (x - -y) = ψ x + ψ y - ψ (x + y) := by
    rw [hψ.map_neg y, star_star, sub_neg_eq_add]
  rw [hxy, RCLike.normSq_eq_def'] at hcs
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖ψ x + ψ y - ψ (x + y)‖ ^ 2
      ≤ (ψ x + star (ψ x) - ψ (x - x)).re * (ψ (-y) + star (ψ (-y)) - ψ (-y - -y)).re := hcs
    _ ≤ (2 * (ψ x).re) * (2 * (ψ y).re) := mul_le_mul hdiag_x hdiag_y hdiag_y_nonneg (by positivity)
    _ = (2 * √(ψ x).re * √(ψ y).re) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring

/-- **Schilling's Cauchy–Schwarz inequality (difference form).** For any negative definite
`ψ : G → ℂ`, `‖ψ x + star (ψ y) - ψ (x - y)‖ ≤ 2 * √(ψ x).re * √(ψ y).re`. -/
theorem IsNegativeDefiniteFun.norm_add_star_sub_sub_le (hψ : IsNegativeDefiniteFun ψ) (x y : G) :
    ‖ψ x + star (ψ y) - ψ (x - y)‖ ≤ 2 * √(ψ x).re * √(ψ y).re := by
  simpa [hψ.map_neg y, sub_eq_add_neg, RCLike.star_def] using hψ.norm_add_sub_add_le x (-y)

/-- **Schilling's real-part inequality (sum form).** -/
theorem IsNegativeDefiniteFun.abs_re_add_sub_add_le (hψ : IsNegativeDefiniteFun ψ) (x y : G) :
    |(ψ x).re + (ψ y).re - (ψ (x + y)).re| ≤ 2 * √(ψ x).re * √(ψ y).re := by
  have heq : (ψ x).re + (ψ y).re - (ψ (x + y)).re = (ψ x + ψ y - ψ (x + y)).re := by simp
  exact heq ▸ (Complex.abs_re_le_norm _).trans (hψ.norm_add_sub_add_le x y)

/-- **Schilling's real-part inequality (difference form).** -/
theorem IsNegativeDefiniteFun.abs_re_add_sub_sub_le (hψ : IsNegativeDefiniteFun ψ) (x y : G) :
    |(ψ x).re + (ψ y).re - (ψ (x - y)).re| ≤ 2 * √(ψ x).re * √(ψ y).re := by
  have heq : (ψ x).re + (ψ y).re - (ψ (x - y)).re = (ψ x + star (ψ y) - ψ (x - y)).re := by
    simp [RCLike.star_def]
  exact heq ▸ (Complex.abs_re_le_norm _).trans (hψ.norm_add_star_sub_sub_le x y)

/-- Subadditivity of `x ↦ √(ψ x).re` under addition. -/
theorem IsNegativeDefiniteFun.sqrt_re_add_le (hψ : IsNegativeDefiniteFun ψ) (x y : G) :
    √(ψ (x + y)).re ≤ √(ψ x).re + √(ψ y).re := by
  have h1 := (neg_le_abs ((ψ x).re + (ψ y).re - (ψ (x + y)).re)).trans
    (hψ.abs_re_add_sub_add_le x y)
  have hsq : (ψ (x + y)).re ≤ (√(ψ x).re + √(ψ y).re) ^ 2 := by
    have hsum : (ψ x).re + (ψ y).re + 2 * √(ψ x).re * √(ψ y).re =
        (√(ψ x).re + √(ψ y).re) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (hψ.re_nonneg x), Real.sq_sqrt (hψ.re_nonneg y)]; ring
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Subadditivity of `x ↦ √(ψ x).re` under subtraction. -/
theorem IsNegativeDefiniteFun.sqrt_re_sub_le (hψ : IsNegativeDefiniteFun ψ) (x y : G) :
    √(ψ (x - y)).re ≤ √(ψ x).re + √(ψ y).re := by
  simpa [sub_eq_add_neg, hψ.map_neg y, RCLike.star_def] using hψ.sqrt_re_add_le x (-y)

/-- Reverse triangle inequality `|√(ψ x).re - √(ψ y).re| ≤ √(ψ (x - y)).re`. -/
theorem IsNegativeDefiniteFun.abs_sqrt_re_sub_le (hψ : IsNegativeDefiniteFun ψ) (x y : G) :
    |√(ψ x).re - √(ψ y).re| ≤ √(ψ (x - y)).re := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 := hψ.sqrt_re_add_le (x - y) y; rw [sub_add_cancel] at h1; linarith
  · have h2 := hψ.sqrt_re_add_le (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, hψ.map_neg (x - y), RCLike.star_def, Complex.conj_re] at h2
    linarith

/-- Squared difference bound `(√(ψ x).re - √(ψ y).re) ^ 2 ≤ min (ψ (x + y)).re (ψ x + ψ y).re`. -/
theorem IsNegativeDefiniteFun.sq_sqrt_re_sub_le_min_re (hψ : IsNegativeDefiniteFun ψ) (x y : G) :
    (√(ψ x).re - √(ψ y).re) ^ 2 ≤ min (ψ (x + y)).re ((ψ x + ψ y).re) := by
  refine le_min ?_ ?_
  · have h1 : √(ψ x).re - √(ψ y).re ≤ √(ψ (x + y)).re := by
      have hx := hψ.sqrt_re_sub_le (x + y) y; rw [add_sub_cancel_right] at hx; linarith
    have h2 : √(ψ y).re - √(ψ x).re ≤ √(ψ (x + y)).re := by
      have hy := hψ.sqrt_re_sub_le (x + y) x; rw [add_sub_cancel_left] at hy; linarith
    have habs := abs_sub_le_iff.mpr ⟨h1, h2⟩
    simpa [Real.sq_sqrt (hψ.re_nonneg (x + y))] using
      sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
  · have hsq_id : (√(ψ x).re - √(ψ y).re) ^ 2 =
        (ψ x).re + (ψ y).re - 2 * √(ψ x).re * √(ψ y).re := by
      rw [sub_sq, Real.sq_sqrt (hψ.re_nonneg x), Real.sq_sqrt (hψ.re_nonneg y)]; ring
    rw [hsq_id, Complex.add_re]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (ψ x).re))
      (Real.sqrt_nonneg (ψ y).re)]

/-- Difference-form squared bound
`(√(ψ x).re - √(ψ y).re) ^ 2 ≤ min (ψ (x - y)).re ((ψ x).re + (ψ y).re)`. -/
theorem IsNegativeDefiniteFun.sq_sqrt_re_sub_le_min_re_sub (hψ : IsNegativeDefiniteFun ψ)
    (x y : G) : (√(ψ x).re - √(ψ y).re) ^ 2 ≤ min (ψ (x - y)).re ((ψ x).re + (ψ y).re) := by
  simpa [sub_eq_add_neg, hψ.map_neg y, RCLike.star_def, Complex.add_re] using
    hψ.sq_sqrt_re_sub_le_min_re x (-y)

end Schilling

section Continuity

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] {ψ : G → ℂ}

/-- On any topological additive commutative group (in particular any seminormed additive
commutative group), a negative definite function continuous at `0` is continuous everywhere. -/
theorem IsNegativeDefiniteFun.continuous_of_continuousAt_zero (hψ : IsNegativeDefiniteFun ψ)
    (hcont : ContinuousAt ψ 0) : Continuous ψ := by
  let ψ₀ : G → ℂ := fun x ↦ ψ x - ψ 0
  have hψ₀ : IsNegativeDefiniteFun ψ₀ := hψ.sub_map_zero
  have hcont₀ : ContinuousAt ψ₀ 0 := hcont.sub continuousAt_const
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hsub0 : Tendsto (fun y : G ↦ y - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right x).continuousAt (x := x) |>.tendsto
  have hcomp : Tendsto (fun y : G ↦ ψ₀ (y - x)) (𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_def, ψ₀, sub_self] using hcont₀.tendsto.comp hsub0
  have hrhs : Tendsto (fun y : G ↦
      ‖ψ₀ (y - x)‖ + 2 * √(ψ₀ x).re * √(ψ₀ (y - x)).re) (𝓝 x) (𝓝 0) := by
    have hnorm : Tendsto (fun y : G ↦ ‖ψ₀ (y - x)‖) (𝓝 x) (𝓝 0) := by
      simpa only [norm_zero] using hcomp.norm
    have hsqrt : Tendsto (fun y : G ↦ √(ψ₀ (y - x)).re) (𝓝 x) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.zero_re, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp
          (Complex.continuous_re.continuousAt.tendsto.comp hcomp)
    simpa only [mul_zero, add_zero] using hnorm.add (tendsto_const_nhds.mul hsqrt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
  have hrew : ψ y - ψ x = ψ₀ (y - x) - (ψ₀ x + ψ₀ (y - x) - ψ₀ (x + (y - x))) := by
    simp only [ψ₀, add_sub_cancel]; ring
  exact hrew ▸ (norm_sub_le _ _).trans (add_le_add_right (hψ₀.norm_add_sub_add_le x (y - x)) _)

end Continuity

/-! ### Concrete positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive witness: `s ↦ -(Complex.I * (s : ℂ))` is negative definite on `ℝ`. -/
theorem isNegativeDefiniteFun_neg_I_mul_ofReal :
    IsNegativeDefiniteFun (fun s : ℝ ↦ -(Complex.I * (s : ℂ))) :=
  isNegativeDefiniteFun_neg_I_mul_addMonoidHom (AddMonoidHom.id ℝ)

/-- Positive witness: `s ↦ ((s ^ 2 : ℝ) : ℂ)` is negative definite on `ℝ`. -/
theorem isNegativeDefiniteFun_sq_ofReal :
    IsNegativeDefiniteFun (fun s : ℝ ↦ ((s ^ 2 : ℝ) : ℂ)) := by
  simpa only [Real.norm_eq_abs, sq_abs] using isNegativeDefiniteFun_norm_sq (V := ℝ)

/-- Negative witness: constant `-1` fails negative definiteness on `ℝ`, showing `0 ≤ ψ 0` is
necessary. -/
theorem not_isNegativeDefiniteFun_neg_one : ¬ IsNegativeDefiniteFun (fun _ : ℝ ↦ (-1 : ℂ)) := by
  intro h; have h0 := h.map_zero_re_nonneg; norm_num at h0

/-- Negative witness: `s ↦ -((s ^ 2 : ℝ) : ℂ)` satisfies `0 ≤ ψ 0` and `ψ (-s) = star (ψ s)` yet
fails negative definiteness on `ℝ`. -/
theorem not_isNegativeDefiniteFun_neg_sq_ofReal :
    ¬ IsNegativeDefiniteFun (fun s : ℝ ↦ -((s ^ 2 : ℝ) : ℂ)) := by
  intro h
  have heq : (fun x y : ℝ ↦ (-(((x - y) ^ 2 : ℝ) : ℂ)).re) = fun x y : ℝ ↦ -(x - y) ^ 2 := by
    ext x y; norm_cast
  exact not_isConditionallyNegDef_neg_sub_sq (heq ▸ h.re_isConditionallyNegDef)

/-- Sharpness witness: replacing `star (ψ y)` by `ψ y` in
`Complex.IsNegativeDefiniteFun.norm_add_star_sub_sub_le` fails for `ψ s = -Complex.I * s` at
`(0, 1)`. -/
theorem not_norm_neg_I_mul_add_sub_sub_le :
    ¬ (‖(-Complex.I * (0 : ℂ)) + (-Complex.I * (1 : ℂ)) -
        (-Complex.I * ((0 - 1 : ℝ) : ℂ))‖ ≤
      2 * √((-Complex.I * (0 : ℂ)).re) * √((-Complex.I * (1 : ℂ)).re)) := by
  have heq : (-Complex.I * (0 : ℂ)) + (-Complex.I * (1 : ℂ)) -
      (-Complex.I * ((0 - 1 : ℝ) : ℂ)) = -(2 : ℂ) * Complex.I := by push_cast; ring
  have hlhs : ‖(-Complex.I * (0 : ℂ)) + (-Complex.I * (1 : ℂ)) -
      (-Complex.I * ((0 - 1 : ℝ) : ℂ))‖ = 2 := by
    rw [heq, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hrhs : 2 * √((-Complex.I * (0 : ℂ)).re) * √((-Complex.I * (1 : ℂ)).re) = 0 := by simp
  rw [hlhs, hrhs]; norm_num

/-- Sharpness witness: mismatching arguments in
`Complex.IsNegativeDefiniteFun.abs_re_add_sub_add_le` fails for `ψ s = s ^ 2` at `(1, 0)`. -/
theorem not_abs_sq_add_sq_sub_add_sq_le :
    ¬ (|((1 : ℝ) ^ 2 : ℂ).re + ((1 : ℝ) ^ 2 : ℂ).re - (((1 + 0 : ℝ) ^ 2 : ℂ)).re| ≤
      2 * √((1 : ℝ) ^ 2) * √((0 : ℝ) ^ 2)) := by
  norm_num

/-- Sharpness witness: factor `2` in Schilling's inequalities is saturated by `ψ s = s ^ 2` at
`(1, 1)`. -/
theorem sq_ofReal_abs_re_add_sub_add_eq :
    |((1 : ℝ) ^ 2 : ℂ).re + ((1 : ℝ) ^ 2 : ℂ).re - (((1 + 1 : ℝ) ^ 2 : ℂ)).re| =
      2 * √((1 : ℝ) ^ 2) * √((1 : ℝ) ^ 2) := by
  norm_num

end Witnesses

end Complex
