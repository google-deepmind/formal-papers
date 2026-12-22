module

public import PaperLib.Combinatorics.BooleanFunction.BooleanCube
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Equidistribution and Nonzero Lower Bounds for Mod-$p$ Linear Forms on the Boolean Cube

This module develops two foundational distributional theorems for tuples of modulo-$p$ linear forms
$\varphi_1, \dots, \varphi_k : (\iota \to \mathbb{Z}/p\mathbb{Z}) \to_{\mathbb{Z}/p\mathbb{Z}}
\mathbb{Z}/p\mathbb{Z}$ evaluated on the Boolean hypercube $\{0, 1\}^\iota$:

1. **Fourier equidistribution of well-separated $k$-tuples**
   (`BooleanCube.cubeProb_linearForms_sub_inv_pow_le`):
   via exact character factorization on $\{0, 1\}^\iota$ and Jordan's trigonometric inequality on
   the one-coordinate bias `(1 + ZMod.stdAddChar c) / 2`, if every nontrivial linear combination
   $\sum_i a_i \varphi_i$ (`a ≠ 0`) has support size at least `r`, then for every target vector
   `y : Fin k → ZMod p`,
   `|(cubeProb fun x ↦ ∀ i, φ i (cubeVec p x) = y i) - (p : ℝ)⁻¹ ^ k| ≤ (1 - (p : ℝ)⁻¹ ^ 2) ^ r`.
2. **Nonzero probability lower bound** (`BooleanCube.inv_two_pow_le_cubeProb_of_ne_zero`):
   via multilinear reduction and subcube projection over an arbitrary commutative ring
   (`BooleanCube.inv_two_pow_le_cubeProb_mvPolynomial_ne_zero`), any satisfiable polynomial
   nonvanishing condition of degree at most `d` on $\{0, 1\}^\iota$ has cube probability at least
   `2 ^ (-d)`. Specializing to the degree-$k(p-1)$ Fermat indicator polynomial
   $\prod_i (1 - (\varphi_i(x) - y_i)^{p-1})$ yields the sharp dichotomy that
   `cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i)` is either `0` or at least `2 ^ (-k * (p - 1))`.
3. **Nontrivial witnesses**: positive, tightness (`1 / 4 = 2 ^ (-1 * (3 - 1))`), and separation
   witnesses over `ZMod 3`.

## Main declarations

- `BooleanCube.sum_stdAddChar_linearForm_cubeVec`: product factorization of cube character sums.
- `BooleanCube.norm_avg_stdAddChar_linearForm_le`: `(1 - p⁻¹ ^ 2) ^ #(linearFormSupport φ)` decay.
- `BooleanCube.cubeProb_linearForms_sub_inv_pow_le`, `BooleanCube.cubeProb_linearForm_sub_inv_le`:
  equidistribution of well-separated $k$-tuples and single mod-$p$ linear forms.
- `BooleanCube.inv_two_pow_le_cubeProb_mvPolynomial_ne_zero`: general `MvPolynomial` Boolean-cube
  minimum-weight lower bound `(2⁻¹) ^ d`.
- `BooleanCube.inv_two_pow_le_cubeProb_of_ne_zero`,
  `BooleanCube.inv_two_pow_le_cubeProb_linearForm_of_ne_zero`: `0` vs `(2⁻¹) ^ (k * (p - 1))`
  probability dichotomy for mod-$p$ linear forms.
- `BooleanCube.equidistribution_fin_four_zmod_three_witness`,
  `BooleanCube.equidistribution_dependent_zmod_three_witness`,
  `BooleanCube.lower_bound_tight_fin_two_zmod_three_witness`: nontrivial witnesses.

## References

* Thomas Karam, *On the expressive power of mod-$p$ linear forms on the Boolean cube*,
  arXiv:2309.14229 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset

namespace BooleanCube

/-! ### Character Expectations and Fourier Equidistribution -/

section Equidistribution

private lemma addChar_map_sum {A M κ : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset κ) (f : κ → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]

private lemma norm_one_add_stdAddChar_div_two_le {p : ℕ} [Fact p.Prime] {c : ZMod p}
    (hc : c ≠ 0) :
    ‖(1 + (ZMod.stdAddChar (N := p) c : ℂ)) / 2‖ ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_val_pos : 1 ≤ c.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hc (by
    rw [← ZMod.natCast_zmod_val c, h0, Nat.cast_zero])
  have hc_val_lt : c.val < p := ZMod.val_lt c
  let m : ℕ := c.val
  let θ : ℝ := 2 * Real.pi * (m : ℝ) / (p : ℝ)
  have hchar : (ZMod.stdAddChar (N := p) c : ℂ) = Complex.exp (θ * Complex.I) := by
    have hcoe := ZMod.stdAddChar_coe (N := p) (m : ℤ)
    have hcast : ((m : ℤ) : ZMod p) = c := by simp [m]
    rw [hcast] at hcoe
    rw [hcoe]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hnorm_sq : ‖(1 + (ZMod.stdAddChar (N := p) c : ℂ)) / 2‖ ^ 2 =
      1 - Real.sin (θ / 2) ^ 2 := by
    rw [hchar, Complex.exp_mul_I]
    have hre : ((1 + (Complex.cos θ + Complex.sin θ * Complex.I)) / 2).re =
        (1 + Real.cos θ) / 2 := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him : ((1 + (Complex.cos θ + Complex.sin θ * Complex.I)) / 2).im =
        Real.sin θ / 2 := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
      Complex.normSq_apply, hre, him]
    have hcos_sin : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos_half : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    nlinarith
  let k : ℕ := min m (p - m)
  have hk_pos : 1 ≤ k := Nat.le_min.mpr ⟨hc_val_pos, Nat.sub_pos_of_lt hc_val_lt⟩
  have hk_two_le : 2 * k ≤ p := by
    dsimp only [k]
    rcases le_total m (p - m) with hm | hm
    · rw [min_eq_left hm]; omega
    · rw [min_eq_right hm]; omega
  have hsin_sq_eq : Real.sin (θ / 2) ^ 2 = Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) ^ 2 := by
    have hθ2 : θ / 2 = Real.pi * (m : ℝ) / (p : ℝ) := by dsimp [θ]; ring
    rw [hθ2]
    dsimp only [k]
    rcases le_total m (p - m) with hm | hm
    · rw [min_eq_left hm]
    · rw [min_eq_right hm]
      have hsub : Real.pi * ((p - m : ℕ) : ℝ) / (p : ℝ) =
          Real.pi - Real.pi * (m : ℝ) / (p : ℝ) := by
        dsimp only [m] at hc_val_lt ⊢
        rw [Nat.cast_sub hc_val_lt.le]
        field_simp [hp_pos.ne']
      rw [hsub, Real.sin_pi_sub]
  have harg_nonneg : 0 ≤ Real.pi * (k : ℝ) / (p : ℝ) := by positivity
  have harg_le : Real.pi * (k : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hp_pos (by positivity)]
    have hkR : (2 : ℝ) * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hk_two_le
    nlinarith
  have hjordan : 2 / (p : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) := by
    have hsin := Real.mul_le_sin harg_nonneg harg_le
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hstep1 : 2 / (p : ℝ) ≤ 2 / Real.pi * (Real.pi * (k : ℝ) / (p : ℝ)) := by
      have heq : 2 / Real.pi * (Real.pi * (k : ℝ) / (p : ℝ)) = 2 * (k : ℝ) / (p : ℝ) := by
        field_simp [hpi_pos.ne', hp_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
    exact hstep1.trans hsin
  have hsin_sq_ge : 4 / (p : ℝ) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [hsin_sq_eq]
    have hsq := sq_le_sq' (by linarith [show (0 : ℝ) < 2 / (p : ℝ) by positivity]) hjordan
    calc
      4 / (p : ℝ) ^ 2 = (2 / (p : ℝ)) ^ 2 := by ring
      _ ≤ Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) ^ 2 := hsq
  have hrhs_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_lt.le
    have hinv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    have hsq_le : (p : ℝ)⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hp_pos.le]
    linarith
  have hsq_bound : ‖(1 + (ZMod.stdAddChar (N := p) c : ℂ)) / 2‖ ^ 2 ≤
      (1 - (p : ℝ)⁻¹ ^ 2) ^ 2 := by
    rw [hnorm_sq]
    have h4 : 4 / (p : ℝ) ^ 2 = 4 * (p : ℝ)⁻¹ ^ 2 := by ring
    have hinv_sq_nonneg : 0 ≤ (p : ℝ)⁻¹ ^ 2 := sq_nonneg _
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq_bound hrhs_nonneg).2

/-- Product factorization of the exponential sum of a mod-`p` linear form over `{0, 1}^ι`. -/
lemma sum_stdAddChar_linearForm_cubeVec {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [NeZero p] (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    ∑ x : ι → Bool, (ZMod.stdAddChar (N := p) (φ (cubeVec p x)) : ℂ) =
      ∏ i : ι, (1 + (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ)) := by
  classical
  have hfactor : ∀ x : ι → Bool,
      (ZMod.stdAddChar (N := p) (φ (cubeVec p x)) : ℂ) =
        ∏ i : ι, if x i then (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ) else 1 := by
    intro x
    rw [linearForm_apply_cubeVec, addChar_map_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i
    · simp
    · simp only [↓reduceIte]
      convert rfl
  simp_rw [hfactor]
  have hsum :
      (∏ i : ι, ∑ b : Bool,
        if b then (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ) else 1) =
        ∑ x : ι → Bool,
          ∏ i : ι, if x i then (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ) else 1 :=
    Fintype.prod_sum fun i (b : Bool) ↦
      if b then (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ) else 1
  rw [← hsum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [add_comm]

/-- Normalized character expectation decay `‖𝔼_x ω_p(φ(x))‖ ≤ (1 - p⁻²) ^ |supp(φ)|`. -/
lemma norm_avg_stdAddChar_linearForm_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ x : ι → Bool, (ZMod.stdAddChar (N := p) (φ (cubeVec p x)) : ℂ)‖ ≤
      (1 - (p : ℝ)⁻¹ ^ 2) ^ #(linearFormSupport φ) := by
  classical
  rw [sum_stdAddChar_linearForm_cubeVec]
  have hpow_eq : ((2 : ℂ) ^ Fintype.card ι)⁻¹ = ∏ _i : ι, ((2 : ℂ)⁻¹) := by
    rw [Finset.prod_const, Finset.card_univ, inv_pow]
  rw [hpow_eq, ← Finset.prod_mul_distrib]
  have hterm_eq : ∀ i : ι,
      (2 : ℂ)⁻¹ * (1 + (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ)) =
        (1 + (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ)) / 2 := fun i ↦ by
    ring
  simp_rw [hterm_eq]
  rw [Complex.norm_prod]
  have hsupp_prod :
      (∏ i : ι, ‖(1 + (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ)) / 2‖) =
        ∏ i ∈ linearFormSupport φ,
          ‖(1 + (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ)) / 2‖ := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [mem_linearFormSupport_iff, not_not] at hi
    rw [hi, AddChar.map_zero_eq_one]
    norm_num
  rw [hsupp_prod]
  calc
    (∏ i ∈ linearFormSupport φ,
        ‖(1 + (ZMod.stdAddChar (N := p) (φ (Pi.single i 1)) : ℂ)) / 2‖)
      ≤ ∏ _i ∈ linearFormSupport φ, (1 - (p : ℝ)⁻¹ ^ 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
          exact norm_one_add_stdAddChar_div_two_le (mem_linearFormSupport_iff.mp hi)
    _ = (1 - (p : ℝ)⁻¹ ^ 2) ^ #(linearFormSupport φ) := by rw [Finset.prod_const]

/-- **Equidistribution of $k$-tuples of well-separated mod-$p$ linear forms**: if every
nontrivial linear combination `∑ i, a i • φ i` (`a ≠ 0`) has support size at least `r`, then for
every `y : Fin k → ZMod p`,
`|cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) - (p : ℝ)⁻¹ ^ k| ≤ (1 - (p : ℝ)⁻¹ ^ 2) ^ r`. -/
theorem cubeProb_linearForms_sub_inv_pow_le {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    {k r : ℕ} (φ : Fin k → (ι → ZMod p) →ₗ[ZMod p] ZMod p)
    (hsep : ∀ a : Fin k → ZMod p, a ≠ 0 → r ≤ #(linearFormSupport (∑ i, a i • φ i)))
    (y : Fin k → ZMod p) :
    |cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) - (p : ℝ)⁻¹ ^ k| ≤
      (1 - (p : ℝ)⁻¹ ^ 2) ^ r := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hp_neC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hind_one : ∀ u : ZMod p,
      (if u = 0 then (1 : ℂ) else 0) =
        ((p : ℂ)⁻¹) * ∑ c : ZMod p, (ZMod.stdAddChar (N := p) (c * u) : ℂ) := by
    intro u
    have hsum : ∑ c : ZMod p, (ZMod.stdAddChar (N := p) (c * u) : ℂ) =
        if u = 0 then (p : ℂ) else 0 := by
      simpa [ZMod.card] using AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar p)
    rw [hsum]
    split_ifs
    · rw [inv_mul_cancel₀ hp_neC]
    · simp
  have hind_tuple : ∀ x : ι → Bool,
      (if (∀ i, φ i (cubeVec p x) = y i) then (1 : ℂ) else 0) =
        ((p : ℂ)⁻¹ ^ k) * ∑ a : Fin k → ZMod p,
          (ZMod.stdAddChar (N := p) (-(∑ i, a i * y i)) : ℂ) *
            (ZMod.stdAddChar (N := p) ((∑ i, a i • φ i) (cubeVec p x)) : ℂ) := by
    intro x
    have hprod_ite :
        (if (∀ i, φ i (cubeVec p x) = y i) then (1 : ℂ) else 0) =
          ∏ i : Fin k, if φ i (cubeVec p x) - y i = 0 then (1 : ℂ) else 0 := by
      split_ifs with h
      · exact (Finset.prod_eq_one fun i _ ↦ by simp [h i]).symm
      · push Not at h
        obtain ⟨i₀, hi₀⟩ := h
        refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
        split_ifs with h0
        · exact absurd (sub_eq_zero.mp h0) hi₀
        · rfl
    rw [hprod_ite]
    have hrewrite :
        (∏ i : Fin k, if φ i (cubeVec p x) - y i = 0 then (1 : ℂ) else 0) =
          ∏ i : Fin k, ((p : ℂ)⁻¹ *
            ∑ c : ZMod p, (ZMod.stdAddChar (N := p) (c * (φ i (cubeVec p x) - y i)) : ℂ)) :=
      Finset.prod_congr rfl fun i _ ↦ hind_one (φ i (cubeVec p x) - y i)
    rw [hrewrite, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← addChar_map_sum, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  have hprobC :
      ((cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) - (p : ℝ)⁻¹ ^ k : ℝ) : ℂ) =
        ((p : ℂ)⁻¹ ^ k) * ∑ a ∈ (Finset.univ : Finset (Fin k → ZMod p)).erase 0,
          (ZMod.stdAddChar (N := p) (-(∑ i, a i * y i)) : ℂ) *
            (((2 : ℂ) ^ Fintype.card ι)⁻¹ *
              ∑ x : ι → Bool, (ZMod.stdAddChar (N := p) ((∑ i, a i • φ i) (cubeVec p x)) : ℂ)) := by
    have hcubeC :
        (cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) : ℂ) =
          ((p : ℂ)⁻¹ ^ k) * ∑ a : Fin k → ZMod p,
            (ZMod.stdAddChar (N := p) (-(∑ i, a i * y i)) : ℂ) *
              (((2 : ℂ) ^ Fintype.card ι)⁻¹ *
                ∑ x : ι → Bool,
                  (ZMod.stdAddChar (N := p) ((∑ i, a i • φ i) (cubeVec p x)) : ℂ)) := by
      rw [cubeProb_eq_sum_ite]
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_sum]
      have hiteC :
          (∑ x : ι → Bool, ((if (∀ i, φ i (cubeVec p x) = y i) then (1 : ℝ) else 0 : ℝ) : ℂ)) =
            ∑ x : ι → Bool, if (∀ i, φ i (cubeVec p x) = y i) then (1 : ℂ) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      rw [hiteC]
      simp_rw [hind_tuple, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
      hcubeC, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k → ZMod p))]
    have hzero_term :
        (ZMod.stdAddChar (N := p) (-(∑ i, (0 : Fin k → ZMod p) i * y i)) : ℂ) *
            (((2 : ℂ) ^ Fintype.card ι)⁻¹ *
              ∑ x : ι → Bool,
                (ZMod.stdAddChar (N := p) ((∑ i, (0 : Fin k → ZMod p) i • φ i)
                  (cubeVec p x)) : ℂ)) = 1 := by
      have h2ne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hsum1 : ∑ _x : ι → Bool, (1 : ℂ) = (2 : ℂ) ^ Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
          mul_one, Nat.cast_pow, Nat.cast_ofNat]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, AddChar.map_zero_eq_one,
        zero_smul, LinearMap.zero_apply, one_mul]
      rw [hsum1, inv_mul_cancel₀ h2ne]
    rw [hzero_term, mul_add, mul_one, add_sub_cancel_left]
  have hnorm_eq :
      |cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) - (p : ℝ)⁻¹ ^ k| =
        ‖((cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) - (p : ℝ)⁻¹ ^ k : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hbase_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_lt.le
    have hinv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    have hsq_le : (p : ℝ)⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hp_pos.le]
    linarith
  have hbase_le : 1 - (p : ℝ)⁻¹ ^ 2 ≤ 1 := by
    have hsq_nonneg : 0 ≤ (p : ℝ)⁻¹ ^ 2 := sq_nonneg _
    linarith
  rw [hnorm_eq, hprobC, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  calc
    (p : ℝ)⁻¹ ^ k *
        ‖∑ a ∈ (Finset.univ : Finset (Fin k → ZMod p)).erase 0,
          (ZMod.stdAddChar (N := p) (-(∑ i, a i * y i)) : ℂ) *
            (((2 : ℂ) ^ Fintype.card ι)⁻¹ *
              ∑ x : ι → Bool,
                (ZMod.stdAddChar (N := p) ((∑ i, a i • φ i) (cubeVec p x)) : ℂ))‖
      ≤ (p : ℝ)⁻¹ ^ k *
          ∑ a ∈ (Finset.univ : Finset (Fin k → ZMod p)).erase 0,
            ‖(ZMod.stdAddChar (N := p) (-(∑ i, a i * y i)) : ℂ) *
              (((2 : ℂ) ^ Fintype.card ι)⁻¹ *
                ∑ x : ι → Bool,
                  (ZMod.stdAddChar (N := p) ((∑ i, a i • φ i) (cubeVec p x)) : ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ ^ k *
          ∑ _a ∈ (Finset.univ : Finset (Fin k → ZMod p)).erase 0,
            (1 - (p : ℝ)⁻¹ ^ 2) ^ r := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦ ?_) (by positivity)
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have hnorm1 : ‖(ZMod.stdAddChar (N := p) (-(∑ i, a i * y i)) : ℂ)‖ = 1 := by
            rw [ZMod.stdAddChar_apply]
            exact Circle.norm_coe _
          rw [norm_mul, hnorm1, one_mul]
          refine (norm_avg_stdAddChar_linearForm_le _).trans ?_
          exact pow_le_pow_of_le_one hbase_nonneg hbase_le (hsep a ha0)
    _ = (p : ℝ)⁻¹ ^ k *
          (((Finset.univ : Finset (Fin k → ZMod p)).erase 0).card : ℝ) *
            (1 - (p : ℝ)⁻¹ ^ 2) ^ r := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 1 * (1 - (p : ℝ)⁻¹ ^ 2) ^ r := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hbase_nonneg _)
          have hcard_le : ((Finset.univ : Finset (Fin k → ZMod p)).erase 0).card ≤ p ^ k := by
            calc
              ((Finset.univ : Finset (Fin k → ZMod p)).erase 0).card
                  ≤ (Finset.univ : Finset (Fin k → ZMod p)).card := Finset.card_erase_le
              _ = Fintype.card (Fin k → ZMod p) := Finset.card_univ
              _ = p ^ k := by simp [ZMod.card]
          have hcardR : (((Finset.univ : Finset (Fin k → ZMod p)).erase 0).card : ℝ) ≤
              (p : ℝ) ^ k := by exact_mod_cast hcard_le
          calc
            (p : ℝ)⁻¹ ^ k * (((Finset.univ : Finset (Fin k → ZMod p)).erase 0).card : ℝ)
                ≤ (p : ℝ)⁻¹ ^ k * (p : ℝ) ^ k :=
                  mul_le_mul_of_nonneg_left hcardR (by positivity)
            _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp_pos.ne', one_pow]
    _ = (1 - (p : ℝ)⁻¹ ^ 2) ^ r := one_mul _

/-- Single linear-form specialization of `BooleanCube.cubeProb_linearForms_sub_inv_pow_le`:
`|cubeProb (fun x ↦ φ (cubeVec p x) = y) - (p : ℝ)⁻¹| ≤
(1 - (p : ℝ)⁻¹ ^ 2) ^ #(linearFormSupport φ)`. -/
theorem cubeProb_linearForm_sub_inv_le {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (y : ZMod p) :
    |cubeProb (fun x ↦ φ (cubeVec p x) = y) - (p : ℝ)⁻¹| ≤
      (1 - (p : ℝ)⁻¹ ^ 2) ^ #(linearFormSupport φ) := by
  have hsep : ∀ a : Fin 1 → ZMod p, a ≠ 0 →
      #(linearFormSupport φ) ≤ #(linearFormSupport (∑ i : Fin 1, a i • φ)) := by
    intro a ha
    have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by fin_cases i; exact h0)
    rw [Fin.sum_univ_one, linearFormSupport_smul_of_ne_zero ha0 φ]
  have hmain := cubeProb_linearForms_sub_inv_pow_le (k := 1) (r := #(linearFormSupport φ))
    (fun _ ↦ φ) hsep (fun _ ↦ y)
  have hcongr : cubeProb (fun x ↦ ∀ i : Fin 1, φ (cubeVec p x) = y) =
      cubeProb (fun x ↦ φ (cubeVec p x) = y) :=
    cubeProb_congr fun x ↦ ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  simpa [hcongr] using hmain

end Equidistribution

/-! ### Multilinear Reduction and Nonzero Probability Lower Bound -/

section NonzeroLowerBound

private def boolBit {R : Type*} [CommRing R] (b : Bool) : R :=
  if b then 1 else 0

private lemma boolBit_pow_eq {R : Type*} [CommRing R] (b : Bool) {e : ℕ} (he : e ≠ 0) :
    (boolBit b : R) ^ e = boolBit b := by
  cases b <;> simp [boolBit, he]

private def isMultilinear {ι R : Type*} [CommRing R] (P : MvPolynomial ι R) : Prop :=
  ∀ m ∈ P.support, ∀ j : ι, m j ≤ 1

private lemma isMultilinear_zero {ι R : Type*} [CommRing R] :
    isMultilinear (0 : MvPolynomial ι R) := by
  intro m hm; simp at hm

private lemma isMultilinear_add {ι R : Type*} [CommRing R] {P Q : MvPolynomial ι R}
    (hP : isMultilinear P) (hQ : isMultilinear Q) : isMultilinear (P + Q) := by
  classical
  intro m hm j
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h ↦ hP m h j) (fun h ↦ hQ m h j)

private lemma isMultilinear_C_mul {ι R : Type*} [CommRing R] (c : R) {P : MvPolynomial ι R}
    (hP : isMultilinear P) : isMultilinear (MvPolynomial.C c * P) := by
  intro m hm j
  by_cases hc : c = 0
  · subst hc; simp at hm
  · have hsupp : (MvPolynomial.C c * P).support ⊆ P.support := by
      intro m' hm'
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm'
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm')
    exact hP m (hsupp hm) j

private lemma isMultilinear_sum {ι α R : Type*} [CommRing R] (s : Finset α)
    (f : α → MvPolynomial ι R) (hf : ∀ a ∈ s, isMultilinear (f a)) :
    isMultilinear (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isMultilinear_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultilinear_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma prod_X_eq_monomial {ι R : Type*} [CommRing R] (s : Finset ι) :
    (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial ι R)) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finset_sum_single_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι) :
    (∑ k ∈ s, Finsupp.single k (1 : ℕ)) j = if j ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

private lemma isMultilinear_prod_X {ι R : Type*} [CommRing R] (s : Finset ι) :
    isMultilinear (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial ι R)) := by
  classical
  rw [prod_X_eq_monomial]
  intro m hm j
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm_eq
  rw [finset_sum_single_apply]
  split_ifs <;> omega

private lemma eq_zero_of_isMultilinear_of_eval_eq_zero {ι R : Type*} [CommRing R]
    {P : MvPolynomial ι R} (hP : isMultilinear P)
    (heq : ∀ x : ι → Bool, MvPolynomial.eval (fun j ↦ boolBit (x j)) P = 0) :
    P = 0 := by
  classical
  by_contra hP0
  obtain ⟨m, hm, hmin⟩ := P.support.exists_min_image
    (fun m' : ι →₀ ℕ ↦ m'.support.card) (MvPolynomial.support_nonempty.mpr hP0)
  let x : ι → Bool := fun j ↦ decide (j ∈ m.support)
  have heval : MvPolynomial.eval (fun j ↦ boolBit (x j)) P = P.coeff m := by
    rw [MvPolynomial.eval_eq]
    refine (Finset.sum_eq_single m (fun m' hm' hne' ↦ ?_) (fun h ↦ absurd hm h)).trans ?_
    · have hnsub : ¬ m'.support ⊆ m.support := by
        intro hsub
        by_cases heq_supp : m'.support = m.support
        · apply hne'; ext j
          have hmj := hP m hm j
          have hm'j := hP m' hm' j
          have hmem : j ∈ m.support ↔ j ∈ m'.support := by rw [heq_supp]
          simp only [Finsupp.mem_support_iff, ne_eq] at hmem
          omega
        · exact Nat.not_lt.mpr (hmin m' hm')
            (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq_supp⟩))
      obtain ⟨j, hjm', hjm⟩ := Finset.not_subset.mp hnsub
      have hmj_pos : 0 < m' j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hjm')
      have hx0 : x j = false := decide_eq_false hjm
      have hv0 : boolBit (R := R) (x j) = 0 := by simp [boolBit, hx0]
      rw [Finset.prod_eq_zero hjm' (by rw [hv0, zero_pow hmj_pos.ne']), mul_zero]
    · have h1 : ∀ j ∈ m.support, (boolBit (R := R) (x j)) ^ m j = 1 := fun j hj ↦ by
        have hx1 : x j = true := decide_eq_true hj
        simp [boolBit, hx1]
      rw [Finset.prod_eq_one h1, mul_one]
  exact (MvPolynomial.mem_support_iff.mp hm) (heval ▸ heq x)

private noncomputable def multilinearReduce {ι R : Type*} [CommRing R] (P : MvPolynomial ι R) :
    MvPolynomial ι R :=
  ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * ∏ j ∈ m.support, MvPolynomial.X j

private lemma isMultilinear_multilinearReduce {ι R : Type*} [CommRing R] (P : MvPolynomial ι R) :
    isMultilinear (multilinearReduce P) :=
  isMultilinear_sum P.support _ fun _ _ ↦ isMultilinear_C_mul _ (isMultilinear_prod_X _)

private lemma eval_multilinearReduce {ι R : Type*} [CommRing R] (P : MvPolynomial ι R)
    (x : ι → Bool) :
    MvPolynomial.eval (fun j ↦ boolBit (x j)) (multilinearReduce P) =
      MvPolynomial.eval (fun j ↦ boolBit (x j)) P := by
  rw [multilinearReduce, map_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [MvPolynomial.eval_X, boolBit_pow_eq (x j) (Finsupp.mem_support_iff.mp hj)]

private lemma totalDegree_multilinearReduce_le {ι R : Type*} [CommRing R] (P : MvPolynomial ι R) :
    (multilinearReduce P).totalDegree ≤ P.totalDegree := by
  rw [multilinearReduce]
  refine (MvPolynomial.totalDegree_finsetSum P.support _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd m.support _).trans ?_
  calc
    (∑ j ∈ m.support, (MvPolynomial.X j : MvPolynomial ι R).totalDegree)
        ≤ ∑ _j ∈ m.support, 1 := Finset.sum_le_sum fun j _ ↦ by
          rcases subsingleton_or_nontrivial R with hR | hR
          · rw [Subsingleton.elim (MvPolynomial.X j : MvPolynomial ι R) 0]
            simp
          · simp
    _ = m.support.card := by simp
    _ = ∑ _j ∈ m.support, 1 := by simp
    _ ≤ ∑ j ∈ m.support, m j := Finset.sum_le_sum fun j hj ↦
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm

private lemma exists_subcube_eval_ne_zero {ι R : Type*} [DecidableEq ι] [CommRing R]
    {Q : MvPolynomial ι R} (hQ_ml : isMultilinear Q) {m₀ : ι →₀ ℕ} (hm₀ : m₀ ∈ Q.support)
    (hS_max : ∀ m ∈ Q.support, m₀.support ⊆ m.support → m = m₀)
    (z : {j : ι // j ∉ m₀.support} → Bool) :
    ∃ y : m₀.support → Bool,
      MvPolynomial.eval
        (fun j ↦ boolBit (if hj : j ∈ m₀.support then y ⟨j, hj⟩ else z ⟨j, hj⟩)) Q ≠ 0 := by
  classical
  let S : Finset ι := m₀.support
  let substMap : ι → MvPolynomial S R :=
    fun j ↦ if hj : j ∈ S then MvPolynomial.X ⟨j, hj⟩ else MvPolynomial.C (boolBit (z ⟨j, hj⟩))
  let f : MvPolynomial ι R →+* MvPolynomial S R :=
    MvPolynomial.eval₂Hom MvPolynomial.C substMap
  let R_z : MvPolynomial S R := f Q
  have hQ_as_prod : Q =
      ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * ∏ j ∈ m.support, MvPolynomial.X j := by
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hmj := hQ_ml m hm j
    have hpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have h1 : m j = 1 := by omega
    rw [h1, pow_one]
  have hRz_decomp : R_z =
      ∑ m ∈ Q.support,
        MvPolynomial.C (Q.coeff m * ∏ j ∈ m.support \ S,
          if hj : j ∈ S then (1 : R) else boolBit (z ⟨j, hj⟩)) *
          ∏ u ∈ S.attach.filter (fun u ↦ u.val ∈ m.support), MvPolynomial.X u := by
    dsimp only [R_z, f]
    conv_lhs => rw [hQ_as_prod, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, MvPolynomial.eval₂Hom_C, map_prod]
    simp only [MvPolynomial.eval₂Hom_X']
    rw [← Finset.prod_inter_mul_prod_sdiff m.support S substMap]
    have hS_part : (∏ j ∈ m.support ∩ S, substMap j) =
        ∏ u ∈ S.attach.filter (fun u ↦ u.val ∈ m.support), MvPolynomial.X u :=
      Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_inter.mp hj).2⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_inter.mp hj).1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u hu ↦ ⟨u.val, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).2, u.property⟩, rfl⟩)
        fun j hj ↦ by simp [substMap, (Finset.mem_inter.mp hj).2]
    have hdiff_part : (∏ j ∈ m.support \ S, substMap j) =
        MvPolynomial.C (∏ j ∈ m.support \ S,
          if hj : j ∈ S then (1 : R) else boolBit (z ⟨j, hj⟩)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      simp [substMap, hjS]
    rw [hS_part, hdiff_part,
      mul_comm (∏ u ∈ S.attach.filter (fun u ↦ u.val ∈ m.support), MvPolynomial.X u),
      ← mul_assoc, ← map_mul]
  have hRz_ml : isMultilinear R_z := by
    rw [hRz_decomp]
    exact isMultilinear_sum Q.support _ fun m _ ↦ isMultilinear_C_mul _ (isMultilinear_prod_X _)
  let mS : S →₀ ℕ := ∑ u : S, Finsupp.single u 1
  have hRz_coeff : R_z.coeff mS = Q.coeff m₀ := by
    rw [hRz_decomp, MvPolynomial.coeff_sum]
    refine (Finset.sum_eq_single m₀ (fun m hm hne ↦ ?_) (fun h ↦ absurd hm₀ h)).trans ?_
    · have hnsub : ¬ S ⊆ m.support := fun hsub ↦ hne (hS_max m hm hsub)
      obtain ⟨j₀, hj₀S, hj₀m⟩ := Finset.not_subset.mp hnsub
      rw [prod_X_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        dsimp only [mS] at heq
        have hval := congrArg (fun g : S →₀ ℕ ↦ g ⟨j₀, hj₀S⟩) heq
        rw [finset_sum_single_apply, finset_sum_single_apply] at hval
        rw [Finsupp.mem_support_iff, not_not] at hj₀m
        simp [hj₀m] at hval
      · simp
    · have hdiff_empty : m₀.support \ S = ∅ := Finset.sdiff_self S
      have hfilt_univ : S.attach.filter (fun u ↦ u.val ∈ m₀.support) = Finset.univ := by
        ext u; simp [S]
      rw [hdiff_empty, Finset.prod_empty, mul_one, hfilt_univ, prod_X_eq_monomial,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      simp [mS]
  have hRz0 : R_z ≠ 0 := by
    intro h0
    rw [h0, AddMonoidAlgebra.coeff_zero] at hRz_coeff
    exact (MvPolynomial.mem_support_iff.mp hm₀) hRz_coeff.symm
  have hex_y : ∃ y : S → Bool, MvPolynomial.eval (fun u ↦ boolBit (y u)) R_z ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hRz0 (eq_zero_of_isMultilinear_of_eval_eq_zero hRz_ml hall)
  obtain ⟨y, hy⟩ := hex_y
  refine ⟨y, ?_⟩
  have hcomp : (MvPolynomial.eval (fun u ↦ boolBit (y u))).comp MvPolynomial.C = RingHom.id R := by
    ext r; simp
  have hev_eq :
      MvPolynomial.eval (fun j ↦ boolBit (if hj : j ∈ S then y ⟨j, hj⟩ else z ⟨j, hj⟩)) Q =
        MvPolynomial.eval (fun u ↦ boolBit (y u)) R_z := by
    dsimp only [R_z, f]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂, hcomp, MvPolynomial.eval₂_id]
    refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun j ↦ ?_)
    dsimp only [substMap]
    split_ifs with hj <;> simp
  rw [hev_eq]
  exact hy

/-- **Polynomial nonvanishing lower bound on the Boolean cube**: if `P : MvPolynomial ι R`
over a commutative ring has total degree at most `d` and does not vanish identically on
`{0, 1}^ι`, then `((2 : ℝ)⁻¹) ^ d ≤ cubeProb (fun x ↦ eval (boolBit ∘ x) P ≠ 0)`. -/
theorem inv_two_pow_le_cubeProb_mvPolynomial_ne_zero {ι R : Type*} [Fintype ι] [CommRing R]
    (P : MvPolynomial ι R) {d : ℕ} (hdeg : P.totalDegree ≤ d)
    (hne : ∃ x₀ : ι → Bool, MvPolynomial.eval (fun j ↦ if x₀ j then (1 : R) else 0) P ≠ 0) :
    ((2 : ℝ)⁻¹) ^ d ≤
      cubeProb (fun x ↦ MvPolynomial.eval (fun j ↦ if x j then (1 : R) else 0) P ≠ 0) := by
  classical
  let Q : MvPolynomial ι R := multilinearReduce P
  have hQ_ml : isMultilinear Q := isMultilinear_multilinearReduce P
  have hQ_deg : Q.totalDegree ≤ d := (totalDegree_multilinearReduce_le P).trans hdeg
  have hQ_eval : ∀ x : ι → Bool,
      MvPolynomial.eval (fun j ↦ boolBit (x j)) Q =
        MvPolynomial.eval (fun j ↦ if x j then (1 : R) else 0) P :=
    fun x ↦ eval_multilinearReduce P x
  obtain ⟨x₀, hx₀⟩ := hne
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hx₀
    rw [← hQ_eval x₀, h0, map_zero]
  obtain ⟨m₀, hm₀, hm₀_max⟩ := Q.support.exists_max_image
    (fun m : ι →₀ ℕ ↦ m.support.card) (MvPolynomial.support_nonempty.mpr hQ0)
  let S : Finset ι := m₀.support
  have hS_le_deg : S.card ≤ d := by
    calc
      S.card = ∑ _j ∈ S, 1 := by simp
      _ ≤ ∑ j ∈ S, m₀ j := Finset.sum_le_sum fun j hj ↦
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      _ ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm₀
      _ ≤ d := hQ_deg
  have hS_max : ∀ m ∈ Q.support, S ⊆ m.support → m = m₀ := by
    intro m hm hsub
    have hsupp_eq : m.support = S := (Finset.eq_of_subset_of_card_le hsub (hm₀_max m hm)).symm
    ext j
    have hmj := hQ_ml m hm j
    have hm₀j := hQ_ml m₀ hm₀ j
    have hmem : j ∈ m.support ↔ j ∈ m₀.support := by rw [hsupp_eq]
    simp only [Finsupp.mem_support_iff, ne_eq] at hmem
    omega
  let extendBool : ({j : ι // j ∉ S} → Bool) → (S → Bool) → (ι → Bool) :=
    fun z y j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else z ⟨j, hj⟩
  have hfiber_exists : ∀ z : {j : ι // j ∉ S} → Bool,
      ∃ y : S → Bool,
        MvPolynomial.eval (fun j ↦ if extendBool z y j then (1 : R) else 0) P ≠ 0 := by
    intro z
    obtain ⟨y, hy⟩ := exists_subcube_eval_ne_zero hQ_ml hm₀ hS_max z
    exact ⟨y, by rwa [← hQ_eval (extendBool z y)]⟩
  choose y hy using hfiber_exists
  let witness : ({j : ι // j ∉ S} → Bool) → (ι → Bool) := fun z ↦ extendBool z (y z)
  have hwitness_inj : Function.Injective witness := by
    intro z₁ z₂ h
    ext ⟨j, hj⟩
    have hj_eq := congrFun h j
    simpa [witness, extendBool, hj] using hj_eq
  have hwitness_mem : ∀ z, witness z ∈
      Finset.univ.filter fun x : ι → Bool ↦
        MvPolynomial.eval (fun j ↦ if x j then (1 : R) else 0) P ≠ 0 :=
    fun z ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy z⟩
  have hcard_le : Fintype.card ({j : ι // j ∉ S} → Bool) ≤
      #(Finset.univ.filter fun x : ι → Bool ↦
        MvPolynomial.eval (fun j ↦ if x j then (1 : R) else 0) P ≠ 0) :=
    Finset.card_le_card_of_injOn witness (fun z _ ↦ hwitness_mem z)
      (fun z₁ _ z₂ _ h ↦ hwitness_inj h)
  have hcard_dom : Fintype.card ({j : ι // j ∉ S} → Bool) = 2 ^ (Fintype.card ι - S.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hcard_dom] at hcard_le
  have hS_le_card : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hpow_le : (2 : ℕ) ^ Fintype.card ι ≤
      2 ^ d * #(Finset.univ.filter fun x : ι → Bool ↦
        MvPolynomial.eval (fun j ↦ if x j then (1 : R) else 0) P ≠ 0) := by
    calc
      (2 : ℕ) ^ Fintype.card ι = 2 ^ S.card * 2 ^ (Fintype.card ι - S.card) := by
          rw [← pow_add, Nat.add_sub_of_le hS_le_card]
      _ ≤ 2 ^ d * #(Finset.univ.filter fun x : ι → Bool ↦
            MvPolynomial.eval (fun j ↦ if x j then (1 : R) else 0) P ≠ 0) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hS_le_deg) hcard_le
  rw [cubeProb_def, inv_pow, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast hpow_le

/-- **Nonzero probability lower bound for $k$-tuples of mod-$p$ linear forms**: for any prime `p`,
any finite index type `ι`, any `k : ℕ`, any `φ : Fin k → (ι → ZMod p) →ₗ[ZMod p] ZMod p`, and any
`y : Fin k → ZMod p`,
`cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) = 0 ∨
((2 : ℝ)⁻¹) ^ (k * (p - 1)) ≤ cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i)`. -/
theorem inv_two_pow_le_cubeProb_of_ne_zero {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    {k : ℕ} (φ : Fin k → (ι → ZMod p) →ₗ[ZMod p] ZMod p) (y : Fin k → ZMod p) :
    cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) = 0 ∨
      ((2 : ℝ)⁻¹) ^ (k * (p - 1)) ≤ cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) := by
  classical
  by_cases h0 : cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) = 0
  · exact Or.inl h0
  right
  obtain ⟨x₀, hx₀⟩ := cubeProb_ne_zero_iff.mp h0
  have hp_prime : p.Prime := Fact.out
  have hp_sub_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp_prime.one_lt
  let L : Fin k → MvPolynomial ι (ZMod p) := fun i ↦
    (∑ j : ι, MvPolynomial.C (φ i (Pi.single j 1)) * MvPolynomial.X j) - MvPolynomial.C (y i)
  let P : MvPolynomial ι (ZMod p) := ∏ i : Fin k, (1 - (L i) ^ (p - 1))
  have hP_eval : ∀ x : ι → Bool,
      MvPolynomial.eval (fun j ↦ if x j then (1 : ZMod p) else 0) P =
        if (∀ i, φ i (cubeVec p x) = y i) then 1 else 0 := by
    intro x
    have hL_eval : ∀ i : Fin k,
        MvPolynomial.eval (fun j ↦ if x j then (1 : ZMod p) else 0) (L i) =
          φ i (cubeVec p x) - y i := by
      intro i
      simp only [L, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [linearForm_apply_cubeVec]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases x j <;> simp
    simp only [P, map_prod, map_sub, map_one, map_pow, hL_eval]
    split_ifs with hall
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [hall i, sub_self, zero_pow hp_sub_ne, sub_zero]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hi₀), sub_self]
  have hP_deg : P.totalDegree ≤ k * (p - 1) := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    calc
      (∑ i : Fin k, (1 - (L i) ^ (p - 1)).totalDegree)
          ≤ ∑ _i : Fin k, (p - 1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
            · simp
            · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
              have hLi_deg : (L i).totalDegree ≤ 1 := by
                refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
                refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
                rw [Finset.sup_le_iff]
                intro j _
                exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
              nlinarith
      _ = k * (p - 1) := by simp
  have hx₀_ne : MvPolynomial.eval (fun j ↦ if x₀ j then (1 : ZMod p) else 0) P ≠ 0 := by
    rw [hP_eval x₀]
    split_ifs
    exact one_ne_zero
  have hbound := inv_two_pow_le_cubeProb_mvPolynomial_ne_zero P hP_deg ⟨x₀, hx₀_ne⟩
  have hcongr :
      cubeProb (fun x ↦ MvPolynomial.eval (fun j ↦ if x j then (1 : ZMod p) else 0) P ≠ 0) =
        cubeProb (fun x ↦ ∀ i, φ i (cubeVec p x) = y i) := by
    refine cubeProb_congr fun x ↦ ?_
    rw [hP_eval x]
    split_ifs with hx
    · exact iff_of_true one_ne_zero hx
    · exact iff_of_false (not_not.mpr rfl) hx
  rwa [hcongr] at hbound

/-- Single linear-form specialization of `BooleanCube.inv_two_pow_le_cubeProb_of_ne_zero`. -/
theorem inv_two_pow_le_cubeProb_linearForm_of_ne_zero {ι : Type*} [Fintype ι] {p : ℕ}
    [Fact p.Prime] (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (y : ZMod p) :
    cubeProb (fun x ↦ φ (cubeVec p x) = y) = 0 ∨
      ((2 : ℝ)⁻¹) ^ (p - 1) ≤ cubeProb (fun x ↦ φ (cubeVec p x) = y) := by
  have h := inv_two_pow_le_cubeProb_of_ne_zero (k := 1) (fun _ ↦ φ) (fun _ ↦ y)
  have hcongr : cubeProb (fun x ↦ ∀ _ : Fin 1, φ (cubeVec p x) = y) =
      cubeProb (fun x ↦ φ (cubeVec p x) = y) :=
    cubeProb_congr fun x ↦ ⟨fun hx ↦ hx 0, fun hx _ ↦ hx⟩
  simpa [hcongr] using h

end NonzeroLowerBound

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `BooleanCube.cubeProb_linearForms_sub_inv_pow_le`: on
`Fin 4` over `ZMod 3`, the forms `φ₀(x) = x₀ + x₁ + x₂ + x₃` and `φ₁(x) = x₀ + 2x₁ + x₂` have every
nonzero linear combination supported on at least `2` coordinates, yielding the `(1 - 1 / 9)^2`
deviation bound from `1 / 9`. -/
theorem equidistribution_fin_four_zmod_three_witness :
    let φ : Fin 2 → (Fin 4 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      ![coordForm 3 0 + coordForm 3 1 + coordForm 3 2 + coordForm 3 3,
        coordForm 3 0 + (2 : ZMod 3) • coordForm 3 1 + coordForm 3 2]
    Nontrivial (Fin 4) ∧ Nontrivial (Fin 2) ∧
      ∀ y : Fin 2 → ZMod 3,
        |cubeProb (fun x ↦ ∀ i, φ i (cubeVec 3 x) = y i) - (3 : ℝ)⁻¹ ^ 2| ≤
          (1 - (3 : ℝ)⁻¹ ^ 2) ^ 2 := by
  have h2ne : (2 : ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  let φ : Fin 2 → (Fin 4 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    ![coordForm 3 0 + coordForm 3 1 + coordForm 3 2 + coordForm 3 3,
      coordForm 3 0 + (2 : ZMod 3) • coordForm 3 1 + coordForm 3 2]
  refine ⟨inferInstance, inferInstance, fun y ↦ ?_⟩
  refine cubeProb_linearForms_sub_inv_pow_le φ ?_ y
  intro a ha
  have hval : ∀ j : Fin 4,
      (∑ i : Fin 2, a i • φ i) (Pi.single j 1) =
        ![a 0 + a 1, a 0 + 2 * a 1, a 0 + a 1, a 0] j := by
    intro j
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [φ, smul_eq_mul]
    ring
  by_cases ha0 : a 0 = 0
  · have ha1 : a 1 ≠ 0 := fun h1 ↦ ha (funext fun i ↦ by fin_cases i <;> simp [ha0, h1])
    have h2a1 : 2 * a 1 ≠ 0 := mul_ne_zero h2ne ha1
    have hsub : {0, 1} ⊆ linearFormSupport (∑ i : Fin 2, a i • φ i) := by
      intro j hj
      rw [mem_linearFormSupport_iff, hval j]
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · simpa [ha0] using ha1
      · rw [Finset.mem_singleton.mp hj']
        simpa [ha0] using h2a1
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  · by_cases hsum0 : a 0 + a 1 = 0
    · have ha1' : a 0 + 2 * a 1 ≠ 0 := by
        have h1 : a 1 = -a 0 := eq_neg_of_add_eq_zero_right hsum0
        rw [h1, show a 0 + 2 * (-a 0) = -a 0 by ring]
        exact neg_ne_zero.mpr ha0
      have hsub : {1, 3} ⊆ linearFormSupport (∑ i : Fin 2, a i • φ i) := by
        intro j hj
        rw [mem_linearFormSupport_iff, hval j]
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact ha1'
        · rw [Finset.mem_singleton.mp hj']
          exact ha0
      exact (by decide : 2 ≤ ({1, 3} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
    · have hsub : {0, 3} ⊆ linearFormSupport (∑ i : Fin 2, a i • φ i) := by
        intro j hj
        rw [mem_linearFormSupport_iff, hval j]
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hsum0
        · rw [Finset.mem_singleton.mp hj']
          exact ha0
      exact (by decide : 2 ≤ ({0, 3} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)

/-- Sharpness witness showing that linear independence alone does not force joint uniformity on
the cube: on `Fin 2` over `ZMod 3`, `φ₀(x) = x₀` and `φ₁(x) = x₀ + x₁` are linearly independent
over `ZMod 3` yet satisfy `cubeProb (φ₀ = 0 ∧ φ₁ = 2) = 0 ≠ 1 / 9`. -/
theorem equidistribution_dependent_zmod_three_witness :
    let φ : Fin 2 → (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      ![coordForm 3 0, coordForm 3 0 + coordForm 3 1]
    Nontrivial (Fin 2) ∧
      LinearIndependent (ZMod 3) φ ∧
      cubeProb (fun x ↦ ∀ i, φ i (cubeVec 3 x) = ![0, 2] i) = 0 ∧
      |cubeProb (fun x ↦ ∀ i, φ i (cubeVec 3 x) = ![0, 2] i) - (3 : ℝ)⁻¹ ^ 2| = 1 / 9 := by
  dsimp only
  have hli : LinearIndependent (ZMod 3)
      (![coordForm (ι := Fin 2) 3 0, coordForm 3 0 + coordForm 3 1] :
        Fin 2 → (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := LinearMap.congr_fun hc ![0, 1]
    have h0 := LinearMap.congr_fun hc ![1, 0]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      coordForm_apply, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] at h0 h1
    fin_cases i
    · simpa [h1] using h0
    · exact h1
  have hzero : cubeProb (fun x : Fin 2 → Bool ↦
      ∀ i : Fin 2, ![coordForm 3 0, coordForm 3 0 + coordForm 3 1] i (cubeVec 3 x) = ![0, 2] i) =
      0 := by
    rw [cubeProb_eq_zero_iff]
    intro x h
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      coordForm_apply, LinearMap.add_apply, cubeVec_apply] at h0 h1
    rw [h0, zero_add] at h1
    cases hx1 : x 1
    · rw [hx1, boolToZMod_false] at h1
      exact absurd h1 (by decide)
    · rw [hx1, boolToZMod_true] at h1
      exact absurd h1 (by decide)
  refine ⟨inferInstance, hli, hzero, ?_⟩
  rw [hzero]
  norm_num

/-- Tightness and zero-probability witness for `BooleanCube.inv_two_pow_le_cubeProb_of_ne_zero`:
on `Fin 2` over `ZMod 3`, `φ₀(x) = x₀ + x₁` attains exact lower-bound equality
`cubeProb (x₀ + x₁ = 2) = (2⁻¹) ^ (1 * (3 - 1)) = 1 / 4`, while `x₀ = 2` has probability `0`. -/
theorem lower_bound_tight_fin_two_zmod_three_witness :
    let φ : Fin 1 → (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := ![coordForm 3 0 + coordForm 3 1]
    Nontrivial (Fin 2) ∧
      cubeProb (fun x ↦ ∀ i, φ i (cubeVec 3 x) = ![2] i) = ((2 : ℝ)⁻¹) ^ (1 * (3 - 1)) ∧
      cubeProb (fun x : Fin 2 → Bool ↦ coordForm 3 0 (cubeVec 3 x) = 2) = 0 := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_⟩
  · have heq :
        (Finset.univ.filter fun x : Fin 2 → Bool ↦
          ∀ i : Fin 1,
            (![coordForm (ι := Fin 2) 3 0 + coordForm 3 1] :
              Fin 1 → (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3) i (cubeVec 3 x) = ![2] i) =
          {fun _ ↦ true} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        have h0 := hx 0
        simp only [Matrix.cons_val_fin_one, LinearMap.add_apply, coordForm_apply,
          cubeVec_apply] at h0
        cases hxj0 : x 0 <;> cases hxj1 : x 1
        · rw [hxj0, hxj1, boolToZMod_false, zero_add] at h0
          exact absurd h0 (by decide)
        · rw [hxj0, hxj1, boolToZMod_false, boolToZMod_true, zero_add] at h0
          exact absurd h0 (by decide)
        · rw [hxj0, hxj1, boolToZMod_true, boolToZMod_false, add_zero] at h0
          exact absurd h0 (by decide)
        · ext j
          fin_cases j <;> simp [hxj0, hxj1]
      · rintro rfl i
        fin_cases i
        simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_fin_one, cubeVec_true,
          LinearMap.add_apply, coordForm_apply, Pi.one_apply]
        decide
    classical
    rw [cubeProb_def, heq, Finset.card_singleton, Fintype.card_fin]
    norm_num
  · rw [cubeProb_eq_zero_iff]
    intro x h
    simp only [coordForm_apply, cubeVec_apply] at h
    cases hx : x 0
    · rw [hx, boolToZMod_false] at h
      exact absurd h (by decide)
    · rw [hx, boolToZMod_true] at h
      exact absurd h (by decide)

end Witnesses

end BooleanCube
