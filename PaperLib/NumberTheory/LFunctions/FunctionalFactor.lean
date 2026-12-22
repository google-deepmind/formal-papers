module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# The Functional-Equation Factor of the Riemann Zeta Function

This module develops the canonical functional-equation factor
`RiemannZeta.functionalFactor s = Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s`
satisfying `ζ(s) = X(s) ζ(1 - s)` and `X(1 - s) = X(s)⁻¹`, together with its algebraic,
meromorphic, analytic, and quantitative Stirling asymptotic properties:

1. **Definition, symmetries, and `Gammaℂ`/`cos` equivalences (`RiemannZeta.functionalFactor`)**:
   global normal-form ratio `Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s`, reflection symmetry
   `X(1 - s) = X(s)⁻¹`, conjugation symmetry `X(conj s) = conj (X s)`, critical-line unit
   modulus `‖X(s)‖ = 1` for `Re(s) = 1/2`, zero and pole values, and identities expressing
   `X(1 - s)` and `X(s)` via `Complex.Gammaℂ`, `cos`, and `sin`.
2. **Meromorphy, normal form, analyticity, and `riemannZeta` bridges**:
   global meromorphic normal form on `ℂ`, exact meromorphic orders (`-1` at `2n + 1`, `1` at
   `-2n`), exact analyticity/differentiability characterization off `{2n + 1 | n : ℕ}`, and
   functional-equation identities `ζ(s) = X(s) ζ(1 - s)` and `X(s) = ζ(s) / ζ(1 - s)` together
   with non-vacuity and pole-hypothesis sharpness witnesses.
3. **Quantitative Stirling asymptotics and vertical-strip bounds**:
   uniform `O(t⁻¹)` asymptotic expansions on bounded horizontal strips `σ ∈ [a, b]`, `t ≥ 1` for
   `X(1 - (σ + it))`, its lower-half-plane conjugate `X(1 - (σ - it))`, `X(conj (σ + it))`, and
   `X(σ + it)`, together with the corresponding norm-error bounds `O(t ^ (σ - 3 / 2))` and
   `O(t ^ (-1 / 2 - σ))` and uniform two-sided vertical-strip comparability for `1 ≤ |t|`.

## Main declarations

* `RiemannZeta.functionalFactor`, `RiemannZeta.functionalFactor_def`,
  `RiemannZeta.functionalFactor_one_sub`, `RiemannZeta.functionalFactor_conj`,
  `RiemannZeta.functionalFactor_zero`, `RiemannZeta.functionalFactor_one`,
  `RiemannZeta.functionalFactor_inv_two`, `RiemannZeta.functionalFactor_half`,
  `RiemannZeta.functionalFactor_neg_two_mul_nat`,
  `RiemannZeta.functionalFactor_two_mul_nat_add_one`,
  `RiemannZeta.functionalFactor_ne_zero_iff`,
  `RiemannZeta.functionalFactor_of_re_eq_half`, `RiemannZeta.norm_functionalFactor_of_re_eq_half`:
  definition, algebraic symmetries, unit modulus on `Re(s) = 1/2`, and zero/nonvanishing
  characterization.
* `RiemannZeta.functionalFactor_one_sub_eq_Gammaℂ_mul_cos`,
  `RiemannZeta.functionalFactor_one_sub_eq`,
  `RiemannZeta.functionalFactor_eq_Gammaℂ_one_sub_mul_cos`, `RiemannZeta.functionalFactor_eq`,
  `RiemannZeta.functionalFactor_eq_two_cpow_mul_sin`:
  Deligne `Gammaℂ` and trigonometric representations.
* `RiemannZeta.meromorphic_functionalFactor`, `RiemannZeta.meromorphicOn_functionalFactor`,
  `RiemannZeta.meromorphicNFOn_functionalFactor`, `RiemannZeta.meromorphicOrderAt_functionalFactor`,
  `RiemannZeta.meromorphicOrderAt_functionalFactor_two_mul_nat_add_one`,
  `RiemannZeta.meromorphicOrderAt_functionalFactor_neg_two_mul_nat`,
  `RiemannZeta.analyticAt_functionalFactor_iff`,
  `RiemannZeta.analyticOnNhd_functionalFactor`,
  `RiemannZeta.differentiableAt_functionalFactor_iff`,
  `RiemannZeta.differentiableOn_functionalFactor_re_lt_one`:
  global meromorphic normal form, orders, and holomorphy off `{2n + 1 | n : ℕ}`.
* `RiemannZeta.riemannZeta_eq_functionalFactor_mul`,
  `RiemannZeta.riemannZeta_eq_functionalFactor_mul_of_re_lt_one`,
  `RiemannZeta.riemannZeta_one_sub_eq_functionalFactor_one_sub_mul`,
  `RiemannZeta.functionalFactor_eq_div_riemannZeta`,
  `RiemannZeta.functionalFactor_one_sub_eq_div_riemannZeta`,
  `RiemannZeta.riemannZeta_eq_zero_iff_one_sub_of_criticalStrip`:
  functional-equation bridges to `riemannZeta`.
* `RiemannZeta.functionalFactor_two`, `RiemannZeta.functionalFactor_neg_one`,
  `RiemannZeta.riemannZeta_zero_ne_functionalFactor_zero_mul`,
  `RiemannZeta.riemannZeta_three_ne_functionalFactor_three_mul`:
  concrete non-vacuity evaluations and hypothesis-sharpness witnesses.
* `RiemannZeta.exists_norm_functionalFactor_one_sub_div_sub_one_le`,
  `RiemannZeta.exists_functionalFactor_one_sub_asymp`,
  `RiemannZeta.exists_norm_functionalFactor_one_sub_sub_le`,
  `RiemannZeta.exists_norm_functionalFactor_one_sub_conj_div_sub_one_le`,
  `RiemannZeta.exists_functionalFactor_one_sub_conj_asymp`,
  `RiemannZeta.exists_norm_functionalFactor_one_sub_conj_sub_le`,
  `RiemannZeta.exists_norm_functionalFactor_conj_div_sub_one_le`,
  `RiemannZeta.exists_functionalFactor_conj_asymp`,
  `RiemannZeta.exists_norm_functionalFactor_conj_sub_le`,
  `RiemannZeta.exists_norm_functionalFactor_div_sub_one_le`,
  `RiemannZeta.exists_functionalFactor_asymp`,
  `RiemannZeta.exists_norm_functionalFactor_sub_le`:
  uniform `O(t⁻¹)` Stirling asymptotics on bounded horizontal strips `σ ∈ [a, b]`, `t ≥ 1`.
* `RiemannZeta.exists_norm_functionalFactor_one_sub_bounds`,
  `RiemannZeta.exists_norm_functionalFactor_one_sub_le`,
  `RiemannZeta.exists_norm_functionalFactor_bounds`,
  `RiemannZeta.exists_norm_functionalFactor_le`,
  `RiemannZeta.exists_norm_functionalFactor_one_sub_criticalStrip_le`:
  uniform two-sided and upper vertical-strip bounds on `σ ∈ [a, b]`, `1 ≤ |t|`.

## References

* William Banks, *The Generalized Riemann Hypothesis from zeros of the zeta function*,
  arXiv:2303.09510 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Topology
open scoped ComplexConjugate

namespace RiemannZeta

/-! ### 1. Definition, symmetries, and Deligne/trigonometric representations -/

/-- The canonical functional-equation factor `X(s) = Γ_ℝ(1 - s) / Γ_ℝ(s)` appearing in
`ζ(s) = X(s) ζ(1 - s)`. -/
noncomputable def functionalFactor (s : ℂ) : ℂ :=
  Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s

/-- Definitional unfolding of `RiemannZeta.functionalFactor`. -/
theorem functionalFactor_def (s : ℂ) :
    functionalFactor s = Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s :=
  rfl

/-- Reflection symmetry `X(1 - s) = X(s)⁻¹`, holding globally on `ℂ`. -/
@[simp, grind =]
theorem functionalFactor_one_sub (s : ℂ) :
    functionalFactor (1 - s) = (functionalFactor s)⁻¹ := by
  simp only [functionalFactor_def, sub_sub_cancel, inv_div]

/-- Conjugation symmetry `X(conj s) = conj (X s)`, holding globally on `ℂ`. -/
@[simp, grind =]
theorem functionalFactor_conj (s : ℂ) :
    functionalFactor (conj s) = conj (functionalFactor s) := by
  simp only [functionalFactor_def, map_div₀, ← Complex.Gammaℝ_conj, map_sub, map_one]

/-- Value at `s = 0`: `X(0) = 0` (since `Gammaℝ 0 = 0`). -/
@[simp, grind =]
theorem functionalFactor_zero : functionalFactor 0 = 0 := by
  simp [functionalFactor_def, Complex.Gammaℝ_def, Complex.Gamma_zero]

/-- Value at `s = 1`: `X(1) = 0` (since `Gammaℝ 0 = 0`). -/
@[simp, grind =]
theorem functionalFactor_one : functionalFactor 1 = 0 := by
  simp [functionalFactor_def, Complex.Gammaℝ_def, Complex.Gamma_zero]

/-- Value at the critical center `s = 2⁻¹`: `X(2⁻¹) = 1`. -/
@[simp, grind =]
theorem functionalFactor_inv_two : functionalFactor (2⁻¹ : ℂ) = 1 := by
  have h12 : (1 : ℂ) - 2⁻¹ = 2⁻¹ := by norm_num
  have hne : Complex.Gammaℝ (2⁻¹ : ℂ) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  rw [functionalFactor_def, h12, div_self hne]

/-- Value at the critical center `s = 1 / 2`: `X(1 / 2) = 1`. -/
theorem functionalFactor_half : functionalFactor (1 / 2 : ℂ) = 1 := by
  simpa only [one_div] using functionalFactor_inv_two

/-- `functionalFactor` vanishes at every nonpositive even integer `-(2 * n)`. -/
@[simp, grind =]
theorem functionalFactor_neg_two_mul_nat (n : ℕ) :
    functionalFactor (-(2 * (n : ℂ))) = 0 := by
  have h0 : Complex.Gammaℝ (-(2 * (n : ℂ))) = 0 :=
    Complex.Gammaℝ_eq_zero_iff.mpr ⟨n, rfl⟩
  rw [functionalFactor_def, h0, div_zero]

/-- `functionalFactor` vanishes (as a totalized pole value) at every positive odd integer
`2 * n + 1`. -/
@[simp, grind =]
theorem functionalFactor_two_mul_nat_add_one (n : ℕ) :
    functionalFactor (2 * (n : ℂ) + 1) = 0 := by
  have h0 : Complex.Gammaℝ (1 - (2 * (n : ℂ) + 1)) = 0 :=
    Complex.Gammaℝ_eq_zero_iff.mpr ⟨n, by ring⟩
  rw [functionalFactor_def, h0, zero_div]

/-- Nonvanishing characterization: `X(s) ≠ 0` if and only if `s` avoids both `-2ℕ` and `2ℕ + 1`. -/
theorem functionalFactor_ne_zero_iff (s : ℂ) :
    functionalFactor s ≠ 0 ↔
      (∀ n : ℕ, s ≠ -(2 * (n : ℂ))) ∧ (∀ n : ℕ, s ≠ 2 * (n : ℂ) + 1) := by
  rw [functionalFactor_def, div_ne_zero_iff, ne_eq, ne_eq,
    Complex.Gammaℝ_eq_zero_iff, Complex.Gammaℝ_eq_zero_iff, not_exists, not_exists, and_comm]
  refine and_congr ?_ ?_
  · constructor <;> intro h n hn <;> apply h n <;> linear_combination hn
  · constructor <;> intro h n hn <;> apply h n <;> linear_combination -hn

/-- On the critical line `Re(s) = 1 / 2`, `X(s) = conj (Γ_ℝ(s)) / Γ_ℝ(s)`. -/
theorem functionalFactor_of_re_eq_half {s : ℂ} (hs : s.re = 1 / 2) :
    functionalFactor s = conj (Complex.Gammaℝ s) / Complex.Gammaℝ s := by
  have h1s : 1 - s = conj s := by
    apply Complex.ext <;> simp [hs]
    ring
  rw [functionalFactor_def, h1s, Complex.Gammaℝ_conj]

/-- On the critical line `Re(s) = 1 / 2`, the functional factor has unit modulus `‖X(s)‖ = 1`. -/
theorem norm_functionalFactor_of_re_eq_half {s : ℂ} (hs : s.re = 1 / 2) :
    ‖functionalFactor s‖ = 1 := by
  have hne : Complex.Gammaℝ s ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [functionalFactor_of_re_eq_half hs, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hne)]

/-- Deligne-Gamma representation of `X(1 - s)` away from negative odd integers `-(2 * n + 1)`. -/
theorem functionalFactor_one_sub_eq_Gammaℂ_mul_cos {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(2 * (n : ℂ) + 1)) :
    functionalFactor (1 - s) = Complex.Gammaℂ s * Complex.cos ((Real.pi : ℂ) * s / 2) := by
  rw [functionalFactor_one_sub, functionalFactor_def, inv_div]
  exact Complex.Gammaℝ_div_Gammaℝ_one_sub hs

/-- Explicit Gamma-cosine representation of `X(1 - s)` away from negative odd integers. -/
theorem functionalFactor_one_sub_eq {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * (n : ℂ) + 1)) :
    functionalFactor (1 - s) =
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2) := by
  rw [functionalFactor_one_sub_eq_Gammaℂ_mul_cos hs, Complex.Gammaℂ_def]

/-- Deligne-Gamma representation of `X(s)` away from positive even integers `2 * (n + 1)`. -/
theorem functionalFactor_eq_Gammaℂ_one_sub_mul_cos {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ 2 * ((n : ℂ) + 1)) :
    functionalFactor s =
      Complex.Gammaℂ (1 - s) * Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) := by
  have h1s : ∀ n : ℕ, 1 - s ≠ -(2 * (n : ℂ) + 1) := fun n hn ↦
    hs n (by linear_combination -hn)
  simpa only [sub_sub_cancel] using functionalFactor_one_sub_eq_Gammaℂ_mul_cos h1s

/-- Explicit Gamma-cosine representation of `X(s)` away from positive even integers. -/
theorem functionalFactor_eq {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 * ((n : ℂ) + 1)) :
    functionalFactor s =
      2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) := by
  rw [functionalFactor_eq_Gammaℂ_one_sub_mul_cos hs, Complex.Gammaℂ_def]

/-- Classical Riemann sine representation `X(s) = 2^s π^(s-1) sin(πs/2) Γ(1 - s)` away from
positive even integers `2 * (n + 1)`. -/
theorem functionalFactor_eq_two_cpow_mul_sin {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ 2 * ((n : ℂ) + 1)) :
    functionalFactor s =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (1 - s) := by
  rw [functionalFactor_eq hs]
  have h2pi : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    rw [show -(1 - s) = s - 1 by ring,
      show (2 : ℂ) * (Real.pi : ℂ) = (((2 : ℝ) : ℂ) * ((Real.pi : ℝ) : ℂ)) by push_cast; rfl,
      Complex.ofReal_mul_cpow (by norm_num)]
    push_cast
    rfl
  have h2 : (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s := by
    nth_rewrite 1 [← Complex.cpow_one (2 : ℂ)]
    rw [← Complex.cpow_add _ _ two_ne_zero]
    congr 1; ring
  have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring,
      Complex.cos_pi_div_two_sub]
  rw [h2pi, hcos]
  calc 2 * ((2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1)) * Complex.Gamma (1 - s) *
        Complex.sin ((Real.pi : ℂ) * s / 2)
      = (2 * (2 : ℂ) ^ (s - 1)) * (Real.pi : ℂ) ^ (s - 1) *
          Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s) := by ring
    _ = _ := by rw [h2]

/-! ### 2. Meromorphy, normal form, analyticity, and `riemannZeta` functional equations -/

private lemma meromorphicAt_Gammaℝ_one_sub (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) s :=
  (TauCeti.meromorphic_Gammaℝ (1 - s)).comp_analyticAt (g := fun z : ℂ ↦ 1 - z) (by fun_prop)

private lemma meromorphicNFAt_Gammaℝ_one_sub (s : ℂ) :
    MeromorphicNFAt (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) s :=
  (TauCeti.meromorphicNFOn_Gammaℝ (Set.mem_univ (1 - s))).comp_analyticAt (by fun_prop)

/-- `functionalFactor` is meromorphic on the whole complex plane. -/
@[fun_prop]
theorem meromorphic_functionalFactor : Meromorphic functionalFactor := by
  intro s
  have heq : functionalFactor = (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) / Complex.Gammaℝ :=
    funext functionalFactor_def
  rw [heq]
  exact (meromorphicAt_Gammaℝ_one_sub s).div (TauCeti.meromorphic_Gammaℝ s)

/-- `functionalFactor` is meromorphic on every subset of `ℂ`. -/
@[fun_prop]
theorem meromorphicOn_functionalFactor {U : Set ℂ} : MeromorphicOn functionalFactor U :=
  meromorphic_functionalFactor.meromorphicOn

/-- Exact meromorphic order of `functionalFactor` at every point `s : ℂ`. -/
theorem meromorphicOrderAt_functionalFactor (s : ℂ) :
    meromorphicOrderAt functionalFactor s =
      meromorphicOrderAt Complex.Gammaℝ (1 - s) - meromorphicOrderAt Complex.Gammaℝ s := by
  have heq : functionalFactor =
      (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) * (fun z : ℂ ↦ (Complex.Gammaℝ z)⁻¹) := by
    funext z
    simp only [functionalFactor_def, Pi.mul_apply, div_eq_mul_inv]
  rw [heq, meromorphicOrderAt_mul (meromorphicAt_Gammaℝ_one_sub s)
      (Complex.differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt,
    show (fun z : ℂ ↦ (Complex.Gammaℝ z)⁻¹) = Complex.Gammaℝ⁻¹ from rfl,
    meromorphicOrderAt_inv, ← sub_eq_add_neg]
  congr 1
  have h1 : (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) = Complex.Gammaℝ ∘ (fun z : ℂ ↦ 1 - z) := rfl
  rw [h1]
  refine meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) ?_
  have hd : HasDerivAt (fun z : ℂ ↦ 1 - z) (0 - 1) s :=
    (hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)
  rw [zero_sub] at hd
  rw [hd.deriv]
  exact neg_ne_zero.mpr one_ne_zero

/-- `functionalFactor` has a simple pole (`meromorphicOrderAt = -1`) at each positive odd integer
`2 * n + 1`. -/
theorem meromorphicOrderAt_functionalFactor_two_mul_nat_add_one (n : ℕ) :
    meromorphicOrderAt functionalFactor (2 * (n : ℂ) + 1) = -1 := by
  have h1s : 1 - (2 * (n : ℂ) + 1) = -(2 * (n : ℂ)) := by ring
  have hnum : meromorphicOrderAt Complex.Gammaℝ (-(2 * (n : ℂ))) = -1 :=
    (Complex.meromorphicOrderAt_Gammaℝ_eq_neg_one_iff _).mpr ⟨n, rfl⟩
  have hden_ne : Complex.Gammaℝ (2 * (n : ℂ) + 1) ≠ 0 := by
    rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨m, hm⟩
    have him := congrArg Complex.re hm
    simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, sub_zero, one_re,
      neg_re, natCast_im, mul_zero] at him
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hden : meromorphicOrderAt Complex.Gammaℝ (2 * (n : ℂ) + 1) = 0 :=
    (Complex.meromorphicOrderAt_Gammaℝ_eq_zero_iff _).mpr hden_ne
  rw [meromorphicOrderAt_functionalFactor, h1s, hnum, hden, sub_zero]

/-- `functionalFactor` has a simple zero (`meromorphicOrderAt = 1`) at each nonpositive even
integer `-(2 * n)`. -/
theorem meromorphicOrderAt_functionalFactor_neg_two_mul_nat (n : ℕ) :
    meromorphicOrderAt functionalFactor (-(2 * (n : ℂ))) = 1 := by
  have hnum_ne : Complex.Gammaℝ (1 - -(2 * (n : ℂ))) ≠ 0 := by
    rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨m, hm⟩
    have him := congrArg Complex.re hm
    simp only [sub_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, sub_zero,
      natCast_im, mul_zero] at him
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hnum : meromorphicOrderAt Complex.Gammaℝ (1 - -(2 * (n : ℂ))) = 0 :=
    (Complex.meromorphicOrderAt_Gammaℝ_eq_zero_iff _).mpr hnum_ne
  have hden : meromorphicOrderAt Complex.Gammaℝ (-(2 * (n : ℂ))) = -1 :=
    (Complex.meromorphicOrderAt_Gammaℝ_eq_neg_one_iff _).mpr ⟨n, rfl⟩
  rw [meromorphicOrderAt_functionalFactor, hnum, hden, zero_sub, neg_neg]

/-- `functionalFactor` is analytic at `s` if and only if `s` is not a positive odd integer
`2 * n + 1`. -/
theorem analyticAt_functionalFactor_iff {s : ℂ} :
    AnalyticAt ℂ functionalFactor s ↔ ∀ n : ℕ, s ≠ 2 * (n : ℂ) + 1 := by
  constructor
  · intro ha n h
    subst h
    have hord := meromorphicOrderAt_functionalFactor_two_mul_nat_add_one n
    rw [ha.meromorphicOrderAt_eq] at hord
    cases h : analyticOrderAt functionalFactor (2 * (n : ℂ) + 1) with
    | top =>
      simp only [h, ENat.map_top] at hord
      exact absurd hord WithTop.top_ne_coe
    | coe k =>
      simp only [h, ENat.map_natCast] at hord
      have hk : (k : ℤ) = -1 := WithTop.coe_inj.mp hord
      omega
  · intro hs
    have h1s : ∀ n : ℕ, (1 - s) / 2 ≠ -(n : ℂ) := fun n hn ↦ by
      apply hs n
      linear_combination -2 * hn
    have hG1 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma ((1 - z) / 2)) s :=
      AnalyticAt.comp (g := Complex.Gamma) (f := fun z : ℂ ↦ (1 - z) / 2)
        (Complex.analyticAt_Gamma h1s) (by fun_prop)
    have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-(1 - z) / 2)) s := by
      fun_prop (disch := exact Or.inl (by simpa using Real.pi_pos))
    have hnum : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) s := by
      have heq : (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) =
          fun z : ℂ ↦ (Real.pi : ℂ) ^ (-(1 - z) / 2) * Complex.Gamma ((1 - z) / 2) := by
        funext z; exact Complex.Gammaℝ_def (1 - z)
      rw [heq]
      exact hpow.mul hG1
    have hden : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gammaℝ z)⁻¹) s :=
      Complex.differentiable_Gammaℝ_inv.analyticAt s
    have heq : functionalFactor =
        fun z : ℂ ↦ Complex.Gammaℝ (1 - z) * (Complex.Gammaℝ z)⁻¹ := by
      funext z; rw [functionalFactor_def, div_eq_mul_inv]
    rw [heq]
    exact hnum.mul hden

/-- `functionalFactor` is analytic on the open domain avoiding `{2 * n + 1 | n : ℕ}`. -/
theorem analyticOnNhd_functionalFactor :
    AnalyticOnNhd ℂ functionalFactor {s : ℂ | ∀ n : ℕ, s ≠ 2 * (n : ℂ) + 1} :=
  fun _ hs ↦ analyticAt_functionalFactor_iff.mpr hs

/-- `functionalFactor` is in meromorphic normal form on every subset of `ℂ`. -/
theorem meromorphicNFOn_functionalFactor {U : Set ℂ} : MeromorphicNFOn functionalFactor U := by
  intro s _
  classical
  by_cases hs : ∀ n : ℕ, s ≠ 2 * (n : ℂ) + 1
  · exact (analyticAt_functionalFactor_iff.mpr hs).meromorphicNFAt
  · push Not at hs
    rcases hs with ⟨n, rfl⟩
    have hden_ne : (Complex.Gammaℝ (2 * (n : ℂ) + 1))⁻¹ ≠ 0 := by
      refine inv_ne_zero ?_
      rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
      rintro ⟨m, hm⟩
      have hre := congrArg Complex.re hm
      simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, sub_zero, one_re,
        neg_re, natCast_im, mul_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    have hden : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gammaℝ z)⁻¹) (2 * (n : ℂ) + 1) :=
      Complex.differentiable_Gammaℝ_inv.analyticAt _
    have heq : functionalFactor =
        (fun z : ℂ ↦ (Complex.Gammaℝ z)⁻¹) * (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) := by
      funext z; simp only [functionalFactor_def, Pi.mul_apply, div_eq_mul_inv, mul_comm]
    rw [heq, meromorphicNFAt_mul_iff_right hden hden_ne]
    exact meromorphicNFAt_Gammaℝ_one_sub (2 * (n : ℂ) + 1)

/-- `functionalFactor` is differentiable at `s` if and only if `s` is not a positive odd integer
`2 * n + 1`. -/
theorem differentiableAt_functionalFactor_iff {s : ℂ} :
    DifferentiableAt ℂ functionalFactor s ↔ ∀ n : ℕ, s ≠ 2 * (n : ℂ) + 1 := by
  constructor
  · intro hd n hn
    subst hn
    have hG_ne : Complex.Gammaℝ (2 * (n : ℂ) + 1) ≠ 0 := by
      rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
      rintro ⟨m, hm⟩
      have hre := congrArg Complex.re hm
      simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, sub_zero, one_re,
        neg_re, natCast_im, mul_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    have hG_diff : DifferentiableAt ℂ Complex.Gammaℝ (2 * (n : ℂ) + 1) := by
      have hinv := (Complex.differentiable_Gammaℝ_inv (2 * (n : ℂ) + 1)).inv (inv_ne_zero hG_ne)
      rwa [show (fun z : ℂ ↦ (Complex.Gammaℝ z)⁻¹)⁻¹ = Complex.Gammaℝ from
        funext fun z ↦ inv_inv _] at hinv
    have hGR_one_sub : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℝ (1 - z))
        (2 * (n : ℂ) + 1) := by
      have heq : (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) =ᶠ[𝓝 (2 * (n : ℂ) + 1)]
          fun z : ℂ ↦ functionalFactor z * Complex.Gammaℝ z := by
        have hcont : ContinuousAt Complex.Gammaℝ (2 * (n : ℂ) + 1) := hG_diff.continuousAt
        filter_upwards [hcont.eventually_ne hG_ne] with z hz
        rw [functionalFactor_def, div_mul_cancel₀ _ hz]
      exact (hd.mul hG_diff).congr_of_eventuallyEq heq
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hGamma_comp : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((1 - z) / 2))
        (2 * (n : ℂ) + 1) := by
      have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ ((1 - z) / 2))
          (2 * (n : ℂ) + 1) :=
        (((differentiableAt_const 1).sub differentiableAt_id).div_const 2).const_cpow
          (Or.inl hpi)
      have heq : (fun z : ℂ ↦ Complex.Gamma ((1 - z) / 2)) =
          fun z : ℂ ↦ Complex.Gammaℝ (1 - z) * (Real.pi : ℂ) ^ ((1 - z) / 2) := by
        funext z
        rw [Complex.Gammaℝ_def, mul_right_comm, ← Complex.cpow_add _ _ hpi,
          show -(1 - z) / 2 + (1 - z) / 2 = 0 by ring, Complex.cpow_zero, one_mul]
      rw [heq]
      exact hGR_one_sub.mul hpow
    have hGamma_neg : DifferentiableAt ℂ Complex.Gamma (-(n : ℂ)) := by
      have haff : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - 2 * w) (-(n : ℂ)) :=
        (differentiableAt_const 1).sub ((differentiableAt_const 2).mul differentiableAt_id)
      have hval : (1 : ℂ) - 2 * -(n : ℂ) = 2 * (n : ℂ) + 1 := by ring
      have hcomp := (hval ▸ hGamma_comp).comp (-(n : ℂ)) haff
      convert hcomp using 1
      funext w
      congr 1
      ring
    exact Complex.not_differentiableAt_Gamma_neg_nat n hGamma_neg
  · intro hs
    exact (analyticAt_functionalFactor_iff.mpr hs).differentiableAt

/-- `functionalFactor` is holomorphic on the open half-plane `{s : ℂ | s.re < 1}`. -/
theorem differentiableOn_functionalFactor_re_lt_one :
    DifferentiableOn ℂ functionalFactor {s : ℂ | s.re < 1} := fun s hs ↦ by
  refine (analyticAt_functionalFactor_iff.mpr fun n hn ↦ ?_).differentiableAt.differentiableWithinAt
  have hre := congrArg Complex.re hn
  simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, zero_mul, sub_zero, one_re] at hre
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith [show s.re < 1 from hs]

/-- Functional equation of `riemannZeta`: for every `s ≠ 0` avoiding `{2 * n + 1 | n : ℕ}`,
`ζ(s) = X(s) * ζ(1 - s)`. -/
theorem riemannZeta_eq_functionalFactor_mul {s : ℂ} (hs0 : s ≠ 0)
    (hs : ∀ n : ℕ, s ≠ 2 * (n : ℂ) + 1) :
    riemannZeta s = functionalFactor s * riemannZeta (1 - s) := by
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr (hs 0 |>.symm |> fun h ↦ by simpa using h)
  have hG1s : Complex.Gammaℝ (1 - s) ≠ 0 := by
    rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hs n (by linear_combination -hn)
  rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero h1s0,
    completedRiemannZeta_one_sub, functionalFactor_def,
    div_mul_div_cancel₀' hG1s]

/-- Functional equation of `riemannZeta` on the open half-plane `Re(s) < 1` (`s ≠ 0`). -/
theorem riemannZeta_eq_functionalFactor_mul_of_re_lt_one {s : ℂ} (hs0 : s ≠ 0) (hs : s.re < 1) :
    riemannZeta s = functionalFactor s * riemannZeta (1 - s) := by
  refine riemannZeta_eq_functionalFactor_mul hs0 fun n hn ↦ ?_
  have hre := congrArg Complex.re hn
  simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, zero_mul, sub_zero, one_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Reflected functional equation: for `s ≠ 1` avoiding `{-2 * n | n : ℕ}`,
`ζ(1 - s) = X(1 - s) * ζ(s)`. -/
theorem riemannZeta_one_sub_eq_functionalFactor_one_sub_mul {s : ℂ} (hs1 : s ≠ 1)
    (hs : ∀ n : ℕ, s ≠ -(2 * (n : ℂ))) :
    riemannZeta (1 - s) = functionalFactor (1 - s) * riemannZeta s := by
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s_odd : ∀ n : ℕ, 1 - s ≠ 2 * (n : ℂ) + 1 := fun n hn ↦
    hs n (by linear_combination -hn)
  simpa only [sub_sub_cancel] using riemannZeta_eq_functionalFactor_mul h1s0 h1s_odd

/-- Ratio characterization `X(s) = ζ(s) / ζ(1 - s)` away from `0`, `{2 * n + 1 | n : ℕ}`, and
zeros of `ζ(1 - s)`. -/
theorem functionalFactor_eq_div_riemannZeta {s : ℂ} (hs0 : s ≠ 0)
    (hs : ∀ n : ℕ, s ≠ 2 * (n : ℂ) + 1) (hζ : riemannZeta (1 - s) ≠ 0) :
    functionalFactor s = riemannZeta s / riemannZeta (1 - s) := by
  rw [riemannZeta_eq_functionalFactor_mul hs0 hs, mul_div_cancel_right₀ _ hζ]

/-- Reflected ratio characterization `X(1 - s) = ζ(1 - s) / ζ(s)` away from `1`,
`{-2 * n | n : ℕ}`, and zeros of `ζ(s)`. -/
theorem functionalFactor_one_sub_eq_div_riemannZeta {s : ℂ} (hs1 : s ≠ 1)
    (hs : ∀ n : ℕ, s ≠ -(2 * (n : ℂ))) (hζ : riemannZeta s ≠ 0) :
    functionalFactor (1 - s) = riemannZeta (1 - s) / riemannZeta s := by
  rw [riemannZeta_one_sub_eq_functionalFactor_one_sub_mul hs1 hs, mul_div_cancel_right₀ _ hζ]

/-- Critical-strip reflection equivalence for zeros of `riemannZeta`. -/
theorem riemannZeta_eq_zero_iff_one_sub_of_criticalStrip {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    riemannZeta s = 0 ↔ riemannZeta (1 - s) = 0 := by
  have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hX_ne : functionalFactor s ≠ 0 := by
    rw [functionalFactor_ne_zero_iff]
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · have hre := congrArg Complex.re hn
      simp only [neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, sub_zero,
        natCast_im, mul_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · have hre := congrArg Complex.re hn
      simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, zero_mul, sub_zero, one_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [riemannZeta_eq_functionalFactor_mul_of_re_lt_one hs_ne0 hs1, mul_eq_zero,
    or_iff_right hX_ne]

/-! ### 3. Concrete non-vacuity evaluations and hypothesis-sharpness witnesses -/

/-- Concrete evaluation at `s = 2`: `X(2) = -2 * π ^ 2`. -/
theorem functionalFactor_two : functionalFactor 2 = -2 * (Real.pi : ℂ) ^ 2 := by
  rw [functionalFactor_def, show (1 : ℂ) - 2 = -1 by ring, Complex.Gammaℝ_def,
    Complex.Gammaℝ_def, show (2 : ℂ) / 2 = 1 by ring, Complex.Gamma_one, mul_one,
    show -(-1 : ℂ) / 2 = 1 / 2 by ring, show -(2 : ℂ) / 2 = -1 by ring,
    Complex.cpow_neg_one]
  have hpi12 : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.sqrt Real.pi := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]
  have hG : Complex.Gamma (-1 / 2 : ℂ) = -2 * Real.sqrt Real.pi := by
    have h12 := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, Complex.Gamma_one_half_eq, hpi12] at h12
    linear_combination 2 * h12
  rw [show (-1 : ℂ) / 2 = (-1 / 2 : ℂ) by ring, hG, hpi12]
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  calc (Real.sqrt Real.pi : ℂ) * (-2 * Real.sqrt Real.pi) / (Real.pi : ℂ)⁻¹
      = (-2 * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ))) * (Real.pi : ℂ) := by
        rw [div_inv_eq_mul]; ring
    _ = -2 * (Real.pi : ℂ) ^ 2 := by rw [hsq]; ring

/-- Concrete evaluation at `s = -1`: `X(-1) = -(2 * π ^ 2)⁻¹`. -/
theorem functionalFactor_neg_one :
    functionalFactor (-1) = -(2 * (Real.pi : ℂ) ^ 2)⁻¹ := by
  have h : (-1 : ℂ) = 1 - 2 := by ring
  rw [h, functionalFactor_one_sub, functionalFactor_two, neg_mul, inv_neg]

/-- Sharpness witness for `s ≠ 0` in `riemannZeta_eq_functionalFactor_mul`: at `s = 0`,
`ζ(0) = -1 / 2 ≠ 0` while `X(0) * ζ(1) = 0`. -/
theorem riemannZeta_zero_ne_functionalFactor_zero_mul :
    riemannZeta 0 ≠ functionalFactor 0 * riemannZeta (1 - 0) := by
  rw [riemannZeta_zero, functionalFactor_zero, zero_mul]
  norm_num

/-- Sharpness witness for `∀ n, s ≠ 2 * n + 1` in `riemannZeta_eq_functionalFactor_mul`: at
`s = 3`, `ζ(3) ≠ 0` while `X(3) * ζ(-2) = 0`. -/
theorem riemannZeta_three_ne_functionalFactor_three_mul :
    riemannZeta 3 ≠ functionalFactor 3 * riemannZeta (1 - 3) := by
  have hζ3 : riemannZeta 3 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hζm2 : riemannZeta (1 - 3) = 0 := by
    simpa [show (1 : ℂ) - 3 = -2 * ((0 : ℕ) + 1) by ring] using
      riemannZeta_neg_two_mul_nat_add_one 0
  rw [hζm2, mul_zero]
  exact hζ3

/-! ### 4. Quantitative Stirling asymptotics on horizontal strips -/

private lemma abs_arg_add_mul_I_le_three_pi_div_four {σ t : ℝ} (ht : 0 < t) (hσ : |σ| ≤ t) :
    |((σ : ℂ) + (t : ℂ) * I).arg| ≤ Real.pi - Real.pi / 4 := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have him : 0 < s.im := by simpa [s] using ht
  have harg_eq : s.arg = Real.arccos (s.re / ‖s‖) := Complex.arg_of_im_pos him
  have harg_nn : 0 ≤ s.arg := harg_eq ▸ Real.arccos_nonneg _
  have hcos : Real.cos (3 * Real.pi / 4) ≤ s.re / ‖s‖ := by
    have hre : s.re = σ := by simp [s]
    have hnorm : ‖s‖ = Real.sqrt (σ ^ 2 + t ^ 2) := by
      simpa [s] using Complex.norm_add_mul_I σ t
    rw [hre, hnorm, show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsqrt_pos : 0 < Real.sqrt (σ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : σ ^ 2 ≤ ((Real.sqrt 2 / 2) * Real.sqrt (σ ^ 2 + t ^ 2)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      have hst : σ ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs σ, abs_le.mp hσ]
      linarith
    have hneg := (abs_le_of_sq_le_sq' hsq (by positivity)).1
    rw [le_div_iff₀ hsqrt_pos]
    linarith
  have harg_le : s.arg ≤ 3 * Real.pi / 4 := by
    rw [harg_eq]
    exact (Real.arccos_le_arccos hcos).trans_eq
      (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos]))
  rw [abs_of_nonneg harg_nn]
  linarith

private lemma log_add_mul_I_eq {σ t : ℝ} (ht : 0 < t) :
    Complex.log ((σ : ℂ) + (t : ℂ) * I) =
      (Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I + Complex.log (1 - (σ / t : ℂ) * I) := by
  set w : ℂ := 1 - (σ / t : ℂ) * I
  have hfac : (σ : ℂ) + (t : ℂ) * I = ((t : ℂ) * I) * w := by
    dsimp [w]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have h1 : (t : ℂ) * I * ((σ / t : ℂ) * I) = -(σ : ℂ) := by
      calc (t : ℂ) * I * ((σ / t : ℂ) * I)
          = ((t : ℂ) * ((σ : ℂ) / (t : ℂ))) * (I * I) := by ring
        _ = -(σ : ℂ) := by rw [Complex.I_mul_I, mul_div_cancel₀ _ ht0]; ring
    calc (σ : ℂ) + (t : ℂ) * I = (t : ℂ) * I - (-(σ : ℂ)) := by ring
      _ = (t : ℂ) * I - (t : ℂ) * I * ((σ / t : ℂ) * I) := by rw [h1]
      _ = ((t : ℂ) * I) * w := by dsimp [w]; ring
  have hti0 : (t : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') I_ne_zero
  have hw_re : 0 < w.re := by simp [w]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hti_im : 0 < ((t : ℂ) * I).im := by simpa using ht
  have hti_arg : ((t : ℂ) * I).arg = Real.pi / 2 := by
    rw [Complex.arg_of_im_pos hti_im]; simp
  have hw_arg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
  have hsum_arg : ((t : ℂ) * I).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h := abs_lt.mp hw_arg
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hlog_ti : Complex.log ((t : ℂ) * I) = (Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I := by
    have hexp : Complex.exp ((Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I) = (t : ℂ) * I := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht,
        show (Real.pi / 2 : ℂ) * I = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; rfl,
        Complex.exp_ofReal_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have him1 : -Real.pi < ((Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I).im := by
      simp; linarith [Real.pi_pos]
    have him2 : ((Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I).im ≤ Real.pi := by
      simp; linarith [Real.pi_pos]
    rw [← hexp, Complex.log_exp him1 him2]
  rw [hfac, Complex.log_mul hti0 hw0 hsum_arg, hlog_ti]

private lemma functionalFactor_one_sub_exact_exp {σ t : ℝ} (ht : 0 < t) :
    functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) =
      Complex.exp (TauCeti.logGamma ((σ : ℂ) + (t : ℂ) * I) -
          ((σ : ℂ) + (t : ℂ) * I) * (Real.log (2 * Real.pi) : ℂ) -
          I * (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2) *
        (1 + Complex.exp (I * (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_ne : ∀ n : ℕ, s ≠ -(2 * (n : ℂ) + 1) := fun n h ↦ by
    have him := congrArg Complex.im h
    simp [s] at him
    linarith
  have hslit : s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa [s] using ht.ne'))
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) = Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero h2pi_ne,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h2pi_pos.le, mul_comm]
  have hcos : (2 : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2) =
      Complex.exp (-I * (Real.pi : ℂ) * s / 2) * (1 + Complex.exp (I * (Real.pi : ℂ) * s)) := by
    rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero]
    symm
    rw [mul_add, mul_one, ← Complex.exp_add, add_comm]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [functionalFactor_one_sub_eq hs_ne, ← TauCeti.exp_logGamma hslit, hcpow]
  calc 2 * Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) *
        Complex.exp (TauCeti.logGamma s) * Complex.cos ((Real.pi : ℂ) * s / 2)
      = Complex.exp (TauCeti.logGamma s) * Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) *
          ((2 : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2)) := by ring
    _ = Complex.exp (TauCeti.logGamma s - s * (Real.log (2 * Real.pi) : ℂ) -
            I * (Real.pi : ℂ) * s / 2) * (1 + Complex.exp (I * (Real.pi : ℂ) * s)) := by
          rw [hcos, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; ring

private noncomputable def leadingXOneSub (σ t : ℝ) : ℂ :=
  Complex.exp (-I * (Real.pi : ℂ) / 4) * (((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ) *
    Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))

private lemma leadingXOneSub_eq_exp {σ t : ℝ} (ht : 0 < t) :
    leadingXOneSub σ t =
      Complex.exp (((σ - 1 / 2 : ℝ) : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ) +
        I * ((t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ) - (Real.pi : ℂ) / 4)) := by
  have hpow : (((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ) =
      Complex.exp (((σ - 1 / 2 : ℝ) : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ)) := by
    rw [Real.rpow_def_of_pos (by positivity), Complex.ofReal_exp, Complex.ofReal_mul]
    congr 1; ring
  dsimp [leadingXOneSub]
  rw [hpow, mul_comm (Complex.exp (-I * (Real.pi : ℂ) / 4)) _, mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

private lemma norm_leadingXOneSub {σ t : ℝ} (ht : 0 < t) :
    ‖leadingXOneSub σ t‖ = (t / (2 * Real.pi)) ^ (σ - 1 / 2) := by
  dsimp [leadingXOneSub]
  have h1 : ‖Complex.exp (-I * (Real.pi : ℂ) / 4)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have h3 : ‖(((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ)‖ =
      (t / (2 * Real.pi)) ^ (σ - 1 / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rw [norm_mul, norm_mul, h1, h2, h3, mul_one, one_mul]

private lemma leadingXOneSub_ne_zero {σ t : ℝ} (ht : 0 < t) : leadingXOneSub σ t ≠ 0 := by
  rw [leadingXOneSub_eq_exp ht]
  exact Complex.exp_ne_zero _

private lemma norm_logGamma_phase_sub_le {B σ t : ℝ} (hσ : |σ| ≤ B) (ht2 : 2 ≤ t)
    (h2B : 2 * B ≤ t) :
    ‖(TauCeti.logGamma ((σ : ℂ) + (t : ℂ) * I) -
        ((σ : ℂ) + (t : ℂ) * I) * (Real.log (2 * Real.pi) : ℂ) -
        I * (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2) -
      (((σ - 1 / 2 : ℝ) : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ) +
        I * ((t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ) -
          (Real.pi : ℂ) / 4))‖ ≤
      (1 / (12 * Real.sin (Real.pi / 4 / 2) ^ 2) + (B + 2) * B ^ 2 + B * (B + 1 / 2)) / t := by
  have hB : 0 ≤ B := (abs_nonneg σ).trans hσ
  have ht_pos : 0 < t := by linarith
  have hsin_sq_pos : 0 < Real.sin (Real.pi / 4 / 2) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  set K : ℝ := 1 / (12 * Real.sin (Real.pi / 4 / 2) ^ 2)
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := fun h ↦ ht_pos.ne' (by simpa [s] using congrArg Complex.im h)
  have hs_norm : t ≤ ‖s‖ := by simpa [s, abs_of_pos ht_pos] using Complex.abs_im_le_norm s
  have hs_arg : |s.arg| ≤ Real.pi - Real.pi / 4 :=
    abs_arg_add_mul_I_le_three_pi_div_four ht_pos (by linarith)
  have hstir : ‖TauCeti.logGamma s - ((s - 1 / 2) * Complex.log s - s +
      (Real.log (2 * Real.pi) / 2 : ℝ))‖ ≤ K / t := by
    rw [← TauCeti.stirlingRemainder_def]
    refine (TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le (by positivity) hs_arg hs0).le.trans ?_
    dsimp [K]
    rw [div_div (1 : ℝ)]
    have h12 : 0 < 12 * Real.sin (Real.pi / 4 / 2) ^ 2 := mul_pos (by norm_num) hsin_sq_pos
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos h12 ht_pos)
      (mul_le_mul_of_nonneg_left hs_norm h12.le)
  set u : ℂ := -(σ / t : ℂ) * I
  have hunorm_eq : ‖u‖ = |σ| / t := by
    rw [show u = ((-(σ / t) : ℝ) : ℂ) * I by push_cast; simp [u],
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_pos ht_pos]
  have hunorm_le : ‖u‖ ≤ B / t := hunorm_eq ▸ div_le_div_of_nonneg_right hσ ht_pos.le
  have hu_norm : ‖u‖ ≤ 1 / 2 := hunorm_eq ▸ (div_le_iff₀ ht_pos).mpr (by linarith)
  have hu_lt : ‖u‖ < 1 := lt_of_le_of_lt hu_norm (by norm_num)
  have hlog_u : ‖Complex.log (1 + u) - u‖ ≤ B ^ 2 / t ^ 2 := by
    have h1 := Complex.norm_log_one_add_sub_self_le hu_lt
    have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)
    calc ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := h1
      _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖u‖ ^ 2 := by ring
      _ ≤ (B / t) ^ 2 := by gcongr
      _ = B ^ 2 / t ^ 2 := by rw [div_pow]
  have hlog_s : Complex.log s =
      (Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I + u + (Complex.log (1 + u) - u) := by
    have hl := log_add_mul_I_eq ht_pos (σ := σ)
    rw [show (1 : ℂ) - (σ / t : ℂ) * I = 1 + u by dsimp [u]; ring] at hl
    rw [hl]; ring
  have hlog_div1 : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
    Real.log_div ht_pos.ne' (by positivity)
  have hlog_div2 : Real.log (t / (2 * Real.pi * Real.exp 1)) =
      Real.log t - Real.log (2 * Real.pi) - 1 := by
    rw [Real.log_div ht_pos.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have htu : (t : ℂ) * I * u = (σ : ℂ) := by
    dsimp [u]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    calc (t : ℂ) * I * (-(σ / t : ℂ) * I)
        = -((t : ℂ) * ((σ : ℂ) / (t : ℂ))) * (I * I) := by ring
      _ = (σ : ℂ) := by rw [Complex.I_mul_I, mul_div_cancel₀ _ ht0]; ring
  have hΔ_eq : (TauCeti.logGamma s - s * (Real.log (2 * Real.pi) : ℂ) -
        I * (Real.pi : ℂ) * s / 2) -
      (((σ - 1 / 2 : ℝ) : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ) +
        I * ((t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ) -
          (Real.pi : ℂ) / 4)) =
      (TauCeti.logGamma s - ((s - 1 / 2) * Complex.log s - s +
        (Real.log (2 * Real.pi) / 2 : ℝ))) +
      (s - 1 / 2) * (Complex.log (1 + u) - u) + (((σ : ℂ) - 1 / 2) * u) := by
    dsimp only [s]
    rw [hlog_div1, hlog_div2, hlog_s]
    push_cast
    linear_combination htu
  have hσ_half_le : |σ - 1 / 2| ≤ B + 1 / 2 := by
    have := abs_le.mp hσ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hp2 : ‖(s - 1 / 2) * (Complex.log (1 + u) - u)‖ ≤ (B + 2) * B ^ 2 / t := by
    have hs_half_norm : ‖s - 1 / 2‖ ≤ (B + 2) * t := by
      have h1 : ‖s - 1 / 2‖ ≤ |σ - 1 / 2| + t := by
        calc ‖s - 1 / 2‖
            = ‖(((σ - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
              congr 1; dsimp [s]; push_cast; ring
          _ ≤ ‖((σ - 1 / 2 : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = |σ - 1 / 2| + t := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos ht_pos]
      nlinarith
    rw [norm_mul]
    calc ‖s - 1 / 2‖ * ‖Complex.log (1 + u) - u‖
        ≤ ((B + 2) * t) * (B ^ 2 / t ^ 2) :=
          mul_le_mul hs_half_norm hlog_u (norm_nonneg _) (by positivity)
      _ = (B + 2) * B ^ 2 / t := by field_simp [ht_pos.ne']
  have hp3 : ‖((σ : ℂ) - 1 / 2) * u‖ ≤ B * (B + 1 / 2) / t := by
    rw [norm_mul, show ((σ : ℂ) - 1 / 2) = ((σ - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    calc |σ - 1 / 2| * ‖u‖ ≤ (B + 1 / 2) * (B / t) :=
          mul_le_mul hσ_half_le hunorm_le (norm_nonneg _) (by positivity)
      _ = B * (B + 1 / 2) / t := by ring
  change ‖(TauCeti.logGamma s - s * (Real.log (2 * Real.pi) : ℂ) - I * (Real.pi : ℂ) * s / 2) -
    (((σ - 1 / 2 : ℝ) : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ) +
      I * ((t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ) - (Real.pi : ℂ) / 4))‖ ≤ _
  rw [hΔ_eq]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hstir hp2)) hp3)).trans_eq ?_
  dsimp [K]; ring

private lemma exists_norm_functionalFactor_one_sub_div_sub_one_tail {B : ℝ} (hB : 0 ≤ B) :
    ∃ t₀ ≥ 2, ∃ C > 0, ∀ σ : ℝ, |σ| ≤ B → ∀ t : ℝ, t₀ ≤ t →
      ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t - 1‖ ≤ C / t := by
  set t₀ : ℝ := max 2 (2 * B)
  have ht₀_ge2 : 2 ≤ t₀ := le_max_left 2 (2 * B)
  have hsin_sq_pos : 0 < Real.sin (Real.pi / 4 / 2) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  set C₁ : ℝ := 1 / (12 * Real.sin (Real.pi / 4 / 2) ^ 2) + (B + 2) * B ^ 2 + B * (B + 1 / 2)
  have hC₁_pos : 0 < C₁ := by positivity
  set t₁ : ℝ := max t₀ C₁
  have ht₁_ge2 : 2 ≤ t₁ := ht₀_ge2.trans (le_max_left t₀ C₁)
  set C : ℝ := 2 * C₁ + Real.exp 1
  refine ⟨t₁, ht₁_ge2, C, by positivity, fun σ hσ t ht ↦ ?_⟩
  have ht_ge_t₀ : t₀ ≤ t := (le_max_left t₀ C₁).trans ht
  have ht_ge_C₁ : C₁ ≤ t := (le_max_right t₀ C₁).trans ht
  have ht_ge2 : 2 ≤ t := ht₀_ge2.trans ht_ge_t₀
  have ht_pos : 0 < t := by linarith
  have h2B_le : 2 * B ≤ t := (le_max_right 2 (2 * B)).trans ht_ge_t₀
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set A : ℂ := TauCeti.logGamma s - s * (Real.log (2 * Real.pi) : ℂ) - I * (Real.pi : ℂ) * s / 2
  set M : ℂ := ((σ - 1 / 2 : ℝ) : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ) +
    I * ((t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ) - (Real.pi : ℂ) / 4)
  set Δ : ℂ := A - M
  have hΔ_norm : ‖Δ‖ ≤ C₁ / t := norm_logGamma_phase_sub_le hσ ht_ge2 h2B_le
  have hΔ_le_one : ‖Δ‖ ≤ 1 := hΔ_norm.trans ((div_le_one ht_pos).mpr ht_ge_C₁)
  have hratio : functionalFactor (1 - s) / leadingXOneSub σ t - 1 =
      (Complex.exp Δ - 1) + Complex.exp Δ * Complex.exp (I * (Real.pi : ℂ) * s) := by
    rw [functionalFactor_one_sub_exact_exp ht_pos, leadingXOneSub_eq_exp ht_pos]
    change Complex.exp A * (1 + Complex.exp (I * (Real.pi : ℂ) * s)) / Complex.exp M - 1 = _
    have hAM : Complex.exp A / Complex.exp M = Complex.exp Δ := by
      rw [← Complex.exp_sub]
    rw [mul_div_right_comm, hAM]
    ring
  have hcos_err : ‖Complex.exp (I * (Real.pi : ℂ) * s)‖ ≤ 1 / t := by
    have hre : (I * (Real.pi : ℂ) * s).re = -Real.pi * t := by
      simp [s, Complex.mul_re]
    rw [Complex.norm_exp, hre, show -Real.pi * t = -(Real.pi * t) by ring, Real.exp_neg,
      ← one_div]
    have hpi_t : t ≤ Real.exp (Real.pi * t) := by
      have h1 : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := by
        simpa [add_comm] using Real.add_one_le_exp (Real.pi * t)
      nlinarith [Real.two_le_pi]
    exact one_div_le_one_div_of_le ht_pos hpi_t
  have hexp_Δ : ‖Complex.exp Δ‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm Δ).trans hΔ_le_one)
  rw [hratio]
  calc ‖(Complex.exp Δ - 1) + Complex.exp Δ * Complex.exp (I * (Real.pi : ℂ) * s)‖
      ≤ ‖Complex.exp Δ - 1‖ + ‖Complex.exp Δ‖ * ‖Complex.exp (I * (Real.pi : ℂ) * s)‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    _ ≤ 2 * ‖Δ‖ + Real.exp 1 * (1 / t) :=
        add_le_add (Complex.norm_exp_sub_one_le hΔ_le_one)
          (mul_le_mul hexp_Δ hcos_err (norm_nonneg _) (Real.exp_pos 1).le)
    _ ≤ 2 * (C₁ / t) + Real.exp 1 * (1 / t) := by gcongr
    _ = C / t := by dsimp [C]; ring

private lemma continuousOn_functionalFactor_one_sub_pair (a b t₁ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ functionalFactor (1 - ((p.1 : ℂ) + (p.2 : ℂ) * I)))
      (Set.Icc a b ×ˢ Set.Icc 1 t₁) := by
  intro p hp
  have hp2 : 1 ≤ p.2 := hp.2.1
  have hana : AnalyticAt ℂ functionalFactor (1 - ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
    refine analyticAt_functionalFactor_iff.mpr fun n hn ↦ ?_
    have him := congrArg Complex.im hn
    simp at him
    linarith
  have hmap : Continuous fun r : ℝ × ℝ ↦ (1 : ℂ) - ((r.1 : ℂ) + (r.2 : ℂ) * I) := by
    fun_prop
  exact (hana.continuousAt.comp (f := fun r : ℝ × ℝ ↦ (1 : ℂ) - ((r.1 : ℂ) + (r.2 : ℂ) * I))
    hmap.continuousAt).continuousWithinAt

/-- Quantitative Stirling asymptotic for `X(1 - (σ + it))` in the upper half-plane (ratio form):
uniformly for `σ ∈ [a, b]` and `t ≥ 1`,
`‖X(1 - (σ + it)) / (e^(-iπ/4) * (t / (2π))^(σ - 1/2) * exp(it log(t / (2π e)))) - 1‖ ≤ C / t`. -/
theorem exists_norm_functionalFactor_one_sub_div_sub_one_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
      ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) /
          (Complex.exp (-I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ) *
            Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) - 1‖ ≤
        C / t := by
  rcases lt_or_ge b a with hlt | hle
  · exact ⟨1, one_pos, fun _ hσ _ _ ↦ absurd (hσ.1.trans hσ.2) (not_le.mpr hlt)⟩
  set B : ℝ := max |a| |b|
  obtain ⟨t₁, ht₁, C₁, hC₁, htail⟩ :=
    exists_norm_functionalFactor_one_sub_div_sub_one_tail (abs_nonneg a |>.trans (le_max_left _ _))
  have ht₁_ge1 : 1 ≤ t₁ := by linarith
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 1 t₁
  have hK_ne : K.Nonempty := ⟨(a, 1), ⟨le_rfl, hle⟩, ⟨le_rfl, ht₁_ge1⟩⟩
  let q : ℝ × ℝ → ℂ := fun p ↦
    functionalFactor (1 - ((p.1 : ℂ) + (p.2 : ℂ) * I)) / leadingXOneSub p.1 p.2 - 1
  have hq_cont : ContinuousOn q K := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.div (continuousOn_functionalFactor_one_sub_pair a b t₁) ?_
      (fun p hp ↦ leadingXOneSub_ne_zero (by linarith [hp.2.1]))
    have hnum1 : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.exp (-I * (Real.pi : ℂ) / 4)) K :=
      continuousOn_const
    have hnum2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ (((p.2 / (2 * Real.pi)) ^ (p.1 - 1 / 2) : ℝ) : ℂ)) K := by
      refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
      exact ContinuousOn.rpow (continuousOn_snd.div_const _)
        (continuousOn_fst.sub continuousOn_const)
        (fun p hp ↦ Or.inl (by positivity [show 0 < p.2 by linarith [hp.2.1]]))
    have hnum3 : ContinuousOn (fun p : ℝ × ℝ ↦
        Complex.exp (I * (p.2 : ℂ) * (Real.log (p.2 / (2 * Real.pi * Real.exp 1)) : ℂ))) K := by
      refine Complex.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
      refine (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp continuousOn_snd
        (mapsTo_univ _ _))).mul ?_
      refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
      exact ContinuousOn.log (continuousOn_snd.div_const _)
        (fun p hp ↦ by positivity [show 0 < p.2 by linarith [hp.2.1]])
    exact (hnum1.mul hnum2).mul hnum3
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hq_cont
  set C : ℝ := max C₁ (max M₀ 0 * t₁)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC_pos, fun σ hσ t ht ↦ ?_⟩
  change ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t - 1‖ ≤ C / t
  rcases le_total t₁ t with ht_hi | ht_lo
  · have hσB : |σ| ≤ B := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hσ.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hσ.2]⟩
    exact (htail σ hσB t ht_hi).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hpK : (σ, t) ∈ K := ⟨hσ, ⟨ht, ht_lo⟩⟩
    have hbd : ‖q (σ, t)‖ ≤ max M₀ 0 := (hM₀ (σ, t) hpK).trans (le_max_left _ _)
    have ht_pos : 0 < t := by linarith
    calc ‖q (σ, t)‖ ≤ max M₀ 0 := hbd
      _ ≤ max M₀ 0 * (t₁ / t) :=
          le_mul_of_one_le_right (le_max_right _ _) ((one_le_div ht_pos).mpr ht_lo)
      _ = max M₀ 0 * t₁ / t := by ring
      _ ≤ C / t := div_le_div_of_nonneg_right (le_max_right _ _) ht_pos.le

/-- Multiplicative `(1 + E(s))` Stirling asymptotic for `X(1 - (σ + it))` on bounded horizontal
strips `σ ∈ [a, b]`, `t ≥ 1`. -/
theorem exists_functionalFactor_one_sub_asymp (a b : ℝ) :
    ∃ C > 0, ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t → ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
        functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) =
          Complex.exp (-I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ) *
            Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
            (1 + E ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_functionalFactor_one_sub_div_sub_one_le a b
  refine ⟨C, hC, fun s ↦ functionalFactor (1 - s) / leadingXOneSub s.re s.im - 1, ?_, ?_⟩
  · intro σ hσ t ht
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    dsimp only
    rw [hre, him]
    exact h σ hσ t ht
  · intro σ hσ t ht
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    have hL : leadingXOneSub σ t ≠ 0 := leadingXOneSub_ne_zero (by linarith)
    dsimp only
    rw [hre, him]
    change functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) =
      leadingXOneSub σ t * (1 + (functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) /
        leadingXOneSub σ t - 1))
    field_simp [hL]
    ring

/-- Quantitative norm-difference Stirling bound for `X(1 - (σ + it))` on bounded horizontal strips
`σ ∈ [a, b]`, `t ≥ 1`, with error bounded by `C * t ^ (σ - 3 / 2)`. -/
theorem exists_norm_functionalFactor_one_sub_sub_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
      ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) -
          Complex.exp (-I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ) *
            Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))‖ ≤
        C * t ^ (σ - 3 / 2) := by
  obtain ⟨C₀, hC₀, hratio⟩ := exists_norm_functionalFactor_one_sub_div_sub_one_le a b
  set C : ℝ := C₀ * (2 * Real.pi) ^ (1 / 2 - a)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨C, by positivity, fun σ hσ t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hL : leadingXOneSub σ t ≠ 0 := leadingXOneSub_ne_zero ht_pos
  have hdiff : functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) - leadingXOneSub σ t =
      (functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t - 1) *
        leadingXOneSub σ t := by
    field_simp [hL]
  change ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) - leadingXOneSub σ t‖ ≤ _
  rw [hdiff, norm_mul, norm_leadingXOneSub ht_pos]
  have hpow_split : (t / (2 * Real.pi)) ^ (σ - 1 / 2) =
      t ^ (σ - 1 / 2) * (2 * Real.pi) ^ (1 / 2 - σ) := by
    rw [Real.div_rpow ht_pos.le h2pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg h2pi_pos.le]
    congr 2; ring
  have h2pi_le : (2 * Real.pi) ^ (1 / 2 - σ) ≤ (2 * Real.pi) ^ (1 / 2 - a) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith [hσ.1])
  have ht_pow : t ^ (σ - 1 / 2) / t = t ^ (σ - 3 / 2) := by
    nth_rewrite 2 [← Real.rpow_one t]
    rw [← Real.rpow_sub ht_pos]
    congr 1; ring
  calc ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t - 1‖ *
        (t / (2 * Real.pi)) ^ (σ - 1 / 2)
      ≤ (C₀ / t) * (t ^ (σ - 1 / 2) * (2 * Real.pi) ^ (1 / 2 - σ)) := by
        rw [← hpow_split]
        exact mul_le_mul_of_nonneg_right (hratio σ hσ t ht)
          (Real.rpow_nonneg (by positivity) _)
    _ = C₀ * (2 * Real.pi) ^ (1 / 2 - σ) * (t ^ (σ - 1 / 2) / t) := by ring
    _ ≤ C * t ^ (σ - 3 / 2) := by
        rw [ht_pow]
        dsimp [C]
        gcongr

private lemma conj_leadingXOneSub (σ t : ℝ) :
    conj (leadingXOneSub σ t) =
      Complex.exp (I * (Real.pi : ℂ) / 4) * (((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ) *
        Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) := by
  dsimp [leadingXOneSub]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_neg, Complex.conj_I,
    Complex.conj_ofNat]
  congr 2
  congr 1
  ring

/-- Lower-half-plane conjugate Stirling asymptotic for `X(1 - (σ - it))` (ratio form) on bounded
horizontal strips `σ ∈ [a, b]`, `t ≥ 1`. -/
theorem exists_norm_functionalFactor_one_sub_conj_div_sub_one_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
      ‖functionalFactor (1 - ((σ : ℂ) - (t : ℂ) * I)) /
          (Complex.exp (I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ) *
            Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) - 1‖ ≤
        C / t := by
  obtain ⟨C, hC, h⟩ := exists_norm_functionalFactor_one_sub_div_sub_one_le a b
  refine ⟨C, hC, fun σ hσ t ht ↦ ?_⟩
  have hconj_s : (1 : ℂ) - ((σ : ℂ) - (t : ℂ) * I) = conj (1 - ((σ : ℂ) + (t : ℂ) * I)) := by
    apply Complex.ext <;> simp
  rw [hconj_s, functionalFactor_conj, ← conj_leadingXOneSub]
  rw [show conj (functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I))) / conj (leadingXOneSub σ t) - 1 =
      conj (functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t - 1) by
    simp only [map_sub, map_div₀, map_one]]
  rw [Complex.norm_conj]
  exact h σ hσ t ht

/-- Lower-half-plane conjugate multiplicative `(1 + E(s))` Stirling asymptotic for
`X(1 - (σ - it))` on bounded horizontal strips `σ ∈ [a, b]`, `t ≥ 1`. -/
theorem exists_functionalFactor_one_sub_conj_asymp (a b : ℝ) :
    ∃ C > 0, ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t → ‖E ((σ : ℂ) - (t : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
        functionalFactor (1 - ((σ : ℂ) - (t : ℂ) * I)) =
          Complex.exp (I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ) *
            Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
            (1 + E ((σ : ℂ) - (t : ℂ) * I)) := by
  obtain ⟨C, hC, E₀, hE₀, hfac⟩ := exists_functionalFactor_one_sub_asymp a b
  refine ⟨C, hC, fun s ↦ conj (E₀ (conj s)), ?_, ?_⟩
  · intro σ hσ t ht
    have hc : conj ((σ : ℂ) - (t : ℂ) * I) = (σ : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp
    dsimp only
    rw [Complex.norm_conj, hc]
    exact hE₀ σ hσ t ht
  · intro σ hσ t ht
    have hconj_s : (1 : ℂ) - ((σ : ℂ) - (t : ℂ) * I) = conj (1 - ((σ : ℂ) + (t : ℂ) * I)) := by
      apply Complex.ext <;> simp
    have hc : conj ((σ : ℂ) - (t : ℂ) * I) = (σ : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp
    dsimp only
    rw [hconj_s, functionalFactor_conj, hfac σ hσ t ht, hc]
    change conj (leadingXOneSub σ t * (1 + E₀ ((σ : ℂ) + (t : ℂ) * I))) = _
    rw [map_mul, map_add, map_one, conj_leadingXOneSub]

/-- Lower-half-plane conjugate norm-difference Stirling bound for `X(1 - (σ - it))` on bounded
horizontal strips `σ ∈ [a, b]`, `t ≥ 1`. -/
theorem exists_norm_functionalFactor_one_sub_conj_sub_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
      ‖functionalFactor (1 - ((σ : ℂ) - (t : ℂ) * I)) -
          Complex.exp (I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (σ - 1 / 2) : ℝ) : ℂ) *
            Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))‖ ≤
        C * t ^ (σ - 3 / 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_functionalFactor_one_sub_sub_le a b
  refine ⟨C, hC, fun σ hσ t ht ↦ ?_⟩
  have hconj_s : (1 : ℂ) - ((σ : ℂ) - (t : ℂ) * I) = conj (1 - ((σ : ℂ) + (t : ℂ) * I)) := by
    apply Complex.ext <;> simp
  rw [hconj_s, functionalFactor_conj, ← conj_leadingXOneSub, ← map_sub, Complex.norm_conj]
  exact h σ hσ t ht

/-- Quantitative Stirling asymptotic for `X(conj (σ + it))` in the upper half-plane (ratio form):
uniformly for `σ ∈ [a, b]` and `t ≥ 1`,
`‖X(conj (σ + it)) / (e^(-iπ/4) * (t / (2π))^(1/2 - σ) * exp(it log(t / (2π e)))) - 1‖ ≤ C / t`. -/
theorem exists_norm_functionalFactor_conj_div_sub_one_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
      ‖functionalFactor (conj ((σ : ℂ) + (t : ℂ) * I)) /
          (Complex.exp (-I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
            Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) - 1‖ ≤
        C / t := by
  obtain ⟨C, hC, h⟩ := exists_norm_functionalFactor_one_sub_div_sub_one_le (1 - b) (1 - a)
  refine ⟨C, hC, fun σ hσ t ht ↦ ?_⟩
  have h1σ : 1 - σ ∈ Set.Icc (1 - b) (1 - a) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have harg : conj ((σ : ℂ) + (t : ℂ) * I) = 1 - (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I) := by
    apply Complex.ext <;> simp [sub_eq_add_neg]
  have hexp : (1 - σ) - 1 / 2 = 1 / 2 - σ := by ring
  rw [harg, ← hexp]
  exact h (1 - σ) h1σ t ht

/-- Multiplicative `(1 + E'(s))` Stirling asymptotic for `X(conj (σ + it))` on bounded horizontal
strips `σ ∈ [a, b]`, `t ≥ 1`. -/
theorem exists_functionalFactor_conj_asymp (a b : ℝ) :
    ∃ C > 0, ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t → ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
        functionalFactor (conj ((σ : ℂ) + (t : ℂ) * I)) =
          Complex.exp (-I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
            Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
            (1 + E ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, hC, E₀, hE₀, hfac⟩ := exists_functionalFactor_one_sub_asymp (1 - b) (1 - a)
  refine ⟨C, hC, fun s ↦ E₀ (1 - conj s), ?_, ?_⟩
  · intro σ hσ t ht
    have h1σ : 1 - σ ∈ Set.Icc (1 - b) (1 - a) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hc : 1 - conj ((σ : ℂ) + (t : ℂ) * I) = ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp
    dsimp only
    rw [hc]
    exact hE₀ (1 - σ) h1σ t ht
  · intro σ hσ t ht
    have h1σ : 1 - σ ∈ Set.Icc (1 - b) (1 - a) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have harg : conj ((σ : ℂ) + (t : ℂ) * I) = 1 - (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    have hc : 1 - conj ((σ : ℂ) + (t : ℂ) * I) = ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp
    have hexp : (1 - σ) - 1 / 2 = 1 / 2 - σ := by ring
    dsimp only
    rw [hc, harg, ← hexp]
    exact hfac (1 - σ) h1σ t ht

/-- Quantitative norm-difference Stirling bound for `X(conj (σ + it))` on bounded horizontal
strips `σ ∈ [a, b]`, `t ≥ 1`, with error bounded by `C * t ^ (-1 / 2 - σ)`. -/
theorem exists_norm_functionalFactor_conj_sub_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
      ‖functionalFactor (conj ((σ : ℂ) + (t : ℂ) * I)) -
          Complex.exp (-I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
            Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))‖ ≤
        C * t ^ (-1 / 2 - σ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_functionalFactor_one_sub_sub_le (1 - b) (1 - a)
  refine ⟨C, hC, fun σ hσ t ht ↦ ?_⟩
  have h1σ : 1 - σ ∈ Set.Icc (1 - b) (1 - a) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have harg : conj ((σ : ℂ) + (t : ℂ) * I) = 1 - (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I) := by
    apply Complex.ext <;> simp
  have hexp1 : (1 - σ) - 1 / 2 = 1 / 2 - σ := by ring
  have hexp2 : (1 - σ) - 3 / 2 = -1 / 2 - σ := by ring
  rw [harg, ← hexp1, ← hexp2]
  exact h (1 - σ) h1σ t ht

/-- Upper-half-plane Stirling asymptotic for `X(σ + it)` (ratio form) on bounded horizontal strips
`σ ∈ [a, b]`, `t ≥ 1`. -/
theorem exists_norm_functionalFactor_div_sub_one_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
      ‖functionalFactor ((σ : ℂ) + (t : ℂ) * I) /
          (Complex.exp (I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
            Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) - 1‖ ≤
        C / t := by
  obtain ⟨C, hC, h⟩ := exists_norm_functionalFactor_one_sub_conj_div_sub_one_le (1 - b) (1 - a)
  refine ⟨C, hC, fun σ hσ t ht ↦ ?_⟩
  have h1σ : 1 - σ ∈ Set.Icc (1 - b) (1 - a) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have harg : (σ : ℂ) + (t : ℂ) * I = 1 - (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I) := by
    apply Complex.ext <;> simp
  have hexp : (1 - σ) - 1 / 2 = 1 / 2 - σ := by ring
  rw [harg, ← hexp]
  exact h (1 - σ) h1σ t ht

/-- Upper-half-plane multiplicative `(1 + E(s))` Stirling asymptotic for `X(σ + it)` on bounded
horizontal strips `σ ∈ [a, b]`, `t ≥ 1`. -/
theorem exists_functionalFactor_asymp (a b : ℝ) :
    ∃ C > 0, ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t → ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
        functionalFactor ((σ : ℂ) + (t : ℂ) * I) =
          Complex.exp (I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
            Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
            (1 + E ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, hC, E₀, hE₀, hfac⟩ := exists_functionalFactor_conj_asymp a b
  refine ⟨C, hC, fun s ↦ conj (E₀ s), ?_, ?_⟩
  · intro σ hσ t ht
    rw [Complex.norm_conj]
    exact hE₀ σ hσ t ht
  · intro σ hσ t ht
    have heq : functionalFactor ((σ : ℂ) + (t : ℂ) * I) =
        conj (functionalFactor (conj ((σ : ℂ) + (t : ℂ) * I))) := by
      rw [functionalFactor_conj, Complex.conj_conj]
    have hexp : (1 : ℝ) / 2 - σ = (1 - σ) - 1 / 2 := by ring
    rw [heq, hfac σ hσ t ht, hexp]
    change conj (leadingXOneSub (1 - σ) t * (1 + E₀ ((σ : ℂ) + (t : ℂ) * I))) = _
    rw [map_mul, map_add, map_one, conj_leadingXOneSub]

/-- Upper-half-plane norm-difference Stirling bound for `X(σ + it)` on bounded horizontal strips
`σ ∈ [a, b]`, `t ≥ 1`. -/
theorem exists_norm_functionalFactor_sub_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
      ‖functionalFactor ((σ : ℂ) + (t : ℂ) * I) -
          Complex.exp (I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
            Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))‖ ≤
        C * t ^ (-1 / 2 - σ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_functionalFactor_conj_sub_le a b
  refine ⟨C, hC, fun σ hσ t ht ↦ ?_⟩
  have hconj_eq : functionalFactor ((σ : ℂ) + (t : ℂ) * I) =
      conj (functionalFactor (conj ((σ : ℂ) + (t : ℂ) * I))) := by
    rw [functionalFactor_conj, Complex.conj_conj]
  have hconj_lead :
      Complex.exp (I * (Real.pi : ℂ) / 4) *
          (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
          Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) =
        conj (Complex.exp (-I * (Real.pi : ℂ) / 4) *
          (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
          Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) := by
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_neg, Complex.conj_I,
      Complex.conj_ofNat]
    congr 2
    congr 1
    ring
  rw [hconj_eq, hconj_lead, ← map_sub, Complex.norm_conj]
  exact h σ hσ t ht

/-! ### 5. Vertical-strip magnitude bounds on `σ ∈ [a, b]`, `1 ≤ |t|` -/

private lemma exists_norm_functionalFactor_one_sub_bounds_pos (a b : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ t →
      c₁ * t ^ (σ - 1 / 2) ≤ ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I))‖ ∧
      ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I))‖ ≤ c₂ * t ^ (σ - 1 / 2) := by
  rcases lt_or_ge b a with hlt | hle
  · exact ⟨1, 1, one_pos, one_pos, fun _ hσ _ _ ↦ absurd (hσ.1.trans hσ.2) (not_le.mpr hlt)⟩
  obtain ⟨C, hC, hratio⟩ := exists_norm_functionalFactor_one_sub_div_sub_one_le a b
  set t₁ : ℝ := max 1 (2 * C)
  have ht₁_ge1 : 1 ≤ t₁ := le_max_left 1 (2 * C)
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 1 t₁
  have hK_ne : K.Nonempty := ⟨(a, 1), ⟨le_rfl, hle⟩, ⟨le_rfl, ht₁_ge1⟩⟩
  let q : ℝ × ℝ → ℝ := fun p ↦
    ‖functionalFactor (1 - ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ / p.2 ^ (p.1 - 1 / 2)
  have hq_cont : ContinuousOn q K := by
    refine ContinuousOn.div (ContinuousOn.norm (continuousOn_functionalFactor_one_sub_pair a b t₁))
      (ContinuousOn.rpow continuousOn_snd (continuousOn_fst.sub continuousOn_const)
        (fun p hp ↦ Or.inl (by linarith [hp.2.1])))
      (fun p hp ↦ (Real.rpow_pos_of_pos (by linarith [hp.2.1]) _).ne')
  have hq_pos : ∀ p ∈ K, 0 < q p := fun p hp ↦ by
    have hp2 : 0 < p.2 := by linarith [hp.2.1]
    have hX_ne : functionalFactor (1 - ((p.1 : ℂ) + (p.2 : ℂ) * I)) ≠ 0 := by
      rw [functionalFactor_ne_zero_iff]
      refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩ <;>
        · have him := congrArg Complex.im hn
          simp at him
          linarith
    exact div_pos (norm_pos_iff.mpr hX_ne) (Real.rpow_pos_of_pos hp2 _)
  obtain ⟨p_min, hp_minK, hp_min⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK_ne hq_cont
  obtain ⟨p_max, hp_maxK, hp_max⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hq_cont
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set d₁ : ℝ := (1 / 2 : ℝ) * (2 * Real.pi) ^ (1 / 2 - b)
  set d₂ : ℝ := (3 / 2 : ℝ) * (2 * Real.pi) ^ (1 / 2 - a)
  refine ⟨min (q p_min) d₁, max (q p_max) d₂,
    lt_min (hq_pos p_min hp_minK) (by positivity),
    lt_max_of_lt_left (hq_pos p_max hp_maxK), fun σ hσ t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hpow_pos : 0 < t ^ (σ - 1 / 2) := Real.rpow_pos_of_pos ht_pos _
  rcases le_total t t₁ with ht_lo | ht_hi
  · have hlo : q p_min ≤ q (σ, t) := hp_min ⟨hσ, ht, ht_lo⟩
    have hhi : q (σ, t) ≤ q p_max := hp_max ⟨hσ, ht, ht_lo⟩
    dsimp [q] at hlo hhi
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hpow_pos.le).trans
        ((le_div_iff₀ hpow_pos).mp hlo),
      ((div_le_iff₀ hpow_pos).mp hhi).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_pos.le)⟩
  · have h2C : 2 * C ≤ t := (le_max_right 1 (2 * C)).trans ht_hi
    have hCdiv : C / t ≤ 1 / 2 := (div_le_div_iff₀ ht_pos two_pos).mpr (by linarith)
    have hratio_bd : ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) /
        leadingXOneSub σ t - 1‖ ≤ 1 / 2 := (hratio σ hσ t ht).trans hCdiv
    have hnorm_lo : 1 / 2 ≤ ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) /
        leadingXOneSub σ t‖ := by
      have htri := norm_sub_norm_le (1 : ℂ)
        (functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t)
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hnorm_hi : ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) /
        leadingXOneSub σ t‖ ≤ 3 / 2 := by
      have htri := norm_add_le
        (functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t - 1) 1
      simp only [sub_add_cancel, norm_one] at htri
      linarith
    have hL : leadingXOneSub σ t ≠ 0 := leadingXOneSub_ne_zero ht_pos
    have hmul_eq : ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I))‖ =
        ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t‖ *
          (t / (2 * Real.pi)) ^ (σ - 1 / 2) := by
      rw [← norm_leadingXOneSub ht_pos, ← norm_mul, div_mul_cancel₀ _ hL]
    have hpow_split : (t / (2 * Real.pi)) ^ (σ - 1 / 2) =
        (2 * Real.pi) ^ (1 / 2 - σ) * t ^ (σ - 1 / 2) := by
      rw [Real.div_rpow ht_pos.le h2pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg h2pi_pos.le]
      ring_nf
    have h2pi_lo : (2 * Real.pi) ^ (1 / 2 - b) ≤ (2 * Real.pi) ^ (1 / 2 - σ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith [hσ.2])
    have h2pi_hi : (2 * Real.pi) ^ (1 / 2 - σ) ≤ (2 * Real.pi) ^ (1 / 2 - a) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith [hσ.1])
    rw [hmul_eq, hpow_split]
    constructor
    · calc min (q p_min) d₁ * t ^ (σ - 1 / 2)
          ≤ d₁ * t ^ (σ - 1 / 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) hpow_pos.le
        _ = (1 / 2 : ℝ) * (2 * Real.pi) ^ (1 / 2 - b) * t ^ (σ - 1 / 2) := rfl
        _ ≤ ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t‖ *
              ((2 * Real.pi) ^ (1 / 2 - σ) * t ^ (σ - 1 / 2)) := by
            rw [mul_assoc]
            exact mul_le_mul hnorm_lo (mul_le_mul_of_nonneg_right h2pi_lo hpow_pos.le)
              (by positivity) (by positivity)
    · calc ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I)) / leadingXOneSub σ t‖ *
              ((2 * Real.pi) ^ (1 / 2 - σ) * t ^ (σ - 1 / 2))
          ≤ (3 / 2 : ℝ) * ((2 * Real.pi) ^ (1 / 2 - a) * t ^ (σ - 1 / 2)) :=
            mul_le_mul hnorm_hi (mul_le_mul_of_nonneg_right h2pi_hi hpow_pos.le)
              (by positivity) (by norm_num)
        _ = d₂ * t ^ (σ - 1 / 2) := by dsimp [d₂]; ring
        _ ≤ max (q p_max) d₂ * t ^ (σ - 1 / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_pos.le

/-- Uniform two-sided vertical-strip bounds for `‖X(1 - (σ + it))‖` on `σ ∈ [a, b]` and
`1 ≤ |t|`. -/
theorem exists_norm_functionalFactor_one_sub_bounds (a b : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      c₁ * |t| ^ (σ - 1 / 2) ≤ ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I))‖ ∧
      ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I))‖ ≤ c₂ * |t| ^ (σ - 1 / 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_norm_functionalFactor_one_sub_bounds_pos a b
  refine ⟨c₁, c₂, hc₁, hc₂, fun σ hσ t ht ↦ ?_⟩
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢
    exact h σ hσ t ht
  · have hconj : 1 - ((σ : ℂ) + (t : ℂ) * I) =
        conj (1 - ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
      apply Complex.ext <;> simp
    rw [hconj, functionalFactor_conj, Complex.norm_conj]
    rw [abs_of_nonpos ht0] at ht ⊢
    exact h σ hσ (-t) ht

/-- Uniform vertical-strip upper bound `‖X(1 - (σ + it))‖ ≤ C * |t| ^ (σ - 1 / 2)` on
`σ ∈ [a, b]` and `1 ≤ |t|`. -/
theorem exists_norm_functionalFactor_one_sub_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I))‖ ≤ C * |t| ^ (σ - 1 / 2) := by
  obtain ⟨_, c₂, _, hc₂, h⟩ := exists_norm_functionalFactor_one_sub_bounds a b
  exact ⟨c₂, hc₂, fun σ hσ t ht ↦ (h σ hσ t ht).2⟩

/-- Uniform two-sided vertical-strip bounds for `‖X(σ + it)‖` on `σ ∈ [a, b]` and
`1 ≤ |t|`. -/
theorem exists_norm_functionalFactor_bounds (a b : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      c₁ * |t| ^ (1 / 2 - σ) ≤ ‖functionalFactor ((σ : ℂ) + (t : ℂ) * I)‖ ∧
      ‖functionalFactor ((σ : ℂ) + (t : ℂ) * I)‖ ≤ c₂ * |t| ^ (1 / 2 - σ) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_norm_functionalFactor_one_sub_bounds (1 - b) (1 - a)
  refine ⟨c₁, c₂, hc₁, hc₂, fun σ hσ t ht ↦ ?_⟩
  have h1σ : 1 - σ ∈ Set.Icc (1 - b) (1 - a) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have harg : (σ : ℂ) + (t : ℂ) * I =
      1 - (((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  have hexp : (1 - σ) - 1 / 2 = 1 / 2 - σ := by ring
  rw [harg, ← hexp, ← abs_neg t]
  exact h (1 - σ) h1σ (-t) (by simpa [abs_neg] using ht)

/-- Uniform vertical-strip upper bound `‖X(σ + it)‖ ≤ C * |t| ^ (1 / 2 - σ)` on
`σ ∈ [a, b]` and `1 ≤ |t|`. -/
theorem exists_norm_functionalFactor_le (a b : ℝ) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖functionalFactor ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (1 / 2 - σ) := by
  obtain ⟨_, c₂, _, hc₂, h⟩ := exists_norm_functionalFactor_bounds a b
  exact ⟨c₂, hc₂, fun σ hσ t ht ↦ (h σ hσ t ht).2⟩

/-- Uniform critical-strip bound `‖X(1 - (σ + it))‖ ≤ C * |t| ^ (1 / 2)` for `σ ∈ [0, 1]` and
`1 ≤ |t|`. -/
theorem exists_norm_functionalFactor_one_sub_criticalStrip_le :
    ∃ C > 0, ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, 1 ≤ |t| →
      ‖functionalFactor (1 - ((σ : ℂ) + (t : ℂ) * I))‖ ≤ C * |t| ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_functionalFactor_one_sub_le 0 1
  refine ⟨C, hC, fun σ hσ t ht ↦ (h σ hσ t ht).trans ?_⟩
  gcongr
  linarith [hσ.2]

end RiemannZeta
