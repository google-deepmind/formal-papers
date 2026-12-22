module

public import PaperLib.NumberTheory.ClassNumberOne.OrderClassification
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

import PaperLib.NumberTheory.ClassFieldHecke.SingularModuli
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact Class-Number-One Singular Moduli and Linear Hilbert Class Polynomials

This module evaluates under standard Lean axioms the thirteen singular moduli $j(\tau_{-\Delta})$
attached to the imaginary quadratic orders of Picard number one
($\Delta \in \mathrm{heegnerOrderDiscriminants}$), together with their linear Hilbert class
polynomials:

1. **Exact singular-modulus table and finite set**:
   defines `WeierstrassCurve.heegnerOrderJValue: ℕ → ℤ` mapping
   `{3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163}` to their classical singular moduli and
   `WeierstrassCurve.rationalCMJInvariants: Finset ℚ` of cardinality $13$, proving injectivity on
   `heegnerOrderDiscriminants` and exact image equality.
2. **Exact evaluation of the 13 class-number-one singular moduli
**: combines rational integrality of
   degree-one singular moduli (`complexMultiplication_ringClassField_corollaries`) with Weber's
   level-two Siegel cubic `(g_{(0, 1/2)}(\tau)^{12} + 16)^3 = j(\tau)\,g_{(0, 1/2)}(\tau)^{12}` and
   certified enclosures of $e^{\pi\sqrt{\Delta}}$ to prove unconditionally
   `j (principalRoot Δ hΔ) = heegnerOrderJValue Δ` and
   `hilbertClassPolynomial Δ = X - C (heegnerOrderJValue Δ)` for every
   `Δ ∈ heegnerOrderDiscriminants`.

## Main declarations

- `WeierstrassCurve.heegnerOrderJValue`, `WeierstrassCurve.heegnerOrderJValue_def`,
  `WeierstrassCurve.heegnerOrderJValue_of_notMem`, `WeierstrassCurve.injOn_heegnerOrderJValue`,
  `WeierstrassCurve.rationalCMJInvariants`, `WeierstrassCurve.rationalCMJInvariants_def`,
  `WeierstrassCurve.mem_rationalCMJInvariants_iff`, `WeierstrassCurve.card_rationalCMJInvariants`,
  `WeierstrassCurve.image_heegnerOrderJValue`.
- `WeierstrassCurve.j_principalRoot_of_mem_heegnerOrderDiscriminants`,
  `WeierstrassCurve.hilbertClassPolynomial_of_mem_heegnerOrderDiscriminants`,
  `WeierstrassCurve.singularModulus_of_mem_heegnerOrderDiscriminants`.

## References

* Adrian Barquero-Sanchez, Jimmy Calvo-Monge, *The density and distribution of CM elliptic
  curves over $\mathbb{Q}$*, arXiv:2411.13526 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Finset Polynomial
open UpperHalfPlane hiding I
open scoped Real

namespace WeierstrassCurve

open TauCeti

/-! ### 1. Singular-Modulus Table and Rational CM $j$-Invariants -/

/-- Exact integer singular modulus $j(\tau_{-\Delta}) \in \mathbb{Z}$ for each of the thirteen
imaginary quadratic order discriminants $\Delta \in \mathrm{heegnerOrderDiscriminants}$, and $0$
outside `heegnerOrderDiscriminants`. -/
def heegnerOrderJValue (Δ : ℕ) : ℤ :=
  match Δ with
  | 3 => 0 | 4 => 1728 | 7 => -3375 | 8 => 8000 | 11 => -32768 | 12 => 54000 | 16 => 287496
  | 19 => -884736 | 27 => -12288000 | 28 => 16581375 | 43 => -884736000 | 67 => -147197952000
  | 163 => -262537412640768000 | _ => 0

/-- Definitional table for `WeierstrassCurve.heegnerOrderJValue`. -/
theorem heegnerOrderJValue_def (Δ : ℕ) :
    heegnerOrderJValue Δ =
      match Δ with
      | 3 => 0 | 4 => 1728 | 7 => -3375 | 8 => 8000 | 11 => -32768 | 12 => 54000 | 16 => 287496
      | 19 => -884736 | 27 => -12288000 | 28 => 16581375 | 43 => -884736000 | 67 => -147197952000
      | 163 => -262537412640768000 | _ => 0 := by
  rfl

/-- Outside `heegnerOrderDiscriminants`, `heegnerOrderJValue` takes the default value $0$. -/
@[simp, grind =]
theorem heegnerOrderJValue_of_notMem {Δ : ℕ} (h : Δ ∉ heegnerOrderDiscriminants) :
    heegnerOrderJValue Δ = 0 := by
  rw [mem_heegnerOrderDiscriminants] at h
  unfold heegnerOrderJValue
  split <;> omega

/-- The thirteen singular-modulus values on `heegnerOrderDiscriminants` are pairwise distinct. -/
theorem injOn_heegnerOrderJValue :
    Set.InjOn heegnerOrderJValue heegnerOrderDiscriminants := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, mem_heegnerOrderDiscriminants] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [heegnerOrderJValue]

/-- The thirteen rational CM $j$-invariants realized by elliptic curves over $\mathbb{Q}$ with
geometric complex multiplication. -/
def rationalCMJInvariants : Finset ℚ :=
  {-262537412640768000, -147197952000, -884736000, -12288000, -884736, -32768, -3375,
    0, 1728, 8000, 54000, 287496, 16581375}

/-- Definitional formula for `WeierstrassCurve.rationalCMJInvariants`. -/
theorem rationalCMJInvariants_def :
    rationalCMJInvariants =
      {-262537412640768000, -147197952000, -884736000, -12288000, -884736, -32768, -3375,
        0, 1728, 8000, 54000, 287496, 16581375} := by
  rfl

/-- Membership characterization of `WeierstrassCurve.rationalCMJInvariants`. -/
@[simp, grind =]
theorem mem_rationalCMJInvariants_iff {j : ℚ} :
    j ∈ rationalCMJInvariants ↔
      j = -262537412640768000 ∨ j = -147197952000 ∨ j = -884736000 ∨ j = -12288000 ∨
        j = -884736 ∨ j = -32768 ∨ j = -3375 ∨ j = 0 ∨ j = 1728 ∨ j = 8000 ∨
        j = 54000 ∨ j = 287496 ∨ j = 16581375 := by
  simp [rationalCMJInvariants]

/-- `WeierstrassCurve.rationalCMJInvariants` has cardinality $13$. -/
@[simp]
theorem card_rationalCMJInvariants : rationalCMJInvariants.card = 13 := by
  rw [rationalCMJInvariants_def]
  repeat (rw [Finset.card_insert_of_notMem (by norm_num)])
  rw [Finset.card_singleton]

/-- `rationalCMJInvariants` is the exact image of `heegnerOrderDiscriminants` under
`Δ ↦ (heegnerOrderJValue Δ : ℚ)`. -/
theorem image_heegnerOrderJValue :
    heegnerOrderDiscriminants.image (fun Δ ↦ (heegnerOrderJValue Δ : ℚ)) =
      rationalCMJInvariants := by
  ext j
  simp only [Finset.mem_image, mem_heegnerOrderDiscriminants, mem_rationalCMJInvariants_iff]
  constructor
  · rintro ⟨Δ, hΔ, rfl⟩
    rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [heegnerOrderJValue]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨163, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨67, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨43, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨27, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨19, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨11, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨7, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨3, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨4, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨8, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨12, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨16, by simp, by norm_num [heegnerOrderJValue]⟩,
      ⟨28, by simp, by norm_num [heegnerOrderJValue]⟩]

/-! ### 2. Exact Evaluation of the 13 Class-Number-One Singular Moduli -/

section ExactSingularModuli

private lemma bernoulli_pow_ge {u : ℝ} (hu : -1 ≤ u) :
    ∀ n : ℕ, 1 + (n : ℝ) * u ≤ (1 + u) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_pow_ge hu n
    calc 1 + ((n + 1 : ℕ) : ℝ) * u
        ≤ (1 + (n : ℝ) * u) * (1 + u) := by push_cast; nlinarith [sq_nonneg u]
      _ ≤ (1 + u) ^ n * (1 + u) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + u) ^ (n + 1) := (pow_succ _ _).symm

private lemma pow_twenty_four_bounds {u : ℝ} (hu : |u| ≤ 1 / 100) :
    1 + 24 * u ≤ (1 + u) ^ 24 ∧ (1 + u) ^ 24 ≤ 1 + 24 * u + 576 * u ^ 2 := by
  have hu_abs := abs_le.mp hu
  refine ⟨by simpa using bernoulli_pow_ge (by linarith) 24, ?_⟩
  have h1 : (1 + u) ^ 24 ≤ Real.exp (24 * u) := by
    calc (1 + u) ^ 24 ≤ (Real.exp u) ^ 24 :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) 24
      _ = Real.exp (24 * u) := by rw [← Real.exp_natCast_mul]; norm_num
  have hz : |24 * u| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    linarith
  have hexp := Real.exp_bound hz (n := 2) (by norm_num)
  rw [sq_abs] at hexp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one] at hexp
  have h2 := (abs_le.mp hexp).2
  norm_num at h2
  nlinarith [sq_nonneg u]

private lemma tprod_tail_bounds {q : ℝ} (hq : |q| ≤ 1 / 1000) :
    1 - 2 * q ^ 2 ≤ (∏' n : ℕ, (1 - q ^ (n + 1) * (-q))) ∧
      (∏' n : ℕ, (1 - q ^ (n + 1) * (-q))) ≤ 1 + 2 * q ^ 2 := by
  set A := |q|
  have hA1 : A < 1 := by linarith
  have hq2 : q ^ 2 ≤ 1 / 1000000 := by
    have : A ^ 2 ≤ 1 / 1000000 := by nlinarith [abs_nonneg q]
    rwa [sq_abs] at this
  have hsub := norm_tprod_one_sub_pow_mul_sub_one_le (𝕜 := ℝ)
    (by simpa [Real.norm_eq_abs] using hA1) (-q)
  simp only [Real.norm_eq_abs, abs_neg, ← sq, sq_abs] at hsub
  set y := q ^ 2 / (1 - A)
  have hy0 : 0 ≤ y := div_nonneg (sq_nonneg q) (by linarith)
  have hy_lt1 : y < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hexp := Real.exp_bound_div_one_sub_of_interval hy0 hy_lt1
  have hdiv_le : 1 / (1 - y) - 1 ≤ 2 * q ^ 2 := by
    have h1y : 0 < 1 - y := by linarith
    rw [div_sub_one h1y.ne', show (1 : ℝ) - (1 - y) = y by ring, div_le_iff₀ h1y]
    have hy_le : y ≤ (1000 / 999 : ℝ) * q ^ 2 := by
      dsimp only [y]; rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg q]
    nlinarith [sq_nonneg q]
  have habs := abs_le.mp (show |(∏' n : ℕ, (1 - q ^ (n + 1) * (-q))) - 1| ≤ 2 * q ^ 2 by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma tail_pow_twenty_four_bounds {A P : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 1000)
    (hP : 1 - 2 * A ^ 2 ≤ P ∧ P ≤ 1 + 2 * A ^ 2) :
    1 - 48 * A ^ 2 ≤ P ^ 24 ∧ P ^ 24 ≤ 1 + 49 * A ^ 2 := by
  have hA2 : A ^ 2 ≤ 1 / 1000000 := by nlinarith
  have h1 := (pow_twenty_four_bounds (u := -2 * A ^ 2)
    (by rw [abs_of_nonpos (by nlinarith)]; linarith)).1
  have h1' : 1 - 48 * A ^ 2 ≤ (1 - 2 * A ^ 2) ^ 24 := by
    have : 1 + -2 * A ^ 2 = 1 - 2 * A ^ 2 := by ring
    rw [this] at h1; linarith
  have h2 : (1 - 2 * A ^ 2) ^ 24 ≤ P ^ 24 := pow_le_pow_left₀ (by linarith) hP.1 24
  have h3 := (pow_twenty_four_bounds (u := 2 * A ^ 2)
    (by rw [abs_of_nonneg (by positivity)]; linarith)).2
  have h4 : P ^ 24 ≤ (1 + 2 * A ^ 2) ^ 24 := pow_le_pow_left₀ (by linarith) hP.2 24
  have hA4 : 2304 * A ^ 4 ≤ A ^ 2 := by nlinarith [sq_nonneg A]
  ring_nf at h3
  exact ⟨by linarith, by linarith⟩

private lemma exp_two_pi_I_principalRoot {Δ : ℕ} [NeZero Δ]
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    cexp (2 * π * I * (BinaryQuadraticForm.principalRoot Δ hΔ : ℂ)) =
      (((if (-Δ : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
        Real.exp (-(π * √(Δ : ℝ))) : ℝ) : ℂ) := by
  set τ := BinaryQuadraticForm.principalRoot Δ hΔ
  have hτ : (τ : ℂ) = ((τ.re : ℝ) : ℂ) + ((τ.im : ℝ) : ℂ) * I := (τ.re_add_im).symm
  rw [hτ, BinaryQuadraticForm.re_principalRoot, BinaryQuadraticForm.im_principalRoot]
  have hexp_arg : 2 * (π : ℂ) * I *
      (((-(((-Δ : ℤ) % 2 : ℤ) : ℝ) / 2 : ℝ) : ℂ) + ((√(Δ : ℝ) / 2 : ℝ) : ℂ) * I) =
      -(((-Δ : ℤ) % 2 : ℤ) : ℂ) * ((π : ℂ) * I) + ((-(π * √(Δ : ℝ)) : ℝ) : ℂ) := by
    push_cast
    linear_combination (π : ℂ) * (√(Δ : ℝ) : ℂ) * Complex.I_sq
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
  rcases Int.emod_two_eq_zero_or_one (-Δ : ℤ) with h2 | h2
  · simp [h2]
  · simp [h2, Complex.exp_neg_pi_mul_I]

private lemma weber_formula_principalRoot {Δ : ℕ} [NeZero Δ]
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) {m : ℤ}
    (hj : ModularForm.j (BinaryQuadraticForm.principalRoot Δ hΔ) = (m : ℂ))
    (hA : Real.exp (-(π * √(Δ : ℝ))) ≤ 1 / 1000) {q P x : ℝ}
    (hq_def : q = (if (-Δ : ℤ) % 2 = 0 then 1 else -1) * Real.exp (-(π * √(Δ : ℝ))))
    (hP_def : P = ∏' n : ℕ, (1 - q ^ (n + 1) * (-q)))
    (hx_def : x = 4096 * q * (1 + q) ^ 24 * P ^ 24) :
    (m : ℝ) = 4096 / x + 768 + 48 * x + x ^ 2 := by
  set τ := BinaryQuadraticForm.principalRoot Δ hΔ
  set A := Real.exp (-(π * √(Δ : ℝ)))
  have hA_pos : 0 < A := Real.exp_pos _
  have hq_abs : |q| = A := by
    rw [hq_def, abs_mul, abs_of_pos hA_pos]
    split_ifs <;> simp
  have hq_norm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, hq_abs]; linarith
  have hm_prod : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) := multipliable_one_add_pow hq_norm
  have htprod_C : (∏' n : ℕ, (1 + (q : ℂ) ^ (n + 1))) =
      ((∏' n : ℕ, (1 + q ^ (n + 1)) : ℝ) : ℂ) := by
    simpa [Function.comp_def] using
      (hm_prod.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  have hshift : (∏' n : ℕ, (1 + q ^ (n + 1))) = (1 + q) * P := by
    have h1 := tprod_one_sub_pow_mul_eq (𝕜 := ℝ) hq_norm (-1)
    simpa [hP_def, sub_eq_add_neg] using h1
  have hsiegel : ModularForm.siegelFunction ![0, 1 / 2] τ ^ 12 = (x : ℂ) := by
    rw [ModularForm.siegelFunction_zero_half_pow_twelve τ.im_pos,
      exp_two_pi_I_principalRoot hΔ, ← hq_def, htprod_C, hshift, hx_def]
    push_cast
    rw [mul_pow, ← mul_assoc]
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hq_abs; linarith
  have h1q_pos : 0 < 1 + q := by have := neg_abs_le q; linarith
  have hP_pos : 0 < P := by
    rw [hP_def]
    have hPb := (tprod_tail_bounds (hq_abs.trans_le hA)).1
    have hq2 : q ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by nlinarith [sq_abs q]
    linarith
  have hx_ne : x ≠ 0 := by
    rw [hx_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq_ne)
      (pow_ne_zero 24 h1q_pos.ne')) (pow_ne_zero 24 hP_pos.ne')
  have hcub := ModularForm.siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three τ
  rw [hsiegel, hj] at hcub
  have hreal : (x + 16) ^ 3 = (m : ℝ) * x := by exact_mod_cast hcub
  field_simp [hx_ne]
  linear_combination -hreal

private lemma exp_one_twenty_bounds :
    (27182818284590452353 / 10 ^ 19 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (27182818284590452354 / 10 ^ 19 : ℝ) := by
  have h := abs_sub_le_iff.mp Real.exp_one_near_20
  constructor <;> linarith [h.1, h.2]

private lemma exp_pi_mul_sqrt_bounds {Δ k M : ℕ}
    {s_lo s_hi c_lo c_hi E_lo E_hi S_lo S_hi R_lo R_hi : ℝ}
    (hM : 0 < M) (hs_lo0 : 0 ≤ s_lo) (hs_hi0 : 0 ≤ s_hi)
    (hs_lo : s_lo ^ 2 ≤ Δ) (hs_hi : (Δ : ℝ) ≤ s_hi ^ 2)
    (hc_lo0 : 0 ≤ c_lo) (hc_hi1 : c_hi ≤ 1)
    (hpi_lo : (k : ℝ) + c_lo ≤ 3.14159265358979323846 * s_lo)
    (hpi_hi : 3.14159265358979323847 * s_hi ≤ (k : ℝ) + c_hi)
    (hE_lo : E_lo ≤ (27182818284590452353 / 10 ^ 19 : ℝ) ^ k)
    (hE_hi : (27182818284590452354 / 10 ^ 19 : ℝ) ^ k ≤ E_hi)
    (hS_lo0 : 0 ≤ S_lo)
    (hS_lo : S_lo ≤ ∑ i ∈ Finset.range M, c_lo ^ i / i.factorial)
    (hS_hi : (∑ i ∈ Finset.range M, c_hi ^ i / i.factorial) +
      c_hi ^ M * (M + 1) / (M.factorial * M) ≤ S_hi)
    (hR_lo : R_lo ≤ E_lo * S_lo) (hR_hi : E_hi * S_hi ≤ R_hi) :
    R_lo ≤ Real.exp (π * √(Δ : ℝ)) ∧ Real.exp (π * √(Δ : ℝ)) ≤ R_hi := by
  have hsq_lo : s_lo ≤ √(Δ : ℝ) := by simpa [Real.sqrt_sq hs_lo0] using Real.sqrt_le_sqrt hs_lo
  have hsq_hi : √(Δ : ℝ) ≤ s_hi := by simpa [Real.sqrt_sq hs_hi0] using Real.sqrt_le_sqrt hs_hi
  have hx_lo : (k : ℝ) + c_lo ≤ π * √(Δ : ℝ) :=
    hpi_lo.trans (mul_le_mul Real.pi_gt_d20.le hsq_lo hs_lo0 Real.pi_pos.le)
  have hx_hi : π * √(Δ : ℝ) ≤ (k : ℝ) + c_hi :=
    (mul_le_mul Real.pi_lt_d20.le hsq_hi (Real.sqrt_nonneg _) (by norm_num)).trans hpi_hi
  have hc_hi0 : 0 ≤ c_hi := by linarith
  obtain ⟨he_lo, he_hi⟩ := exp_one_twenty_bounds
  have hEk_lo : E_lo ≤ Real.exp k := by
    calc E_lo ≤ (27182818284590452353 / 10 ^ 19 : ℝ) ^ k := hE_lo
      _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) he_lo k
      _ = Real.exp k := by rw [← Real.exp_natCast_mul, mul_one]
  have hEk_hi : Real.exp k ≤ E_hi := by
    calc Real.exp k = (Real.exp 1) ^ k := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ (27182818284590452354 / 10 ^ 19 : ℝ) ^ k :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he_hi k
      _ ≤ E_hi := hE_hi
  have hEc_lo : S_lo ≤ Real.exp c_lo := hS_lo.trans (Real.sum_le_exp_of_nonneg hc_lo0 M)
  have hEc_hi : Real.exp c_hi ≤ S_hi := (Real.exp_bound' hc_hi0 hc_hi1 hM).trans hS_hi
  refine ⟨?_, ?_⟩
  · calc R_lo ≤ E_lo * S_lo := hR_lo
      _ ≤ Real.exp k * Real.exp c_lo := mul_le_mul hEk_lo hEc_lo hS_lo0 (Real.exp_pos _).le
      _ = Real.exp ((k : ℝ) + c_lo) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (π * √(Δ : ℝ)) := Real.exp_le_exp.mpr hx_lo
  · calc Real.exp (π * √(Δ : ℝ)) ≤ Real.exp ((k : ℝ) + c_hi) := Real.exp_le_exp.mpr hx_hi
      _ = Real.exp k * Real.exp c_hi := Real.exp_add _ _
      _ ≤ E_hi * S_hi :=
          mul_le_mul hEk_hi hEc_hi (Real.exp_pos _).le ((Real.exp_pos _).le.trans hEk_hi)
      _ ≤ R_hi := hR_hi

private lemma j_even_enclosure {R A x m P : ℝ}
    (hR_pos : 0 < R) (hRA : A = R⁻¹) (hA : A ≤ 1 / 1000)
    (hP : 1 - 2 * A ^ 2 ≤ P ∧ P ≤ 1 + 2 * A ^ 2)
    (hx_eq : x = 4096 * A * ((1 + A) ^ 24 * P ^ 24))
    (hm_eq : m = 4096 / x + 768 + 48 * x + x ^ 2) :
    (R - 24 - 627 * A) + 768 + 48 * (4096 * A) + (4096 * A) ^ 2 ≤ m ∧
      m ≤ (R - 24 + 650 * A) + 768 + 48 * (4096 * A * (1 + 25 * A)) +
        (4096 * A * (1 + 25 * A)) ^ 2 := by
  have hA_pos : 0 < A := by rw [hRA]; positivity
  have hA2 : A ^ 2 ≤ 1 / 1000000 := by nlinarith
  have hmul : R * A = 1 := by rw [hRA, mul_inv_cancel₀ hR_pos.ne']
  have hR1000 : 1000 ≤ R := by
    have := mul_le_mul_of_nonneg_left hA hR_pos.le
    rw [hmul] at this; linarith
  obtain ⟨hU_lo, hU_hi⟩ := pow_twenty_four_bounds (u := A)
    (by rw [abs_of_pos hA_pos]; linarith)
  obtain ⟨hV_lo, hV_hi⟩ := tail_pow_twenty_four_bounds hA_pos.le hA hP
  generalize (1 + A) ^ 24 = U at hU_lo hU_hi hx_eq
  generalize P ^ 24 = V at hV_lo hV_hi hx_eq
  generalize hd : U * V = d at hx_eq
  have hD_lo : 1 + 24 * A - 50 * A ^ 2 ≤ d := by
    have h1 : (1 + 24 * A) * (1 - 48 * A ^ 2) ≤ d :=
      hd ▸ mul_le_mul hU_lo hV_lo (by linarith) (by linarith)
    nlinarith
  have hD_hi : d ≤ 1 + 24 * A + 627 * A ^ 2 := by
    have h1 : d ≤ (1 + 24 * A + 576 * A ^ 2) * (1 + 49 * A ^ 2) :=
      hd ▸ mul_le_mul hU_hi hV_hi (by linarith) (by positivity)
    nlinarith
  have hd_ge1 : 1 ≤ d := by nlinarith
  have hd_pos : 0 < d := by linarith
  have hx_lo : 4096 * A ≤ x := by rw [hx_eq]; nlinarith
  have hx_hi : x ≤ 4096 * A * (1 + 25 * A) := by rw [hx_eq]; nlinarith
  have h4096_eq : 4096 / x = R / d := by rw [hx_eq, hRA]; field_simp [hR_pos.ne', hd_pos.ne']
  have hinv_lo : R - 24 - 627 * A ≤ 4096 / x := by
    rw [h4096_eq, le_div_iff₀ hd_pos]
    have h1 : (R - 24 - 627 * A) * d ≤ (R - 24 - 627 * A) * (1 + 24 * A + 627 * A ^ 2) :=
      mul_le_mul_of_nonneg_left hD_hi (by linarith)
    have h2 : (R - 24 - 627 * A) * (1 + 24 * A + 627 * A ^ 2) =
        R * (1 - (24 * A + 627 * A ^ 2) ^ 2) := by
      linear_combination (24 + 627 * A) * (1 + 24 * A + 627 * A ^ 2) * hmul
    nlinarith [sq_nonneg (24 * A + 627 * A ^ 2)]
  have hinv_hi : 4096 / x ≤ R - 24 + 650 * A := by
    rw [h4096_eq, div_le_iff₀ hd_pos]
    have h1 : (R - 24 + 650 * A) * (1 + 24 * A - 50 * A ^ 2) ≤ (R - 24 + 650 * A) * d :=
      mul_le_mul_of_nonneg_left hD_lo (by linarith)
    have h2 : (R - 24 + 650 * A) * (1 + 24 * A - 50 * A ^ 2) =
        R * (1 + 24 * A ^ 2 + 16800 * A ^ 3 - 32500 * A ^ 4) := by
      linear_combination (24 - 650 * A) * (1 + 24 * A - 50 * A ^ 2) * hmul
    have h3 : 1 ≤ 1 + 24 * A ^ 2 + 16800 * A ^ 3 - 32500 * A ^ 4 := by
      nlinarith [pow_pos hA_pos 3]
    nlinarith
  have hx2_lo : (4096 * A) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx_lo
  have hx2_hi : x ^ 2 ≤ (4096 * A * (1 + 25 * A)) ^ 2 := sq_le_sq' (by linarith) hx_hi
  rw [hm_eq]
  exact ⟨by linarith, by linarith⟩

private lemma j_odd_enclosure {R A x m P : ℝ}
    (hR_pos : 0 < R) (hRA : A = R⁻¹) (hA : A ≤ 1 / 1000)
    (hP : 1 - 2 * A ^ 2 ≤ P ∧ P ≤ 1 + 2 * A ^ 2)
    (hx_eq : x = -4096 * A * ((1 - A) ^ 24 * P ^ 24))
    (hm_eq : m = 4096 / x + 768 + 48 * x + x ^ 2) :
    (-R - 24 - 650 * A) + 768 + 48 * (-4096 * A) + (-4096 * A * (1 - 25 * A)) ^ 2 ≤ m ∧
      m ≤ (-R - 24 + 626 * A) + 768 + 48 * (-4096 * A * (1 - 25 * A)) + (-4096 * A) ^ 2 := by
  have hA_pos : 0 < A := by rw [hRA]; positivity
  have hA2 : A ^ 2 ≤ 1 / 1000000 := by nlinarith
  have hmul : R * A = 1 := by rw [hRA, mul_inv_cancel₀ hR_pos.ne']
  obtain ⟨hU_lo, hU_hi⟩ := pow_twenty_four_bounds (u := -A)
    (by rw [abs_neg, abs_of_pos hA_pos]; linarith)
  obtain ⟨hV_lo, hV_hi⟩ := tail_pow_twenty_four_bounds hA_pos.le hA hP
  simp only [← sub_eq_add_neg, neg_sq] at hU_lo hU_hi
  generalize (1 - A) ^ 24 = U at hU_lo hU_hi hx_eq
  generalize P ^ 24 = V at hV_lo hV_hi hx_eq
  generalize hd : U * V = d at hx_eq
  have hD_lo : 1 - 24 * A - 48 * A ^ 2 ≤ d := by
    have h1 : (1 - 24 * A) * (1 - 48 * A ^ 2) ≤ d :=
      hd ▸ mul_le_mul (by linarith) hV_lo (by linarith) (by linarith)
    nlinarith [pow_pos hA_pos 3]
  have hD_hi : d ≤ 1 - 24 * A + 626 * A ^ 2 := by
    have h1 : d ≤ (1 - 24 * A + 576 * A ^ 2) * (1 + 49 * A ^ 2) :=
      hd ▸ mul_le_mul (by linarith) hV_hi (by linarith) (by linarith)
    nlinarith
  clear hd U V hU_lo hU_hi hV_lo hV_hi
  have hd_pos : 0 < d := by linarith
  have hd_le1 : d ≤ 1 := by nlinarith
  have hd_ge25 : 1 - 25 * A ≤ d := by nlinarith
  have hx_lo : -4096 * A ≤ x := by rw [hx_eq]; nlinarith
  have hx_hi : x ≤ -4096 * A * (1 - 25 * A) := by rw [hx_eq]; nlinarith
  have h4096_eq : 4096 / x = -(R / d) := by rw [hx_eq, hRA]; field_simp [hR_pos.ne', hd_pos.ne']
  have hinv_lo : -R - 24 - 650 * A ≤ 4096 / x := by
    rw [h4096_eq]
    suffices R / d ≤ R + 24 + 650 * A by linarith
    rw [div_le_iff₀ hd_pos]
    have h1 : (R + 24 + 650 * A) * (1 - 24 * A - 48 * A ^ 2) ≤ (R + 24 + 650 * A) * d :=
      mul_le_mul_of_nonneg_left hD_lo (by positivity)
    have h2 : (R + 24 + 650 * A) * (1 - 24 * A - 48 * A ^ 2) =
        R * (1 + 26 * A ^ 2 - 16752 * A ^ 3 - 31200 * A ^ 4) := by
      linear_combination -(24 + 650 * A) * (1 - 24 * A - 48 * A ^ 2) * hmul
    have h3 : 1 ≤ 1 + 26 * A ^ 2 - 16752 * A ^ 3 - 31200 * A ^ 4 := by nlinarith
    nlinarith
  have hinv_hi : 4096 / x ≤ -R - 24 + 626 * A := by
    rw [h4096_eq]
    suffices R + 24 - 626 * A ≤ R / d by linarith
    rw [le_div_iff₀ hd_pos]
    have h1 : (R + 24 - 626 * A) * d ≤ (R + 24 - 626 * A) * (1 - 24 * A + 626 * A ^ 2) :=
      mul_le_mul_of_nonneg_left hD_hi (by linarith)
    have h2 : (R + 24 - 626 * A) * (1 - 24 * A + 626 * A ^ 2) =
        R * (1 - (24 * A - 626 * A ^ 2) ^ 2) := by
      linear_combination (-24 + 626 * A) * (1 - 24 * A + 626 * A ^ 2) * hmul
    nlinarith [sq_nonneg (24 * A - 626 * A ^ 2)]
  have h0_hi : -4096 * A * (1 - 25 * A) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hx2_lo : (-4096 * A * (1 - 25 * A)) ^ 2 ≤ x ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonpos h0_hi, abs_of_nonpos (hx_hi.trans h0_hi)]; linarith)
  have hx2_hi : x ^ 2 ≤ (-4096 * A) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonpos (hx_hi.trans h0_hi), abs_of_nonpos (by linarith)]; linarith)
  rw [hm_eq]; exact ⟨by linarith, by linarith⟩

private lemma eq_of_j_principalRoot_even {Δ k M : ℕ} [NeZero Δ] {m jt : ℤ}
    {s_lo s_hi c_lo c_hi E_lo E_hi S_lo S_hi R_lo R_hi A_lo A_hi : ℝ}
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) (heven : (-Δ : ℤ) % 2 = 0)
    (hj : ModularForm.j (BinaryQuadraticForm.principalRoot Δ hΔ) = (m : ℂ))
    (hM : 0 < M) (hs_lo0 : 0 ≤ s_lo) (hs_hi0 : 0 ≤ s_hi)
    (hs_lo : s_lo ^ 2 ≤ Δ) (hs_hi : (Δ : ℝ) ≤ s_hi ^ 2)
    (hc_lo0 : 0 ≤ c_lo) (hc_hi1 : c_hi ≤ 1)
    (hpi_lo : (k : ℝ) + c_lo ≤ 3.14159265358979323846 * s_lo)
    (hpi_hi : 3.14159265358979323847 * s_hi ≤ (k : ℝ) + c_hi)
    (hE_lo : E_lo ≤ (27182818284590452353 / 10 ^ 19 : ℝ) ^ k)
    (hE_hi : (27182818284590452354 / 10 ^ 19 : ℝ) ^ k ≤ E_hi)
    (hS_lo0 : 0 ≤ S_lo)
    (hS_lo : S_lo ≤ ∑ i ∈ Finset.range M, c_lo ^ i / i.factorial)
    (hS_hi : (∑ i ∈ Finset.range M, c_hi ^ i / i.factorial) +
      c_hi ^ M * (M + 1) / (M.factorial * M) ≤ S_hi)
    (hR1000 : 1000 ≤ R_lo) (hR_lo : R_lo ≤ E_lo * S_lo) (hR_hi : E_hi * S_hi ≤ R_hi)
    (hA_lo0 : 0 ≤ A_lo) (hA_lo : A_lo ≤ R_hi⁻¹) (hA_hi : R_lo⁻¹ ≤ A_hi) (hA1000 : A_hi ≤ 1 / 1000)
    (hcert_lo : (jt : ℝ) - 1 <
      (R_lo - 24 - 627 * A_hi) + 768 + 48 * (4096 * A_lo) + (4096 * A_lo) ^ 2)
    (hcert_hi : (R_hi - 24 + 650 * A_hi) + 768 + 48 * (4096 * A_hi * (1 + 25 * A_hi)) +
      (4096 * A_hi * (1 + 25 * A_hi)) ^ 2 < (jt : ℝ) + 1) :
    m = jt := by
  obtain ⟨hR_ge, hR_le⟩ := exp_pi_mul_sqrt_bounds hM hs_lo0 hs_hi0 hs_lo hs_hi hc_lo0 hc_hi1
    hpi_lo hpi_hi hE_lo hE_hi hS_lo0 hS_lo hS_hi hR_lo hR_hi
  set R := Real.exp (π * √(Δ : ℝ))
  set A := Real.exp (-(π * √(Δ : ℝ)))
  have hRA : A = R⁻¹ := Real.exp_neg _
  have hR_pos : 0 < R := Real.exp_pos _
  have hA_pos : 0 < A := Real.exp_pos _
  have hA_ge : A_lo ≤ A := hA_lo.trans (by rw [hRA]; exact inv_anti₀ hR_pos hR_le)
  have hA_le : A ≤ A_hi := le_trans (by rw [hRA]; exact inv_anti₀ (by linarith) hR_ge) hA_hi
  have hA_bound : A ≤ 1 / 1000 := hA_le.trans hA1000
  set P := ∏' n : ℕ, (1 - A ^ (n + 1) * (-A))
  set x := 4096 * A * ((1 + A) ^ 24 * P ^ 24)
  have hm_eq := weber_formula_principalRoot hΔ hj hA_bound (q := A) (P := P) (x := x)
    (by simp [heven, A]) rfl (by ring)
  have hP := tprod_tail_bounds (q := A) (by rw [abs_of_pos hA_pos]; exact hA_bound)
  obtain ⟨hm_lo, hm_hi⟩ := j_even_enclosure hR_pos hRA hA_bound hP rfl hm_eq
  generalize x = xv at hm_lo hm_hi
  have hsq_lo : (4096 * A_lo) ^ 2 ≤ (4096 * A) ^ 2 := by gcongr
  have hmul_hi : A * (1 + 25 * A) ≤ A_hi * (1 + 25 * A_hi) :=
    mul_le_mul hA_le (by linarith) (by linarith) (by linarith)
  have hsq_hi : (4096 * A * (1 + 25 * A)) ^ 2 ≤ (4096 * A_hi * (1 + 25 * A_hi)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hlt1 : (jt : ℤ) - 1 < m := by exact_mod_cast (by linarith : (jt : ℝ) - 1 < (m : ℝ))
  have hlt2 : m < (jt : ℤ) + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (jt : ℝ) + 1)
  omega

private lemma eq_of_j_principalRoot_odd {Δ k M : ℕ} [NeZero Δ] {m jt : ℤ}
    {s_lo s_hi c_lo c_hi E_lo E_hi S_lo S_hi R_lo R_hi A_lo A_hi : ℝ}
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) (hodd : (-Δ : ℤ) % 2 = 1)
    (hj : ModularForm.j (BinaryQuadraticForm.principalRoot Δ hΔ) = (m : ℂ))
    (hM : 0 < M) (hs_lo0 : 0 ≤ s_lo) (hs_hi0 : 0 ≤ s_hi)
    (hs_lo : s_lo ^ 2 ≤ Δ) (hs_hi : (Δ : ℝ) ≤ s_hi ^ 2)
    (hc_lo0 : 0 ≤ c_lo) (hc_hi1 : c_hi ≤ 1)
    (hpi_lo : (k : ℝ) + c_lo ≤ 3.14159265358979323846 * s_lo)
    (hpi_hi : 3.14159265358979323847 * s_hi ≤ (k : ℝ) + c_hi)
    (hE_lo : E_lo ≤ (27182818284590452353 / 10 ^ 19 : ℝ) ^ k)
    (hE_hi : (27182818284590452354 / 10 ^ 19 : ℝ) ^ k ≤ E_hi)
    (hS_lo0 : 0 ≤ S_lo)
    (hS_lo : S_lo ≤ ∑ i ∈ Finset.range M, c_lo ^ i / i.factorial)
    (hS_hi : (∑ i ∈ Finset.range M, c_hi ^ i / i.factorial) +
      c_hi ^ M * (M + 1) / (M.factorial * M) ≤ S_hi)
    (hR1000 : 1000 ≤ R_lo) (hR_lo : R_lo ≤ E_lo * S_lo) (hR_hi : E_hi * S_hi ≤ R_hi)
    (hA_lo0 : 0 ≤ A_lo) (hA_lo : A_lo ≤ R_hi⁻¹) (hA_hi : R_lo⁻¹ ≤ A_hi) (hA1000 : A_hi ≤ 1 / 1000)
    (hcert_lo : (jt : ℝ) - 1 <
      (-R_hi - 24 - 650 * A_hi) + 768 + 48 * (-4096 * A_hi) +
        (-4096 * A_lo * (1 - 25 * A_hi)) ^ 2)
    (hcert_hi : (-R_lo - 24 + 626 * A_hi) + 768 + 48 * (-4096 * A_lo * (1 - 25 * A_hi)) +
      (-4096 * A_hi) ^ 2 < (jt : ℝ) + 1) :
    m = jt := by
  obtain ⟨hR_ge, hR_le⟩ := exp_pi_mul_sqrt_bounds hM hs_lo0 hs_hi0 hs_lo hs_hi hc_lo0 hc_hi1
    hpi_lo hpi_hi hE_lo hE_hi hS_lo0 hS_lo hS_hi hR_lo hR_hi
  set R := Real.exp (π * √(Δ : ℝ))
  set A := Real.exp (-(π * √(Δ : ℝ)))
  have hRA : A = R⁻¹ := Real.exp_neg _
  have hR_pos : 0 < R := Real.exp_pos _
  have hA_pos : 0 < A := Real.exp_pos _
  have hA_ge : A_lo ≤ A := hA_lo.trans (by rw [hRA]; exact inv_anti₀ hR_pos hR_le)
  have hA_le : A ≤ A_hi := le_trans (by rw [hRA]; exact inv_anti₀ (by linarith) hR_ge) hA_hi
  have hA_bound : A ≤ 1 / 1000 := hA_le.trans hA1000
  set P := ∏' n : ℕ, (1 - (-A) ^ (n + 1) * (-(-A)))
  set x := -4096 * A * ((1 - A) ^ 24 * P ^ 24)
  have hm_eq := weber_formula_principalRoot hΔ hj hA_bound (q := -A) (P := P) (x := x)
    (by simp [hodd, A]) rfl (by rw [← sub_eq_add_neg]; ring)
  have hP0 := tprod_tail_bounds (q := -A) (by rw [abs_neg, abs_of_pos hA_pos]; exact hA_bound)
  simp only [neg_sq] at hP0
  obtain ⟨hm_lo, hm_hi⟩ := j_odd_enclosure hR_pos hRA hA_bound hP0 rfl hm_eq
  clear hm_eq x hP0 P
  have hprod_ge : A_lo * (1 - 25 * A_hi) ≤ A * (1 - 25 * A) :=
    mul_le_mul hA_ge (by linarith) (by linarith) hA_pos.le
  have hsq_lo : (-4096 * A_lo * (1 - 25 * A_hi)) ^ 2 ≤ (-4096 * A * (1 - 25 * A)) ^ 2 := by
    have h1 : (4096 * (A_lo * (1 - 25 * A_hi))) ^ 2 ≤ (4096 * (A * (1 - 25 * A))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg hA_lo0 (by linarith)))
        (mul_le_mul_of_nonneg_left hprod_ge (by norm_num)) 2
    linarith [show (-4096 * A_lo * (1 - 25 * A_hi)) ^ 2 =
      (4096 * (A_lo * (1 - 25 * A_hi))) ^ 2 by ring,
      show (-4096 * A * (1 - 25 * A)) ^ 2 = (4096 * (A * (1 - 25 * A))) ^ 2 by ring]
  have hsq_hi : (-4096 * A) ^ 2 ≤ (-4096 * A_hi) ^ 2 := by
    have h1 : (4096 * A) ^ 2 ≤ (4096 * A_hi) ^ 2 := by gcongr
    linarith [show (-4096 * A) ^ 2 = (4096 * A) ^ 2 by ring,
      show (-4096 * A_hi) ^ 2 = (4096 * A_hi) ^ 2 by ring]
  have hlt1 : (jt : ℤ) - 1 < m := by exact_mod_cast (by linarith : (jt : ℝ) - 1 < (m : ℝ))
  have hlt2 : m < (jt : ℤ) + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (jt : ℝ) + 1)
  omega

/-- **Exact evaluation of the thirteen class-number-one singular moduli**: for every
$\Delta \in \mathrm{heegnerOrderDiscriminants}$, the modular invariant $j$ at the principal root
$\tau_{-\Delta}$ equals `heegnerOrderJValue Δ`. -/
theorem j_principalRoot_of_mem_heegnerOrderDiscriminants {Δ : ℕ} [NeZero Δ]
    (hmem : Δ ∈ heegnerOrderDiscriminants)
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    ModularForm.j (BinaryQuadraticForm.principalRoot Δ hΔ) = (heegnerOrderJValue Δ : ℂ) := by
  let q₀ : BinaryQuadraticForm.PosDefProperClass Δ :=
    Quotient.mk _ ⟨BinaryQuadraticForm.principalForm (-Δ),
      BinaryQuadraticForm.principalForm_mem_posDef_inf_primitiveForms Δ hΔ⟩
  obtain ⟨m, hm⟩ :=
    BinaryQuadraticForm.complexMultiplication_ringClassField_corollaries.2 hmem q₀
  have hj : ModularForm.j (BinaryQuadraticForm.principalRoot Δ hΔ) = (m : ℂ) := by
    rwa [BinaryQuadraticForm.singularModulus_mk, ← BinaryQuadraticForm.principalRoot_def] at hm
  rw [mem_heegnerOrderDiscriminants] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [heegnerOrderJValue] using BinaryQuadraticForm.j_principalRoot_three
  · simpa [heegnerOrderJValue] using BinaryQuadraticForm.j_principalRoot_four
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_odd (k := 8) (M := 11)
      (s_lo := 132287565553 / 50000000000) (s_hi := 264575131107 / 100000000000)
      (c_lo := 155936441 / 500000000) (c_hi := 3118728821 / 10000000000)
      (E_lo := 29809579870417 / 10000000000) (E_hi := 14904789935209 / 5000000000)
      (S_lo := 3414952603 / 2500000000) (S_hi := 6829905207 / 5000000000)
      (R_lo := 1017983 / 250) (R_hi := 4071933 / 1000) (A_lo := 245583 / 1000000000)
      (A_hi := 15349 / 62500000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_even (k := 8) (M := 11)
      (s_lo := 141421356237 / 50000000000) (s_hi := 11313708499 / 4000000000)
      (c_lo := 4428829381 / 5000000000) (c_hi := 2214414691 / 2500000000)
      (E_lo := 29809579870417 / 10000000000) (E_hi := 14904789935209 / 5000000000)
      (S_lo := 6062102003 / 2500000000) (S_hi := 2424840809 / 1000000000)
      (R_lo := 1807087 / 250) (R_hi := 7228349 / 1000) (A_lo := 17293 / 125000000)
      (A_hi := 27669 / 200000000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_odd (k := 10) (M := 11)
      (s_lo := 66332495807 / 20000000000) (s_hi := 82915619759 / 25000000000)
      (c_lo := 104871019 / 250000000) (c_hi := 2097420381 / 5000000000)
      (E_lo := 220264657948067 / 10000000000) (E_hi := 55066164487017 / 2500000000)
      (S_lo := 1901470677 / 1250000000) (S_hi := 760588271 / 500000000)
      (R_lo := 33506143 / 1000) (R_hi := 4188268 / 125) (A_lo := 5969 / 200000000)
      (A_hi := 14923 / 500000000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_even (k := 10) (M := 11)
      (s_lo := 346410161513 / 100000000000) (s_hi := 173205080757 / 50000000000)
      (c_lo := 8827961853 / 10000000000) (c_hi := 1765592371 / 2000000000)
      (E_lo := 220264657948067 / 10000000000) (E_hi := 55066164487017 / 2500000000)
      (S_lo := 6044126139 / 2500000000) (S_hi := 24176504631 / 10000000000)
      (R_lo := 10650459 / 200) (R_hi := 6656537 / 125) (A_lo := 9389 / 500000000)
      (A_hi := 18779 / 1000000000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_even (k := 12) (M := 11) (s_lo := 4) (s_hi := 4)
      (c_lo := 5663706143 / 10000000000) (c_hi := 176990817 / 312500000)
      (E_lo := 1627547914190039 / 10000000000) (E_hi := 40688697854751 / 250000000)
      (S_lo := 17618609603 / 10000000000) (S_hi := 8809304803 / 5000000000)
      (R_lo := 286751313 / 1000) (R_hi := 143375657 / 500) (A_lo := 3487 / 1000000000)
      (A_hi := 109 / 31250000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_odd (k := 13) (M := 11)
      (s_lo := 217944947177 / 50000000000) (s_hi := 87177978871 / 20000000000)
      (c_lo := 6938848987 / 10000000000) (c_hi := 1734712247 / 2500000000)
      (E_lo := 884826784017841 / 2000000000) (E_hi := 2212066960044603 / 5000000000)
      (S_lo := 20014759801 / 10000000000) (S_hi := 20014759809 / 10000000000)
      (R_lo := 885479777 / 1000) (R_hi := 442739889 / 500) (A_lo := 1129 / 1000000000)
      (A_hi := 113 / 100000000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_odd (k := 16) (M := 11)
      (s_lo := 51961524227 / 10000000000) (s_hi := 519615242271 / 100000000000)
      (c_lo := 162097139 / 500000000) (c_hi := 1620971391 / 5000000000)
      (E_lo := 44430552602539363 / 5000000000) (E_hi := 88861105205078727 / 10000000000)
      (S_lo := 13829159511 / 10000000000) (S_hi := 2765831903 / 2000000000)
      (R_lo := 6144371991 / 500) (R_hi := 6144371993 / 500) (A_lo := 81 / 1000000000)
      (A_hi := 41 / 500000000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_even (k := 16) (M := 11)
      (s_lo := 132287565553 / 25000000000) (s_hi := 529150262213 / 100000000000)
      (c_lo := 6237457641 / 10000000000) (c_hi := 3118728821 / 5000000000)
      (E_lo := 44430552602539363 / 5000000000) (E_hi := 88861105205078727 / 10000000000)
      (S_lo := 18659042049 / 10000000000) (S_hi := 9329521027 / 5000000000)
      (R_lo := 3316126197 / 200) (R_hi := 1658063099 / 100) (A_lo := 3 / 50000000)
      (A_hi := 61 / 1000000000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_odd (k := 20) (M := 14)
      (s_lo := 3278719262151 / 500000000000) (s_hi := 6557438524302001 / 1000000000000000)
      (c_lo := 12016013886277 / 20000000000000) (c_hi := 60080069431387 / 100000000000000)
      (E_lo := 4851651954097902777539 / 10000000000000)
      (E_hi := 48516519540979027811087 / 100000000000000)
      (S_lo := 4558945861999 / 2500000000000) (S_hi := 91178917239983 / 50000000000000)
      (R_lo := 884736743999 / 1000) (R_hi := 884736744) (A_lo := 0) (A_hi := 1 / 1000000)
      hΔ (by decide) hj <;> norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_odd (k := 25) (M := 14)
      (s_lo := 8185352771872449 / 1000000000000000) (s_hi := 163707055437449 / 20000000000000)
      (c_lo := 71504413515533 / 100000000000000) (c_hi := 35752206757767 / 50000000000000)
      (E_lo := 7200489933738587248423729 / 100000000000000)
      (E_hi := 7200489933738587255046011 / 100000000000000)
      (S_lo := 25553461309327 / 12500000000000) (S_hi := 204427690474631 / 100000000000000)
      (R_lo := 14719795274399 / 100) (R_hi := 147197952744001 / 1000) (A_lo := 0)
      (A_hi := 1 / 1000000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]
  · rw [hj]; congr 1; apply eq_of_j_principalRoot_odd (k := 40) (M := 12)
      (s_lo := 1276714533480370466171 / 100000000000000000000)
      (s_hi := 319178633370092616543 / 25000000000000000000)
      (c_lo := 1091699911325197553 / 10000000000000000000)
      (c_hi := 218339982265039511 / 2000000000000000000)
      (E_lo := 2353852668370199851990800248533885803 / 10000000000000000000)
      (E_hi := 1176926334185099927727268132746817841 / 5000000000000000000)
      (S_lo := 11153519341656537003 / 10000000000000000000)
      (S_hi := 5576759670828268503 / 5000000000000000000)
      (R_lo := 32817176580096092967 / 125) (R_hi := 131268706320384372097 / 500)
      (A_lo := 0) (A_hi := 1 / 1000000) hΔ (by decide) hj <;>
      norm_num [Finset.sum_range_succ, Nat.factorial, heegnerOrderJValue]

/-- **Exact linear Hilbert class polynomials across all 13 order discriminants**: for every
$\Delta \in \mathrm{heegnerOrderDiscriminants}$,
`hilbertClassPolynomial Δ = X - C (heegnerOrderJValue Δ)`. -/
theorem hilbertClassPolynomial_of_mem_heegnerOrderDiscriminants {Δ : ℕ} [NeZero Δ]
    (hmem : Δ ∈ heegnerOrderDiscriminants) :
    BinaryQuadraticForm.hilbertClassPolynomial Δ = X - C (heegnerOrderJValue Δ : ℂ) := by
  have hΔ := neg_emod_four_eq_zero_or_one_of_mem_heegnerOrderDiscriminants hmem
  have hpic := card_pic_eq_one_of_mem_heegnerOrderDiscriminants hmem hΔ
  rw [(BinaryQuadraticForm.card_pic_eq_one_iff_hilbertClassPolynomial_eq_X_sub_C Δ hΔ).mp hpic,
    j_principalRoot_of_mem_heegnerOrderDiscriminants hmem hΔ]

/-- For every $\Delta \in \mathrm{heegnerOrderDiscriminants}$ and every proper class `q` of
primitive positive definite forms of discriminant $-\Delta$, `singularModulus Δ q` equals
`heegnerOrderJValue Δ`. -/
theorem singularModulus_of_mem_heegnerOrderDiscriminants {Δ : ℕ} [NeZero Δ]
    (hmem : Δ ∈ heegnerOrderDiscriminants) (q : BinaryQuadraticForm.PosDefProperClass Δ) :
    BinaryQuadraticForm.singularModulus Δ q = (heegnerOrderJValue Δ : ℂ) := by
  have hr := BinaryQuadraticForm.isRoot_hilbertClassPolynomial_singularModulus Δ q
  rw [hilbertClassPolynomial_of_mem_heegnerOrderDiscriminants hmem, Polynomial.IsRoot.def,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
  exact hr

end ExactSingularModuli

end WeierstrassCurve
