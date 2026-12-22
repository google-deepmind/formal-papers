module

public import PaperLib.Analysis.Gabor.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Gabor Analysis: Walnut's Diagonal-Dominance Frame Criterion

Walnut correlation coefficients $G_k(x) = \sum_{n \in \mathbb{Z}} \varphi(x - n a)
\overline{\varphi(x - n a - k / b)}$, diagonal and off-diagonal Walnut bounds, Christensen's
Theorem 11.4.2 (Walnut diagonal-dominance Gabor frame criterion) on $L^2(\mathbb{R}, \mathbb{C})$
without Wiener-amalgam hypotheses, its sharp infimum/supremum formulation on $[0, a]$ and $(0, a]$,
and positive and negative indicator-window witnesses.

## Main declarations

- Walnut correlation coefficients and bounds (`Gabor`): `walnutCoeff`, `walnutCoeff_def`,
  `walnutCoeff_apply`, `walnutCoeff_zero_eq_tsum`, `norm_walnutCoeff_zero`,
  `walnutCoeff_add_int_mul`, `walnutCoeff_add_div`, `norm_walnutCoeff_add_div`,
  `walnutLower`, `walnutLower_def`, `walnutLower_apply`, `walnutLower_add_int_mul`,
  `walnutUpper`, `walnutUpper_def`, `walnutUpper_apply`, `walnutUpper_add_int_mul`,
  `walnutUpper_eq_diag_add_offDiag`, `walnutLower_le_walnutUpper`.
- Walnut Gabor frame criteria (`Gabor`): `isHilbertFrame_gaborSystemLp_of_walnut_le`,
  `isGaborFrame_of_walnut_le`, `isHilbertFrame_gaborSystemLp_of_walnut_Ioc_le`,
  `isGaborFrame_of_walnut_Ioc_le`, `isHilbertFrame_gaborSystemLp_of_walnut`,
  `isGaborFrame_of_walnut`, `isHilbertFrame_gaborSystemLp_of_walnut_Ioc`,
  `isGaborFrame_of_walnut_Ioc`.
- Indicator witnesses (`Gabor`): `isHilbertFrame_gaborSystemLp_indicator_Ioc_one_half`,
  `isGaborFrame_indicator_Ioc_one_half`, `walnutLower_indicator_Ioc_two_one_three_halves`,
  `not_isGaborFrame_indicator_Ioc_two_one`.

## References

* Divya Jindal, Jyoti, Lalit Kumar Vashisht, *Sums of Frames from the Weyl--Heisenberg Group and
  Applications to Frame Algorithm*, arXiv:2306.09493 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Partition, shift, and exponential helpers -/

private lemma shift_mem_Ico_a {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x - (⌊x / a⌋ : ℝ) * a ∈ Set.Ico 0 a := by
  have h1 : (⌊x / a⌋ : ℝ) ≤ x / a := Int.floor_le (x / a)
  have h2 : x / a < (⌊x / a⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / a)
  have heq : x - (⌊x / a⌋ : ℝ) * a = a * (x / a - ⌊x / a⌋) := by field_simp [ha.ne']
  rw [heq]
  exact ⟨mul_nonneg ha.le (sub_nonneg.mpr h1),
    (mul_lt_iff_lt_one_right ha).mpr (sub_lt_iff_lt_add'.mpr h2)⟩

private lemma iUnion_Ico_div {b : ℝ} (hb : 0 < b) :
    (⋃ j : ℤ, Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b)) = Set.univ := by
  ext y; refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊b * y⌋, ?_⟩⟩
  have h1 : (⌊b * y⌋ : ℝ) ≤ b * y := Int.floor_le (b * y)
  have h2 : b * y < (⌊b * y⌋ : ℝ) + 1 := Int.lt_floor_add_one (b * y)
  exact ⟨(div_le_iff₀ hb).mpr (by linarith), (lt_div_iff₀ hb).mpr (by linarith)⟩

private lemma pairwiseDisjoint_Ico_div {b : ℝ} (hb : 0 < b) :
    Pairwise (Function.onFun Disjoint fun j : ℤ ↦ Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b)) := by
  intro j l _; rw [Function.onFun, Set.disjoint_left]; intro y ⟨hj1, hj2⟩ ⟨hl1, hl2⟩
  have h1 : (j : ℝ) < (l : ℝ) + 1 := by
    have := (div_le_iff₀ hb).mp hj1; have := (lt_div_iff₀ hb).mp hl2; linarith
  have h2 : (l : ℝ) < (j : ℝ) + 1 := by
    have := (div_le_iff₀ hb).mp hl1; have := (lt_div_iff₀ hb).mp hj2; linarith
  have h1' : j < l + 1 := by exact_mod_cast h1
  have h2' : l < j + 1 := by exact_mod_cast h2
  omega

private lemma preimage_Ico_add_div (b : ℝ) (j : ℤ) :
    (fun x : ℝ ↦ x + (j : ℝ) / b) ⁻¹' Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b) =
      Set.Ico (0 : ℝ) (1 / b) := by
  ext x; simp only [mem_preimage, mem_Ico]
  have heq : ((j : ℝ) + 1) / b = (j : ℝ) / b + 1 / b := by ring
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma setIntegral_Ico_add_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (b : ℝ) (j : ℤ) :
    ∫ y in Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b), g y ∂volume =
      ∫ x in Set.Ico (0 : ℝ) (1 / b), g (x + (j : ℝ) / b) ∂volume := by
  rw [← (measurePreserving_add_right volume ((j : ℝ) / b)).setIntegral_preimage_emb
    (measurableEmbedding_addRight ((j : ℝ) / b)), preimage_Ico_add_div b j]

private lemma tendsto_sum_Icc_of_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (nhds a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦
    have : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

private lemma exp_two_pi_I_int_mul (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma norm_exp_neg_two_pi_I_mul (u v : ℝ) :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (v : ℂ)))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (v : ℂ)) =
    ((-2 * Real.pi * u * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-! ### Walnut correlation coefficients and diagonal-dominance bounds -/

/-- The `k`-th Walnut correlation coefficient
`G_k(x) = ∑' n : ℤ, φ (x - n * a) * star (φ (x - n * a - k / b))`
for window `φ : ℝ → ℂ` and lattice steps `a, b : ℝ`. -/
def walnutCoeff (φ : ℝ → ℂ) (a b : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, φ (x - n * a) * star (φ (x - n * a - k / b))

/-- Definitional equation for `Gabor.walnutCoeff`. -/
theorem walnutCoeff_def (φ : ℝ → ℂ) (a b : ℝ) (k : ℤ) (x : ℝ) :
    walnutCoeff φ a b k x = ∑' n : ℤ, φ (x - n * a) * star (φ (x - n * a - k / b)) := by rfl

/-- Evaluation formula for `Gabor.walnutCoeff`. -/
@[simp, grind =] theorem walnutCoeff_apply (φ : ℝ → ℂ) (a b : ℝ) (k : ℤ) (x : ℝ) :
    walnutCoeff φ a b k x = ∑' n : ℤ, φ (x - n * a) * star (φ (x - n * a - k / b)) := by rfl

/-- At `k = 0`, the Walnut correlation coefficient equals
`∑' n : ℤ, ((‖φ (x - n * a)‖ ^ 2 : ℝ) : ℂ)`. -/
theorem walnutCoeff_zero_eq_tsum (φ : ℝ → ℂ) (a b x : ℝ) :
    walnutCoeff φ a b 0 x = ∑' n : ℤ, ((‖φ (x - n * a)‖ ^ 2 : ℝ) : ℂ) := by
  rw [walnutCoeff_apply]
  refine tsum_congr fun n ↦ ?_
  simp only [Int.cast_zero, zero_div, sub_zero, Complex.star_def, Complex.mul_conj',
    Complex.ofReal_pow]

/-- The modulus of the `0`-th Walnut correlation coefficient equals
`∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2`. -/
theorem norm_walnutCoeff_zero (φ : ℝ → ℂ) (a b x : ℝ) :
    ‖walnutCoeff φ a b 0 x‖ = ∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2 := by
  rw [walnutCoeff_zero_eq_tsum]
  by_cases hsum : Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2)
  · simp_rw [← Complex.ofRealCLM_apply]
    rw [← Complex.ofRealCLM.map_tsum hsum, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
  · have hns : ¬ Summable (fun n : ℤ ↦ ((‖φ (x - n * a)‖ ^ 2 : ℝ) : ℂ)) := fun hc ↦
      hsum ((Complex.reCLM.summable hc).congr fun n ↦ by
        simp only [Complex.reCLM_apply, Complex.ofReal_re])
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hns, norm_zero]

/-- `a`-periodicity of `Gabor.walnutCoeff`: shifting `x` by `m * a` (`m : ℤ`) preserves
`walnutCoeff φ a b k`. -/
theorem walnutCoeff_add_int_mul (φ : ℝ → ℂ) (a b : ℝ) (k m : ℤ) (x : ℝ) :
    walnutCoeff φ a b k (x + m * a) = walnutCoeff φ a b k x := by
  rw [walnutCoeff_apply, walnutCoeff_apply, ← (Equiv.addRight m).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add]
  rw [show x + (m : ℝ) * a - ((n : ℝ) + (m : ℝ)) * a = x - (n : ℝ) * a by ring]

/-- Conjugate symmetry under frequency shift:
`walnutCoeff φ a b k (x + k / b) = star (walnutCoeff φ a b (-k) x)`. -/
theorem walnutCoeff_add_div (φ : ℝ → ℂ) (a b : ℝ) (k : ℤ) (x : ℝ) :
    walnutCoeff φ a b k (x + k / b) = star (walnutCoeff φ a b (-k) x) := by
  rw [walnutCoeff_apply, walnutCoeff_apply, tsum_star]
  refine tsum_congr fun n ↦ ?_
  simp only [star_mul', star_star, Int.cast_neg, neg_div, sub_neg_eq_add]
  rw [mul_comm,
    show x + (k : ℝ) / b - (n : ℝ) * a - (k : ℝ) / b = x - (n : ℝ) * a by ring,
    show x + (k : ℝ) / b - (n : ℝ) * a = x - (n : ℝ) * a + (k : ℝ) / b by ring]

/-- Symmetry of the Walnut correlation modulus under frequency shift:
`‖walnutCoeff φ a b k (x + k / b)‖ = ‖walnutCoeff φ a b (-k) x‖`. -/
theorem norm_walnutCoeff_add_div (φ : ℝ → ℂ) (a b : ℝ) (k : ℤ) (x : ℝ) :
    ‖walnutCoeff φ a b k (x + k / b)‖ = ‖walnutCoeff φ a b (-k) x‖ := by
  rw [walnutCoeff_add_div, norm_star]

/-- The Walnut lower diagonal-dominance quantity
`(∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2) - ∑' k : ℤ, if k = 0 then 0 else ‖walnutCoeff φ a b k x‖`. -/
def walnutLower (φ : ℝ → ℂ) (a b x : ℝ) : ℝ :=
  (∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2) - ∑' k : ℤ, if k = 0 then 0 else ‖walnutCoeff φ a b k x‖

/-- Definitional equation for `Gabor.walnutLower`. -/
theorem walnutLower_def (φ : ℝ → ℂ) (a b x : ℝ) :
    walnutLower φ a b x =
      (∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2) -
        ∑' k : ℤ, if k = 0 then 0 else ‖walnutCoeff φ a b k x‖ := by rfl

/-- Evaluation formula for `Gabor.walnutLower`. -/
@[simp, grind =] theorem walnutLower_apply (φ : ℝ → ℂ) (a b x : ℝ) :
    walnutLower φ a b x =
      (∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2) -
        ∑' k : ℤ, if k = 0 then 0 else ‖walnutCoeff φ a b k x‖ := by rfl

/-- `a`-periodicity of `Gabor.walnutLower`. -/
theorem walnutLower_add_int_mul (φ : ℝ → ℂ) (a b : ℝ) (m : ℤ) (x : ℝ) :
    walnutLower φ a b (x + m * a) = walnutLower φ a b x := by
  simp only [walnutLower_apply]
  congr 1
  · rw [← (Equiv.addRight m).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.coe_addRight, Int.cast_add]
    rw [show x + (m : ℝ) * a - ((n : ℝ) + (m : ℝ)) * a = x - (n : ℝ) * a by ring]
  · exact tsum_congr fun k ↦ by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
      · simp only [hk, ↓reduceIte, walnutCoeff_add_int_mul]

/-- The Walnut upper absolute-correlation sum `∑' k : ℤ, ‖walnutCoeff φ a b k x‖`. -/
def walnutUpper (φ : ℝ → ℂ) (a b x : ℝ) : ℝ :=
  ∑' k : ℤ, ‖walnutCoeff φ a b k x‖

/-- Definitional equation for `Gabor.walnutUpper`. -/
theorem walnutUpper_def (φ : ℝ → ℂ) (a b x : ℝ) :
    walnutUpper φ a b x = ∑' k : ℤ, ‖walnutCoeff φ a b k x‖ := by rfl

/-- Evaluation formula for `Gabor.walnutUpper`. -/
@[simp, grind =] theorem walnutUpper_apply (φ : ℝ → ℂ) (a b x : ℝ) :
    walnutUpper φ a b x = ∑' k : ℤ, ‖walnutCoeff φ a b k x‖ := by rfl

/-- `a`-periodicity of `Gabor.walnutUpper`. -/
theorem walnutUpper_add_int_mul (φ : ℝ → ℂ) (a b : ℝ) (m : ℤ) (x : ℝ) :
    walnutUpper φ a b (x + m * a) = walnutUpper φ a b x := by
  simp only [walnutUpper_apply]
  exact tsum_congr fun k ↦ by rw [walnutCoeff_add_int_mul]

/-- Decomposition of `walnutUpper` into its diagonal `k = 0` term and off-diagonal `k ≠ 0`
tail when the `k`-series converges. -/
theorem walnutUpper_eq_diag_add_offDiag {φ : ℝ → ℂ} {a b x : ℝ}
    (hsum : Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖)) :
    walnutUpper φ a b x =
      (∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2) +
        ∑' k : ℤ, if k = 0 then 0 else ‖walnutCoeff φ a b k x‖ := by
  rw [walnutUpper_apply, ← norm_walnutCoeff_zero φ a b x]
  have hsub : Summable (fun k : ℤ ↦ if k = 0 then 0 else ‖walnutCoeff φ a b k x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp [norm_nonneg]) hsum
  have hadd := (summable_of_ne_finset_zero (s := {0})
    (f := fun k : ℤ ↦ if k = 0 then ‖walnutCoeff φ a b 0 x‖ else 0)
    fun k hk ↦ by simp_all).tsum_add hsub
  simp_rw [show ∀ k : ℤ, (if k = 0 then ‖walnutCoeff φ a b 0 x‖ else 0) +
      (if k = 0 then 0 else ‖walnutCoeff φ a b k x‖) = ‖walnutCoeff φ a b k x‖ from
    fun k ↦ by by_cases hk : k = 0 <;> simp [hk]] at hadd
  rw [hadd, tsum_eq_single (0 : ℤ) fun k hk ↦ by simp [hk]]
  simp

/-- Pointwise comparison `walnutLower φ a b x ≤ walnutUpper φ a b x` whenever the `k`-series
converges. -/
theorem walnutLower_le_walnutUpper {φ : ℝ → ℂ} {a b x : ℝ}
    (hsum : Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖)) :
    walnutLower φ a b x ≤ walnutUpper φ a b x := by
  rw [walnutLower_apply, walnutUpper_eq_diag_add_offDiag hsum]
  have hnn : 0 ≤ ∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k x‖ :=
    tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  linarith

/-! ### Global periodicity propagation, measurability, and Walnut identity on `C_c(ℝ, ℂ)` -/

private lemma summable_norm_sq_shift_all {φ : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (x : ℝ) : Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2) := by
  let m : ℤ := ⌊x / a⌋
  have hx0 : x - (m : ℝ) * a ∈ Set.Icc 0 a := Set.Ico_subset_Icc_self (shift_mem_Ico_a ha x)
  have h2 := (Equiv.subRight m).summable_iff.mpr (hsum_diag (x - (m : ℝ) * a) hx0)
  refine h2.congr fun n ↦ ?_
  change ‖φ (x - (m : ℝ) * a - ((n - m : ℤ) : ℝ) * a)‖ ^ 2 = ‖φ (x - (n : ℝ) * a)‖ ^ 2
  push_cast; congr 3; ring

private lemma summable_walnut_term_all {φ : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (b : ℝ) (k : ℤ) (x : ℝ) :
    Summable (fun n : ℤ ↦ φ (x - n * a) * star (φ (x - n * a - k / b))) := by
  have h1 := summable_norm_sq_shift_all ha hsum_diag x
  have h2 := summable_norm_sq_shift_all ha hsum_diag (x - k / b)
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((h1.add h2).mul_left (1 / 2))).of_norm
  rw [norm_mul, norm_star, show x - (n : ℝ) * a - (k : ℝ) / b = (x - (k : ℝ) / b) - (n : ℝ) * a by
    ring]
  nlinarith [sq_nonneg (‖φ (x - (n : ℝ) * a)‖ - ‖φ ((x - (k : ℝ) / b) - (n : ℝ) * a)‖)]

private lemma walnut_bounds_all {φ : ℝ → ℂ} {a b A B : ℝ} (ha : 0 < a)
    (hsum_k : ∀ x ∈ Set.Icc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hlow : ∀ x ∈ Set.Icc 0 a, A * b ≤ walnutLower φ a b x)
    (hupp : ∀ x ∈ Set.Icc 0 a, walnutUpper φ a b x ≤ B * b)
    (x : ℝ) :
    Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖) ∧
      A * b ≤ walnutLower φ a b x ∧
      walnutUpper φ a b x ≤ B * b ∧
      (∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2) ≤ B * b ∧
      (∀ k : ℤ, ‖walnutCoeff φ a b k x‖ ≤ B * b) := by
  let m : ℤ := ⌊x / a⌋
  let x₀ : ℝ := x - (m : ℝ) * a
  have hx₀ : x₀ ∈ Set.Icc 0 a := Set.Ico_subset_Icc_self (shift_mem_Ico_a ha x)
  have hx_eq : x = x₀ + (m : ℝ) * a := by simp only [x₀]; ring
  have hk_sum : Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖) := by
    refine (hsum_k x₀ hx₀).congr fun k ↦ ?_
    rw [hx_eq, walnutCoeff_add_int_mul]
  have hlow_x : A * b ≤ walnutLower φ a b x := by
    rw [hx_eq, walnutLower_add_int_mul]; exact hlow x₀ hx₀
  have hupp_x : walnutUpper φ a b x ≤ B * b := by
    rw [hx_eq, walnutUpper_add_int_mul]; exact hupp x₀ hx₀
  have hdiag_le : (∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2) ≤ B * b := by
    rw [← norm_walnutCoeff_zero φ a b x]
    exact (hk_sum.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans hupp_x
  have hcoeff_le : ∀ k : ℤ, ‖walnutCoeff φ a b k x‖ ≤ B * b := fun k ↦
    (hk_sum.le_tsum k fun _ _ ↦ norm_nonneg _).trans hupp_x
  exact ⟨hk_sum, hlow_x, hupp_x, hdiag_le, hcoeff_le⟩

private lemma aestronglyMeasurable_shift_sub {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) (c : ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦ φ (x - c)) volume :=
  hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_sub_right volume c).quasiMeasurePreserving

private lemma aestronglyMeasurable_walnutCoeff {φ : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (b : ℝ) (k : ℤ) : AEStronglyMeasurable (walnutCoeff φ a b k) volume := by
  have hterm : ∀ n : ℤ, AEStronglyMeasurable
      (fun y : ℝ ↦ φ (y - (n : ℝ) * a) * star (φ (y - (n : ℝ) * a - (k : ℝ) / b))) volume :=
    fun n ↦ (aestronglyMeasurable_shift_sub hφ ((n : ℝ) * a)).mul
      ((continuous_star.comp_aestronglyMeasurable
        (aestronglyMeasurable_shift_sub hφ ((n : ℝ) * a + (k : ℝ) / b))).congr
        (.of_forall fun y ↦ congrArg (fun t ↦ star (φ t)) (by ring)))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(N : ℤ)) N) fun n _ ↦ hterm n)
    (.of_forall fun y ↦ ?_)
  simpa only [walnutCoeff_apply] using
    tendsto_sum_Icc_of_hasSum (summable_walnut_term_all ha hsum_diag b k y).hasSum

private lemma aestronglyMeasurable_diag_shift {φ : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2)) :
    AEStronglyMeasurable (fun x : ℝ ↦ ∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2) volume := by
  have hterm : ∀ n : ℤ, AEStronglyMeasurable (fun x : ℝ ↦ ‖φ (x - (n : ℝ) * a)‖ ^ 2) volume :=
    fun n ↦ (aestronglyMeasurable_shift_sub hφ ((n : ℝ) * a)).norm.pow 2
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(N : ℤ)) N) fun n _ ↦ hterm n)
    (.of_forall fun y ↦ tendsto_sum_Icc_of_hasSum
      (summable_norm_sq_shift_all ha hsum_diag y).hasSum)

private lemma aestronglyMeasurable_offDiag {φ : ℝ → ℂ} {a b A B : ℝ} (ha : 0 < a)
    (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Icc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hlow : ∀ x ∈ Set.Icc 0 a, A * b ≤ walnutLower φ a b x)
    (hupp : ∀ x ∈ Set.Icc 0 a, walnutUpper φ a b x ≤ B * b) :
    AEStronglyMeasurable
      (fun x : ℝ ↦ ∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k x‖) volume := by
  have hterm : ∀ k : ℤ, AEStronglyMeasurable
      (fun x : ℝ ↦ if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k x‖) volume := fun k ↦ by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact aestronglyMeasurable_const
    · simp only [hk, ↓reduceIte]; exact (aestronglyMeasurable_walnutCoeff ha hφ hsum_diag b k).norm
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(N : ℤ)) N) fun k _ ↦ hterm k)
    (.of_forall fun y ↦ ?_)
  have hk := (walnut_bounds_all ha hsum_k hlow hupp y).1
  have hsub : Summable (fun k : ℤ ↦ if k = 0 then 0 else ‖walnutCoeff φ a b k y‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp [norm_nonneg]) hk
  exact tendsto_sum_Icc_of_hasSum hsub.hasSum

private def walnutPeriod (φ : ℝ → ℂ) (a b : ℝ) (S : Finset ℤ) (f : ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  ∑ j ∈ S, f (x + (j : ℝ) / b) * star (φ (x + (j : ℝ) / b - (n : ℝ) * a))

private lemma walnutPeriod_sq_le {φ : ℝ → ℂ} {a b : ℝ} {S : Finset ℤ} {f : ℝ → ℂ} {M : ℝ}
    (hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M) (n : ℤ) (x : ℝ) :
    ‖walnutPeriod φ a b S f n x‖ ^ 2 ≤
      ((S.card : ℝ) * M ^ 2) * ∑ j ∈ S, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ ^ 2 := by
  have h1 : ‖walnutPeriod φ a b S f n x‖ ≤ ∑ j ∈ S, M * ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ :=
    (norm_sum_le S _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hf_bound _) (norm_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
    (fun j ↦ M * ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at hcs
  calc ‖walnutPeriod φ a b S f n x‖ ^ 2
      ≤ (∑ j ∈ S, M * ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (S.card : ℝ) * ∑ j ∈ S, M ^ 2 * ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ ^ 2 := hcs
    _ = ((S.card : ℝ) * M ^ 2) * ∑ j ∈ S, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]

private lemma walnutPeriod_sq_summable {φ : ℝ → ℂ} {a b M : ℝ} (ha : 0 < a)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    {S : Finset ℤ} {f : ℝ → ℂ} (hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M) (x : ℝ) :
    Summable (fun n : ℤ ↦ ‖walnutPeriod φ a b S f n x‖ ^ 2) := by
  have hsum_j : Summable (fun n : ℤ ↦ ∑ j ∈ S, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ ^ 2) :=
    summable_sum fun j _ ↦ summable_norm_sq_shift_all ha hsum_diag (x + (j : ℝ) / b)
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ walnutPeriod_sq_le hf_bound n x)
    (hsum_j.mul_left ((S.card : ℝ) * M ^ 2))

private lemma walnutPeriod_aestronglyMeasurable {φ : ℝ → ℂ} {a b : ℝ} (hφ : MemLp φ 2 volume)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (S : Finset ℤ) (n : ℤ) :
    AEStronglyMeasurable (walnutPeriod φ a b S f n) volume :=
  Finset.aestronglyMeasurable_fun_sum S fun j _ ↦
    ((hf_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable).mul
      ((continuous_star.comp_aestronglyMeasurable
        (aestronglyMeasurable_shift_sub hφ ((n : ℝ) * a - (j : ℝ) / b))).congr
        (.of_forall fun x ↦ congrArg (fun t ↦ star (φ t)) (by ring)))

private lemma walnutPeriod_memLp {φ : ℝ → ℂ} (a : ℝ) {b : ℝ} (hφ : MemLp φ 2 volume) {f : ℝ → ℂ}
    (hf_cont : Continuous f) {M : ℝ} (hM_nonneg : 0 ≤ M) (hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M)
    (S : Finset ℤ) (n : ℤ) :
    MemLp (walnutPeriod φ a b S f n) 2 (volume.restrict (Set.Ioc 0 (1 / b))) := by
  refine memLp_finsetSum S fun j _ ↦ ?_
  have hterm_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ f (x + (j : ℝ) / b) * star (φ (x + (j : ℝ) / b - (n : ℝ) * a)))
      (volume.restrict (Set.Ioc 0 (1 / b))) :=
    (((hf_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable).mul
      ((continuous_star.comp_aestronglyMeasurable
        (aestronglyMeasurable_shift_sub hφ ((n : ℝ) * a - (j : ℝ) / b))).congr
        (.of_forall fun x ↦ congrArg (fun t ↦ star (φ t)) (by ring)))).mono_measure
      Measure.restrict_le_self
  have hφ_shift : MemLp (fun x : ℝ ↦ star (φ (x + (j : ℝ) / b - (n : ℝ) * a))) 2 volume :=
    ((hφ.comp_measurePreserving
      (measurePreserving_sub_right volume ((n : ℝ) * a - (j : ℝ) / b))).norm.mono'
      (continuous_star.comp_aestronglyMeasurable
        (aestronglyMeasurable_shift_sub hφ ((n : ℝ) * a - (j : ℝ) / b)))
      (.of_forall fun _ ↦ by simp)).ae_eq
      (.of_forall fun x ↦ congrArg (fun t ↦ star (φ t)) (by ring))
  have hM_mem : MemLp (fun x : ℝ ↦ M • star (φ (x + (j : ℝ) / b - (n : ℝ) * a))) 2
      (volume.restrict (Set.Ioc 0 (1 / b))) :=
    (hφ_shift.restrict (Set.Ioc 0 (1 / b))).const_smul M
  have hpt_le : ∀ x : ℝ, ‖f (x + (j : ℝ) / b) * star (φ (x + (j : ℝ) / b - (n : ℝ) * a))‖ ≤
      ‖M • star (φ (x + (j : ℝ) / b - (n : ℝ) * a))‖ := fun x ↦ by
    rw [norm_mul, norm_smul, Real.norm_of_nonneg hM_nonneg]
    exact mul_le_mul_of_nonneg_right (hf_bound _) (norm_nonneg _)
  exact hM_mem.norm.mono' hterm_meas (.of_forall hpt_le)

private lemma walnut_compact_fourierCoeff {φ : ℝ → ℂ} {a b : ℝ}
    (hb : 0 < b) (hφ : MemLp φ 2 volume) {f : ℝ → ℂ}
    (hf_mem : MemLp f 2 volume) {S : Finset ℤ}
    (hIco_vanish : ∀ j : ℤ, j ∉ S → ∀ y ∈ Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b), f y = 0)
    (n m : ℤ) :
    AddCircle.fourierCoeffOn (one_div_pos.mpr hb) (walnutPeriod φ a b S f n) m =
      (b : ℂ) * ⟪gaborSystemLp (hφ.toLp φ) a b (n, m), hf_mem.toLp f⟫_ℂ := by
  have hb_inv : 0 < 1 / b := one_div_pos.mpr hb
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, show 1 / (1 / b) = b by simp,
    intervalIntegral.integral_of_le hb_inv.le, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
    Complex.real_smul]
  congr 1
  have hinner_eq : ⟪gaborSystemLp (hφ.toLp φ) a b (n, m), hf_mem.toLp f⟫_ℂ =
      ∫ y : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) * (y : ℂ))) *
        star (φ (y - (n : ℝ) * a)) * f y ∂volume := by
    rw [gaborSystemLp_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (a * n) (b * m) hφ, hf_mem.coeFn_toLp] with
      y hy1 hy2
    simp only [RCLike.inner_apply, hy1, hy2, timeFreqShiftFun_apply, map_mul, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, Complex.ofReal_mul,
      Complex.ofReal_intCast, ← Complex.star_def]
    rw [show Complex.exp (2 * (Real.pi : ℂ) * -Complex.I * ((b : ℂ) * (m : ℂ)) * (y : ℂ)) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) * (y : ℂ))) by
        congr 1; ring,
      show y - a * (n : ℝ) = y - (n : ℝ) * a by ring]
    ring
  have hint_y : Integrable (fun y : ℝ ↦
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) * (y : ℂ))) *
        star (φ (y - (n : ℝ) * a)) * f y) volume := by
    have hprod : Integrable (fun y : ℝ ↦ star (φ (y - (n : ℝ) * a)) * f y) volume :=
      ((hφ.comp_measurePreserving (measurePreserving_sub_right volume ((n : ℝ) * a))).norm.mono'
        (continuous_star.comp_aestronglyMeasurable
          (aestronglyMeasurable_shift_sub hφ ((n : ℝ) * a)))
        (.of_forall fun _ ↦ by simp)).integrable_mul hf_mem
    refine hprod.norm.mono'
      (((by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
          (b : ℂ) * (m : ℂ) * (y : ℂ)))).aestronglyMeasurable.mul
        hprod.aestronglyMeasurable).congr (.of_forall fun y ↦ by
          dsimp only [Pi.mul_apply]; ring))
      (.of_forall fun y ↦ by
        have hexp1 : ‖Complex.exp
            (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) * (y : ℂ)))‖ = 1 := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) * (y : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * ((b * (m : ℝ) : ℝ) : ℂ) * (y : ℂ) by
              push_cast; ring]
          exact norm_exp_neg_two_pi_I_mul (b * m) y
        rw [mul_assoc, norm_mul, hexp1, one_mul])
  have hsum_y := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_div hb)
    hint_y.integrableOn
  rw [iUnion_Ico_div hb, Measure.restrict_univ] at hsum_y
  rw [hinner_eq, ← hsum_y.tsum_eq]
  rw [tsum_eq_sum (s := S) fun j hj ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
    simp [hIco_vanish j hj y hy]]
  simp_rw [setIntegral_Ico_add_div _ b]
  have hint_j : ∀ j ∈ S, IntegrableOn (fun x : ℝ ↦
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) *
        ((x + (j : ℝ) / b : ℝ) : ℂ))) *
        star (φ (x + (j : ℝ) / b - (n : ℝ) * a)) * f (x + (j : ℝ) / b))
      (Set.Ico 0 (1 / b)) volume := fun j _ ↦ by
    rw [← preimage_Ico_add_div b j]
    exact ((measurePreserving_add_right volume ((j : ℝ) / b)).integrableOn_comp_preimage
      (measurableEmbedding_addRight ((j : ℝ) / b))).mpr hint_y.integrableOn
  rw [← integral_finsetSum S hint_j]
  refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
  simp only [walnutPeriod, AddCircle.fourier_coe_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) /
        ((1 / b : ℝ) : ℂ)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) *
        ((x + (j : ℝ) / b : ℝ) : ℂ))) := by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) *
          ((x + (j : ℝ) / b : ℝ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / ((1 / b : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((-(m * j) : ℤ) : ℂ) by
        push_cast; field_simp [hb.ne']; ring,
      Complex.exp_add, exp_two_pi_I_int_mul, mul_one]
  rw [hexp]; ring

private lemma walnut_compact_lint_fin {φ : ℝ → ℂ} {a b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume) (hB : 0 < B)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hdiag_bd : ∀ y : ℝ, (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2) ≤ B * b)
    {f : ℝ → ℂ} {M : ℝ} (hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M) (S : Finset ℤ) :
    ∑' n : ℤ, ∫⁻ x in Set.Ico 0 (1 / b), ‖‖walnutPeriod φ a b S f n x‖ ^ 2‖ₑ ∂volume < ⊤ := by
  have hmeas_j : ∀ (n j : ℤ), AEMeasurable
      (fun x : ℝ ↦ ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ₑ ^ 2)
      (volume.restrict (Set.Ico 0 (1 / b))) := fun n j ↦
    (((aestronglyMeasurable_shift_sub hφ ((n : ℝ) * a - (j : ℝ) / b)).congr
      (.of_forall fun x ↦ congrArg φ (by ring))).mono_measure
      Measure.restrict_le_self).eNorm.pow_const 2
  have hdom_j : ∀ j ∈ S, ∑' n : ℤ, ∫⁻ x in Set.Ico 0 (1 / b),
      ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ₑ ^ 2 ∂volume ≤ ENNReal.ofReal B := fun j _ ↦ by
    rw [← lintegral_tsum fun n ↦ hmeas_j n j]
    calc ∫⁻ x in Set.Ico 0 (1 / b), ∑' n : ℤ, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ₑ ^ 2 ∂volume
        ≤ ∫⁻ _ in Set.Ico 0 (1 / b), ENNReal.ofReal (B * b) ∂volume := by
          refine setLIntegral_mono' measurableSet_Ico fun x _ ↦ ?_
          have hsum_x := summable_norm_sq_shift_all ha hsum_diag (x + (j : ℝ) / b)
          have hts_eq : ∑' n : ℤ, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ₑ ^ 2 =
              ENNReal.ofReal (∑' n : ℤ, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ ^ 2) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_x]
            exact tsum_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          exact hts_eq.symm ▸ ENNReal.ofReal_le_ofReal (hdiag_bd (x + (j : ℝ) / b))
      _ = ENNReal.ofReal (B * b) * ENNReal.ofReal (1 / b) := by
          rw [setLIntegral_const, Real.volume_Ico, sub_zero]
      _ = ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hB.le hb.le)]
          congr 1; field_simp [hb.ne']
  have hstep_n : ∀ n : ℤ, ∫⁻ x in Set.Ico 0 (1 / b), ‖‖walnutPeriod φ a b S f n x‖ ^ 2‖ₑ ∂volume ≤
      ENNReal.ofReal ((S.card : ℝ) * M ^ 2) * ∑ j ∈ S,
        ∫⁻ x in Set.Ico 0 (1 / b), ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ₑ ^ 2 ∂volume := fun n ↦ by
    calc ∫⁻ x in Set.Ico 0 (1 / b), ‖‖walnutPeriod φ a b S f n x‖ ^ 2‖ₑ ∂volume
        ≤ ∫⁻ x in Set.Ico 0 (1 / b), ENNReal.ofReal ((S.card : ℝ) * M ^ 2) *
            ∑ j ∈ S, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ₑ ^ 2 ∂volume := by
          refine setLIntegral_mono' measurableSet_Ico fun x _ ↦ ?_
          rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
          refine (ENNReal.ofReal_le_ofReal (walnutPeriod_sq_le hf_bound n x)).trans_eq ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ = ENNReal.ofReal ((S.card : ℝ) * M ^ 2) * ∑ j ∈ S,
            ∫⁻ x in Set.Ico 0 (1 / b), ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ₑ ^ 2 ∂volume := by
          rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum S fun j _ ↦ hmeas_j n j),
            lintegral_finsetSum' S fun j _ ↦ hmeas_j n j]
  calc ∑' n : ℤ, ∫⁻ x in Set.Ico 0 (1 / b), ‖‖walnutPeriod φ a b S f n x‖ ^ 2‖ₑ ∂volume
      ≤ ∑' n : ℤ, ENNReal.ofReal ((S.card : ℝ) * M ^ 2) * ∑ j ∈ S,
          ∫⁻ x in Set.Ico 0 (1 / b), ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ₑ ^ 2 ∂volume :=
        tsum_le_tsum hstep_n
    _ = ENNReal.ofReal ((S.card : ℝ) * M ^ 2) * ∑ j ∈ S, ∑' n : ℤ,
          ∫⁻ x in Set.Ico 0 (1 / b), ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ₑ ^ 2 ∂volume := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    _ ≤ ENNReal.ofReal ((S.card : ℝ) * M ^ 2) * ∑ j ∈ S, ENNReal.ofReal B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdom_j) zero_le
    _ < ⊤ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)

private lemma walnut_compact_row_hasSum {φ : ℝ → ℂ} (a : ℝ) {b : ℝ}
    (hb : 0 < b) (hφ : MemLp φ 2 volume) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_mem : MemLp f 2 volume)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M)
    {S : Finset ℤ}
    (hIco_vanish : ∀ j : ℤ, j ∉ S → ∀ y ∈ Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b), f y = 0)
    (n : ℤ) :
    HasSum (fun m : ℤ ↦ ‖⟪gaborSystemLp (hφ.toLp φ) a b (n, m), hf_mem.toLp f⟫_ℂ‖ ^ 2)
      (b⁻¹ * ∫ x in Set.Ico 0 (1 / b), ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume) := by
  have hb_inv : 0 < 1 / b := one_div_pos.mpr hb
  have hP := AddCircle.hasSum_sq_fourierCoeffOn hb_inv
    (walnutPeriod_memLp a hφ hf_cont hM_nonneg hf_bound S n)
  simp_rw [walnut_compact_fourierCoeff hb hφ hf_mem hIco_vanish n] at hP
  rw [show (1 / b - 0)⁻¹ = b by simp, smul_eq_mul, intervalIntegral.integral_of_le hb_inv.le,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP
  have hP' := hP.mul_left (b ^ 2)⁻¹
  rw [show (b ^ 2)⁻¹ * (b * ∫ x in Set.Ico 0 (1 / b), ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume) =
      b⁻¹ * ∫ x in Set.Ico 0 (1 / b), ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume by
    field_simp [hb.ne']] at hP'
  refine hP'.congr_fun fun m ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, mul_pow]
  field_simp [hb.ne']

private lemma walnut_compact_hint_F {φ : ℝ → ℂ} {a b B : ℝ}
    (ha : 0 < a) (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hdiag_bd : ∀ y : ℝ, (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2) ≤ B * b)
    {f : ℝ → ℂ} (hf_cont : Continuous f) {M : ℝ} (hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M)
    (S : Finset ℤ) :
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2)
      (Set.Ico 0 (1 / b)) volume := by
  have hFn_meas : ∀ n : ℤ, AEStronglyMeasurable
      (fun x : ℝ ↦ ‖walnutPeriod φ a b S f n x‖ ^ 2) (volume.restrict (Set.Ico 0 (1 / b))) :=
    fun n ↦ (((walnutPeriod_aestronglyMeasurable hφ hf_cont S n).norm.pow 2).mono_measure
      Measure.restrict_le_self)
  refine (integrableOn_const (C := (S.card : ℝ) * M ^ 2 * (S.card : ℝ) * (B * b))
    (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top.ne)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(N : ℤ)) N)
        fun n _ ↦ hFn_meas n)
      (.of_forall fun x ↦ tendsto_sum_Icc_of_hasSum
        (walnutPeriod_sq_summable ha hsum_diag hf_bound x).hasSum))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have hsum_j : Summable (fun n : ℤ ↦ ∑ j ∈ S, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ ^ 2) :=
    summable_sum fun j _ ↦ summable_norm_sq_shift_all ha hsum_diag (x + (j : ℝ) / b)
  have hdom_n := hsum_j.mul_left ((S.card : ℝ) * M ^ 2)
  have hts : (∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2) ≤ ((S.card : ℝ) * M ^ 2) *
      ∑ j ∈ S, ∑' n : ℤ, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ ^ 2 := by
    refine ((walnutPeriod_sq_summable ha hsum_diag hf_bound x).tsum_le_tsum
      (fun n ↦ walnutPeriod_sq_le hf_bound n x) hdom_n).trans_eq ?_
    rw [tsum_mul_left]
    congr 1
    exact Summable.tsum_finsetSum
      (f := fun (j : ℤ) (n : ℤ) ↦ ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ ^ 2)
      fun j _ ↦ summable_norm_sq_shift_all ha hsum_diag (x + (j : ℝ) / b)
  calc (∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2)
      ≤ ((S.card : ℝ) * M ^ 2) * ∑ j ∈ S, ∑' n : ℤ, ‖φ (x + (j : ℝ) / b - (n : ℝ) * a)‖ ^ 2 :=
        hts
    _ ≤ ((S.card : ℝ) * M ^ 2) * ∑ _j ∈ S, (B * b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hdiag_bd (x + (j : ℝ) / b))
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = (S.card : ℝ) * M ^ 2 * (S.card : ℝ) * (B * b) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma walnut_compact_parseval {φ : ℝ → ℂ} {a b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume) (hB : 0 < B)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hdiag_bd : ∀ y : ℝ, (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2) ≤ B * b)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_mem : MemLp f 2 volume)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M)
    {S : Finset ℤ}
    (hIco_vanish : ∀ j : ℤ, j ∉ S → ∀ y ∈ Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b), f y = 0) :
    Summable (fun nm : ℤ × ℤ ↦ ‖⟪gaborSystemLp (hφ.toLp φ) a b nm, hf_mem.toLp f⟫_ℂ‖ ^ 2) ∧
      (∑' nm : ℤ × ℤ, ‖⟪gaborSystemLp (hφ.toLp φ) a b nm, hf_mem.toLp f⟫_ℂ‖ ^ 2) =
        b⁻¹ * ∫ x in Set.Ico 0 (1 / b), ∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume ∧
      IntegrableOn (fun x : ℝ ↦ ∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2)
        (Set.Ico 0 (1 / b)) volume := by
  have hrow := fun n ↦ walnut_compact_row_hasSum a hb hφ hf_cont hf_mem hM_nonneg hf_bound
    hIco_vanish n
  have hlint_fin := walnut_compact_lint_fin ha hb hφ hB hsum_diag hdiag_bd hf_bound S
  have houter_summable : Summable (fun n : ℤ ↦
      b⁻¹ * ∫ x in Set.Ico 0 (1 / b), ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume) := by
    have heq : ∀ n : ℤ,
        ENNReal.ofReal (∫ x in Set.Ico 0 (1 / b), ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume) =
        ∫⁻ x in Set.Ico 0 (1 / b), ‖‖walnutPeriod φ a b S f n x‖ ^ 2‖ₑ ∂volume := fun n ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal
        (by rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
            exact (walnutPeriod_memLp a hφ hf_cont hM_nonneg hf_bound S n).norm.integrable_sq)
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    exact ((ENNReal.summable_toReal (by simpa only [heq] using hlint_fin.ne)).congr fun _ ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)).mul_left b⁻¹
  have hsum_prod : Summable
      (fun nm : ℤ × ℤ ↦ ‖⟪gaborSystemLp (hφ.toLp φ) a b nm, hf_mem.toLp f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
      ⟨fun n ↦ (hrow n).summable, by simpa only [fun n ↦ (hrow n).tsum_eq] using houter_summable⟩
  have htsum_eq : (∑' nm : ℤ × ℤ,
      ‖⟪gaborSystemLp (hφ.toLp φ) a b nm, hf_mem.toLp f⟫_ℂ‖ ^ 2) =
      b⁻¹ * ∫ x in Set.Ico 0 (1 / b), ∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume := by
    rw [hsum_prod.tsum_prod]; simp_rw [(hrow _).tsum_eq, tsum_mul_left]
    congr 1
    exact (integral_tsum (fun n ↦
      ((walnutPeriod_aestronglyMeasurable hφ hf_cont S n).norm.pow 2).mono_measure
        Measure.restrict_le_self)
      hlint_fin.ne).symm
  exact ⟨hsum_prod, htsum_eq, walnut_compact_hint_F ha hφ hsum_diag hdiag_bd hf_cont hf_bound S⟩

private lemma walnut_compact_fib_pt {φ : ℝ → ℂ} {a b M : ℝ} (ha : 0 < a)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    {S : Finset ℤ} {f : ℝ → ℂ} (hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M) (x : ℝ) :
    ((∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ S, ∑ l ∈ S, f (x + (j : ℝ) / b) * star (f (x + (l : ℝ) / b)) *
        walnutCoeff φ a b (l - j) (x + (l : ℝ) / b) := by
  simp_rw [← Complex.ofRealCLM_apply]
  rw [Complex.ofRealCLM.map_tsum (walnutPeriod_sq_summable ha hsum_diag hf_bound x)]
  simp only [Complex.ofRealCLM_apply]
  have hterm_eq : ∀ n : ℤ, ((‖walnutPeriod φ a b S f n x‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ S, ∑ l ∈ S, (f (x + (j : ℝ) / b) * star (f (x + (l : ℝ) / b))) *
        (φ (x + (l : ℝ) / b - (n : ℝ) * a) *
          star (φ (x + (l : ℝ) / b - (n : ℝ) * a - ((l - j : ℤ) : ℝ) / b))) := fun n ↦ by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
    dsimp only [walnutPeriod]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_mul', star_star, show x + (l : ℝ) / b - (n : ℝ) * a - ((l - j : ℤ) : ℝ) / b =
      x + (j : ℝ) / b - (n : ℝ) * a by push_cast; ring]
    ring
  simp_rw [hterm_eq]
  have hsum_jl : ∀ j l : ℤ, Summable (fun n : ℤ ↦
      (f (x + (j : ℝ) / b) * star (f (x + (l : ℝ) / b))) *
        (φ (x + (l : ℝ) / b - (n : ℝ) * a) *
          star (φ (x + (l : ℝ) / b - (n : ℝ) * a - ((l - j : ℤ) : ℝ) / b)))) := fun j l ↦
    (summable_walnut_term_all ha hsum_diag b (l - j) (x + (l : ℝ) / b)).mul_left _
  rw [Summable.tsum_finsetSum fun j _ ↦ summable_sum fun l _ ↦ hsum_jl j l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Summable.tsum_finsetSum fun l _ ↦ hsum_jl j l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [tsum_mul_left, walnutCoeff_apply, mul_assoc]

private lemma walnut_compact_expand_K0 {φ : ℝ → ℂ} {a b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hcoeff_bd : ∀ (k : ℤ) (y : ℝ), ‖walnutCoeff φ a b k y‖ ≤ B * b)
    (hdiag_bd : ∀ y : ℝ, (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2) ≤ B * b)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_mem : MemLp f 2 volume)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M)
    {S K₀ : Finset ℤ} (hzero_K0 : (0 : ℤ) ∈ K₀)
    (hSK : ∀ l ∈ S, S.image (fun j : ℤ ↦ l - j) ⊆ K₀)
    (hS_vanish : ∀ x ∈ Set.Icc (0 : ℝ) (1 / b), ∀ j : ℤ, j ∉ S → f (x + (j : ℝ) / b) = 0)
    (hIco_vanish : ∀ j : ℤ, j ∉ S → ∀ y ∈ Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b), f y = 0)
    (hint_F : IntegrableOn (fun x : ℝ ↦ ∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2)
      (Set.Ico 0 (1 / b)) volume) :
    (∀ k : ℤ, Integrable (fun y : ℝ ↦
      f (y - (k : ℝ) / b) * star (f y) * walnutCoeff φ a b k y) volume) ∧
    (b⁻¹ * ∫ x in Set.Ico 0 (1 / b), ∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume) =
      b⁻¹ * ((∫ y : ℝ, ‖f y‖ ^ 2 * (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2) ∂volume) +
        ∑ k ∈ K₀.erase 0, (∫ y : ℝ, f (y - (k : ℝ) / b) * star (f y) *
          walnutCoeff φ a b k y ∂volume).re) := by
  have hint_kl : ∀ k l : ℤ, IntegrableOn (fun x : ℝ ↦
      f (x + ((l - k : ℤ) : ℝ) / b) * star (f (x + (l : ℝ) / b)) *
        walnutCoeff φ a b k (x + (l : ℝ) / b)) (Set.Ico 0 (1 / b)) volume := fun k l ↦ by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
        f (x + ((l - k : ℤ) : ℝ) / b) * star (f (x + (l : ℝ) / b)) *
          walnutCoeff φ a b k (x + (l : ℝ) / b)) (volume.restrict (Set.Ico 0 (1 / b))) :=
      ((((hf_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
        (continuous_star.comp
          (hf_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable).mul
        ((aestronglyMeasurable_walnutCoeff ha hφ hsum_diag b k).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume ((l : ℝ) / b)).quasiMeasurePreserving))).mono_measure
        Measure.restrict_le_self
    refine (integrableOn_const (C := M ^ 2 * (B * b))
      (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top.ne)).mono' hmeas
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_mul, norm_star]
    have hff : ‖f (x + ((l - k : ℤ) : ℝ) / b)‖ * ‖f (x + (l : ℝ) / b)‖ ≤ M ^ 2 := by
      nlinarith [hf_bound (x + ((l - k : ℤ) : ℝ) / b), hf_bound (x + (l : ℝ) / b),
        norm_nonneg (f (x + ((l - k : ℤ) : ℝ) / b)), norm_nonneg (f (x + (l : ℝ) / b))]
    exact mul_le_mul hff (hcoeff_bd k (x + (l : ℝ) / b)) (norm_nonneg _) (sq_nonneg M)
  have hint_k : ∀ k : ℤ, Integrable (fun y : ℝ ↦
      f (y - (k : ℝ) / b) * star (f y) * walnutCoeff φ a b k y) volume := fun k ↦ by
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
        f (y - (k : ℝ) / b) * star (f y) * walnutCoeff φ a b k y) volume :=
      ((hf_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        (continuous_star.comp hf_cont).aestronglyMeasurable).mul
        (aestronglyMeasurable_walnutCoeff ha hφ hsum_diag b k)
    refine ((hf_cont.integrable_of_hasCompactSupport hf_supp).norm.const_mul (M * (B * b))).mono'
      hmeas (.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul, norm_star]
    calc ‖f (y - (k : ℝ) / b)‖ * ‖f y‖ * ‖walnutCoeff φ a b k y‖
        ≤ (M * ‖f y‖) * (B * b) := mul_le_mul
          (mul_le_mul_of_nonneg_right (hf_bound _) (norm_nonneg _))
          (hcoeff_bd k y) (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg _))
      _ = M * (B * b) * ‖f y‖ := by ring
  have hsum_eq_K0 : ((∫ x in Set.Ico 0 (1 / b),
        ∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume : ℝ) : ℂ) =
      ∑ k ∈ K₀, ∫ y : ℝ, f (y - (k : ℝ) / b) * star (f y) * walnutCoeff φ a b k y ∂volume := by
    rw [show ((∫ x in Set.Ico 0 (1 / b), ∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume : ℝ) :
        ℂ) = Complex.ofRealCLM (∫ x in Set.Ico 0 (1 / b),
          ∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2 ∂volume) from rfl,
      ← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_F]
    simp only [Complex.ofRealCLM_apply]
    have hpt_K0 : ∀ x ∈ Set.Ico (0 : ℝ) (1 / b),
        ((∑' n : ℤ, ‖walnutPeriod φ a b S f n x‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ K₀, ∑ l ∈ S, f (x + ((l - k : ℤ) : ℝ) / b) * star (f (x + (l : ℝ) / b)) *
          walnutCoeff φ a b k (x + (l : ℝ) / b) := fun x hx ↦ by
      rw [walnut_compact_fib_pt ha hsum_diag hf_bound x, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have himg : (∑ j ∈ S, f (x + (j : ℝ) / b) * star (f (x + (l : ℝ) / b)) *
            walnutCoeff φ a b (l - j) (x + (l : ℝ) / b)) =
          ∑ k ∈ S.image (fun j : ℤ ↦ l - j),
            f (x + ((l - k : ℤ) : ℝ) / b) * star (f (x + (l : ℝ) / b)) *
              walnutCoeff φ a b k (x + (l : ℝ) / b) := by
        rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [sub_sub_cancel]
      rw [himg]
      refine Finset.sum_subset (hSK l hl) fun k _ hnot ↦ ?_
      have hj_not : l - k ∉ S := fun hmem ↦ hnot (Finset.mem_image.mpr ⟨l - k, hmem, by ring⟩)
      rw [hS_vanish x (Set.Ico_subset_Icc_self hx) (l - k) hj_not, zero_mul, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ico hpt_K0,
      integral_finsetSum K₀ fun k _ ↦ integrable_finsetSum S fun l _ ↦ hint_kl k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum S fun l _ ↦ hint_kl k l]
    have hsum_l := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_div hb)
      (hint_k k).integrableOn
    rw [iUnion_Ico_div hb, Measure.restrict_univ] at hsum_l
    rw [← hsum_l.tsum_eq, tsum_eq_sum (s := S) fun l hl ↦
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        simp [hIco_vanish l hl y hy]]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [setIntegral_Ico_add_div _ b l]
    exact setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by
      rw [show x + (l : ℝ) / b - (k : ℝ) / b = x + ((l - k : ℤ) : ℝ) / b by push_cast; ring]
  have hre := congrArg Complex.re hsum_eq_K0
  rw [Complex.ofReal_re, ← Finset.add_sum_erase K₀ _ hzero_K0, Complex.add_re,
    Complex.re_sum] at hre
  refine ⟨hint_k, ?_⟩
  congr 1
  refine hre.trans ?_
  congr 1
  have hk0_eq : (fun y : ℝ ↦ f (y - (0 : ℤ) / b) * star (f y) * walnutCoeff φ a b 0 y) =
      fun y : ℝ ↦ Complex.ofRealCLM (‖f y‖ ^ 2 * (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2)) :=
    funext fun y ↦ by
      simp only [Int.cast_zero, zero_div, sub_zero, Complex.ofRealCLM_apply]
      rw [walnutCoeff_zero_eq_tsum]
      simp_rw [← Complex.ofRealCLM_apply]
      rw [← Complex.ofRealCLM.map_tsum (summable_norm_sq_shift_all ha hsum_diag y),
        Complex.ofRealCLM_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
      rfl
  have hint_D : Integrable
      (fun y : ℝ ↦ ‖f y‖ ^ 2 * (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2)) volume :=
    (hf_mem.norm.integrable_sq.const_mul (B * b)).mono'
      ((hf_mem.norm.integrable_sq.aestronglyMeasurable).mul
        (aestronglyMeasurable_diag_shift ha hφ hsum_diag))
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)),
          mul_comm (B * b)]
        exact mul_le_mul_of_nonneg_left (hdiag_bd y) (sq_nonneg _))
  rw [hk0_eq, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_D,
    Complex.ofRealCLM_apply, Complex.ofReal_re]

private lemma walnut_compact_continuous_bounds {φ : ℝ → ℂ} {a b A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume) (hA : 0 < A) (hAB : A ≤ B)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Icc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hlow : ∀ x ∈ Set.Icc 0 a, A * b ≤ walnutLower φ a b x)
    (hupp : ∀ x ∈ Set.Icc 0 a, walnutUpper φ a b x ≤ B * b)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    let hf_mem := hf_cont.memLp_of_hasCompactSupport (p := 2) (μ := volume) hf_supp
    Summable (fun nm : ℤ × ℤ ↦ ‖⟪gaborSystemLp (hφ.toLp φ) a b nm, hf_mem.toLp f⟫_ℂ‖ ^ 2) ∧
      A * ‖hf_mem.toLp f‖ ^ 2 ≤
        (∑' nm : ℤ × ℤ, ‖⟪gaborSystemLp (hφ.toLp φ) a b nm, hf_mem.toLp f⟫_ℂ‖ ^ 2) ∧
      (∑' nm : ℤ × ℤ, ‖⟪gaborSystemLp (hφ.toLp φ) a b nm, hf_mem.toLp f⟫_ℂ‖ ^ 2) ≤
        B * ‖hf_mem.toLp f‖ ^ 2 := by
  intro hf_mem
  have hB : 0 < B := hA.trans_le hAB
  obtain ⟨R₀, hR₀⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hf_vanish : ∀ y : ℝ, y ∉ Set.Icc (-R) R → f y = 0 := fun y hy ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hcb : y ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hcb
    exact hy ⟨by linarith [le_max_left R₀ 1], by linarith [le_max_left R₀ 1]⟩
  obtain ⟨M₀, hM₀⟩ := hf_cont.bounded_above_of_compact_support hf_supp
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hf_bound : ∀ y : ℝ, ‖f y‖ ≤ M := fun y ↦ (hM₀ y).trans (le_max_left M₀ 0)
  let N : ℕ := ⌈R * b + 1⌉₊
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let K₀ : Finset ℤ := Finset.Icc (-2 * (N : ℤ)) (2 * (N : ℤ))
  have hS_vanish : ∀ x ∈ Set.Icc (0 : ℝ) (1 / b), ∀ j : ℤ, j ∉ S →
      f (x + (j : ℝ) / b) = 0 := fun x hx j hj ↦ by
    by_contra hnz
    have hIcc : x + (j : ℝ) / b ∈ Set.Icc (-R) R := by
      by_contra hnot; exact hnz (hf_vanish _ hnot)
    have hjb_lo : -R - 1 / b ≤ (j : ℝ) / b := by linarith [hIcc.1, hx.2]
    have hjb_hi : (j : ℝ) / b ≤ R := by linarith [hIcc.2, hx.1]
    have hj_lo : -(R * b + 1) ≤ (j : ℝ) := by
      have h1 := (le_div_iff₀ hb).mp hjb_lo
      rw [sub_mul, one_div_mul_cancel hb.ne'] at h1; linarith
    have hj_hi : (j : ℝ) ≤ R * b := (div_le_iff₀ hb).mp hjb_hi
    have hN_ge : R * b + 1 ≤ ((N : ℤ) : ℝ) := by
      simpa only [Int.cast_natCast] using Nat.le_ceil (R * b + 1)
    have hj_lo' : -(N : ℤ) ≤ j := by exact_mod_cast (by linarith : (-((N : ℤ) : ℝ)) ≤ (j : ℝ))
    have hj_hi' : j ≤ (N : ℤ) := by exact_mod_cast (by linarith : (j : ℝ) ≤ ((N : ℤ) : ℝ))
    exact hj (Finset.mem_Icc.mpr ⟨hj_lo', hj_hi'⟩)
  have hIco_vanish : ∀ j : ℤ, j ∉ S → ∀ y ∈ Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b),
      f y = 0 := fun j hj y hy ↦ by
    have hdiff : y - (j : ℝ) / b ∈ Set.Icc (0 : ℝ) (1 / b) :=
      ⟨sub_nonneg.mpr hy.1,
        by linarith [hy.2, show ((j : ℝ) + 1) / b = (j : ℝ) / b + 1 / b by ring]⟩
    simpa only [sub_add_cancel] using hS_vanish (y - (j : ℝ) / b) hdiff j hj
  have hzero_K0 : (0 : ℤ) ∈ K₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSK : ∀ l ∈ S, S.image (fun j : ℤ ↦ l - j) ⊆ K₀ := fun l hl k hk ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hj' := Finset.mem_Icc.mp hj
    have hl' := Finset.mem_Icc.mp hl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨hsum_prod, htsum_eq, hint_F⟩ := walnut_compact_parseval ha hb hφ hB hsum_diag
    (fun y ↦ (walnut_bounds_all ha hsum_k hlow hupp y).2.2.2.1) hf_cont hf_mem hM_nonneg
    hf_bound hIco_vanish
  obtain ⟨hint_k, hexp_K0⟩ := walnut_compact_expand_K0 ha hb hφ hsum_diag
    (fun k y ↦ (walnut_bounds_all ha hsum_k hlow hupp y).2.2.2.2 k)
    (fun y ↦ (walnut_bounds_all ha hsum_k hlow hupp y).2.2.2.1) hf_cont hf_supp hf_mem
    hM_nonneg hf_bound hzero_K0 hSK hS_vanish hIco_vanish hint_F
  have hsplit_re : (∑' nm : ℤ × ℤ,
      ‖⟪gaborSystemLp (hφ.toLp φ) a b nm, hf_mem.toLp f⟫_ℂ‖ ^ 2) =
      b⁻¹ * ((∫ y : ℝ, ‖f y‖ ^ 2 * (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2) ∂volume) +
        ∑ k ∈ K₀.erase 0, (∫ y : ℝ, f (y - (k : ℝ) / b) * star (f y) *
          walnutCoeff φ a b k y ∂volume).re) := htsum_eq.trans hexp_K0
  have hint_sq_coeff : ∀ k : ℤ, Integrable (fun y : ℝ ↦
      ‖f y‖ ^ 2 * ‖walnutCoeff φ a b k y‖) volume := fun k ↦
    (hf_mem.norm.integrable_sq.const_mul (B * b)).mono'
      (hf_mem.norm.integrable_sq.aestronglyMeasurable.mul
        (aestronglyMeasurable_walnutCoeff ha hφ hsum_diag b k).norm)
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), mul_comm (B * b)]
        exact mul_le_mul_of_nonneg_left
          ((walnut_bounds_all ha hsum_k hlow hupp y).2.2.2.2 k) (sq_nonneg _))
  have hint_D : Integrable
      (fun y : ℝ ↦ ‖f y‖ ^ 2 * (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2)) volume :=
    (hf_mem.norm.integrable_sq.const_mul (B * b)).mono'
      (hf_mem.norm.integrable_sq.aestronglyMeasurable.mul
        (aestronglyMeasurable_diag_shift ha hφ hsum_diag))
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)),
          mul_comm (B * b)]
        exact mul_le_mul_of_nonneg_left
          (walnut_bounds_all ha hsum_k hlow hupp y).2.2.2.1 (sq_nonneg _))
  have hint_E : Integrable (fun y : ℝ ↦
      ‖f y‖ ^ 2 * ∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k y‖) volume :=
    (hf_mem.norm.integrable_sq.const_mul (B * b)).mono'
      (hf_mem.norm.integrable_sq.aestronglyMeasurable.mul
        (aestronglyMeasurable_offDiag ha hφ hsum_diag hsum_k hlow hupp))
      (.of_forall fun y ↦ by
        have hk := (walnut_bounds_all ha hsum_k hlow hupp y).1
        have hupp_y := (walnut_bounds_all ha hsum_k hlow hupp y).2.2.1
        have hsub_le : (∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k y‖) ≤ B * b :=
          ((Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun _ ↦ by split_ifs <;> simp [norm_nonneg]) hk).tsum_le_tsum
            (fun _ ↦ by split_ifs <;> simp [norm_nonneg]) hk).trans hupp_y
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)), mul_comm (B * b)]
        exact mul_le_mul_of_nonneg_left hsub_le (sq_nonneg _))
  have hR_bound : |∑ k ∈ K₀.erase 0, (∫ y : ℝ, f (y - (k : ℝ) / b) * star (f y) *
        walnutCoeff φ a b k y ∂volume).re| ≤
      ∫ y : ℝ, ‖f y‖ ^ 2 * (∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k y‖)
        ∂volume := by
    have hterm_le : ∀ k : ℤ,
        |(∫ y : ℝ, f (y - (k : ℝ) / b) * star (f y) * walnutCoeff φ a b k y ∂volume).re| ≤
          (1 / 2) * ∫ y : ℝ, ‖f y‖ ^ 2 * ‖walnutCoeff φ a b (-k) y‖ ∂volume +
            (1 / 2) * ∫ y : ℝ, ‖f y‖ ^ 2 * ‖walnutCoeff φ a b k y‖ ∂volume := fun k ↦ by
      have hint_shift : Integrable (fun y : ℝ ↦
          ‖f (y - (k : ℝ) / b)‖ ^ 2 * ‖walnutCoeff φ a b k y‖) volume := by
        have hmp := (hint_sq_coeff (-k)).comp_sub_right ((k : ℝ) / b)
        refine hmp.congr (.of_forall fun y ↦ ?_)
        dsimp only
        rw [← norm_walnutCoeff_add_div φ a b k (y - (k : ℝ) / b), sub_add_cancel]
      have h1 : |(∫ y : ℝ, f (y - (k : ℝ) / b) * star (f y) * walnutCoeff φ a b k y ∂volume).re| ≤
          ∫ y : ℝ, ‖f (y - (k : ℝ) / b) * star (f y) * walnutCoeff φ a b k y‖ ∂volume :=
        (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)
      have h2 : ∫ y : ℝ, ‖f (y - (k : ℝ) / b) * star (f y) * walnutCoeff φ a b k y‖ ∂volume ≤
          (1 / 2 : ℝ) * ∫ y : ℝ, ‖f y‖ ^ 2 * ‖walnutCoeff φ a b (-k) y‖ ∂volume +
            (1 / 2 : ℝ) * ∫ y : ℝ, ‖f y‖ ^ 2 * ‖walnutCoeff φ a b k y‖ ∂volume := by
        have h2' : ∫ y : ℝ, ‖f (y - (k : ℝ) / b) * star (f y) * walnutCoeff φ a b k y‖ ∂volume ≤
            ∫ y : ℝ, (1 / 2 : ℝ) * (‖f (y - (k : ℝ) / b)‖ ^ 2 * ‖walnutCoeff φ a b k y‖ +
              ‖f y‖ ^ 2 * ‖walnutCoeff φ a b k y‖) ∂volume := by
          refine integral_mono (hint_k k).norm
            ((hint_shift.add (hint_sq_coeff k)).const_mul (1 / 2)) fun y ↦ ?_
          rw [norm_mul, norm_mul, norm_star]
          nlinarith [sq_nonneg (‖f (y - (k : ℝ) / b)‖ - ‖f y‖),
            norm_nonneg (walnutCoeff φ a b k y)]
        rw [integral_const_mul, integral_add hint_shift (hint_sq_coeff k),
          ← integral_add_right_eq_self
            (fun y : ℝ ↦ ‖f (y - (k : ℝ) / b)‖ ^ 2 * ‖walnutCoeff φ a b k y‖) ((k : ℝ) / b)] at h2'
        simp_rw [add_sub_cancel_right, norm_walnutCoeff_add_div] at h2'
        exact h2'.trans_eq (mul_add _ _ _)
      exact h1.trans h2
    have hsymm : (∑ k ∈ K₀.erase 0, ∫ y : ℝ, ‖f y‖ ^ 2 * ‖walnutCoeff φ a b (-k) y‖ ∂volume) =
        ∑ k ∈ K₀.erase 0, ∫ y : ℝ, ‖f y‖ ^ 2 * ‖walnutCoeff φ a b k y‖ ∂volume :=
      Finset.sum_bij (fun k _ ↦ -k)
        (fun k hk ↦ by
          obtain ⟨hk0, hkI⟩ := Finset.mem_erase.mp hk
          have hkI' := Finset.mem_Icc.mp hkI
          exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hk0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨-k, by
          obtain ⟨hk0, hkI⟩ := Finset.mem_erase.mp hk
          have hkI' := Finset.mem_Icc.mp hkI
          exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hk0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
          neg_neg k⟩)
        (fun _ _ ↦ rfl)
    have hsum_le_off : ∀ y : ℝ, (∑ k ∈ K₀.erase 0, ‖walnutCoeff φ a b k y‖) ≤
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k y‖ := fun y ↦ by
      have hk := (walnut_bounds_all ha hsum_k hlow hupp y).1
      have hsub : Summable (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k y‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> simp [norm_nonneg]) hk
      rw [show (∑ k ∈ K₀.erase 0, ‖walnutCoeff φ a b k y‖) =
          ∑ k ∈ K₀.erase 0, (if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k y‖) from
        Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]]
      exact hsub.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
    have hint_K0 : Integrable
        (fun y : ℝ ↦ ‖f y‖ ^ 2 * ∑ k ∈ K₀.erase 0, ‖walnutCoeff φ a b k y‖) volume :=
      (integrable_finsetSum (K₀.erase 0) fun k _ ↦ hint_sq_coeff k).congr
        (.of_forall fun y ↦ by dsimp only; rw [Finset.mul_sum])
    calc |∑ k ∈ K₀.erase 0, (∫ y : ℝ, f (y - (k : ℝ) / b) * star (f y) *
            walnutCoeff φ a b k y ∂volume).re|
        ≤ ∑ k ∈ K₀.erase 0, |(∫ y : ℝ, f (y - (k : ℝ) / b) * star (f y) *
            walnutCoeff φ a b k y ∂volume).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ K₀.erase 0, ((1 / 2) * ∫ y : ℝ, ‖f y‖ ^ 2 * ‖walnutCoeff φ a b (-k) y‖ ∂volume +
            (1 / 2) * ∫ y : ℝ, ‖f y‖ ^ 2 * ‖walnutCoeff φ a b k y‖ ∂volume) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = ∑ k ∈ K₀.erase 0, ∫ y : ℝ, ‖f y‖ ^ 2 * ‖walnutCoeff φ a b k y‖ ∂volume := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsymm]; ring
      _ = ∫ y : ℝ, ‖f y‖ ^ 2 * ∑ k ∈ K₀.erase 0, ‖walnutCoeff φ a b k y‖ ∂volume := by
          rw [← integral_finsetSum _ fun k _ ↦ hint_sq_coeff k]
          exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [Finset.mul_sum])
      _ ≤ ∫ y : ℝ, ‖f y‖ ^ 2 * (∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k y‖)
            ∂volume :=
          integral_mono hint_K0 hint_E fun y ↦
            mul_le_mul_of_nonneg_left (hsum_le_off y) (sq_nonneg _)
  have hf_norm_sq : ∫ y : ℝ, ‖f y‖ ^ 2 ∂volume = ‖hf_mem.toLp f‖ ^ 2 := by
    have h := congrArg (RCLike.re (K := ℂ))
      (L2.inner_def (f := hf_mem.toLp f) (g := hf_mem.toLp f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner (hf_mem.toLp f) (hf_mem.toLp f))]
      at h
    calc ∫ y : ℝ, ‖f y‖ ^ 2 ∂volume
        = ∫ y : ℝ, ‖(hf_mem.toLp f : ℝ → ℂ) y‖ ^ 2 ∂volume :=
          integral_congr_ae (hf_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
      _ = ‖hf_mem.toLp f‖ ^ 2 := by simpa only [inner_self_eq_norm_sq] using h.symm
  obtain ⟨hR_lo, hR_hi⟩ := abs_le.mp hR_bound
  refine ⟨hsum_prod, ?_, ?_⟩
  · have hlow_int : A * ‖hf_mem.toLp f‖ ^ 2 ≤
        b⁻¹ * ∫ y : ℝ, ‖f y‖ ^ 2 * walnutLower φ a b y ∂volume := by
      rw [← hf_norm_sq, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono (hf_mem.norm.integrable_sq.const_mul A)
        (((hint_D.sub hint_E).const_mul b⁻¹).congr (.of_forall fun y ↦ by
          dsimp only [Pi.sub_apply]; rw [walnutLower_apply]; ring)) fun y ↦ ?_
      have hly := (walnut_bounds_all ha hsum_k hlow hupp y).2.1
      calc A * ‖f y‖ ^ 2
          = b⁻¹ * (‖f y‖ ^ 2 * (A * b)) := by field_simp [hb.ne']
        _ ≤ b⁻¹ * (‖f y‖ ^ 2 * walnutLower φ a b y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hly (sq_nonneg _))
              (inv_nonneg.mpr hb.le)
    refine hlow_int.trans ?_
    rw [hsplit_re]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb.le)
    calc ∫ y : ℝ, ‖f y‖ ^ 2 * walnutLower φ a b y ∂volume
        = (∫ y : ℝ, ‖f y‖ ^ 2 * (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2) ∂volume) -
            ∫ y : ℝ, ‖f y‖ ^ 2 *
              (∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k y‖) ∂volume := by
          simp_rw [walnutLower_apply, mul_sub]
          exact integral_sub hint_D hint_E
      _ ≤ _ := by linarith
  · have hupp_int : b⁻¹ * ∫ y : ℝ, ‖f y‖ ^ 2 * walnutUpper φ a b y ∂volume ≤
        B * ‖hf_mem.toLp f‖ ^ 2 := by
      rw [← hf_norm_sq, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono
        (((hint_D.add hint_E).const_mul b⁻¹).congr (.of_forall fun y ↦ by
          dsimp only [Pi.add_apply]
          rw [walnutUpper_eq_diag_add_offDiag (walnut_bounds_all ha hsum_k hlow hupp y).1]
          ring))
        (hf_mem.norm.integrable_sq.const_mul B) fun y ↦ ?_
      have huy := (walnut_bounds_all ha hsum_k hlow hupp y).2.2.1
      calc b⁻¹ * (‖f y‖ ^ 2 * walnutUpper φ a b y)
          ≤ b⁻¹ * (‖f y‖ ^ 2 * (B * b)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huy (sq_nonneg _))
              (inv_nonneg.mpr hb.le)
        _ = B * ‖f y‖ ^ 2 := by field_simp [hb.ne']
    refine le_trans ?_ hupp_int
    rw [hsplit_re]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb.le)
    calc (∫ y : ℝ, ‖f y‖ ^ 2 * (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2) ∂volume) +
            ∑ k ∈ K₀.erase 0, (∫ y : ℝ, f (y - (k : ℝ) / b) * star (f y) *
              walnutCoeff φ a b k y ∂volume).re
        ≤ (∫ y : ℝ, ‖f y‖ ^ 2 * (∑' n : ℤ, ‖φ (y - (n : ℝ) * a)‖ ^ 2) ∂volume) +
            ∫ y : ℝ, ‖f y‖ ^ 2 *
              (∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖walnutCoeff φ a b k y‖) ∂volume := by
          linarith
      _ = ∫ y : ℝ, ‖f y‖ ^ 2 * walnutUpper φ a b y ∂volume := by
          rw [← integral_add hint_D hint_E]
          exact integral_congr_ae (.of_forall fun y ↦ by
            dsimp only
            rw [walnutUpper_eq_diag_add_offDiag (walnut_bounds_all ha hsum_k hlow hupp y).1]
            ring)

/-! ### Walnut diagonal-dominance Gabor frame theorems -/

/-- **Walnut diagonal-dominance Gabor frame criterion** (explicit constant-bound form on `[0, a]`):
if `a, b > 0`, `φ ∈ L²(ℝ)`, the diagonal shift series `∑' n, ‖φ (x - n * a)‖ ^ 2` and the
correlation series `∑' k, ‖walnutCoeff φ a b k x‖` converge on `[0, a]`, and
`A * b ≤ walnutLower φ a b x` and `walnutUpper φ a b x ≤ B * b` for all `x ∈ [0, a]` with
`0 < A ≤ B`, then `gaborSystemLp (hφ.toLp φ) a b` is an `(A, B)`-Hilbert frame of `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_gaborSystemLp_of_walnut_le {φ : ℝ → ℂ} {a b A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume) (hA : 0 < A) (hAB : A ≤ B)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Icc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hlow : ∀ x ∈ Set.Icc 0 a, A * b ≤ walnutLower φ a b x)
    (hupp : ∀ x ∈ Set.Icc 0 a, walnutUpper φ a b x ≤ B * b) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp (hφ.toLp φ) a b) A B := by
  let v := gaborSystemLp (hφ.toLp φ) a b
  have hex_approx : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      ∃ s : ℕ → Lp ℂ 2 (volume : Measure ℝ), Tendsto s atTop (nhds g) ∧
        ∀ r : ℕ, Summable (fun nm : ℤ × ℤ ↦ ‖⟪v nm, s r⟫_ℂ‖ ^ 2) ∧
          A * ‖s r‖ ^ 2 ≤ (∑' nm : ℤ × ℤ, ‖⟪v nm, s r⟫_ℂ‖ ^ 2) ∧
          (∑' nm : ℤ × ℤ, ‖⟪v nm, s r⟫_ℂ‖ ^ 2) ≤ B * ‖s r‖ ^ 2 := fun g ↦ by
    have hstep : ∀ r : ℕ, ∃ (f : ℝ → ℂ) (hf : MemLp f 2 volume),
        dist (hf.toLp f) g ≤ ((r : ℝ) + 1)⁻¹ ∧
        Summable (fun nm : ℤ × ℤ ↦ ‖⟪v nm, hf.toLp f⟫_ℂ‖ ^ 2) ∧
        A * ‖hf.toLp f‖ ^ 2 ≤ (∑' nm : ℤ × ℤ, ‖⟪v nm, hf.toLp f⟫_ℂ‖ ^ 2) ∧
        (∑' nm : ℤ × ℤ, ‖⟪v nm, hf.toLp f⟫_ℂ‖ ^ 2) ≤ B * ‖hf.toLp f‖ ^ 2 := fun r ↦ by
      have hr_pos : (0 : ℝ) < ((r : ℝ) + 1)⁻¹ := by positivity
      obtain ⟨f, hf_supp, hnorm_le, hf_cont, hf_mem⟩ :=
        (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top
          (ENNReal.ofReal_pos.mpr hr_pos).ne'
      have hdist : dist (hf_mem.toLp f) g ≤ ((r : ℝ) + 1)⁻¹ := by
        rw [dist_comm, dist_edist, ← Lp.toLp_coeFn g (Lp.memLp g), Lp.edist_toLp_toLp]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le).trans_eq
          (ENNReal.toReal_ofReal hr_pos.le)
      exact ⟨f, hf_mem, hdist, walnut_compact_continuous_bounds ha hb hφ hA hAB hsum_diag
        hsum_k hlow hupp hf_cont hf_supp⟩
    choose f hf hdist hsum hlo hhi using hstep
    refine ⟨fun r ↦ (hf r).toLp (f r), ?_, fun r ↦ ⟨hsum r, hlo r, hhi r⟩⟩
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hdist
      (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hv_bessel : InnerProductSpace.IsBesselFamily ℂ v B := by
    refine InnerProductSpace.isBesselFamily_iff.mpr ⟨(hA.trans_le hAB).le, fun g ↦ ?_⟩
    obtain ⟨s, hs_lim, hs_bounds⟩ := hex_approx g
    have hfin : ∀ F : Finset (ℤ × ℤ), ∑ nm ∈ F, ‖⟪v nm, g⟫_ℂ‖ ^ 2 ≤ B * ‖g‖ ^ 2 := fun F ↦ by
      have hF_lim : Tendsto (fun r ↦ ∑ nm ∈ F, ‖⟪v nm, s r⟫_ℂ‖ ^ 2) atTop
          (nhds (∑ nm ∈ F, ‖⟪v nm, g⟫_ℂ‖ ^ 2)) :=
        tendsto_finsetSum F fun nm _ ↦
          (((continuous_inner.comp (continuous_const.prodMk continuous_id)).norm.pow 2).tendsto
            g).comp hs_lim
      have hB_lim : Tendsto (fun r ↦ B * ‖s r‖ ^ 2) atTop (nhds (B * ‖g‖ ^ 2)) :=
        ((continuous_const.mul (continuous_norm.pow 2) :
          Continuous fun x : Lp ℂ 2 volume ↦ B * ‖x‖ ^ 2).tendsto g).comp hs_lim
      exact le_of_tendsto_of_tendsto hF_lim hB_lim (.of_forall fun r ↦
        ((hs_bounds r).1.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans (hs_bounds r).2.2)
    have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, hAB, fun g ↦ ?_⟩
  refine ⟨hv_bessel.summable g, ?_, hv_bessel.tsum_le g⟩
  rw [← hv_bessel.norm_analysisCLM_apply_sq g]
  obtain ⟨s, hs_lim, hs_bounds⟩ := hex_approx g
  have hA_lim : Tendsto (fun r ↦ A * ‖s r‖ ^ 2) atTop (nhds (A * ‖g‖ ^ 2)) :=
    ((continuous_const.mul (continuous_norm.pow 2) :
      Continuous fun x : Lp ℂ 2 volume ↦ A * ‖x‖ ^ 2).tendsto g).comp hs_lim
  have hT_lim : Tendsto (fun r ↦ ‖hv_bessel.analysisCLM (s r)‖ ^ 2) atTop
      (nhds (‖hv_bessel.analysisCLM g‖ ^ 2)) :=
    ((continuous_pow 2).tendsto _).comp
      ((continuous_norm.tendsto _).comp ((hv_bessel.analysisCLM.continuous.tendsto g).comp hs_lim))
  exact le_of_tendsto_of_tendsto hA_lim hT_lim (.of_forall fun r ↦ by
    dsimp only
    rw [hv_bessel.norm_analysisCLM_apply_sq (s r)]
    exact (hs_bounds r).2.1)

/-- `IsGaborFrame` corollary of `isHilbertFrame_gaborSystemLp_of_walnut_le`. -/
theorem isGaborFrame_of_walnut_le {φ : ℝ → ℂ} {a b A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume) (hA : 0 < A) (hAB : A ≤ B)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Icc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hlow : ∀ x ∈ Set.Icc 0 a, A * b ≤ walnutLower φ a b x)
    (hupp : ∀ x ∈ Set.Icc 0 a, walnutUpper φ a b x ≤ B * b) :
    IsGaborFrame φ a b :=
  isGaborFrame_iff.mpr ⟨hφ, isGaborFrameLp_iff.mpr ⟨A, B,
    isHilbertFrame_gaborSystemLp_of_walnut_le ha hb hφ hA hAB hsum_diag hsum_k hlow hupp⟩⟩

private lemma walnut_Ioc_to_Icc {φ : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hsum_diag : ∀ x ∈ Set.Ioc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Ioc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖)) :
    (∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2)) ∧
      (∀ x ∈ Set.Icc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖)) ∧
      walnutLower φ a b '' Set.Ioc 0 a = walnutLower φ a b '' Set.Icc 0 a ∧
      walnutUpper φ a b '' Set.Ioc 0 a = walnutUpper φ a b '' Set.Icc 0 a := by
  have ha_mem : a ∈ Set.Ioc 0 a := ⟨ha, le_rfl⟩
  have h0_eq : (0 : ℝ) = a + (-1 : ℤ) * a := by simp
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have h1 := (Equiv.addRight (1 : ℤ)).summable_iff.mpr (hsum_diag a ha_mem)
      refine h1.congr fun n ↦ ?_
      simp only [Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_one]
      rw [show a - ((n : ℝ) + 1) * a = 0 - (n : ℝ) * a by ring]
    · exact hsum_diag x ⟨hx_pos, hx.2⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · refine (hsum_k a ha_mem).congr fun k ↦ ?_
      rw [h0_eq, walnutCoeff_add_int_mul]
    · exact hsum_k x ⟨hx_pos, hx.2⟩
  · refine Set.Subset.antisymm (Set.image_mono Set.Ioc_subset_Icc_self) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact ⟨a, ha_mem, by rw [h0_eq, walnutLower_add_int_mul]⟩
    · exact ⟨x, ⟨hx_pos, hx.2⟩, rfl⟩
  · refine Set.Subset.antisymm (Set.image_mono Set.Ioc_subset_Icc_self) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact ⟨a, ha_mem, by rw [h0_eq, walnutUpper_add_int_mul]⟩
    · exact ⟨x, ⟨hx_pos, hx.2⟩, rfl⟩

/-- Half-open interval variant `(0, a]` of `isHilbertFrame_gaborSystemLp_of_walnut_le`, deduced
via `a`-periodicity. -/
theorem isHilbertFrame_gaborSystemLp_of_walnut_Ioc_le {φ : ℝ → ℂ} {a b A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume) (hA : 0 < A) (hAB : A ≤ B)
    (hsum_diag : ∀ x ∈ Set.Ioc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Ioc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hlow : ∀ x ∈ Set.Ioc 0 a, A * b ≤ walnutLower φ a b x)
    (hupp : ∀ x ∈ Set.Ioc 0 a, walnutUpper φ a b x ≤ B * b) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp (hφ.toLp φ) a b) A B := by
  obtain ⟨hd, hk, _, _⟩ := walnut_Ioc_to_Icc ha hsum_diag hsum_k
  have ha_mem : a ∈ Set.Ioc 0 a := ⟨ha, le_rfl⟩
  have h0_eq : (0 : ℝ) = a + (-1 : ℤ) * a := by simp
  refine isHilbertFrame_gaborSystemLp_of_walnut_le ha hb hφ hA hAB hd hk
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [h0_eq, walnutLower_add_int_mul]; exact hlow a ha_mem
    · exact hlow x ⟨hx_pos, hx.2⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [h0_eq, walnutUpper_add_int_mul]; exact hupp a ha_mem
    · exact hupp x ⟨hx_pos, hx.2⟩

/-- `IsGaborFrame` corollary of `isHilbertFrame_gaborSystemLp_of_walnut_Ioc_le`. -/
theorem isGaborFrame_of_walnut_Ioc_le {φ : ℝ → ℂ} {a b A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume) (hA : 0 < A) (hAB : A ≤ B)
    (hsum_diag : ∀ x ∈ Set.Ioc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Ioc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hlow : ∀ x ∈ Set.Ioc 0 a, A * b ≤ walnutLower φ a b x)
    (hupp : ∀ x ∈ Set.Ioc 0 a, walnutUpper φ a b x ≤ B * b) :
    IsGaborFrame φ a b :=
  isGaborFrame_iff.mpr ⟨hφ, isGaborFrameLp_iff.mpr ⟨A, B,
    isHilbertFrame_gaborSystemLp_of_walnut_Ioc_le ha hb hφ hA hAB hsum_diag hsum_k hlow hupp⟩⟩

/-- **Walnut diagonal-dominance Gabor frame criterion (`sInf`/`sSup` form on `[0, a]`)**:
if `a, b > 0`, `φ ∈ L²(ℝ)`, the Walnut correlation series converge on `[0, a]`,
`walnutUpper φ a b` is bounded above on `[0, a]`, and
`0 < b⁻¹ * sInf (walnutLower φ a b '' Set.Icc 0 a)`, then `gaborSystemLp (hφ.toLp φ) a b` is a
Hilbert frame with bounds `b⁻¹ * sInf (walnutLower φ a b '' Set.Icc 0 a)` and
`b⁻¹ * sSup (walnutUpper φ a b '' Set.Icc 0 a)`. -/
theorem isHilbertFrame_gaborSystemLp_of_walnut {φ : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Icc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hbdd : BddAbove (walnutUpper φ a b '' Set.Icc 0 a))
    (hA : 0 < b⁻¹ * sInf (walnutLower φ a b '' Set.Icc 0 a)) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp (hφ.toLp φ) a b)
      (b⁻¹ * sInf (walnutLower φ a b '' Set.Icc 0 a))
      (b⁻¹ * sSup (walnutUpper φ a b '' Set.Icc 0 a)) := by
  have hsInf_pos : 0 < sInf (walnutLower φ a b '' Set.Icc 0 a) :=
    pos_of_mul_pos_right hA (inv_nonneg.mpr hb.le)
  have hbdd_low : BddBelow (walnutLower φ a b '' Set.Icc 0 a) := by
    by_contra hnot
    rw [Real.sInf_of_not_bddBelow hnot] at hsInf_pos
    exact lt_irrefl 0 hsInf_pos
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 a := ⟨le_rfl, ha.le⟩
  have hAB : b⁻¹ * sInf (walnutLower φ a b '' Set.Icc 0 a) ≤
      b⁻¹ * sSup (walnutUpper φ a b '' Set.Icc 0 a) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb.le)
    calc sInf (walnutLower φ a b '' Set.Icc 0 a)
        ≤ walnutLower φ a b 0 := csInf_le hbdd_low ⟨0, h0_mem, rfl⟩
      _ ≤ walnutUpper φ a b 0 := walnutLower_le_walnutUpper (hsum_k 0 h0_mem)
      _ ≤ sSup (walnutUpper φ a b '' Set.Icc 0 a) := le_csSup hbdd ⟨0, h0_mem, rfl⟩
  refine isHilbertFrame_gaborSystemLp_of_walnut_le ha hb hφ hA hAB hsum_diag hsum_k
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [mul_right_comm, inv_mul_cancel₀ hb.ne', one_mul]
    exact csInf_le hbdd_low ⟨x, hx, rfl⟩
  · rw [mul_right_comm, inv_mul_cancel₀ hb.ne', one_mul]
    exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- `IsGaborFrame` corollary of `isHilbertFrame_gaborSystemLp_of_walnut`. -/
theorem isGaborFrame_of_walnut {φ : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Icc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Icc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hbdd : BddAbove (walnutUpper φ a b '' Set.Icc 0 a))
    (hA : 0 < b⁻¹ * sInf (walnutLower φ a b '' Set.Icc 0 a)) :
    IsGaborFrame φ a b :=
  isGaborFrame_iff.mpr ⟨hφ, isGaborFrameLp_iff.mpr ⟨_, _,
    isHilbertFrame_gaborSystemLp_of_walnut ha hb hφ hsum_diag hsum_k hbdd hA⟩⟩

/-- Half-open interval variant `(0, a]` of `isHilbertFrame_gaborSystemLp_of_walnut`. -/
theorem isHilbertFrame_gaborSystemLp_of_walnut_Ioc {φ : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Ioc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Ioc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hbdd : BddAbove (walnutUpper φ a b '' Set.Ioc 0 a))
    (hA : 0 < b⁻¹ * sInf (walnutLower φ a b '' Set.Ioc 0 a)) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp (hφ.toLp φ) a b)
      (b⁻¹ * sInf (walnutLower φ a b '' Set.Ioc 0 a))
      (b⁻¹ * sSup (walnutUpper φ a b '' Set.Ioc 0 a)) := by
  obtain ⟨hd, hk, hlow_eq, hupp_eq⟩ := walnut_Ioc_to_Icc ha hsum_diag hsum_k
  rw [hupp_eq] at hbdd ⊢
  rw [hlow_eq] at hA ⊢
  exact isHilbertFrame_gaborSystemLp_of_walnut ha hb hφ hd hk hbdd hA

/-- `IsGaborFrame` corollary of `isHilbertFrame_gaborSystemLp_of_walnut_Ioc`. -/
theorem isGaborFrame_of_walnut_Ioc {φ : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Ioc 0 a, Summable (fun n : ℤ ↦ ‖φ (x - n * a)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Ioc 0 a, Summable (fun k : ℤ ↦ ‖walnutCoeff φ a b k x‖))
    (hbdd : BddAbove (walnutUpper φ a b '' Set.Ioc 0 a))
    (hA : 0 < b⁻¹ * sInf (walnutLower φ a b '' Set.Ioc 0 a)) :
    IsGaborFrame φ a b :=
  isGaborFrame_iff.mpr ⟨hφ, isGaborFrameLp_iff.mpr ⟨_, _,
    isHilbertFrame_gaborSystemLp_of_walnut_Ioc ha hb hφ hsum_diag hsum_k hbdd hA⟩⟩

/-! ### Concrete indicator-window benchmark witnesses -/

private lemma memLp_indicator_Ioc_zero_one :
    MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 volume :=
  memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ)
    (Or.inr (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top))

private lemma indicator_Ioc_sub_int_mem_iff {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (n : ℤ) :
    x - (n : ℝ) * 1 ∈ Set.Ioc (0 : ℝ) 1 ↔ n = 0 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simpa using hx⟩
  rw [mul_one] at h1 h2
  have hn1 : (-1 : ℤ) < n := by
    exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith [hx.1, h2])
  have hn2 : n < 1 := by
    exact_mod_cast (show (n : ℝ) < 1 by linarith [hx.2, h1])
  omega

private lemma indicator_Ioc_sub_two_int_mem_iff {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (k : ℤ) :
    x - (k : ℝ) / (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ↔ k = 0 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simpa using hx⟩
  rw [div_div_eq_mul_div, div_one, mul_comm] at h1 h2
  have hk1 : (-1 : ℤ) < 2 * k := by
    exact_mod_cast (show (-1 : ℝ) < 2 * (k : ℝ) by linarith [hx.1, h2])
  have hk2 : 2 * k < 1 := by
    exact_mod_cast (show 2 * (k : ℝ) < 1 by linarith [hx.2, h1])
  omega

/-- Positive witness: `1_{(0, 1]}` generates a `(2, 2)`-tight Hilbert frame at lattice
`(a, b) = (1, 1 / 2)` via `isHilbertFrame_gaborSystemLp_of_walnut_Ioc_le`. -/
theorem isHilbertFrame_gaborSystemLp_indicator_Ioc_one_half
    (hφ : MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 volume) :
    InnerProductSpace.IsHilbertFrame ℂ
      (gaborSystemLp (hφ.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))) 1 (1 / 2))
      2 2 := by
  let φ : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hdiag_term : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℤ,
      ‖φ (x - (n : ℝ) * 1)‖ ^ 2 = if n = 0 then (1 : ℝ) else 0 := fun x hx n ↦ by
    dsimp only [φ]
    by_cases hn : n = 0
    · subst hn; simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem ((indicator_Ioc_sub_int_mem_iff hx n).mp.mt hn)]
      simp [hn]
  have hdiag_sum : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (∑' n : ℤ, ‖φ (x - (n : ℝ) * 1)‖ ^ 2) = 1 := fun x hx ↦ by
    simp_rw [hdiag_term x hx]
    exact tsum_ite_eq 0 1
  have hcoeff_val : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℤ,
      walnutCoeff φ 1 (1 / 2) k x = if k = 0 then (1 : ℂ) else 0 := fun x hx k ↦ by
    rw [walnutCoeff_apply]
    have hterm : ∀ n : ℤ, φ (x - (n : ℝ) * 1) *
          star (φ (x - (n : ℝ) * 1 - (k : ℝ) / (1 / 2 : ℝ))) =
        if n = 0 then (if k = 0 then (1 : ℂ) else 0) else 0 := fun n ↦ by
      dsimp only [φ]
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte, Int.cast_zero, zero_mul, sub_zero]
        by_cases hk : k = 0
        · subst hk; simp [Set.indicator_of_mem hx]
        · simp only [hk, ↓reduceIte]
          rw [Set.indicator_of_notMem ((indicator_Ioc_sub_two_int_mem_iff hx k).mp.mt hk),
            star_zero, mul_zero]
      · simp only [hn, ↓reduceIte]
        rw [Set.indicator_of_notMem ((indicator_Ioc_sub_int_mem_iff hx n).mp.mt hn), zero_mul]
    simp_rw [hterm]
    exact tsum_ite_eq 0 _
  refine isHilbertFrame_gaborSystemLp_of_walnut_Ioc_le (φ := φ) zero_lt_one (by norm_num) hφ
    (by norm_num) le_rfl (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp_rw [hdiag_term x hx]
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp_all
  · simp_rw [hcoeff_val x hx]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all
  · rw [walnutLower_apply, hdiag_sum x hx]
    simp_rw [hcoeff_val x hx, show ∀ k : ℤ,
      (if k = 0 then (0 : ℝ) else ‖if k = 0 then (1 : ℂ) else 0‖) = 0 from
      fun k ↦ by by_cases hk : k = 0 <;> simp [hk]]
    norm_num
  · rw [walnutUpper_apply]
    simp_rw [hcoeff_val x hx, show ∀ k : ℤ, ‖if k = 0 then (1 : ℂ) else 0‖ =
      if k = 0 then (1 : ℝ) else 0 from fun k ↦ by by_cases hk : k = 0 <;> simp [hk]]
    rw [tsum_ite_eq (0 : ℤ) (fun _ ↦ (1 : ℝ))]; norm_num

/-- `IsGaborFrame` corollary of `isHilbertFrame_gaborSystemLp_indicator_Ioc_one_half`. -/
theorem isGaborFrame_indicator_Ioc_one_half :
    IsGaborFrame (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 1 (1 / 2) :=
  isGaborFrame_iff.mpr ⟨memLp_indicator_Ioc_zero_one, isGaborFrameLp_iff.mpr ⟨2, 2,
    isHilbertFrame_gaborSystemLp_indicator_Ioc_one_half memLp_indicator_Ioc_zero_one⟩⟩

/-- At `(a, b) = (2, 1)` and `x = 3 / 2`, the Walnut lower quantity of `1_{(0, 1]}` vanishes. -/
theorem walnutLower_indicator_Ioc_two_one_three_halves :
    walnutLower (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 1 (3 / 2) = 0 := by
  let φ : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  change walnutLower φ 2 1 (3 / 2) = 0
  have hvan : ∀ n : ℤ, φ (3 / 2 - (n : ℝ) * 2) = 0 := fun n ↦ by
    apply Set.indicator_of_notMem
    intro ⟨h1, h2⟩
    have hn1 : (0 : ℤ) < n := by
      exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
    have hn2 : n < 1 := by
      exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  rw [walnutLower_apply]
  have hdiag0 : (∑' n : ℤ, ‖φ (3 / 2 - (n : ℝ) * 2)‖ ^ 2) = 0 := by simp [hvan]
  have hcoeff0 : ∀ k : ℤ, walnutCoeff φ 2 1 k (3 / 2) = 0 := fun k ↦ by
    rw [walnutCoeff_apply]
    simp [hvan]
  simp only [hdiag0, hcoeff0, norm_zero, ite_self, tsum_zero, sub_self]

/-- Negative witness: `1_{(0, 1]}` does not generate a Gabor frame at `(2, 1)` (where
`walnutLower` vanishes at `x = 3 / 2` and every atom is orthogonal to `1_{(1, 2]}`). -/
theorem not_isGaborFrame_indicator_Ioc_two_one :
    ¬ IsGaborFrame (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 1 := by
  intro hf
  simp only [isGaborFrame_iff, isGaborFrameLp_iff] at hf
  rcases hf with ⟨hg, _, _, hframe⟩
  have hμs : volume (Set.Ioc (1 : ℝ) 2) ≠ ⊤ := by
    rw [Real.volume_Ioc]; norm_num
  let f₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := Set.Ioc (1 : ℝ) 2) measurableSet_Ioc hμs (1 : ℂ)
  have hf₀_norm : ‖f₀‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, Real.volume_Ioc]
    norm_num
  have hf₀_zero : f₀ = 0 := hframe.eq_zero_of_forall_inner_eq_zero fun ⟨k, m⟩ ↦ by
    rw [gaborSystemLp_apply, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (2 * (k : ℝ)) (1 * (m : ℝ)) hg,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc (a := (1 : ℝ)) (b := 2))
        (hμs := hμs) (c := (1 : ℂ))] with x hx hf'
    simp only [Pi.zero_apply, RCLike.inner_apply, hx, show (f₀ : ℝ → ℂ) x =
      (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℂ)) x from hf',
      timeFreqShiftFun_apply, Set.indicator_apply, Set.mem_Ioc]
    by_cases hx12 : (1 : ℝ) < x ∧ x ≤ 2
    · have hnot : ¬ (0 < x - 2 * (k : ℝ) ∧ x - 2 * (k : ℝ) ≤ 1) := fun ⟨h1, h2⟩ ↦ by
        have hk0 : (0 : ℤ) < k := by
          exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
        have hk1 : k < 1 := by
          exact_mod_cast (show (k : ℝ) < 1 by linarith)
        omega
      simp only [hnot, ↓reduceIte, mul_zero, map_zero]
    · simp only [hx12, ↓reduceIte, zero_mul]
  rw [hf₀_zero, norm_zero] at hf₀_norm
  exact zero_ne_one hf₀_norm

end Gabor
