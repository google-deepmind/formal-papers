module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Spectral Calculus on the Boolean Hypercube
Uniform expectations, $L^p$ norms, Walsh–Fourier spectral calculus, discrete derivatives,
influences, the discrete Poincaré inequality, degree-one Boolean classifications, and exact affine
fourth moments on $(\iota \to \mathrm{Bool}) \to \mathbb{R}$.

## Main declarations
- `BooleanFunction.cubeExpect`, `BooleanFunction.cubeInner`, `BooleanFunction.cubeVar`,
  `BooleanFunction.cubeLpNorm`, `BooleanFunction.cubeLpNorm_mono`,
  `BooleanFunction.cubeLpNorm_add_le`, `BooleanFunction.abs_cubeInner_le_cubeLpNorm_mul`,
  `BooleanFunction.cubeLpNorm_le_of_forall_cubeInner_le`.
- `BooleanFunction.walshChar`, `BooleanFunction.fourierCoeff`, `BooleanFunction.fourier_inversion`,
  `BooleanFunction.walshLinearEquiv`, `BooleanFunction.walshBasis`,
  `BooleanFunction.linearIndependent_walshChar`, `BooleanFunction.span_range_walshChar`,
  `BooleanFunction.plancherel`, `BooleanFunction.parseval`, `BooleanFunction.fourierLevelProj`,
  `BooleanFunction.fourierTruncProj`, `BooleanFunction.fourierWeight`,
  `BooleanFunction.HasFourierDegreeLE`, `BooleanFunction.HasFourierDegreeLE.mul`.
- `BooleanFunction.coordExpect`, `BooleanFunction.coordDiff`,
  `BooleanFunction.coordExpect_eq_sum_fourierCoeff`,
  `BooleanFunction.coordDiff_eq_sum_fourierCoeff`, `BooleanFunction.coordInf`,
  `BooleanFunction.totalInf`, `BooleanFunction.cubeVar_le_totalInf`,
  `BooleanFunction.cubeVar_eq_totalInf_iff_hasFourierDegreeLE_one`.
- `BooleanFunction.IsBoolValued`, `BooleanFunction.DependsOnlyOn`,
  `BooleanFunction.IsSignedDictatorOrConst`,
  `BooleanFunction.isBoolValued_and_hasFourierDegreeLE_one_iff`,
  `BooleanFunction.cubeExpect_affine_sq`, `BooleanFunction.cubeExpect_affine_pow_four`,
  `BooleanFunction.cubeExpect_affine_pow_four_le`,
  `BooleanFunction.HasFourierDegreeLE.cubeExpect_pow_four_le_three_mul_sq`,
  `BooleanFunction.cubeExpect_fourierTruncProj_one_sq`,
  `BooleanFunction.cubeExpect_fourierTruncProj_one_pow_four`.

## References

* Aniruddha Biswas, Palash Sarkar, *Influence of a Set of Variables on a Boolean Function*,
  arXiv:2107.08676 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)
/-! ### Uniform Expectation, Inner Product, Variance, and $L^p$ Functionals -/
/-- Scoped `Fintype` structure on $\iota \to \mathrm{Bool}$ over `[Fintype ι]` without requiring
`[DecidableEq ι]`. -/
scoped instance (priority := 900) instFintypeBoolCube {ι : Type*} [Fintype ι] : Fintype Ω[ι] :=
  by classical exact Fintype.ofEquiv (Finset ι) (boolSupportOrderIso ι).toEquiv.symm

private lemma flipCoord_eq_update {ι : Type*} [DecidableEq ι] (i : ι) (x : Ω[ι]) :
    (x i = false → Function.update x i false = x ∧ flipCoord i x = Function.update x i true) ∧
      (x i = true → Function.update x i true = x ∧ flipCoord i x = Function.update x i false) :=
  ⟨fun h0 ↦ ⟨by rw [← h0, Function.update_eq_self], by rw [flipCoord_def, h0]; rfl⟩,
    fun h1 ↦ ⟨by rw [← h1, Function.update_eq_self], by rw [flipCoord_def, h1]; rfl⟩⟩
section ExpectationAndLp
variable {ι : Type*} [Fintype ι]
private lemma card_boolCube_fintype : Fintype.card Ω[ι] = 2 ^ Fintype.card ι := by
  classical exact (@Fintype.card_congr Ω[ι] (Finset ι) instFintypeBoolCube _
    (boolSupportOrderIso ι).toEquiv).trans Fintype.card_finset

/-- Uniform expectation $\mathbb{E}_x[f(x)] := 2^{-|\iota|} \sum_{x \in \{0, 1\}^\iota} f(x)$. -/
def cubeExpect (f : Ω[ι] → ℝ) : ℝ := (∑ x : Ω[ι], f x) / (2 : ℝ) ^ Fintype.card ι

lemma cubeExpect_def (f : Ω[ι] → ℝ) :
    cubeExpect f = (∑ x : Ω[ι], f x) / (2 : ℝ) ^ Fintype.card ι := rfl

lemma cubeExpect_eq_expect (f : Ω[ι] → ℝ) : cubeExpect f = 𝔼 x : Ω[ι], f x := by
  simp [cubeExpect_def, Fintype.expect_eq_sum_div_card, card_boolCube_fintype]

@[simp] lemma cubeExpect_const (c : ℝ) : cubeExpect (fun _ : Ω[ι] ↦ c) = c := by
  simp only [cubeExpect_def, Finset.sum_const, Finset.card_univ, card_boolCube_fintype,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; exact mul_div_cancel_left₀ c (by positivity)

@[simp, grind =] lemma cubeExpect_zero : cubeExpect (0 : Ω[ι] → ℝ) = 0 := cubeExpect_const 0

lemma cubeExpect_add (f g : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ f x + g x) = cubeExpect f + cubeExpect g := by
  simp [cubeExpect_def, Finset.sum_add_distrib, add_div]

lemma cubeExpect_sub (f g : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ f x - g x) = cubeExpect f - cubeExpect g := by
  simp [cubeExpect_def, Finset.sum_sub_distrib, sub_div]

lemma cubeExpect_smul (c : ℝ) (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ c * f x) = c * cubeExpect f := by
  simp [cubeExpect_def, ← Finset.mul_sum, mul_div_assoc]

@[simp] lemma cubeExpect_neg (f : Ω[ι] → ℝ) : cubeExpect (fun x ↦ -f x) = -cubeExpect f := by
  simp only [cubeExpect_def, Finset.sum_neg_distrib, neg_div]

lemma cubeExpect_sum {α : Type*} (s : Finset α) (f : α → Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, cubeExpect (f a) := by
  simp only [cubeExpect_def, div_eq_mul_inv, ← Finset.sum_mul]; rw [Finset.sum_comm]

lemma cubeExpect_nonneg {f : Ω[ι] → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ cubeExpect f :=
  div_nonneg (Finset.sum_nonneg fun x _ ↦ hf x) (by positivity)

lemma cubeExpect_mono {f g : Ω[ι] → ℝ} (hfg : ∀ x, f x ≤ g x) : cubeExpect f ≤ cubeExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ hfg x) (by positivity)

lemma cubeExpect_eq_zero_iff_of_nonneg {f : Ω[ι] → ℝ} (hf : ∀ x, 0 ≤ f x) :
    cubeExpect f = 0 ↔ ∀ x, f x = 0 := by
  rw [cubeExpect_def, div_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hf x)]
  exact ⟨fun h x ↦ h.elim (fun hs ↦ hs x (Finset.mem_univ x)) (fun hp ↦ absurd hp (by positivity)),
    fun h ↦ Or.inl fun x _ ↦ h x⟩

lemma cubeExpect_abs_nonneg (f : Ω[ι] → ℝ) : 0 ≤ cubeExpect (fun x ↦ |f x|) :=
  cubeExpect_nonneg fun x ↦ abs_nonneg (f x)

lemma abs_cubeExpect_le (f : Ω[ι] → ℝ) : |cubeExpect f| ≤ cubeExpect (fun x ↦ |f x|) := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [cubeExpect_def, cubeExpect_def, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le

lemma cubeExpect_comp_equiv (e : Ω[ι] ≃ Ω[ι]) (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ f (e x)) = cubeExpect f := by simp_rw [cubeExpect_def, e.sum_comp]

lemma cubeExpect_flipCoord [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ f (flipCoord i x)) = cubeExpect f :=
  cubeExpect_comp_equiv (flipCoordEquiv i) f

/-- Coordinate-splitting identity for uniform expectation across $x_i$. -/
theorem cubeExpect_split_coord (i : ι) (f : Ω[ι] → ℝ) :
    cubeExpect f = cubeExpect (fun x ↦ by
      classical exact (f (Function.update x i false) + f (Function.update x i true)) / 2) := by
  let g : Ω[ι] → ℝ := fun x ↦ by
    classical exact (f (Function.update x i false) + f (Function.update x i true)) / 2
  classical
  have hg : g = fun x ↦ (2⁻¹ : ℝ) * (f x + f (flipCoord i x)) := funext fun x ↦ by
    dsimp [g]; obtain ⟨hf0, hf1⟩ := flipCoord_eq_update i x
    cases hxi : x i <;> [rw [(hf0 hxi).1, (hf0 hxi).2]; rw [(hf1 hxi).1, (hf1 hxi).2]] <;> ring
  change cubeExpect f = cubeExpect g; rw [hg, cubeExpect_smul, cubeExpect_add, cubeExpect_flipCoord]
  ring

/-- Uniform inner product $\langle f, g \rangle := \mathbb{E}_x[f(x)\,g(x)]$. -/
def cubeInner (f g : Ω[ι] → ℝ) : ℝ := cubeExpect (fun x ↦ f x * g x)

lemma cubeInner_def (f g : Ω[ι] → ℝ) : cubeInner f g = cubeExpect (fun x ↦ f x * g x) := rfl

lemma cubeInner_comm (f g : Ω[ι] → ℝ) : cubeInner f g = cubeInner g f := by
  simp only [cubeInner_def, mul_comm]

@[simp, grind =] lemma cubeInner_zero_left (g : Ω[ι] → ℝ) : cubeInner 0 g = 0 :=
  by simp [cubeInner_def]

@[simp, grind =] lemma cubeInner_zero_right (f : Ω[ι] → ℝ) : cubeInner f 0 = 0 :=
  by simp [cubeInner_def]

lemma cubeInner_add_left (f₁ f₂ g : Ω[ι] → ℝ) :
    cubeInner (fun x ↦ f₁ x + f₂ x) g = cubeInner f₁ g + cubeInner f₂ g := by
  simp_rw [cubeInner_def, add_mul, cubeExpect_add]

lemma cubeInner_add_right (f g₁ g₂ : Ω[ι] → ℝ) :
    cubeInner f (fun x ↦ g₁ x + g₂ x) = cubeInner f g₁ + cubeInner f g₂ := by
  simp_rw [cubeInner_def, mul_add, cubeExpect_add]

lemma cubeInner_sub_left (f₁ f₂ g : Ω[ι] → ℝ) :
    cubeInner (fun x ↦ f₁ x - f₂ x) g = cubeInner f₁ g - cubeInner f₂ g := by
  simp_rw [cubeInner_def, sub_mul, cubeExpect_sub]

lemma cubeInner_sub_right (f g₁ g₂ : Ω[ι] → ℝ) :
    cubeInner f (fun x ↦ g₁ x - g₂ x) = cubeInner f g₁ - cubeInner f g₂ := by
  simp_rw [cubeInner_def, mul_sub, cubeExpect_sub]

lemma cubeInner_smul_left (c : ℝ) (f g : Ω[ι] → ℝ) :
    cubeInner (fun x ↦ c * f x) g = c * cubeInner f g := by
  simp_rw [cubeInner_def, mul_assoc, cubeExpect_smul]

lemma cubeInner_smul_right (c : ℝ) (f g : Ω[ι] → ℝ) :
    cubeInner f (fun x ↦ c * g x) = c * cubeInner f g := by
  simp_rw [cubeInner_def, mul_left_comm _ c _, cubeExpect_smul]

lemma cubeInner_sum_left {α : Type*} (s : Finset α) (f : α → Ω[ι] → ℝ) (g : Ω[ι] → ℝ) :
    cubeInner (fun x ↦ ∑ a ∈ s, f a x) g = ∑ a ∈ s, cubeInner (f a) g := by
  simp_rw [cubeInner_def, Finset.sum_mul, cubeExpect_sum]

lemma cubeInner_sum_right {α : Type*} (s : Finset α) (f : Ω[ι] → ℝ) (g : α → Ω[ι] → ℝ) :
    cubeInner f (fun x ↦ ∑ a ∈ s, g a x) = ∑ a ∈ s, cubeInner f (g a) := by
  simp_rw [cubeInner_def, Finset.mul_sum, cubeExpect_sum]

lemma cubeInner_self_nonneg (f : Ω[ι] → ℝ) : 0 ≤ cubeInner f f :=
  cubeExpect_nonneg fun x ↦ mul_self_nonneg (f x)

@[simp, grind =] lemma cubeInner_self_eq_zero_iff {f : Ω[ι] → ℝ} : cubeInner f f = 0 ↔ f = 0 := by
  simp [cubeInner_def, cubeExpect_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (f x)), funext_iff]

/-- Cauchy–Schwarz inequality for `BooleanFunction.cubeInner`. -/
theorem abs_cubeInner_le (f g : Ω[ι] → ℝ) :
    |cubeInner f g| ≤ Real.sqrt (cubeInner f f) * Real.sqrt (cubeInner g g) := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have habs : |∑ x : Ω[ι], f x * g x| ≤
      Real.sqrt (∑ x : Ω[ι], f x ^ 2) * Real.sqrt (∑ x : Ω[ι], g x ^ 2) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans ?_
    simpa only [sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x ↦ |f x|) (fun x ↦ |g x|)
  simp_rw [cubeInner_def, ← sq, cubeExpect_def, abs_div, abs_of_pos hN,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), div_mul_div_comm,
    Real.mul_self_sqrt hN.le]
  exact div_le_div_of_nonneg_right habs hN.le

/-- Uniform variance $\mathrm{Var}[f] := \mathbb{E}_x[(f(x) - \mathbb{E}[f])^2]$. -/
def cubeVar (f : Ω[ι] → ℝ) : ℝ := cubeExpect (fun x ↦ (f x - cubeExpect f) ^ 2)

lemma cubeVar_def (f : Ω[ι] → ℝ) : cubeVar f = cubeExpect (fun x ↦ (f x - cubeExpect f) ^ 2) := rfl

/-- Second-moment formula $\mathrm{Var}[f] = \mathbb{E}[f^2] - (\mathbb{E}[f])^2$. -/
theorem cubeVar_eq_sub (f : Ω[ι] → ℝ) :
    cubeVar f = cubeExpect (fun x ↦ f x ^ 2) - (cubeExpect f) ^ 2 := by
  rw [cubeVar_def, show (fun x : Ω[ι] ↦ (f x - cubeExpect f) ^ 2) =
    fun x ↦ (f x ^ 2 - (2 * cubeExpect f) * f x) + (cubeExpect f) ^ 2 by funext x; ring,
    cubeExpect_add, cubeExpect_sub, cubeExpect_smul, cubeExpect_const]; ring

lemma cubeVar_nonneg (f : Ω[ι] → ℝ) : 0 ≤ cubeVar f :=
  cubeExpect_nonneg fun x ↦ sq_nonneg (f x - cubeExpect f)

@[simp] lemma cubeVar_const (c : ℝ) : cubeVar (fun _ : Ω[ι] ↦ c) = 0 := by simp [cubeVar_def]

@[simp] lemma cubeVar_add_const (f : Ω[ι] → ℝ) (c : ℝ) : cubeVar (fun x ↦ f x + c) = cubeVar f := by
  simp only [cubeVar_def, cubeExpect_add, cubeExpect_const, add_sub_add_right_eq_sub]

lemma cubeVar_smul (c : ℝ) (f : Ω[ι] → ℝ) : cubeVar (fun x ↦ c * f x) = c ^ 2 * cubeVar f := by
  simp_rw [cubeVar_def, cubeExpect_smul, ← mul_sub, mul_pow, cubeExpect_smul]

@[simp] lemma cubeVar_neg (f : Ω[ι] → ℝ) : cubeVar (fun x ↦ -f x) = cubeVar f := by
  simpa using cubeVar_smul (-1) f

/-- Uniform $L^p$ functional $\|f\|_p := (\mathbb{E}_x[|f(x)|^p])^{1/p}$. -/
def cubeLpNorm (p : ℝ) (f : Ω[ι] → ℝ) : ℝ := (cubeExpect (fun x ↦ |f x| ^ p)) ^ (1 / p)

lemma cubeLpNorm_def (p : ℝ) (f : Ω[ι] → ℝ) :
    cubeLpNorm p f = (cubeExpect (fun x ↦ |f x| ^ p)) ^ (1 / p) := rfl

lemma cubeLpNorm_nonneg (p : ℝ) (f : Ω[ι] → ℝ) : 0 ≤ cubeLpNorm p f :=
  Real.rpow_nonneg (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p) (1 / p)

@[simp] lemma cubeLpNorm_zero {p : ℝ} (hp : 0 < p) : cubeLpNorm p (0 : Ω[ι] → ℝ) = 0 := by
  rw [cubeLpNorm_def]; simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne',
    cubeExpect_const, Real.zero_rpow (one_div_ne_zero hp.ne')]

@[simp] lemma cubeLpNorm_const {p : ℝ} (hp : 0 < p) (c : ℝ) :
    cubeLpNorm p (fun _ : Ω[ι] ↦ c) = |c| := by
  rw [cubeLpNorm_def, cubeExpect_const, ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

lemma cubeLpNorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (f : Ω[ι] → ℝ) :
    cubeLpNorm p (fun x ↦ c * f x) = |c| * cubeLpNorm p f := by
  simp_rw [cubeLpNorm_def, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _), cubeExpect_smul]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
      (cubeExpect_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

@[simp] lemma cubeLpNorm_neg (p : ℝ) (f : Ω[ι] → ℝ) :
    cubeLpNorm p (fun x ↦ -f x) = cubeLpNorm p f := by simp [cubeLpNorm_def]

lemma cubeLpNorm_rpow {p : ℝ} (hp : 0 < p) (f : Ω[ι] → ℝ) :
    cubeLpNorm p f ^ p = cubeExpect (fun x ↦ |f x| ^ p) := by
  rw [cubeLpNorm_def,
    ← Real.rpow_mul (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

lemma cubeLpNorm_two_sq (f : Ω[ι] → ℝ) : cubeLpNorm 2 f ^ 2 = cubeExpect (fun x ↦ f x ^ 2) := by
  simpa only [Real.rpow_two, sq_abs] using cubeLpNorm_rpow (p := 2) zero_lt_two f

@[simp, grind =] lemma cubeLpNorm_one (f : Ω[ι] → ℝ) :
    cubeLpNorm 1 f = cubeExpect (fun x ↦ |f x|) := by simp [cubeLpNorm_def]

/-- Monotonicity of $L^p$ norms on the uniform Boolean hypercube: $\|f\|_p \le \|f\|_q$. -/
theorem cubeLpNorm_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : Ω[ι] → ℝ) :
    cubeLpNorm p f ≤ cubeLpNorm q f := by
  have hq : 0 < q := hp.trans_le hpq
  have hw : ∑ _ : Ω[ι], ((2 : ℝ) ^ Fintype.card ι)⁻¹ = 1 := by simp [card_boolCube_fintype]
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ _ (fun x : Ω[ι] ↦ |f x| ^ p)
    (fun _ _ ↦ by positivity) hw (fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) p)
    ((one_le_div hp).mpr hpq)
  have hj' : (cubeExpect (fun x ↦ |f x| ^ p)) ^ (q / p) ≤ cubeExpect (fun x ↦ |f x| ^ q) := by
    refine (le_of_eq ?_).trans (hj.trans_eq ?_)
    · simp only [cubeExpect_def, div_eq_inv_mul, Finset.mul_sum]
    · simp_rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ q hp.ne', cubeExpect_def,
        div_eq_inv_mul, Finset.mul_sum]
  have hnn := cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p
  simpa only [cubeLpNorm_def, ← Real.rpow_mul hnn,
    show q / p * (1 / q) = 1 / p by field_simp [hp.ne', hq.ne']] using
    Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hj' (by positivity : 0 ≤ 1 / q)

/-- Minkowski triangle inequality for `BooleanFunction.cubeLpNorm` when $1 \le p$. -/
theorem cubeLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (f g : Ω[ι] → ℝ) :
    cubeLpNorm p (f + g) ≤ cubeLpNorm p f + cubeLpNorm p g := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hsc : ∀ h : Ω[ι] → ℝ, cubeLpNorm p h =
      ((∑ x : Ω[ι], |h x| ^ p) ^ (1 / p)) / ((2 : ℝ) ^ Fintype.card ι) ^ (1 / p) := fun h ↦ by
    rw [cubeLpNorm_def, cubeExpect_def,
      Real.div_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (h x)) p) hN.le]
  rw [hsc (f + g), hsc f, hsc g, ← add_div]
  exact div_le_div_of_nonneg_right (Real.Lp_add_le Finset.univ f g hp) (by positivity)

/-- Hölder's inequality $|\langle f, g \rangle| \le \|f\|_p\,\|g\|_q$ for $1/p + 1/q = 1$. -/
theorem abs_cubeInner_le_cubeLpNorm_mul {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (f g : Ω[ι] → ℝ) :
    |cubeInner f g| ≤ cubeLpNorm p f * cubeLpNorm q g := by
  have hconj : p.HolderConjugate q :=
    ⟨by simpa only [one_div, inv_one] using hpq, zero_lt_one.trans hp, zero_lt_one.trans hq⟩
  have hN : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hsum : |∑ x : Ω[ι], f x * g x| ≤
      (∑ x : Ω[ι], |f x| ^ p) ^ (1 / p) * (∑ x : Ω[ι], |g x| ^ q) ^ (1 / q) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans ?_
    simpa only [abs_abs] using
      Real.inner_le_Lp_mul_Lq Finset.univ (fun x ↦ |f x|) (fun x ↦ |g x|) hconj
  rw [cubeInner_def, cubeExpect_def, abs_div, abs_of_pos hN, cubeLpNorm_def, cubeLpNorm_def,
    cubeExpect_def, cubeExpect_def,
    Real.div_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) p) hN.le,
    Real.div_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (g x)) q) hN.le,
    div_mul_div_comm, ← Real.rpow_add hN, hpq, Real.rpow_one]
  exact div_le_div_of_nonneg_right hsum hN.le

/-- Dual norm bound: $|\langle f, g \rangle| \le C\,\|g\|_p$ for all $g$ implies $\|f\|_q \le C$. -/
theorem cubeLpNorm_le_of_forall_cubeInner_le {p q C : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hC : 0 ≤ C) (f : Ω[ι] → ℝ)
    (h : ∀ g : Ω[ι] → ℝ, |cubeInner f g| ≤ C * cubeLpNorm p g) : cubeLpNorm q f ≤ C := by
  have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans hq
  have hpq_mul : (q - 1) * p = q := by
    have h1 := eq_sub_of_add_eq' hpq; field_simp [hp0.ne', hq0.ne'] at h1; linarith
  let g : Ω[ι] → ℝ := fun x ↦ (if 0 ≤ f x then 1 else -1) * |f x| ^ (q - 1)
  have hfg : ∀ x, f x * g x = |f x| ^ q := fun x ↦ by
    have hs : f x * (if 0 ≤ f x then (1 : ℝ) else -1) = |f x| := by
      split_ifs with hfx <;> [rw [mul_one, abs_of_nonneg hfx];
        rw [mul_neg_one, abs_of_neg (lt_of_not_ge hfx)]]
    rw [show f x * g x = |f x| * |f x| ^ (q - 1) by dsimp [g]; rw [← mul_assoc, hs]]
    rcases eq_or_lt_of_le (abs_nonneg (f x)) with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow hq0.ne']
    · simpa [add_sub_cancel] using (Real.rpow_add hpos 1 (q - 1)).symm
  have habsg : ∀ x, |g x| ^ p = |f x| ^ q := fun x ↦ by
    have hs : |(if 0 ≤ f x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    simp only [g, abs_mul, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), hpq_mul]
  rcases eq_or_lt_of_le (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) q)
    with hE0 | hE_pos
  · rwa [cubeLpNorm_def, ← hE0, Real.zero_rpow (one_div_ne_zero hq0.ne')]
  · have ht := h g; simp only [cubeInner_def, hfg, cubeLpNorm_def, habsg, abs_of_pos hE_pos] at ht
    have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hE_pos (1 / p))).mpr ht
    rw [cubeLpNorm_def]; refine (le_of_eq ?_).trans hdiv
    conv_rhs => enter [1]; rw [← Real.rpow_one (cubeExpect _)]
    rw [← Real.rpow_sub hE_pos]; congr 1; linarith
end ExpectationAndLp
/-! ### Walsh–Fourier Characters, Coefficients, Projections, Level Weights, and Degree Closure -/
section WalshFourier
variable {ι : Type*}
/-- Walsh–Fourier character $\chi_S(x) := \prod_{i \in S} \sigma(x_i)$. -/
def walshChar (S : Finset ι) (x : Ω[ι]) : ℝ := ∏ i ∈ S, σ (x i)

lemma walshChar_def (S : Finset ι) (x : Ω[ι]) : walshChar S x = ∏ i ∈ S, σ (x i) := rfl

@[simp, grind =] lemma walshChar_empty (x : Ω[ι]) : walshChar (∅ : Finset ι) x = 1 :=
  by simp [walshChar_def]

@[simp, grind =] lemma walshChar_singleton (i : ι) (x : Ω[ι]) : walshChar {i} x = σ (x i) := by
  simp [walshChar_def]

lemma walshChar_insert [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S) (x : Ω[ι]) :
    walshChar (insert i S) x = σ (x i) * walshChar S x := by
  rw [walshChar_def, Finset.prod_insert hi, ← walshChar_def]

@[simp, grind =] lemma walshChar_mul_self (S : Finset ι) (x : Ω[ι]) :
    walshChar S x * walshChar S x = 1 := by
  simp only [walshChar_def, ← Finset.prod_mul_distrib, boolSign_mul_self, Finset.prod_const_one]

@[simp, grind =] lemma walshChar_sq (S : Finset ι) (x : Ω[ι]) : walshChar S x ^ 2 = 1 := by
  rw [sq, walshChar_mul_self]

@[simp, grind =] lemma abs_walshChar (S : Finset ι) (x : Ω[ι]) : |walshChar S x| = 1 := by
  rw [walshChar_def, Finset.abs_prod]; simp

lemma walshChar_eq_one_or_neg_one (S : Finset ι) (x : Ω[ι]) :
    walshChar S x = 1 ∨ walshChar S x = -1 := sq_eq_one_iff.mp (walshChar_sq S x)

lemma walshChar_symmDiff [DecidableEq ι] (S T : Finset ι) (x : Ω[ι]) :
    walshChar (symmDiff S T) x = walshChar S x * walshChar T x := by
  have hpart : ∀ A B : Finset ι, walshChar A x = (∏ i ∈ A \ B, σ (x i)) * walshChar (A ∩ B) x :=
    fun A B ↦ by rw [walshChar_def, walshChar_def,
      ← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  rw [walshChar_def, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff, hpart S T,
    hpart T S, Finset.inter_comm T S]
  linear_combination -(∏ i ∈ S \ T, σ (x i)) * (∏ i ∈ T \ S, σ (x i)) *
    walshChar_mul_self (S ∩ T) x

private lemma prod_erase_congr [DecidableEq ι] (S : Finset ι) (i : ι) {x y : Ω[ι]}
    (h : ∀ j ≠ i, y j = x j) : (∏ j ∈ S.erase i, σ (y j)) = walshChar (S.erase i) x :=
  Finset.prod_congr rfl fun j hj ↦ by rw [h j (Finset.ne_of_mem_erase hj)]

lemma walshChar_flipCoord [DecidableEq ι] (S : Finset ι) (i : ι) (x : Ω[ι]) :
    walshChar S (flipCoord i x) = if i ∈ S then -walshChar S x else walshChar S x := by
  have he := prod_erase_congr S i (fun j hj ↦ flipCoord_of_ne x hj)
  split_ifs with hi
  · rw [walshChar_def, ← Finset.mul_prod_erase S _ hi, he, flipCoord_same, boolSign_not, neg_mul]
    congr 1; rw [walshChar_def, Finset.mul_prod_erase S (fun j ↦ σ (x j)) hi, ← walshChar_def]
  · rwa [Finset.erase_eq_of_notMem hi, ← walshChar_def] at he

lemma walshChar_update_false [DecidableEq ι] (S : Finset ι) (i : ι) (x : Ω[ι]) :
    walshChar S (Function.update x i false) = walshChar (S.erase i) x := by
  have he := prod_erase_congr S i (fun j hj ↦ Function.update_of_ne hj false x)
  by_cases hi : i ∈ S
  · rwa [walshChar_def, ← Finset.mul_prod_erase S _ hi, Function.update_self, boolSign_false,
      one_mul]
  · rw [Finset.erase_eq_of_notMem hi] at he ⊢; rwa [← walshChar_def] at he

lemma walshChar_update_true [DecidableEq ι] (S : Finset ι) (i : ι) (x : Ω[ι]) :
    walshChar S (Function.update x i true) =
      if i ∈ S then -walshChar (S.erase i) x else walshChar (S.erase i) x := by
  have he := prod_erase_congr S i (fun j hj ↦ Function.update_of_ne hj true x)
  split_ifs with hi
  · rw [walshChar_def, ← Finset.mul_prod_erase S _ hi, Function.update_self, boolSign_true,
      neg_one_mul, he]
  · rw [Finset.erase_eq_of_notMem hi] at he ⊢; rwa [← walshChar_def] at he

lemma walshChar_fin_eq {n : ℕ} (S : Finset (Fin n)) (x : Ω[Fin n]) :
    walshChar S x = CommunicationComplexity.walshChar S x := by
  rw [walshChar_def, CommunicationComplexity.walshChar_eq_prod_boolSign]
end WalshFourier
section SpectralIdentities
variable {ι : Type*} [Fintype ι]
/-- Character expectation $\mathbb{E}_x[\chi_S(x)] = \mathbf{1}_{S = \emptyset}$. -/
theorem cubeExpect_walshChar (S : Finset ι) :
    cubeExpect (walshChar S) = if S.Nonempty then 0 else 1 := by
  split_ifs with hS
  · classical
    obtain ⟨i, hi⟩ := hS
    have hflip := cubeExpect_comp_equiv (flipCoordEquiv i) (walshChar S)
    simp only [flipCoordEquiv_apply, walshChar_flipCoord, hi, ↓reduceIte, cubeExpect_neg] at hflip
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS; exact cubeExpect_const 1

/-- Orthonormality of Walsh–Fourier characters under `BooleanFunction.cubeInner`. -/
theorem cubeInner_walshChar [DecidableEq ι] (S T : Finset ι) :
    cubeInner (walshChar S) (walshChar T) = if S = T then 1 else 0 := by
  rw [cubeInner_def, show (fun x : Ω[ι] ↦ walshChar S x * walshChar T x) =
    walshChar (symmDiff S T) from funext fun x ↦ (walshChar_symmDiff S T x).symm,
    cubeExpect_walshChar]
  have hiff : (symmDiff S T).Nonempty ↔ S ≠ T := by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq]; exact not_iff_not.mpr symmDiff_eq_bot
  by_cases hST : S = T <;> simp [hiff, hST]

/-- Unnormalized character orthogonality over $\iota \to \mathrm{Bool}$. -/
theorem sum_walshChar_mul_walshChar [DecidableEq ι] (S T : Finset ι) :
    (∑ x : Ω[ι], walshChar S x * walshChar T x) =
      if S = T then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have hinner := cubeInner_walshChar S T
  rw [cubeInner_def, cubeExpect_def, div_eq_iff (by positivity)] at hinner
  rw [show (@Finset.univ Ω[ι] _) = (@Finset.univ Ω[ι] instFintypeBoolCube) by ext x; simp, hinner]
  split_ifs <;> ring

private lemma sum_subsets_walshChar_mul_walshChar (x y : Ω[ι]) :
    (∑ S : Finset ι, walshChar S x * walshChar S y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  simp_rw [walshChar_def, ← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]; split_ifs with hxy
  · subst hxy; simp only [boolSign_mul_self]; norm_num
  · obtain ⟨i, hi⟩ : ∃ i : ι, x i ≠ y i := by by_contra! hall; exact hxy (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hxi : x i <;> cases hyi : y i <;>
      first | exact absurd (hxi.trans hyi.symm) hi | norm_num [boolSign_false, boolSign_true]

/-- Normalized Walsh–Fourier coefficient $\widehat{f}(S) := \langle f, \chi_S \rangle$. -/
def fourierCoeff (f : Ω[ι] → ℝ) (S : Finset ι) : ℝ := cubeInner f (walshChar S)

lemma fourierCoeff_def (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff f S = cubeInner f (walshChar S) := rfl

@[simp, grind =] lemma fourierCoeff_zero (S : Finset ι) : fourierCoeff (0 : Ω[ι] → ℝ) S = 0 :=
  cubeInner_zero_left _

lemma fourierCoeff_const (c : ℝ) (S : Finset ι) :
    fourierCoeff (fun _ : Ω[ι] ↦ c) S = if S.Nonempty then 0 else c := by
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_smul, cubeExpect_walshChar]; split_ifs <;> ring

lemma fourierCoeff_add (f g : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ f x + g x) S = fourierCoeff f S + fourierCoeff g S :=
  cubeInner_add_left f g (walshChar S)

lemma fourierCoeff_sub (f g : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ f x - g x) S = fourierCoeff f S - fourierCoeff g S :=
  cubeInner_sub_left f g (walshChar S)

@[simp] lemma fourierCoeff_neg (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ -f x) S = -fourierCoeff f S := by
  simp only [fourierCoeff_def, cubeInner_def, neg_mul, cubeExpect_neg]

lemma fourierCoeff_smul (c : ℝ) (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ c * f x) S = c * fourierCoeff f S :=
  cubeInner_smul_left c f (walshChar S)

lemma fourierCoeff_sum {α : Type*} (s : Finset α) (f : α → Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ ∑ a ∈ s, f a x) S = ∑ a ∈ s, fourierCoeff (f a) S :=
  cubeInner_sum_left s f (walshChar S)

lemma fourierCoeff_walshChar [DecidableEq ι] (S T : Finset ι) :
    fourierCoeff (walshChar S) T = if S = T then 1 else 0 := cubeInner_walshChar S T

@[simp, grind =] lemma fourierCoeff_empty (f : Ω[ι] → ℝ) : fourierCoeff f ∅ = cubeExpect f := by
  simp [fourierCoeff_def, cubeInner_def]

lemma fourierCoeff_fin_eq {n : ℕ} (f : Ω[Fin n] → ℝ) (S : Finset (Fin n)) :
    fourierCoeff f S = CommunicationComplexity.fourierCoeff f S := by
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, Fintype.card_fin,
    CommunicationComplexity.fourierCoeff_def, CommunicationComplexity.walshCoeff_def,
    div_eq_inv_mul, show (@Finset.univ Ω[Fin n] instFintypeBoolCube) =
      (@Finset.univ Ω[Fin n] Pi.instFintype) by ext x; simp [@Finset.mem_univ _ Pi.instFintype]]
  simp_rw [walshChar_fin_eq]

/-- Walsh–Fourier inversion formula $f(x) = \sum_{S \subseteq \iota} \widehat{f}(S)\,\chi_S(x)$. -/
theorem fourier_inversion (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    f x = ∑ S : Finset ι, fourierCoeff f S * walshChar S x := by
  simp_rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, div_mul_eq_mul_div, ← Finset.sum_div,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_subsets_walshChar_mul_walshChar]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp [mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ Fintype.card ι ≠ 0)]

/-- Walsh–Fourier transform as an `ℝ`-linear equivalence $(\iota \to \mathrm{Bool}) \to \mathbb{R}
\simeq_\mathbb{R} (\mathrm{Finset}\,\iota \to \mathbb{R})$. -/
def walshLinearEquiv : (Ω[ι] → ℝ) ≃ₗ[ℝ] (Finset ι → ℝ) where
  toFun f S := fourierCoeff f S
  map_add' f g := funext fun S ↦ fourierCoeff_add f g S
  map_smul' c f := funext fun S ↦ fourierCoeff_smul c f S
  invFun coeff x := ∑ S : Finset ι, coeff S * walshChar S x
  left_inv f := funext fun x ↦ (fourier_inversion f x).symm
  right_inv coeff := funext fun S ↦ by
    classical
    dsimp only; rw [fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
    rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
      (fun hm ↦ absurd (Finset.mem_univ S) hm)]; simp

lemma walshLinearEquiv_def :
    (walshLinearEquiv : (Ω[ι] → ℝ) ≃ₗ[ℝ] (Finset ι → ℝ)).toFun = fourierCoeff := rfl

@[simp, grind =] lemma walshLinearEquiv_apply (f : Ω[ι] → ℝ) (S : Finset ι) :
    walshLinearEquiv f S = fourierCoeff f S := rfl

@[simp, grind =] lemma walshLinearEquiv_symm_apply (coeff : Finset ι → ℝ) (x : Ω[ι]) :
    walshLinearEquiv.symm coeff x = ∑ S : Finset ι, coeff S * walshChar S x := rfl

/-- Bundled `ℝ`-vector-space basis of Walsh–Fourier characters $\{\chi_S : S \subseteq \iota\}$. -/
def walshBasis : Module.Basis (Finset ι) ℝ (Ω[ι] → ℝ) := Module.Basis.ofEquivFun walshLinearEquiv

lemma walshBasis_def : (walshBasis : Module.Basis (Finset ι) ℝ (Ω[ι] → ℝ)) =
    Module.Basis.ofEquivFun walshLinearEquiv := rfl

@[simp, grind =] lemma walshBasis_apply (S : Finset ι) : walshBasis S = walshChar S := by
  classical
  ext x; rw [walshBasis_def, Module.Basis.coe_ofEquivFun]; dsimp only
  rw [walshLinearEquiv_symm_apply, Finset.sum_eq_single S
    (fun T _ hTS ↦ by simp [Pi.single_eq_of_ne hTS]) (fun hm ↦ absurd (Finset.mem_univ S) hm)]
  simp

@[simp, grind =] lemma walshBasis_repr_apply (f : Ω[ι] → ℝ) (S : Finset ι) :
    walshBasis.repr f S = fourierCoeff f S := by
  rw [walshBasis_def, Module.Basis.ofEquivFun_repr_apply, walshLinearEquiv_apply]

/-- Orthonormality of `BooleanFunction.walshBasis` under `BooleanFunction.cubeInner`. -/
theorem cubeInner_walshBasis [DecidableEq ι] (S T : Finset ι) :
    cubeInner (walshBasis S) (walshBasis T) = if S = T then 1 else 0 := by
  simp [cubeInner_walshChar]
end SpectralIdentities
section WalshFiniteBasis
variable {ι : Type*} [Finite ι]
/-- Linear independence of the Walsh–Fourier characters $\{\chi_S : S \subseteq \iota\}$. -/
theorem linearIndependent_walshChar : LinearIndependent ℝ (walshChar : Finset ι → Ω[ι] → ℝ) := by
  cases nonempty_fintype ι
  simpa only [funext walshBasis_apply] using (walshBasis (ι := ι)).linearIndependent

/-- The Walsh–Fourier characters $\{\chi_S : S \subseteq \iota\}$ span $(\iota \to \mathrm{Bool})
\to \mathbb{R}$. -/
theorem span_range_walshChar :
    Submodule.span ℝ (Set.range (walshChar : Finset ι → Ω[ι] → ℝ)) = ⊤ := by
  cases nonempty_fintype ι
  simpa only [funext walshBasis_apply] using (walshBasis (ι := ι)).span_eq
end WalshFiniteBasis
section SpectralIdentitiesMore
variable {ι : Type*} [Fintype ι]
/-- Plancherel's identity $\langle f, g \rangle = \sum_S \widehat{f}(S)\,\widehat{g}(S)$. -/
theorem plancherel (f g : Ω[ι] → ℝ) :
    cubeInner f g = ∑ S : Finset ι, fourierCoeff f S * fourierCoeff g S := by
  conv_lhs => rw [cubeInner_def]; arg 1; ext x; rw [fourier_inversion f x, Finset.sum_mul]
  rw [cubeExpect_sum]; exact Finset.sum_congr rfl fun S _ ↦ by
    simp_rw [mul_right_comm _ (walshChar S _), mul_assoc, cubeExpect_smul, ← cubeInner_def,
      ← fourierCoeff_def]

/-- Parseval's identity $\mathbb{E}[f^2] = \sum_{S \subseteq \iota} \widehat{f}(S)^2$. -/
theorem parseval (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ f x ^ 2) = ∑ S : Finset ι, fourierCoeff f S ^ 2 := by
  simpa only [cubeInner_def, sq] using plancherel f f

/-- Spectral variance identity $\mathrm{Var}[f] = \sum_{S \ne \emptyset} \widehat{f}(S)^2$. -/
theorem cubeVar_eq_sum_fourierCoeff_sq (f : Ω[ι] → ℝ) :
    cubeVar f = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty), fourierCoeff f S ^ 2 := by
  classical
  rw [cubeVar_eq_sub, parseval,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι)), fourierCoeff_empty,
    add_sub_cancel_left]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext S; simp

/-- Homogeneous degree-$k$ Walsh–Fourier projection $f^{=k}$. -/
def fourierLevelProj (k : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, fourierCoeff f S * walshChar S x

lemma fourierLevelProj_def (k : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) : fourierLevelProj k f x =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, fourierCoeff f S * walshChar S x := rfl

/-- Degree-$\le d$ truncated Walsh–Fourier projection $f^{\le d}$. -/
def fourierTruncProj (d : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), fourierCoeff f S * walshChar S x

lemma fourierTruncProj_def (d : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) : fourierTruncProj d f x =
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), fourierCoeff f S * walshChar S x :=
  rfl

/-- Degree-$k$ Fourier weight $W^k[f] := \sum_{|S| = k} \widehat{f}(S)^2$. -/
def fourierWeight (k : ℕ) (f : Ω[ι] → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, fourierCoeff f S ^ 2

lemma fourierWeight_def (k : ℕ) (f : Ω[ι] → ℝ) :
    fourierWeight k f = ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, fourierCoeff f S ^ 2 := rfl

/-- Predicate asserting that $f$ has Walsh–Fourier degree at most $d$. -/
def HasFourierDegreeLE (d : ℕ) (f : Ω[ι] → ℝ) : Prop :=
  ∀ S : Finset ι, d < S.card → fourierCoeff f S = 0

lemma hasFourierDegreeLE_def (d : ℕ) (f : Ω[ι] → ℝ) :
    HasFourierDegreeLE d f = (∀ S : Finset ι, d < S.card → fourierCoeff f S = 0) := rfl

@[simp, grind =] lemma hasFourierDegreeLE_iff {d : ℕ} {f : Ω[ι] → ℝ} :
    HasFourierDegreeLE d f ↔ ∀ S : Finset ι, d < S.card → fourierCoeff f S = 0 := Iff.rfl

lemma fourierWeight_nonneg (k : ℕ) (f : Ω[ι] → ℝ) : 0 ≤ fourierWeight k f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =] lemma fourierWeight_zero_eq (f : Ω[ι] → ℝ) :
    fourierWeight 0 f = (cubeExpect f) ^ 2 := by simp [fourierWeight_def]

/-- Total Fourier weight identity $\sum_{k = 0}^{|\iota|} W^k[f] = \mathbb{E}[f^2]$. -/
theorem sum_fourierWeight_eq (f : Ω[ι] → ℝ) :
    (∑ k ∈ Finset.range (Fintype.card ι + 1), fourierWeight k f) =
      cubeExpect (fun x ↦ f x ^ 2) := by
  rw [parseval]; simp_rw [fourierWeight_def, ← Finset.univ_filter_card_eq]
  exact Finset.sum_fiberwise_of_maps_to
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)) _

/-- Variance decomposition $\mathrm{Var}[f] = \sum_{k = 1}^{|\iota|} W^k[f]$. -/
theorem cubeVar_eq_sum_fourierWeight (f : Ω[ι] → ℝ) :
    cubeVar f = ∑ k ∈ Finset.Icc 1 (Fintype.card ι), fourierWeight k f := by
  have htot := sum_fourierWeight_eq f
  rw [show Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), fourierWeight_zero_eq] at htot
  rw [cubeVar_eq_sub, ← htot]; ring

@[simp, grind =] lemma fourierCoeff_fourierTruncProj (d : ℕ) (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fourierTruncProj d f) S = if S.card ≤ d then fourierCoeff f S else 0 := by
  classical
  change fourierCoeff (fun x ↦ ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.card ≤ d),
    fourierCoeff f T * walshChar T x) S = _
  rw [fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]; split_ifs with hS
  · rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
      (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩) hm)]; simp
  · exact Finset.sum_eq_zero fun T hT ↦ by
      simp [show T ≠ S from fun h ↦ hS (h ▸ (Finset.mem_filter.mp hT).2)]

lemma hasFourierDegreeLE_fourierTruncProj (d : ℕ) (f : Ω[ι] → ℝ) :
    HasFourierDegreeLE d (fourierTruncProj d f) :=
  fun S hS ↦ by simp [fourierCoeff_fourierTruncProj, not_le_of_gt hS]

/-- Exact $L^2$ tail error $\mathbb{E}[(f - f^{\le d})^2] = \sum_{|S| > d} \widehat{f}(S)^2$. -/
theorem cubeExpect_sub_fourierTruncProj_sq (d : ℕ) (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ (f x - fourierTruncProj d f x) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ d < S.card), fourierCoeff f S ^ 2 := by
  rw [parseval]
  simp_rw [show ∀ S : Finset ι, fourierCoeff (fun x ↦ f x - fourierTruncProj d f x) S ^ 2 =
    if d < S.card then fourierCoeff f S ^ 2 else 0 from fun S ↦ by
    rw [fourierCoeff_sub, fourierCoeff_fourierTruncProj]
    by_cases hS : S.card ≤ d <;> simp [hS, not_lt_of_ge, lt_of_not_ge]]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

lemma HasFourierDegreeLE.mono {d₁ d₂ : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d₁ f) (hd : d₁ ≤ d₂) : HasFourierDegreeLE d₂ f :=
  fun S hS ↦ hf S (hd.trans_lt hS)

lemma hasFourierDegreeLE_zero (d : ℕ) : HasFourierDegreeLE d (0 : Ω[ι] → ℝ) :=
  fun S _ ↦ fourierCoeff_zero S

lemma hasFourierDegreeLE_const (d : ℕ) (c : ℝ) :
    HasFourierDegreeLE d (fun _ : Ω[ι] ↦ c) := fun S hS ↦ by
  simp [fourierCoeff_const, Finset.card_pos.mp ((Nat.zero_le d).trans_lt hS)]

lemma HasFourierDegreeLE.add {d : ℕ} {f g : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) (hg : HasFourierDegreeLE d g) :
    HasFourierDegreeLE d (fun x ↦ f x + g x) :=
  fun S hS ↦ by rw [fourierCoeff_add, hf S hS, hg S hS, add_zero]

lemma HasFourierDegreeLE.sub {d : ℕ} {f g : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) (hg : HasFourierDegreeLE d g) :
    HasFourierDegreeLE d (fun x ↦ f x - g x) :=
  fun S hS ↦ by rw [fourierCoeff_sub, hf S hS, hg S hS, sub_zero]

lemma HasFourierDegreeLE.neg {d : ℕ} {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f) :
    HasFourierDegreeLE d (fun x ↦ -f x) := fun S hS ↦ by rw [fourierCoeff_neg, hf S hS, neg_zero]

lemma HasFourierDegreeLE.smul {d : ℕ} (c : ℝ) {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f) :
    HasFourierDegreeLE d (fun x ↦ c * f x) :=
  fun S hS ↦ by rw [fourierCoeff_smul, hf S hS, mul_zero]

lemma hasFourierDegreeLE_walshChar {d : ℕ} {S : Finset ι} (hS : S.card ≤ d) :
    HasFourierDegreeLE d (walshChar S) := fun T hT ↦ by
  classical
  rw [fourierCoeff_walshChar]; simp [show S ≠ T from fun h ↦ not_lt_of_ge hS (h ▸ hT)]

lemma eq_fourierTruncProj_of_hasFourierDegreeLE {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) (x : Ω[ι]) : f x = fourierTruncProj d f x := by
  rw [fourier_inversion f x, fourierTruncProj_def]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
  rw [hf S (lt_of_not_ge fun hle ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)), zero_mul]

/-- Subadditivity of Walsh–Fourier degree under pointwise multiplication. -/
theorem HasFourierDegreeLE.mul {d₁ d₂ : ℕ} {f g : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d₁ f) (hg : HasFourierDegreeLE d₂ g) :
    HasFourierDegreeLE (d₁ + d₂) (fun x ↦ f x * g x) := by
  classical
  have hprod : (fun x : Ω[ι] ↦ f x * g x) =
      fun x ↦ ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ A.card ≤ d₁),
        ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ B.card ≤ d₂),
          (fourierCoeff f A * fourierCoeff g B) * walshChar (symmDiff A B) x := funext fun x ↦ by
    rw [eq_fourierTruncProj_of_hasFourierDegreeLE hf x,
      eq_fourierTruncProj_of_hasFourierDegreeLE hg x,
      fourierTruncProj_def, fourierTruncProj_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun A _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by rw [walshChar_symmDiff]; ring
  intro S hS; rw [hprod, fourierCoeff_sum]; refine Finset.sum_eq_zero fun A hA ↦ ?_
  rw [fourierCoeff_sum]; refine Finset.sum_eq_zero fun B hB ↦ ?_
  have hcardSD : (symmDiff A B).card ≤ d₁ + d₂ :=
    (Finset.card_le_card Finset.symmDiff_subset_union).trans ((Finset.card_union_le A B).trans
      (add_le_add (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2))
  rw [fourierCoeff_smul, hasFourierDegreeLE_walshChar hcardSD S hS, mul_zero]

lemma fourierTruncProj_one_eq (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    fourierTruncProj 1 f x = fourierCoeff f ∅ + ∑ i : ι, fourierCoeff f {i} * σ (x i) := by
  classical
  rw [fourierTruncProj_def, show Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1) =
    insert ∅ ((Finset.univ : Finset ι).powersetCard 1) by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_powersetCard, Finset.subset_univ, ← Finset.card_eq_zero]; omega,
    Finset.sum_insert (by simp), walshChar_empty, mul_one, Finset.powersetCard_one, Finset.sum_map]
  simp
end SpectralIdentitiesMore
/-! ### Coordinate Expectations, Discrete Derivatives, Influences, and Discrete Poincaré -/
section CoordinateCalculus
variable {ι : Type*}
/-- Fiberwise coordinate expectation $E_i f(x)$. -/
def coordExpect (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ := by
  classical exact (f (Function.update x i false) + f (Function.update x i true)) / 2

lemma coordExpect_def (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) : coordExpect i f x = by
  classical exact (f (Function.update x i false) + f (Function.update x i true)) / 2 := rfl

private lemma update_congr_dec {ι : Type*} [DecidableEq ι] (x : Ω[ι]) (i : ι) (b : Bool) :
    (@Function.update ι (fun _ ↦ Bool) (Classical.decEq ι) x i b) = Function.update x i b := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

@[simp, grind =] lemma coordExpect_apply [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    coordExpect i f x = (f (Function.update x i false) + f (Function.update x i true)) / 2 := by
  rw [coordExpect_def, update_congr_dec, update_congr_dec]

/-- Discrete coordinate derivative $D_i f(x)$. -/
def coordDiff (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ := by
  classical exact (f (Function.update x i false) - f (Function.update x i true)) / 2

lemma coordDiff_def (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) : coordDiff i f x = by
  classical exact (f (Function.update x i false) - f (Function.update x i true)) / 2 := rfl

@[simp, grind =] lemma coordDiff_apply [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    coordDiff i f x = (f (Function.update x i false) - f (Function.update x i true)) / 2 := by
  rw [coordDiff_def, update_congr_dec, update_congr_dec]

/-- Pointwise decomposition $f(x) = E_i f(x) + \sigma(x_i)\,D_i f(x)$. -/
theorem coordExpect_add_boolSign_mul_coordDiff (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    coordExpect i f x + σ (x i) * coordDiff i f x = f x := by
  classical
  rw [coordExpect_apply, coordDiff_apply]; obtain ⟨hf0, hf1⟩ := flipCoord_eq_update i x
  cases hxi : x i <;> [rw [boolSign_false, (hf0 hxi).1]; rw [boolSign_true, (hf1 hxi).1]] <;> ring

lemma coordExpect_eq_add_flipCoord [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    coordExpect i f x = (f x + f (flipCoord i x)) / 2 := by
  rw [coordExpect_apply]; obtain ⟨hf0, hf1⟩ := flipCoord_eq_update i x
  cases hxi : x i <;> [rw [(hf0 hxi).1, (hf0 hxi).2]; rw [(hf1 hxi).1, (hf1 hxi).2, add_comm]]

lemma coordDiff_eq_boolSign_mul_sub_flipCoord [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    coordDiff i f x = σ (x i) * (f x - f (flipCoord i x)) / 2 := by
  rw [coordDiff_apply]; obtain ⟨hf0, hf1⟩ := flipCoord_eq_update i x
  cases hxi : x i <;> [rw [boolSign_false, (hf0 hxi).1, (hf0 hxi).2, one_mul];
    (rw [boolSign_true, (hf1 hxi).1, (hf1 hxi).2]; ring)]
end CoordinateCalculus
section InfluencesAndPoincare
variable {ι : Type*} [Fintype ι]
/-- Coordinate influence $\mathrm{Inf}_i[f] := \mathbb{E}_x[(D_i f(x))^2]$. -/
def coordInf (i : ι) (f : Ω[ι] → ℝ) : ℝ := cubeExpect (fun x ↦ coordDiff i f x ^ 2)

lemma coordInf_def (i : ι) (f : Ω[ι] → ℝ) :
    coordInf i f = cubeExpect (fun x ↦ coordDiff i f x ^ 2) := rfl

lemma coordInf_nonneg (i : ι) (f : Ω[ι] → ℝ) : 0 ≤ coordInf i f :=
  cubeExpect_nonneg fun x ↦ sq_nonneg (coordDiff i f x)

/-- Total influence $\mathbf{I}[f] := \sum_{i \in \iota} \mathrm{Inf}_i[f]$. -/
def totalInf (f : Ω[ι] → ℝ) : ℝ := ∑ i : ι, coordInf i f

lemma totalInf_def (f : Ω[ι] → ℝ) : totalInf f = ∑ i : ι, coordInf i f := rfl

lemma totalInf_nonneg (f : Ω[ι] → ℝ) : 0 ≤ totalInf f :=
  Finset.sum_nonneg fun i _ ↦ coordInf_nonneg i f

private lemma fourierCoeff_comp_flipCoord [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ f (flipCoord i x)) S =
      if i ∈ S then -fourierCoeff f S else fourierCoeff f S := by
  rw [fourierCoeff_def, cubeInner_def, ← cubeExpect_flipCoord i]
  simp only [flipCoord_flipCoord, walshChar_flipCoord]
  split_ifs <;> [simp_rw [mul_neg, cubeExpect_neg, ← cubeInner_def, ← fourierCoeff_def]; rfl]

/-- Spectral formula $\widehat{E_i f}(S) = \mathbf{1}_{i \notin S}\,\widehat{f}(S)$. -/
theorem fourierCoeff_coordExpect [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (coordExpect i f) S = if i ∈ S then 0 else fourierCoeff f S := by
  rw [show coordExpect i f = fun x ↦ (1 / 2 : ℝ) * (f x + f (flipCoord i x)) by
    funext x; rw [coordExpect_eq_add_flipCoord]; ring,
    fourierCoeff_smul, fourierCoeff_add, fourierCoeff_comp_flipCoord]
  split_ifs <;> ring

/-- Spectral formula $\widehat{D_i f}(S) = \mathbf{1}_{i \notin S}\,\widehat{f}(S \cup \{i\})$. -/
theorem fourierCoeff_coordDiff [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (coordDiff i f) S = if i ∈ S then 0 else fourierCoeff f (insert i S) := by
  have hsd_eq : symmDiff {i} S = if i ∈ S then S.erase i else insert i S := by
    ext j; by_cases hi : i ∈ S <;> by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hi, hj]
  let g : Ω[ι] → ℝ := fun x ↦ σ (x i) * f x
  have h1 : fourierCoeff g S = fourierCoeff f (symmDiff {i} S) := by
    rw [fourierCoeff_def, cubeInner_def, fourierCoeff_def, cubeInner_def]
    congr 1; funext x; dsimp [g]; rw [walshChar_symmDiff, walshChar_singleton]; ring
  rw [show coordDiff i f = fun x ↦ (1 / 2 : ℝ) * (g x + g (flipCoord i x)) by
    funext x; dsimp [g]; rw [coordDiff_eq_boolSign_mul_sub_flipCoord, flipCoord_same,
      boolSign_not]; ring,
    fourierCoeff_smul, fourierCoeff_add, fourierCoeff_comp_flipCoord i g S, h1, hsd_eq]
  split_ifs <;> ring

/-- Pointwise Walsh–Fourier expansion $E_i f(x) = \sum_{S \not\ni i} \widehat{f}(S)\,\chi_S(x)$. -/
theorem coordExpect_eq_sum_fourierCoeff [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    coordExpect i f x =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∉ S), fourierCoeff f S * walshChar S x := by
  rw [fourier_inversion (coordExpect i f) x]; simp_rw [fourierCoeff_coordExpect]
  rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ ↦ by by_cases hi : i ∈ S <;> simp [hi]

/-- Pointwise Walsh–Fourier expansion
$D_i f(x) = \sum_{S \ni i} \widehat{f}(S)\,\chi_{S \setminus \{i\}}(x)$. -/
theorem coordDiff_eq_sum_fourierCoeff [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    coordDiff i f x = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
      fourierCoeff f S * walshChar (S.erase i) x := by
  rw [fourier_inversion (coordDiff i f) x]; simp_rw [fourierCoeff_coordDiff]
  simp_rw [show ∀ T : Finset ι,
    (if i ∈ T then (0 : ℝ) else fourierCoeff f (insert i T)) * walshChar T x =
      if i ∉ T then fourierCoeff f (insert i T) * walshChar T x else 0 from fun T ↦ by
    by_cases hi : i ∈ T <;> simp [hi]]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun T _ ↦ insert i T)
    (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩)
    (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
    (fun S hS ↦ ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
      Finset.insert_erase (Finset.mem_filter.mp hS).2⟩)
    (fun T hT ↦ by rw [Finset.erase_insert (Finset.mem_filter.mp hT).2])
  simpa only [Finset.erase_insert (Finset.mem_filter.mp hT₁).2,
    Finset.erase_insert (Finset.mem_filter.mp hT₂).2] using congr_arg (fun U ↦ U.erase i) hEq

/-- Spectral formula $\mathrm{Inf}_i[f] = \sum_{S \ni i} \widehat{f}(S)^2$. -/
theorem coordInf_eq_sum_fourierCoeff_sq [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) :
    coordInf i f = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S), fourierCoeff f S ^ 2 := by
  rw [coordInf_def, parseval]; simp_rw [fourierCoeff_coordDiff]
  simp_rw [show ∀ S : Finset ι, (if i ∈ S then (0 : ℝ) else fourierCoeff f (insert i S)) ^ 2 =
    if i ∉ S then fourierCoeff f (insert i S) ^ 2 else 0 from fun S ↦ by
    by_cases hi : i ∈ S <;> simp [hi]]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun S _ ↦ insert i S)
    (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i S⟩)
    (fun S hS T hT hEq ↦ ?_)
    (fun T hT ↦ ⟨T.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i T⟩,
      Finset.insert_erase (Finset.mem_filter.mp hT).2⟩) (fun _ _ ↦ rfl)
  simpa [Finset.erase_insert (Finset.mem_filter.mp hS).2,
    Finset.erase_insert (Finset.mem_filter.mp hT).2] using congr_arg (fun U ↦ U.erase i) hEq

/-- Quarter-squared-difference formula for `BooleanFunction.coordInf`. -/
theorem coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq [DecidableEq ι] (i : ι) (f : Ω[ι] → ℝ) :
    coordInf i f = (1 / 4 : ℝ) * cubeExpect (fun x ↦ (f x - f (flipCoord i x)) ^ 2) := by
  rw [coordInf_def, show (fun x : Ω[ι] ↦ coordDiff i f x ^ 2) =
    fun x ↦ (1 / 4 : ℝ) * (f x - f (flipCoord i x)) ^ 2 from funext fun x ↦ by
    rw [coordDiff_eq_boolSign_mul_sub_flipCoord]
    rcases boolSign_eq_one_or_neg_one (x i) with h | h <;> rw [h] <;> ring, cubeExpect_smul]

/-- Spectral formula $\mathbf{I}[f] = \sum_{S \subseteq \iota} |S|\,\widehat{f}(S)^2$. -/
theorem totalInf_eq_sum_card_mul_fourierCoeff_sq (f : Ω[ι] → ℝ) :
    totalInf f = ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff f S ^ 2 := by
  classical
  rw [totalInf_def]; simp_rw [coordInf_eq_sum_fourierCoeff_sq, Finset.sum_filter]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]

/-- Level-weight formula $\mathbf{I}[f] = \sum_{k = 1}^{|\iota|} k\,W^k[f]$. -/
theorem totalInf_eq_sum_fourierWeight (f : Ω[ι] → ℝ) :
    totalInf f = ∑ k ∈ Finset.Icc 1 (Fintype.card ι), (k : ℝ) * fourierWeight k f := by
  rw [totalInf_eq_sum_card_mul_fourierCoeff_sq, ← Finset.sum_fiberwise_of_maps_to
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)) _,
    show Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), Finset.sum_eq_zero fun S hS ↦ by
      simp [(Finset.mem_filter.mp hS).2], zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierWeight_def, Finset.mul_sum, ← Finset.univ_filter_card_eq]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]

/-- **Discrete Poincaré inequality** $\mathrm{Var}[f] \le \mathbf{I}[f]$. -/
theorem cubeVar_le_totalInf (f : Ω[ι] → ℝ) : cubeVar f ≤ totalInf f := by
  rw [cubeVar_eq_sum_fourierWeight, totalInf_eq_sum_fourierWeight]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (fourierWeight_nonneg k f)

/-- Equality in the discrete Poincaré inequality holds iff $f$ has Fourier degree at most $1$. -/
theorem cubeVar_eq_totalInf_iff_hasFourierDegreeLE_one (f : Ω[ι] → ℝ) :
    cubeVar f = totalInf f ↔ HasFourierDegreeLE 1 f := by
  have hnn : ∀ k ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ ((k : ℝ) - 1) * fourierWeight k f :=
    fun k hk ↦ mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (Finset.mem_Icc.mp hk).1))
      (fourierWeight_nonneg k f)
  rw [cubeVar_eq_sum_fourierWeight, totalInf_eq_sum_fourierWeight, eq_comm,
    ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [show ∀ k : ℕ, (k : ℝ) * fourierWeight k f - fourierWeight k f =
    ((k : ℝ) - 1) * fourierWeight k f from fun _ ↦ by ring]
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn, hasFourierDegreeLE_iff]
  refine ⟨fun hall S hS ↦ ?_, fun hdeg k hk ↦ ?_⟩
  · have hk := hall S.card (Finset.mem_Icc.mpr ⟨by omega, S.card_le_univ⟩)
    have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    have hw0 := (mul_eq_zero.mp hk).resolve_left (by linarith)
    rw [fourierWeight_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hw0
    exact sq_eq_zero_iff.mp (hw0 S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩))
  · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hk1
    · simp
    · rw [fourierWeight_def, Finset.sum_eq_zero fun S hS ↦ by
        rw [hdeg S ((Finset.mem_powersetCard.mp hS).2 ▸ hk1), sq, zero_mul], mul_zero]
end InfluencesAndPoincare
/-! ### Boolean-Valued Functions, Juntas, Degree-One Classification, and Affine Fourth Moments -/
section BoolDefs
variable {ι : Type*}
/-- Predicate asserting that $f$ takes values in $\{1, -1\}$. -/
def IsBoolValued (f : Ω[ι] → ℝ) : Prop := ∀ x, f x = 1 ∨ f x = -1

lemma isBoolValued_def (f : Ω[ι] → ℝ) : IsBoolValued f = (∀ x, f x = 1 ∨ f x = -1) := rfl

@[simp, grind =] lemma isBoolValued_iff {f : Ω[ι] → ℝ} :
    IsBoolValued f ↔ ∀ x, f x = 1 ∨ f x = -1 := Iff.rfl

lemma isBoolValued_iff_sq_eq_one {f : Ω[ι] → ℝ} : IsBoolValued f ↔ ∀ x, f x ^ 2 = 1 := by
  simp only [isBoolValued_iff, sq_eq_one_iff]

lemma IsBoolValued.sq_eq_one {f : Ω[ι] → ℝ} (hf : IsBoolValued f) (x : Ω[ι]) : f x ^ 2 = 1 :=
  isBoolValued_iff_sq_eq_one.mp hf x

lemma IsBoolValued.coordDiff_mem {f : Ω[ι] → ℝ} (hf : IsBoolValued f) (i : ι) (x : Ω[ι]) :
    coordDiff i f x = 0 ∨ coordDiff i f x = 1 ∨ coordDiff i f x = -1 := by
  classical
  rw [coordDiff_apply]
  rcases hf (Function.update x i false) with h0 | h0 <;>
    rcases hf (Function.update x i true) with h1 | h1 <;> rw [h0, h1] <;> norm_num

/-- Predicate asserting that $f$ depends only on coordinates in $J \subseteq \iota$ ($J$-junta). -/
def DependsOnlyOn (J : Finset ι) (f : Ω[ι] → ℝ) : Prop :=
  ∀ ⦃x y : Ω[ι]⦄, (∀ i ∈ J, x i = y i) → f x = f y

lemma dependsOnlyOn_def (J : Finset ι) (f : Ω[ι] → ℝ) :
    DependsOnlyOn J f = (∀ ⦃x y : Ω[ι]⦄, (∀ i ∈ J, x i = y i) → f x = f y) := rfl

@[simp, grind =] lemma dependsOnlyOn_iff {J : Finset ι} {f : Ω[ι] → ℝ} :
    DependsOnlyOn J f ↔ ∀ ⦃x y : Ω[ι]⦄, (∀ i ∈ J, x i = y i) → f x = f y := Iff.rfl

/-- Predicate asserting that $f$ is a constant $\pm 1$ function or a signed dictator. -/
def IsSignedDictatorOrConst (f : Ω[ι] → ℝ) : Prop :=
  (f = fun _ ↦ 1) ∨ (f = fun _ ↦ -1) ∨ ∃ i : ι, (f = fun x ↦ σ (x i)) ∨ (f = fun x ↦ -σ (x i))

lemma isSignedDictatorOrConst_def (f : Ω[ι] → ℝ) :
    IsSignedDictatorOrConst f = ((f = fun _ ↦ 1) ∨ (f = fun _ ↦ -1) ∨
      ∃ i : ι, (f = fun x ↦ σ (x i)) ∨ (f = fun x ↦ -σ (x i))) := rfl

@[simp, grind =] lemma isSignedDictatorOrConst_iff {f : Ω[ι] → ℝ} :
    IsSignedDictatorOrConst f ↔ (f = fun _ ↦ 1) ∨ (f = fun _ ↦ -1) ∨
      ∃ i : ι, (f = fun x ↦ σ (x i)) ∨ (f = fun x ↦ -σ (x i)) := Iff.rfl
end BoolDefs
section BoolValuedAndJuntas
variable {ι : Type*} [Fintype ι]
lemma IsBoolValued.cubeExpect_sq {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    cubeExpect (fun x ↦ f x ^ 2) = 1 := by simp_rw [hf.sq_eq_one, cubeExpect_const]

lemma IsBoolValued.cubeVar_eq {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    cubeVar f = 1 - (cubeExpect f) ^ 2 := by rw [cubeVar_eq_sub, hf.cubeExpect_sq]

lemma IsBoolValued.cubeVar_le_one {f : Ω[ι] → ℝ} (hf : IsBoolValued f) : cubeVar f ≤ 1 := by
  rw [hf.cubeVar_eq]; linarith [sq_nonneg (cubeExpect f)]

lemma IsBoolValued.coordInf_le_one {f : Ω[ι] → ℝ} (hf : IsBoolValued f) (i : ι) :
    coordInf i f ≤ 1 := by
  rw [coordInf_def]; refine (cubeExpect_mono fun x ↦ ?_).trans_eq (cubeExpect_const 1)
  rcases hf.coordDiff_mem i x with h0 | h1 | hm1 <;> [rw [h0]; rw [h1]; rw [hm1]] <;> norm_num

/-- For Boolean-valued $f$, $\mathrm{Inf}_i[f] = \Pr_x[f(x) \ne f(x^{\oplus i})]$. -/
theorem IsBoolValued.coordInf_eq_prob_ne_flipCoord [DecidableEq ι] {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (i : ι) :
    coordInf i f = ((Finset.univ.filter (fun x : Ω[ι] ↦ f x ≠ f (flipCoord i x))).card : ℝ) /
      (2 : ℝ) ^ Fintype.card ι := by
  rw [coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq, cubeExpect_def,
    show (@Finset.univ Ω[ι] instFintypeBoolCube) = (@Finset.univ Ω[ι] Pi.instFintype) by
      ext x; simp [@Finset.mem_univ _ Pi.instFintype]]
  simp_rw [show ∀ x : Ω[ι], (f x - f (flipCoord i x)) ^ 2 =
    if f x ≠ f (flipCoord i x) then 4 else 0 from fun x ↦ by
    rcases hf x with hx | hx <;> rcases hf (flipCoord i x) with hy | hy <;>
      simp [hx, hy] <;> norm_num]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring

/-- For Boolean-valued $f$ and $p > 0$, $\mathbb{E}_x[|D_i f(x)|^p] = \mathrm{Inf}_i[f]$. -/
theorem IsBoolValued.cubeExpect_abs_coordDiff_rpow {f : Ω[ι] → ℝ} (hf : IsBoolValued f)
    {p : ℝ} (hp : 0 < p) (i : ι) :
    cubeExpect (fun x ↦ |coordDiff i f x| ^ p) = coordInf i f := by
  rw [coordInf_def]; congr 1; funext x; rcases hf.coordDiff_mem i x with h0 | h1 | hm1 <;>
    [simp [h0, Real.zero_rpow hp.ne']; simp [h1]; (rw [hm1]; norm_num)]

/-- For Boolean-valued $f$ and $p > 0$, $\|D_i f\|_p = \mathrm{Inf}_i[f]^{1/p}$. -/
theorem IsBoolValued.cubeLpNorm_coordDiff {f : Ω[ι] → ℝ} (hf : IsBoolValued f)
    {p : ℝ} (hp : 0 < p) (i : ι) :
    cubeLpNorm p (coordDiff i f) = (coordInf i f) ^ (1 / p) := by
  rw [cubeLpNorm_def, hf.cubeExpect_abs_coordDiff_rpow hp i]

/-- Spectral characterization of $J$-juntas via vanishing Fourier coefficients outside $J$. -/
theorem dependsOnlyOn_iff_fourierCoeff_eq_zero {J : Finset ι} {f : Ω[ι] → ℝ} :
    DependsOnlyOn J f ↔ ∀ S : Finset ι, ¬ S ⊆ J → fourierCoeff f S = 0 := by
  classical
  refine ⟨fun hJ S hnot ↦ ?_, fun hspec x y hxy ↦ ?_⟩
  · obtain ⟨i, hiS, hiJ⟩ := Finset.not_subset.mp hnot
    have hinv : ∀ x : Ω[ι], f (flipCoord i x) = f x := fun x ↦
      hJ fun j hj ↦ flipCoord_of_ne x (fun h ↦ hiJ (h ▸ hj))
    have hflip := cubeExpect_flipCoord i (fun x ↦ f x * walshChar S x)
    simp only [hinv, walshChar_flipCoord, hiS, ↓reduceIte, mul_neg, cubeExpect_neg] at hflip
    rw [fourierCoeff_def, cubeInner_def]; linarith
  · rw [fourier_inversion f x, fourier_inversion f y]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hSJ : S ⊆ J
    · congr 1; exact Finset.prod_congr rfl fun i hi ↦ by rw [hxy i (hSJ hi)]
    · rw [hspec S hSJ, zero_mul, zero_mul]

/-- Influence characterization of $J$-juntas via vanishing influences outside $J$. -/
theorem dependsOnlyOn_iff_forall_coordInf_eq_zero {J : Finset ι} {f : Ω[ι] → ℝ} :
    DependsOnlyOn J f ↔ ∀ i : ι, i ∉ J → coordInf i f = 0 := by
  classical
  rw [dependsOnlyOn_iff_fourierCoeff_eq_zero]
  refine ⟨fun hspec i hiJ ↦ ?_, fun hinf S hnot ↦ ?_⟩
  · rw [coordInf_eq_sum_fourierCoeff_sq]; exact Finset.sum_eq_zero fun S hS ↦ by
      rw [hspec S (fun hsub ↦ hiJ (hsub (Finset.mem_filter.mp hS).2)), sq, zero_mul]
  · obtain ⟨i, hiS, hiJ⟩ := Finset.not_subset.mp hnot
    have h0 := hinf i hiJ
    rw [coordInf_eq_sum_fourierCoeff_sq,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h0
    exact sq_eq_zero_iff.mp (h0 S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hiS⟩))

/-! ### Exact Fourth-Moment Identity and Degree-One Classification -/

private lemma cubeExpect_add_boolSign_moments [DecidableEq ι] (i : ι)
    {A : Ω[ι] → ℝ} (hA : ∀ x, A (flipCoord i x) = A x) (c : ℝ) :
    cubeExpect (fun x ↦ (A x + c * σ (x i)) ^ 2) = cubeExpect (fun x ↦ A x ^ 2) + c ^ 2 ∧
      cubeExpect (fun x ↦ (A x + c * σ (x i)) ^ 4) =
        cubeExpect (fun x ↦ A x ^ 4) + 6 * c ^ 2 * cubeExpect (fun x ↦ A x ^ 2) + c ^ 4 := by
  have hodds : ∀ g : Ω[ι] → ℝ, (∀ x, g (flipCoord i x) = g x) →
      cubeExpect (fun x ↦ g x * σ (x i)) = 0 := fun g hg ↦ by
    have hf := cubeExpect_flipCoord i (fun x ↦ g x * σ (x i))
    simp only [hg, flipCoord_same, boolSign_not, mul_neg, cubeExpect_neg] at hf; linarith
  have hA1 := hodds A hA
  have hA3 := hodds (fun x ↦ A x ^ 3) (fun x ↦ by simp [hA x])
  refine ⟨?_, ?_⟩
  · rw [show (fun x ↦ (A x + c * σ (x i)) ^ 2) =
      fun x ↦ (A x ^ 2 + 2 * c * (A x * σ (x i))) + c ^ 2 by
      funext x; rcases boolSign_eq_one_or_neg_one (x i) with h | h <;> rw [h] <;> ring,
      cubeExpect_add, cubeExpect_add, cubeExpect_smul, cubeExpect_const, hA1]; ring
  · rw [show (fun x ↦ (A x + c * σ (x i)) ^ 4) =
      fun x ↦ (((A x ^ 4 + 4 * c * (A x ^ 3 * σ (x i))) + 6 * c ^ 2 * A x ^ 2) +
        4 * c ^ 3 * (A x * σ (x i))) + c ^ 4 by
      funext x; rcases boolSign_eq_one_or_neg_one (x i) with h | h <;> rw [h] <;> ring,
      cubeExpect_add, cubeExpect_add, cubeExpect_add, cubeExpect_add, cubeExpect_const,
      cubeExpect_smul, cubeExpect_smul, cubeExpect_smul, hA3, hA1]; ring

private lemma cubeExpect_affine_moments (a₀ : ℝ) (a : ι → ℝ) :
    cubeExpect (fun x ↦ (a₀ + ∑ i : ι, a i * σ (x i)) ^ 2) = a₀ ^ 2 + ∑ i : ι, a i ^ 2 ∧
    cubeExpect (fun x ↦ (a₀ + ∑ i : ι, a i * σ (x i)) ^ 4) =
      (a₀ ^ 2 + ∑ i : ι, a i ^ 2) ^ 2 + 4 * a₀ ^ 2 * (∑ i : ι, a i ^ 2) +
        2 * ((∑ i : ι, a i ^ 2) ^ 2 - ∑ i : ι, a i ^ 4) := by
  classical
  suffices ∀ s : Finset ι,
      cubeExpect (fun x ↦ (a₀ + ∑ i ∈ s, a i * σ (x i)) ^ 2) = a₀ ^ 2 + ∑ i ∈ s, a i ^ 2 ∧
      cubeExpect (fun x ↦ (a₀ + ∑ i ∈ s, a i * σ (x i)) ^ 4) =
        (a₀ ^ 2 + ∑ i ∈ s, a i ^ 2) ^ 2 + 4 * a₀ ^ 2 * (∑ i ∈ s, a i ^ 2) +
          2 * ((∑ i ∈ s, a i ^ 2) ^ 2 - ∑ i ∈ s, a i ^ 4) from this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp [cubeExpect_const]; ring
  | insert i s his ih =>
    let A : Ω[ι] → ℝ := fun x ↦ a₀ + ∑ j ∈ s, a j * σ (x j)
    have hA : ∀ x : Ω[ι], A (flipCoord i x) = A x := fun x ↦ by
      dsimp [A]; congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [flipCoord_of_ne x (show j ≠ i from fun h ↦ his (h ▸ hj))]
    obtain ⟨hm2, hm4⟩ := cubeExpect_add_boolSign_moments i hA (a i)
    simp_rw [Finset.sum_insert his, show ∀ x : Ω[ι],
      a₀ + (a i * σ (x i) + ∑ j ∈ s, a j * σ (x j)) = A x + a i * σ (x i) from fun _ ↦ by
      dsimp [A]; ring]
    rw [hm2, hm4, ih.1, ih.2]; exact ⟨by ring, by ring⟩

/-- **Exact Second-Moment Identity for Affine Walsh Forms**:
$\mathbb{E}[(a_0 + \sum_{i \in \iota} a_i \sigma(x_i))^2] = a_0^2 + \sum_{i \in \iota} a_i^2$. -/
theorem cubeExpect_affine_sq (a₀ : ℝ) (a : ι → ℝ) :
    cubeExpect (fun x ↦ (a₀ + ∑ i : ι, a i * σ (x i)) ^ 2) = a₀ ^ 2 + ∑ i : ι, a i ^ 2 :=
  (cubeExpect_affine_moments a₀ a).1

/-- **Exact Fourth-Moment Identity for Affine Walsh Forms**. -/
theorem cubeExpect_affine_pow_four (a₀ : ℝ) (a : ι → ℝ) :
    cubeExpect (fun x ↦ (a₀ + ∑ i : ι, a i * σ (x i)) ^ 4) =
      (a₀ ^ 2 + ∑ i : ι, a i ^ 2) ^ 2 + 4 * a₀ ^ 2 * (∑ i : ι, a i ^ 2) +
        2 * ((∑ i : ι, a i ^ 2) ^ 2 - ∑ i : ι, a i ^ 4) :=
  (cubeExpect_affine_moments a₀ a).2

/-- **Sharp Fourth-Moment Inequality for Affine Walsh Forms**:
$\mathbb{E}[g^4] \le 3\,(\mathbb{E}[g^2])^2$ for
$g(x) = a_0 + \sum_{i \in \iota} a_i \sigma(x_i)$. -/
theorem cubeExpect_affine_pow_four_le (a₀ : ℝ) (a : ι → ℝ) :
    cubeExpect (fun x ↦ (a₀ + ∑ i : ι, a i * σ (x i)) ^ 4) ≤
      3 * (cubeExpect (fun x ↦ (a₀ + ∑ i : ι, a i * σ (x i)) ^ 2)) ^ 2 := by
  rw [cubeExpect_affine_pow_four, cubeExpect_affine_sq]
  linarith [show 0 ≤ a₀ ^ 4 by positivity,
    Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun i _ ↦ show 0 ≤ a i ^ 4 by positivity]

/-- Sharp fourth-moment inequality $\mathbb{E}[g^4] \le 3\,(\mathbb{E}[g^2])^2$ for any function
$g : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree at most $1$. -/
theorem HasFourierDegreeLE.cubeExpect_pow_four_le_three_mul_sq {g : Ω[ι] → ℝ}
    (hg : HasFourierDegreeLE 1 g) :
    cubeExpect (fun x ↦ g x ^ 4) ≤ 3 * (cubeExpect (fun x ↦ g x ^ 2)) ^ 2 := by
  have hform : g = fun x ↦ fourierCoeff g ∅ + ∑ i : ι, fourierCoeff g {i} * σ (x i) :=
    funext fun x ↦
      (eq_fourierTruncProj_of_hasFourierDegreeLE hg x).trans (fourierTruncProj_one_eq g x)
  rw [hform]
  exact cubeExpect_affine_pow_four_le (fourierCoeff g ∅) (fun i ↦ fourierCoeff g {i})

/-- Exact second-moment identity for the degree-$\le 1$ Walsh–Fourier projection $f^{\le 1}$. -/
theorem cubeExpect_fourierTruncProj_one_sq (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ fourierTruncProj 1 f x ^ 2) = fourierCoeff f ∅ ^ 2 + fourierWeight 1 f := by
  simp_rw [fourierTruncProj_one_eq, show fourierWeight 1 f = ∑ i : ι, fourierCoeff f {i} ^ 2 by
    rw [fourierWeight_def, Finset.powersetCard_one, Finset.sum_map]; rfl]
  exact cubeExpect_affine_sq (fourierCoeff f ∅) (fun i ↦ fourierCoeff f {i})

/-- Exact fourth-moment identity for the degree-$\le 1$ Walsh–Fourier projection $f^{\le 1}$. -/
theorem cubeExpect_fourierTruncProj_one_pow_four (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ fourierTruncProj 1 f x ^ 4) =
      (fourierCoeff f ∅ ^ 2 + fourierWeight 1 f) ^ 2 +
        4 * fourierCoeff f ∅ ^ 2 * fourierWeight 1 f +
        2 * (fourierWeight 1 f ^ 2 - ∑ i : ι, fourierCoeff f {i} ^ 4) := by
  simp_rw [fourierTruncProj_one_eq, show fourierWeight 1 f = ∑ i : ι, fourierCoeff f {i} ^ 2 by
    rw [fourierWeight_def, Finset.powersetCard_one, Finset.sum_map]; rfl]
  exact cubeExpect_affine_pow_four (fourierCoeff f ∅) (fun i ↦ fourierCoeff f {i})

/-- **Degree-One Classification Theorem** for Boolean-valued ($\pm 1$) functions. -/
theorem isBoolValued_and_hasFourierDegreeLE_one_iff {f : Ω[ι] → ℝ} :
    IsBoolValued f ∧ HasFourierDegreeLE 1 f ↔ IsSignedDictatorOrConst f := by
  classical
  refine ⟨fun ⟨hf_bool, hf_deg⟩ ↦ ?_, fun hdict ↦ ?_⟩
  · let a₀ := fourierCoeff f ∅; let a : ι → ℝ := fun i ↦ fourierCoeff f {i}
    have hform : ∀ x : Ω[ι], f x = a₀ + ∑ i : ι, a i * σ (x i) := fun x ↦
      (eq_fourierTruncProj_of_hasFourierDegreeLE hf_deg x).trans (fourierTruncProj_one_eq f x)
    obtain ⟨hm2, hm4⟩ := cubeExpect_affine_moments a₀ a
    simp_rw [← hform, hf_bool.cubeExpect_sq,
      show ∀ x : Ω[ι], f x ^ 4 = 1 from fun x ↦ by
        linear_combination (f x ^ 2 + 1) * hf_bool.sq_eq_one x, cubeExpect_const] at hm2 hm4
    have hdiff : (∑ i : ι, a i ^ 2) ^ 2 - ∑ i : ι, a i ^ 4 =
        ∑ i : ι, a i ^ 2 * ∑ j ∈ Finset.univ.erase i, a j ^ 2 := by
      rw [sq, Finset.sum_mul]
      have h1 : ∀ i : ι, a i ^ 2 * ∑ j : ι, a j ^ 2 =
          a i ^ 4 + a i ^ 2 * ∑ j ∈ Finset.univ.erase i, a j ^ 2 := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring
      simp_rw [h1, Finset.sum_add_distrib, add_sub_cancel_left]
    have hd_nn : 0 ≤ ∑ i : ι, a i ^ 2 * ∑ j ∈ Finset.univ.erase i, a j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [← hm2, one_pow, hdiff] at hm4
    have hs_nn : 0 ≤ ∑ i : ι, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hall : ∀ i : ι, a i = 0
    · simp only [hall, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero] at hm2
      rcases sq_eq_one_iff.mp hm2.symm with ha1 | ham1
      · exact Or.inl (funext fun x ↦ by simp [hform x, ha1, hall])
      · exact Or.inr (Or.inl (funext fun x ↦ by simp [hform x, ham1, hall]))
    · push Not at hall; obtain ⟨i, hai⟩ := hall
      have hai_pos : 0 < a i ^ 2 := sq_pos_of_ne_zero hai
      have hs_pos := lt_of_lt_of_le hai_pos
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      have ha0 : a₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [mul_nonneg (sq_nonneg a₀) hs_nn])
      have hd0 : ∑ k : ι, a k ^ 2 * ∑ j ∈ Finset.univ.erase k, a j ^ 2 = 0 := by
        nlinarith [mul_nonneg (sq_nonneg a₀) hs_nn]
      have her0 : ∑ j ∈ Finset.univ.erase i, a j ^ 2 = 0 := by
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hd0 i (Finset.mem_univ i)
        exact (mul_eq_zero.mp hi0).resolve_left hai_pos.ne'
      have hj0 : ∀ j ≠ i, a j = 0 := fun j hji ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp her0 j
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
      have hai_sq : a i ^ 2 = 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), her0, ha0] at hm2; linarith
      have hsingle : ∀ x : Ω[ι], (∑ j : ι, a j * σ (x j)) = a i * σ (x i) := fun x ↦
        Finset.sum_eq_single i (fun j _ hji ↦ by rw [hj0 j hji, zero_mul])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
      refine Or.inr (Or.inr ⟨i, ?_⟩)
      rcases sq_eq_one_iff.mp hai_sq with h1 | hm1
      · exact Or.inl (funext fun x ↦ by rw [hform x, ha0, hsingle x, h1, zero_add, one_mul])
      · exact Or.inr (funext fun x ↦ by rw [hform x, ha0, hsingle x, hm1, zero_add, neg_one_mul])
  · have hchar1 : ∀ i : ι, HasFourierDegreeLE 1 (fun x : Ω[ι] ↦ σ (x i)) := fun i ↦ by
      simpa only [show walshChar ({i} : Finset ι) = fun x ↦ σ (x i)
        from funext fun x ↦ walshChar_singleton i x] using
        hasFourierDegreeLE_walshChar (d := 1) (S := {i}) (by simp)
    rcases hdict with rfl | rfl | ⟨i, rfl | rfl⟩
    · exact ⟨fun _ ↦ Or.inl rfl, hasFourierDegreeLE_const 1 1⟩
    · exact ⟨fun _ ↦ Or.inr rfl, hasFourierDegreeLE_const 1 (-1)⟩
    · exact ⟨fun x ↦ boolSign_eq_one_or_neg_one (x i), hchar1 i⟩
    · refine ⟨fun x ↦ ?_, (hchar1 i).neg⟩
      rcases boolSign_eq_one_or_neg_one (x i) with h1 | hm1 <;>
        [exact Or.inr (by simp [h1]); exact Or.inl (by simp [hm1])]
end BoolValuedAndJuntas
/-! ### Non-Vacuity and Separation Witnesses on `Fin 2 → Bool` -/
section Witnesses
lemma exists_isBoolValued_fin_two : ∃ f : Ω[Fin 2] → ℝ, IsBoolValued f :=
  ⟨walshChar {0}, fun x ↦ walshChar_eq_one_or_neg_one {0} x⟩

lemma exists_not_isBoolValued_fin_two : ∃ f : Ω[Fin 2] → ℝ, ¬ IsBoolValued f :=
  ⟨0, fun h ↦ by rcases h (fun _ ↦ false) with h1 | hm1 <;> [norm_num at h1; norm_num at hm1]⟩

lemma exists_hasFourierDegreeLE_one_fin_two : ∃ f : Ω[Fin 2] → ℝ, HasFourierDegreeLE 1 f :=
  ⟨walshChar {0}, hasFourierDegreeLE_walshChar (by simp)⟩

lemma exists_not_hasFourierDegreeLE_one_fin_two : ∃ f : Ω[Fin 2] → ℝ, ¬ HasFourierDegreeLE 1 f :=
  ⟨walshChar Finset.univ, fun h ↦ by simpa [fourierCoeff_walshChar] using h Finset.univ (by simp)⟩

lemma exists_dependsOnlyOn_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, (∃ x y, f x ≠ f y) ∧ DependsOnlyOn {0} f :=
  ⟨walshChar {0}, ⟨fun _ ↦ false, fun _ ↦ true, by norm_num [walshChar_singleton]⟩,
    fun _ _ hxy ↦ by simp only [walshChar_singleton, hxy 0 (Finset.mem_singleton_self 0)]⟩

lemma exists_not_dependsOnlyOn_fin_two : ∃ f : Ω[Fin 2] → ℝ, ¬ DependsOnlyOn {0} f :=
  ⟨walshChar {1}, fun h ↦ by
    have heq := h (x := fun _ ↦ false) (y := Function.update (fun _ ↦ false) 1 true)
      (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; rfl)
    norm_num [walshChar_singleton] at heq⟩

lemma exists_isSignedDictatorOrConst_fin_two : ∃ f : Ω[Fin 2] → ℝ, IsSignedDictatorOrConst f :=
  ⟨fun x ↦ σ (x 0), Or.inr (Or.inr ⟨0, Or.inl rfl⟩)⟩

lemma exists_isBoolValued_not_isSignedDictatorOrConst_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, IsBoolValued f ∧ ¬ IsSignedDictatorOrConst f :=
  ⟨walshChar Finset.univ, walshChar_eq_one_or_neg_one _, fun h ↦ by
    simpa [fourierCoeff_walshChar] using
      (isBoolValued_and_hasFourierDegreeLE_one_iff.mpr h).2 Finset.univ (by simp)⟩
end Witnesses
end BooleanFunction
