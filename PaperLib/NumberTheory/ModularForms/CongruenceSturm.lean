module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.SlashActionRat
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic

import PaperLib.NumberTheory.ModularForms.EtaPartition
import PaperLib.NumberTheory.ModularForms.RamanujanTau
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.Module.ZLattice.Level
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cubic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.SqrtTwoCubic
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Congruence Subgroup Sturm Bounds, Level-Two/Three/Four Identities, and Rational Bases

This module develops congruence-subgroup Sturm length formulas on $\Gamma_0(N)$ for
$N \in \{2, 3, 4\}$, weight-$2, 4, 6$ Eisenstein forms at levels $2$ and $3$, algebraic Sturm
identities at levels $2$ and $3$, $\Gamma_0(4)$ Jacobi theta identities via
$\sqrt{2}\,\mathbb{Z}^4$, special evaluations at $\tau = i$ and $\tau = 3i$, and
rational-coefficient Eisenstein polynomial representations of level-one modular forms.

## Main declarations

- `ModularForm.strictWidthInfty_Gamma0_map_eq_one`, `ModularForm.sturmLength_Gamma0_two`,
  `ModularForm.sturmLength_Gamma0_three`, `ModularForm.sturmLength_Gamma0_four`: cusp widths and
  Sturm truncation lengths for $\Gamma_0(2)$, $\Gamma_0(3)$, and $\Gamma_0(4)$.
- `ModularForm.hahnE2Form`, `ModularForm.hahnQForm`, `ModularForm.hahnRForm`,
  `ModularForm.levelThreeE2Form`: weight-$2, 4, 6$ level-$2$ and level-$3$ Eisenstein forms with
  pointwise evaluations and $q$-expansion coefficient formulas.
- `ModularForm.five_mul_hahnE2Form_sq`, `ModularForm.seven_mul_hahnE2Form_cube`,
  `ModularForm.hahnRForm_eq_hahnE2Form_mul_hahnQForm`,
  `ModularForm.E₄_eq_four_mul_hahnE2Form_sq_sub_three_mul_hahnQForm`,
  `ModularForm.E₆_eq_neg_eight_mul_hahnE2Form_cube_add_nine_mul_hahnRForm`,
  `ModularForm.E₄_two_mul_eq`, `ModularForm.E₆_two_mul_eq`,
  `ModularForm.hahnE2Form_cube_sub_three_mul_E₄_two_mul_add_two_mul_E₆_two_mul`:
  level-$2$ Sturm identities.
- `ModularForm.sqrtTwoFourThetaForm`, `ModularForm.sqrtTwoFourThetaHalfShiftForm`,
  `ModularForm.jacobiTheta_two_mul_pow_four_eq`,
  `ModularForm.jacobiTheta_two_mul_add_one_pow_four_eq`,
  `ModularForm.hahnQForm_eq_jacobiTheta_two_mul_add_one_pow_eight`:
  $\Gamma_0(4)$ theta forms and Jacobi theta power identities.
- `ModularForm.E₄_add_nine_mul_E₄_three_mul`, `ModularForm.twentyseven_mul_E₆_three_mul`,
  `ModularForm.discriminant_mul_discriminant_three_mul_eq`, `ModularForm.E₆_I_eq_zero`,
  `ModularForm.E₄_I_re_gt_zero`, `ModularForm.E₄_I_im`, `ModularForm.levelThreeE2Form_I_re_pos`,
  `ModularForm.levelThreeE2Form_I_im`, `ModularForm.levelThreeE2Form_I_sq_div_E₄_I`,
  `ModularForm.E₄_three_mul_I`, `ModularForm.E₆_three_mul_I`,
  `ModularForm.discriminant_three_mul_I`:
  level-$3$ Sturm identities and special values at $i$ and $3i$.
- `ModularForm.exists_mvPolynomial_rat_of_qExpansion_mem_range`: rational-coefficient weighted
  homogeneous Eisenstein polynomial lift for level-one modular forms with rational $q$-expansion.

## Formalization notes

None.

## References

* Masato Kobayashi, *Applications of Ramanujan's work on Eisenstein series*, arXiv:2304.13978
  (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup Complex Real Filter Topology
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma Pointwise Manifold

namespace ModularForm

/-! ### 1. Congruence Subgroup Widths and Sturm Lengths -/

/-- The strict cusp width at `∞` of `(Gamma0 N).map (mapGL ℝ)` equals `1`. -/
theorem strictWidthInfty_Gamma0_map_eq_one (N : ℕ) :
    ((Gamma0 N).map (mapGL ℝ)).strictWidthInfty = 1 :=
  CongruenceSubgroup.strictWidthInfty_Gamma0 N

private lemma card_SL2Z_quot_Gamma0 (N : ℕ) :
    Nat.card (𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = (Gamma0 N).index := by
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex, MonoidHom.range_eq_map (mapGL ℝ),
    ← Subgroup.relIndex_comap, Subgroup.comap_map_eq_self_of_injective mapGL_injective,
    Subgroup.relIndex_top_right]

private lemma sturmLength_Gamma0_eq (N k : ℕ) :
    sturmLength ((Gamma0 N).map (mapGL ℝ)) (k : ℤ) = k * (Gamma0 N).index / 12 + 1 := by
  rw [sturmLength_def, card_SL2Z_quot_Gamma0, ← Nat.cast_mul]; congr 1

/-- The Sturm truncation length on `Γ₀(2)` in weight `k : ℕ` is `k / 4 + 1`. -/
theorem sturmLength_Gamma0_two (k : ℕ) :
    sturmLength ((Gamma0 2).map (mapGL ℝ)) (k : ℤ) = k / 4 + 1 := by
  have hidx : (Gamma0 2).index = 3 := by
    simpa using CongruenceSubgroup.Gamma0_prime_index 2 Nat.prime_two
  rw [sturmLength_Gamma0_eq 2 k, hidx]; omega

/-- The Sturm truncation length on `Γ₀(3)` in weight `k : ℕ` is `k / 3 + 1`. -/
theorem sturmLength_Gamma0_three (k : ℕ) :
    sturmLength ((Gamma0 3).map (mapGL ℝ)) (k : ℤ) = k / 3 + 1 := by
  have hidx : (Gamma0 3).index = 4 := by
    simpa using CongruenceSubgroup.Gamma0_prime_index 3 Nat.prime_three
  rw [sturmLength_Gamma0_eq 3 k, hidx]; omega

/-- The Sturm truncation length on `Γ₀(4)` in weight `k : ℕ` is `k / 2 + 1`. -/
theorem sturmLength_Gamma0_four (k : ℕ) :
    sturmLength ((Gamma0 4).map (mapGL ℝ)) (k : ℤ) = k / 2 + 1 := by
  have hidx : (Gamma0 4).index = 6 := by
    simpa using CongruenceSubgroup.Gamma0_prime_power_index 2 Nat.prime_two 2 (by decide)
  rw [sturmLength_Gamma0_eq 4 k, hidx]; omega

/-! ### 2. Weight-2/4/6 Level-2 and Level-3 Eisenstein Forms -/

/-- Level transport from `Γ₀(d)` into `SL(2, ℤ)` under conjugation by `diag(d, 1)`. -/
theorem gamma0_map_le_conjAct_scaleGL (d : ℕ) [NeZero d] :
    (Gamma0 d).map (mapGL ℝ) ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • 𝒮ℒ := by
  have h1 : (Gamma0 1).map (mapGL ℝ) = 𝒮ℒ := by
    rw [show Gamma0 1 = ⊤ by ext γ; simp, Subgroup.map_top]
  rw [← h1]; simpa [mul_one] using TauCeti.Gamma0_map_le_conjAct_scaleGL 1 d

private lemma qExpansion_restrict {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} (h : 𝒢 ≤ ℋ) {k : ℤ}
    (f : ModularForm ℋ k) : qExpansion 1 (f.restrict h) = qExpansion 1 f := by
  ext n; rw [ModularForm.coe_restrict]

private lemma qExpansion_mcast_mul {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetPlusMinusOne]
    (hper : (1 : ℝ) ∈ 𝒢.strictPeriods) {k₁ k₂ k' : ℤ} (h : k₁ + k₂ = k')
    (f : ModularForm 𝒢 k₁) (g : ModularForm 𝒢 k₂) :
    qExpansion 1 (ModularForm.mcast h (f.mul g)) = qExpansion 1 f * qExpansion 1 g := by
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos hper]

private lemma qExpansion_smul_mcast_pow {N : ℕ} [NeZero N] {n : ℕ} {k k' : ℤ}
    (h : (n : ℤ) * k = k') (c : ℂ) (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    qExpansion 1 ((c • ModularForm.mcast h (f.pow n) : ModularForm ((Gamma0 N).map (mapGL ℝ)) k')) =
      c • qExpansion 1 f ^ n := by
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map N
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hper, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos hper]

private lemma qExpansion_smul_levelRaise_add_smul {N d : ℕ} [NeZero d]
    (hd : (Gamma0 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • 𝒮ℒ)
    (hle : (Gamma0 N).map (mapGL ℝ) ≤ 𝒮ℒ) {k : ℤ} (c₁ c₂ : ℂ) (f₁ f₂ : ModularForm 𝒮ℒ k) :
    qExpansion 1 ((c₁ • TauCeti.ModularForm.levelRaise d hd f₁ + c₂ • f₂.restrict hle :
        ModularForm ((Gamma0 N).map (mapGL ℝ)) k)) =
      c₁ • (qExpansion 1 f₁).expand d (NeZero.ne d) + c₂ • qExpansion 1 f₂ := by
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map N
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper,
    TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL _ f₁, qExpansion_restrict]

private lemma qExpansion_smul_levelRaise_sub_smul {N d : ℕ} [NeZero d]
    (hd : (Gamma0 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • 𝒮ℒ)
    (hle : (Gamma0 N).map (mapGL ℝ) ≤ 𝒮ℒ) {k : ℤ} (c₁ c₂ : ℂ) (f₁ f₂ : ModularForm 𝒮ℒ k) :
    qExpansion 1 ((c₁ • TauCeti.ModularForm.levelRaise d hd f₁ - c₂ • f₂.restrict hle :
        ModularForm ((Gamma0 N).map (mapGL ℝ)) k)) =
      c₁ • (qExpansion 1 f₁).expand d (NeZero.ne d) - c₂ • qExpansion 1 f₂ := by
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map N
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper,
    TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL _ f₁, qExpansion_restrict]

private lemma mcast_pow_apply {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetPlusMinusOne]
    {n : ℕ} {k k' : ℤ} (h : (n : ℤ) * k = k') (f : ModularForm 𝒢 k) (τ : ℍ) :
    (ModularForm.mcast h (f.pow n) : ModularForm 𝒢 k') τ = f τ ^ n := by
  rw [mcast_apply, congrFun (ModularForm.coe_pow f n) τ, Pi.pow_apply]

private lemma mcast_mul_apply {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetPlusMinusOne]
    {k₁ k₂ k' : ℤ} (h : k₁ + k₂ = k') (f : ModularForm 𝒢 k₁) (g : ModularForm 𝒢 k₂) (τ : ℍ) :
    (ModularForm.mcast h (f.mul g) : ModularForm 𝒢 k') τ = f τ * g τ := by
  rw [mcast_apply, congrFun (ModularForm.coe_mul f g) τ, Pi.mul_apply]

/-- The level-`2` weight-`2` Eisenstein form `2 E₂(2τ) - E₂(τ)` on `Γ₀(2)`. -/
def hahnE2Form : ModularForm ((Gamma0 2).map (mapGL ℝ)) 2 := -TauCeti.EisensteinSeries.correctedE2 2

/-- Explicit defining formula for `ModularForm.hahnE2Form`. -/
theorem hahnE2Form_def : hahnE2Form = -TauCeti.EisensteinSeries.correctedE2 2 := by rw [hahnE2Form]

/-- Pointwise evaluation of `ModularForm.hahnE2Form` as `2 E₂(2τ) - E₂(τ)`. -/
@[simp, grind =]
theorem hahnE2Form_apply (τ : ℍ) :
    hahnE2Form τ = 2 * EisensteinSeries.E2 (TauCeti.scaleGL 2 • τ) - EisensteinSeries.E2 τ := by
  rw [hahnE2Form_def, neg_apply, TauCeti.EisensteinSeries.correctedE2_apply]; push_cast; ring

/-- The `n`-th `q`-expansion coefficient of `ModularForm.hahnE2Form`. -/
theorem qExpansion_coeff_hahnE2Form (n : ℕ) :
    (qExpansion 1 hahnE2Form).coeff n =
      if n = 0 then 1 else 24 * ((σ 1 n : ℂ) - if 2 ∣ n then 2 * (σ 1 (n / 2) : ℂ) else 0) := by
  rw [hahnE2Form_def, FunLike.coe_neg,
    ModularForm.qExpansion_neg one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
    map_neg, TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2]
  split_ifs <;> norm_num

/-- The level-`2` weight-`4` Eisenstein form `(16 E₄(2τ) - E₄(τ)) / 15` on `Γ₀(2)`. -/
def hahnQForm : ModularForm ((Gamma0 2).map (mapGL ℝ)) 4 :=
  (15⁻¹ : ℂ) • ((16 : ℂ) •
    TauCeti.ModularForm.levelRaise 2 (gamma0_map_le_conjAct_scaleGL 2) E₄ -
      E₄.restrict (Subgroup.map_le_range _ _))

/-- Explicit defining formula for `ModularForm.hahnQForm`. -/
theorem hahnQForm_def :
    hahnQForm = (15⁻¹ : ℂ) • ((16 : ℂ) •
      TauCeti.ModularForm.levelRaise 2 (gamma0_map_le_conjAct_scaleGL 2) E₄ -
        E₄.restrict (Subgroup.map_le_range _ _)) := by rw [hahnQForm]

/-- Pointwise evaluation of `ModularForm.hahnQForm` as `(16 E₄(2τ) - E₄(τ)) / 15`. -/
@[simp, grind =]
theorem hahnQForm_apply (τ : ℍ) :
    hahnQForm τ = (16 * E₄ (TauCeti.scaleGL 2 • τ) - E₄ τ) / 15 := by
  rw [hahnQForm_def, smul_apply, sub_apply, smul_apply, TauCeti.ModularForm.levelRaise_apply,
    ModularForm.coe_restrict, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]

private lemma qExpansion_coeff_inv_sub_levelRaise {k : ℤ} (d : ℕ) [NeZero d] (c0 c1 : ℂ)
    (f : ModularForm 𝒮ℒ k) (n : ℕ) :
    (qExpansion 1 ((c0 • (c1 • TauCeti.ModularForm.levelRaise d
          (gamma0_map_le_conjAct_scaleGL d) f - f.restrict (Subgroup.map_le_range _ _)) :
        ModularForm ((Gamma0 d).map (mapGL ℝ)) k))).coeff n =
      c0 * (c1 * (if d ∣ n then (qExpansion 1 f).coeff (n / d) else 0) -
        (qExpansion 1 f).coeff n) := by
  rw [FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map d),
    show c1 • TauCeti.ModularForm.levelRaise d (gamma0_map_le_conjAct_scaleGL d) f -
        f.restrict (Subgroup.map_le_range _ _) =
      c1 • TauCeti.ModularForm.levelRaise d (gamma0_map_le_conjAct_scaleGL d) f -
        (1 : ℂ) • f.restrict (Subgroup.map_le_range _ _) from by simp,
    qExpansion_smul_levelRaise_sub_smul (gamma0_map_le_conjAct_scaleGL d)
      (Subgroup.map_le_range _ _) c1 1 f f]
  simp [PowerSeries.coeff_expand]

/-- The `n`-th `q`-expansion coefficient of `ModularForm.hahnQForm`. -/
theorem qExpansion_coeff_hahnQForm (n : ℕ) :
    (qExpansion 1 hahnQForm).coeff n =
      if n = 0 then 1 else 16 * ((if 2 ∣ n then 16 * (σ 3 (n / 2) : ℂ) else 0) - (σ 3 n : ℂ)) := by
  rw [hahnQForm_def, qExpansion_coeff_inv_sub_levelRaise]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩]; norm_num
  · rw [ite_eq_right hn, TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn]
    split_ifs with h2
    · rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero
        (fun h0 ↦ hn (by have := Nat.div_mul_cancel h2; omega))]; ring
    · ring

/-- The level-`2` weight-`6` Eisenstein form `(64 E₆(2τ) - E₆(τ)) / 63` on `Γ₀(2)`. -/
def hahnRForm : ModularForm ((Gamma0 2).map (mapGL ℝ)) 6 :=
  (63⁻¹ : ℂ) • ((64 : ℂ) •
    TauCeti.ModularForm.levelRaise 2 (gamma0_map_le_conjAct_scaleGL 2) E₆ -
      E₆.restrict (Subgroup.map_le_range _ _))

/-- Explicit defining formula for `ModularForm.hahnRForm`. -/
theorem hahnRForm_def :
    hahnRForm = (63⁻¹ : ℂ) • ((64 : ℂ) •
      TauCeti.ModularForm.levelRaise 2 (gamma0_map_le_conjAct_scaleGL 2) E₆ -
        E₆.restrict (Subgroup.map_le_range _ _)) := by rw [hahnRForm]

/-- Pointwise evaluation of `ModularForm.hahnRForm` as `(64 E₆(2τ) - E₆(τ)) / 63`. -/
@[simp, grind =]
theorem hahnRForm_apply (τ : ℍ) :
    hahnRForm τ = (64 * E₆ (TauCeti.scaleGL 2 • τ) - E₆ τ) / 63 := by
  rw [hahnRForm_def, smul_apply, sub_apply, smul_apply, TauCeti.ModularForm.levelRaise_apply,
    ModularForm.coe_restrict, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]

private theorem bernoulli_six_val : bernoulli 6 = 1 / 42 := by decide +kernel

private theorem E₆_qExpansion_coeff_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (qExpansion 1 E₆).coeff m = -504 * (σ 5 m : ℂ) := by
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩, ite_eq_right hm, bernoulli_six_val]; norm_num

/-- The `n`-th `q`-expansion coefficient of `ModularForm.hahnRForm`. -/
theorem qExpansion_coeff_hahnRForm (n : ℕ) :
    (qExpansion 1 hahnRForm).coeff n =
      if n = 0 then 1 else 8 * ((σ 5 n : ℂ) - if 2 ∣ n then 64 * (σ 5 (n / 2) : ℂ) else 0) := by
  rw [hahnRForm_def, qExpansion_coeff_inv_sub_levelRaise]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩]; norm_num
  · rw [ite_eq_right hn, E₆_qExpansion_coeff_of_ne_zero hn]
    split_ifs with h2
    · rw [E₆_qExpansion_coeff_of_ne_zero
        (fun h0 ↦ hn (by have := Nat.div_mul_cancel h2; omega))]; ring
    · ring

/-- The level-`3` weight-`2` Eisenstein form `(3 E₂(3τ) - E₂(τ)) / 2` on `Γ₀(3)`. -/
def levelThreeE2Form : ModularForm ((Gamma0 3).map (mapGL ℝ)) 2 :=
  (-2⁻¹ : ℂ) • TauCeti.EisensteinSeries.correctedE2 3

/-- Explicit defining formula for `ModularForm.levelThreeE2Form`. -/
theorem levelThreeE2Form_def :
    levelThreeE2Form = (-2⁻¹ : ℂ) • TauCeti.EisensteinSeries.correctedE2 3 := by
  rw [levelThreeE2Form]

/-- Pointwise evaluation of `ModularForm.levelThreeE2Form` as `(3 E₂(3τ) - E₂(τ)) / 2`. -/
@[simp, grind =]
theorem levelThreeE2Form_apply (τ : ℍ) :
    levelThreeE2Form τ =
      (3 * EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ) - EisensteinSeries.E2 τ) / 2 := by
  rw [levelThreeE2Form_def, smul_apply, TauCeti.EisensteinSeries.correctedE2_apply, smul_eq_mul]
  push_cast; ring

/-- The `n`-th `q`-expansion coefficient of `ModularForm.levelThreeE2Form`. -/
theorem qExpansion_coeff_levelThreeE2Form (n : ℕ) :
    (qExpansion 1 levelThreeE2Form).coeff n =
      if n = 0 then 1 else 12 * ((σ 1 n : ℂ) - if 3 ∣ n then 3 * (σ 1 (n / 3) : ℂ) else 0) := by
  rw [levelThreeE2Form_def, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 3),
    PowerSeries.coeff_smul, TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2, smul_eq_mul]
  split_ifs
  all_goals norm_num
  all_goals ring

/-! ### 3. Truncated Power-Series Helpers and Level-2 Sturm Identities -/

private instance instDiscreteStrictPeriodsGamma0Map (N : ℕ) :
    DiscreteTopology ((Gamma0 N).map (mapGL ℝ)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0 N]; infer_instance

private def seqMul (a b : ℕ → ℤ) (k : ℕ) : ℤ := ∑ j ∈ Finset.range (k + 1), a j * b (k - j)

private def listSeq (l : List ℤ) (n : ℕ) : ℤ := l.getD n 0

private lemma coeff_mul_intSeq {F G : PowerSeries ℂ} {a b : ℕ → ℤ} {N : ℕ}
    (ha : ∀ k ≤ N, F.coeff k = (a k : ℂ)) (hb : ∀ k ≤ N, G.coeff k = (b k : ℂ))
    {k : ℕ} (hk : k ≤ N) : (F * G).coeff k = (seqMul a b k : ℂ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, seqMul]; push_cast
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ha j (hj_le.trans hk), hb (k - j) ((Nat.sub_le k j).trans hk)]

private lemma sigma_small_vals :
    σ 1 1 = 1 ∧ σ 1 2 = 3 ∧ σ 1 3 = 4 ∧ σ 1 4 = 7 ∧ σ 1 5 = 6 ∧
    σ 3 1 = 1 ∧ σ 3 2 = 9 ∧ σ 3 3 = 28 ∧ σ 3 4 = 73 ∧ σ 3 5 = 126 ∧
    σ 5 1 = 1 ∧ σ 5 2 = 33 ∧ σ 5 3 = 244 ∧ σ 5 4 = 1057 ∧ σ 5 5 = 3126 := by
  simp only [ArithmeticFunction.sigma_apply]; decide

private lemma E₄_q_coeff_zero : (qExpansion 1 E₄).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩

private lemma E₆_q_coeff_zero : (qExpansion 1 E₆).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩

private lemma E₄_q_coeff_le_five (k : ℕ) (hk : k ≤ 5) :
    (qExpansion 1 E₄).coeff k = (listSeq [1, 240, 2160, 6720, 17520, 30240] k : ℂ) := by
  have h := fun m hm ↦ TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (m := m) hm
  interval_cases k <;> simp [E₄_q_coeff_zero, h, listSeq, sigma_small_vals] <;> norm_num

private lemma E₆_q_coeff_le_five (k : ℕ) (hk : k ≤ 5) :
    (qExpansion 1 E₆).coeff k = (listSeq [1, -504, -16632, -122976, -532728, -1575504] k : ℂ) := by
  have h := fun m hm ↦ E₆_qExpansion_coeff_of_ne_zero (m := m) hm
  interval_cases k <;> simp [E₆_q_coeff_zero, h, listSeq, sigma_small_vals] <;> norm_num

private lemma eq_of_qExpansion_coeff_eq_Gamma0_two {k : ℕ}
    {f g : ModularForm ((Gamma0 2).map (mapGL ℝ)) (k : ℤ)}
    (h : ∀ i < k / 4 + 1, (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) : f = g := by
  refine ModularForm.eq_of_coeff_eq_of_lt_sturmLength f g ?_
  rw [strictWidthInfty_Gamma0_map_eq_one 2, sturmLength_Gamma0_two k]; exact h

private lemma hahnE2Form_q_coeff_le_one (k : ℕ) (hk : k ≤ 1) :
    (qExpansion 1 hahnE2Form).coeff k = (listSeq [1, 24] k : ℂ) := by
  interval_cases k <;> simp [qExpansion_coeff_hahnE2Form, listSeq]

private lemma hahnQForm_q_coeff_le_two (k : ℕ) (hk : k ≤ 2) :
    (qExpansion 1 hahnQForm).coeff k = (listSeq [1, -16, 112] k : ℂ) := by
  interval_cases k
  · simp [qExpansion_coeff_hahnQForm, listSeq]
  · simp [qExpansion_coeff_hahnQForm, listSeq]
  · simp [qExpansion_coeff_hahnQForm, listSeq, sigma_small_vals]; norm_num

private lemma hahnRForm_q_coeff_le_one (k : ℕ) (hk : k ≤ 1) :
    (qExpansion 1 hahnRForm).coeff k = (listSeq [1, 8] k : ℂ) := by
  interval_cases k <;> simp [qExpansion_coeff_hahnRForm, listSeq]

/-- Level-2 Sturm identity `5 * hahnE2Form τ ^ 2 = 4 * E₄ (2τ) + E₄ τ`. -/
theorem five_mul_hahnE2Form_sq (τ : ℍ) :
    5 * hahnE2Form τ ^ 2 = 4 * E₄ (TauCeti.scaleGL 2 • τ) + E₄ τ := by
  let lhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) (4 : ℕ) :=
    (5 : ℂ) • ModularForm.mcast (by decide) (hahnE2Form.pow 2)
  let rhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) (4 : ℕ) :=
    (4 : ℂ) • TauCeti.ModularForm.levelRaise 2 (gamma0_map_le_conjAct_scaleGL 2) E₄ +
      (1 : ℂ) • E₄.restrict (Subgroup.map_le_range _ _)
  have heq : lhs = rhs := by
    refine eq_of_qExpansion_coeff_eq_Gamma0_two fun i hi ↦ ?_
    have hi1 : i ≤ 1 := by norm_num at hi; omega
    dsimp only [lhs, rhs]
    rw [qExpansion_smul_mcast_pow, qExpansion_smul_levelRaise_add_smul, PowerSeries.coeff_smul,
      map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, pow_two,
      coeff_mul_intSeq hahnE2Form_q_coeff_le_one hahnE2Form_q_coeff_le_one hi1,
      PowerSeries.coeff_expand, E₄_q_coeff_le_five i (by omega), smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    interval_cases i
    · simp [E₄_q_coeff_le_five 0 (by decide)]; norm_num [seqMul, listSeq]
    · simp [show ¬ 2 ∣ 1 by decide]; norm_num [seqMul, listSeq, Finset.sum_range_succ]
  have hpt := congrFun (congrArg DFunLike.coe heq) τ; dsimp only [lhs, rhs] at hpt
  rw [smul_apply, mcast_pow_apply, smul_eq_mul, add_apply, smul_apply, smul_apply,
    TauCeti.ModularForm.levelRaise_apply, coe_restrict, smul_eq_mul, smul_eq_mul, one_mul] at hpt
  exact hpt

/-- Level-2 Sturm identity `7 * hahnE2Form τ ^ 3 = 8 * E₆ (2τ) - E₆ τ`. -/
theorem seven_mul_hahnE2Form_cube (τ : ℍ) :
    7 * hahnE2Form τ ^ 3 = 8 * E₆ (TauCeti.scaleGL 2 • τ) - E₆ τ := by
  let lhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) (6 : ℕ) :=
    (7 : ℂ) • ModularForm.mcast (by decide) (hahnE2Form.pow 3)
  let rhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) (6 : ℕ) :=
    (8 : ℂ) • TauCeti.ModularForm.levelRaise 2 (gamma0_map_le_conjAct_scaleGL 2) E₆ -
      (1 : ℂ) • E₆.restrict (Subgroup.map_le_range _ _)
  have heq : lhs = rhs := by
    refine eq_of_qExpansion_coeff_eq_Gamma0_two fun i hi ↦ ?_
    have hi1 : i ≤ 1 := by norm_num at hi; omega
    have hsq : ∀ k ≤ 1, ((qExpansion 1 hahnE2Form) ^ 2).coeff k =
        (seqMul (listSeq [1, 24]) (listSeq [1, 24]) k : ℂ) := fun k hk ↦ by
      rw [pow_two]; exact coeff_mul_intSeq hahnE2Form_q_coeff_le_one hahnE2Form_q_coeff_le_one hk
    dsimp only [lhs, rhs]
    rw [qExpansion_smul_mcast_pow, qExpansion_smul_levelRaise_sub_smul, PowerSeries.coeff_smul,
      map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul, pow_succ,
      coeff_mul_intSeq hsq hahnE2Form_q_coeff_le_one hi1, PowerSeries.coeff_expand,
      E₆_q_coeff_le_five i (by omega), smul_eq_mul, smul_eq_mul, smul_eq_mul]
    interval_cases i
    · simp [E₆_q_coeff_le_five 0 (by decide)]; norm_num [seqMul, listSeq]
    · simp [show ¬ 2 ∣ 1 by decide]; norm_num [seqMul, listSeq, Finset.sum_range_succ]
  have hpt := congrFun (congrArg DFunLike.coe heq) τ; dsimp only [lhs, rhs] at hpt
  rw [smul_apply, mcast_pow_apply, smul_eq_mul, sub_apply, smul_apply, smul_apply,
    TauCeti.ModularForm.levelRaise_apply, coe_restrict, smul_eq_mul, smul_eq_mul, one_mul] at hpt
  exact hpt

/-- Level-2 Sturm identity `hahnRForm τ = hahnE2Form τ * hahnQForm τ`. -/
theorem hahnRForm_eq_hahnE2Form_mul_hahnQForm (τ : ℍ) :
    hahnRForm τ = hahnE2Form τ * hahnQForm τ := by
  let rhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) (6 : ℕ) :=
    ModularForm.mcast (by decide) (hahnE2Form.mul hahnQForm)
  have heq : hahnRForm = rhs := by
    refine eq_of_qExpansion_coeff_eq_Gamma0_two fun i hi ↦ ?_
    have hi1 : i ≤ 1 := by norm_num at hi; omega
    dsimp only [rhs]
    rw [qExpansion_mcast_mul (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
      hahnRForm_q_coeff_le_one i hi1, coeff_mul_intSeq hahnE2Form_q_coeff_le_one
        (fun k hk ↦ hahnQForm_q_coeff_le_two k (by omega)) hi1]
    interval_cases i <;> norm_num [seqMul, listSeq, Finset.sum_range_succ]
  have hpt := congrFun (congrArg DFunLike.coe heq) τ; dsimp only [rhs] at hpt
  rwa [mcast_mul_apply] at hpt

/-- Level-2 algebraic consequence `E₄ τ = 4 * hahnE2Form τ ^ 2 - 3 * hahnQForm τ`. -/
theorem E₄_eq_four_mul_hahnE2Form_sq_sub_three_mul_hahnQForm (τ : ℍ) :
    E₄ τ = 4 * hahnE2Form τ ^ 2 - 3 * hahnQForm τ := by
  linear_combination -4 / 5 * five_mul_hahnE2Form_sq τ + 3 * hahnQForm_apply τ

/-- Level-2 algebraic consequence `E₆ τ = -8 * hahnE2Form τ ^ 3 + 9 * hahnRForm τ`. -/
theorem E₆_eq_neg_eight_mul_hahnE2Form_cube_add_nine_mul_hahnRForm (τ : ℍ) :
    E₆ τ = -8 * hahnE2Form τ ^ 3 + 9 * hahnRForm τ := by
  linear_combination 8 / 7 * seven_mul_hahnE2Form_cube τ - 9 * hahnRForm_apply τ

/-- Level-2 algebraic consequence `E₄ (2τ) = (hahnE2Form τ ^ 2 + 3 * hahnQForm τ) / 4`. -/
theorem E₄_two_mul_eq (τ : ℍ) :
    E₄ (TauCeti.scaleGL 2 • τ) = (hahnE2Form τ ^ 2 + 3 * hahnQForm τ) / 4 := by
  linear_combination -1 / 20 * five_mul_hahnE2Form_sq τ - 3 / 4 * hahnQForm_apply τ

/-- Level-2 algebraic consequence `E₆ (2τ) = (9 * hahnRForm τ - hahnE2Form τ ^ 3) / 8`. -/
theorem E₆_two_mul_eq (τ : ℍ) :
    E₆ (TauCeti.scaleGL 2 • τ) = (9 * hahnRForm τ - hahnE2Form τ ^ 3) / 8 := by
  linear_combination 1 / 56 * seven_mul_hahnE2Form_cube τ - 9 / 8 * hahnRForm_apply τ

/-- Level-2 cubic identity `hahnE2Form τ ^ 3 - 3 * E₄(2τ) * hahnE2Form τ + 2 * E₆(2τ) = 0`. -/
theorem hahnE2Form_cube_sub_three_mul_E₄_two_mul_add_two_mul_E₆_two_mul (τ : ℍ) :
    hahnE2Form τ ^ 3 - 3 * E₄ (TauCeti.scaleGL 2 • τ) * hahnE2Form τ +
      2 * E₆ (TauCeti.scaleGL 2 • τ) = 0 := by
  rw [E₄_two_mul_eq, E₆_two_mul_eq, hahnRForm_eq_hahnE2Form_mul_hahnQForm]; ring

/-! ### 4. Level-4 Theta Forms and Jacobi Theta Identities -/

private lemma eq_of_qExpansion_coeff_eq_Gamma0_four {k : ℕ}
    {f g : ModularForm ((Gamma0 4).map (mapGL ℝ)) (k : ℤ)}
    (h : ∀ i < k / 2 + 1, (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) : f = g := by
  refine ModularForm.eq_of_coeff_eq_of_lt_sturmLength f g ?_
  rw [strictWidthInfty_Gamma0_map_eq_one 4, sturmLength_Gamma0_four k]; exact h

/-- Weight-`2` modular form on `Γ₀(4)` given by the theta series of `√2 • ℤ^4`,
evaluating to `jacobiTheta (2 * τ) ^ 4`. -/
def sqrtTwoFourThetaForm : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2 where
  toFun := ZLattice.thetaSeries
    (Real.sqrt 2 • Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ)))
  slash_action_eq' g hg := by
    obtain ⟨A, hA, rfl⟩ := hg
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) := Real.sqrt 2 • Submodule.span ℤ (Set.range b)
    have hfin := b.toBasis.finiteDimensional_of_finite; borelize (EuclideanSpace ℝ (Fin 4))
    have hne : NeZero (Real.sqrt 2) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩
    have hL : ZLattice.IsEven L := ZLattice.isEven_sqrt_two_smul_span_orthonormalBasis b
    have hdisc : DiscreteTopology L := hL.discreteTopology
    have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by simp
    have hlev : ZLattice.level L = 4 := by
      simpa [L] using ZLattice.level_sqrt_smul_span_orthonormalBasis b (m := 2)
    have hcard : Nat.card (ZLattice.DiscriminantGroup L) = 16 := by
      simpa [L] using ZLattice.natCard_discriminantGroup_sqrt_smul_span_orthonormalBasis b (m := 2)
    have hsq : IsSquare (ZLattice.signedDiscr L) := by
      rw [ZLattice.signedDiscr_of_finrank_eq L hk, hcard]; exact ⟨4, by norm_num⟩
    have hA' : A ∈ Gamma0 (ZLattice.level L) := by rw [hlev]; exact hA
    exact hL.thetaSeries_slash_of_mem_Gamma0_of_isSquare hk hsq hA'
  holo' := ZLattice.mdifferentiable_thetaSeries _
  bdd_at_cusps' hc := by
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    have hfin := b.toBasis.finiteDimensional_of_finite
    have hne : NeZero (Real.sqrt 2) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩
    have hL : ZLattice.IsEven (Real.sqrt 2 • Submodule.span ℤ (Set.range b)) :=
      ZLattice.isEven_sqrt_two_smul_span_orthonormalBasis b
    have hdisc : DiscreteTopology (Real.sqrt 2 • Submodule.span ℤ (Set.range b) :
        Submodule ℤ (EuclideanSpace ℝ (Fin 4))) := hL.discreteTopology
    exact hL.isBoundedAt_thetaSeries (by simp) (hc.mono (Subgroup.map_le_range _ _))

/-- Explicit defining identity for `ModularForm.sqrtTwoFourThetaForm`. -/
theorem sqrtTwoFourThetaForm_def :
    (sqrtTwoFourThetaForm : ℍ → ℂ) =
      ZLattice.thetaSeries
        (Real.sqrt 2 • Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))) := by
  rw [sqrtTwoFourThetaForm]; rfl

/-- Pointwise evaluation of `ModularForm.sqrtTwoFourThetaForm` as `jacobiTheta (2 * τ) ^ 4`. -/
@[simp, grind =]
theorem sqrtTwoFourThetaForm_apply (τ : ℍ) :
    sqrtTwoFourThetaForm τ = jacobiTheta (2 * τ) ^ 4 := by
  have hfun := congrFun sqrtTwoFourThetaForm_def τ
  change (sqrtTwoFourThetaForm : ℍ → ℂ) τ = jacobiTheta (2 * τ) ^ 4
  rw [hfun, ZLattice.thetaSeries_smul_span_orthonormalBasis _ (Real.sqrt_ne_zero'.mpr two_pos),
    Real.sq_sqrt zero_le_two]
  simp

private def thetaTwo (τ : ℍ) : ℂ := jacobiTheta (2 * (τ : ℂ))

private lemma thetaTwo_periodic : Function.Periodic (thetaTwo ∘ ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    simpa [thetaTwo, mul_add, add_comm] using jacobiTheta_two_add (2 * (τ : ℂ))

private lemma thetaTwo_mdiff : MDiff thetaTwo := fun z ↦ by
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  refine ((differentiableAt_jacobiTheta (by simpa using mul_pos two_pos z.im_pos)).comp (z : ℂ)
    (differentiableAt_id.const_mul 2)).congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp [thetaTwo, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma thetaTwo_bdd : IsBoundedAtImInfty thetaTwo := by
  have hEq : thetaTwo = ZLattice.thetaSeries
      (Real.sqrt 2 • Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 1) ℝ))) := by
    ext τ
    rw [ZLattice.thetaSeries_smul_span_orthonormalBasis _ (Real.sqrt_ne_zero'.mpr two_pos),
      Real.sq_sqrt zero_le_two]; simp [thetaTwo]
  rw [hEq]; exact ZLattice.isBoundedAtImInfty_thetaSeries _

private def thetaTwoCoeff (k : ℕ) : ℂ :=
  if k = 0 then 1 else if 0 < k ∧ (Nat.sqrt k) ^ 2 = k then 2 else 0

private lemma thetaTwoCoeff_eq_exists (k : ℕ) :
    (0 < k ∧ (Nat.sqrt k) ^ 2 = k) ↔ ∃ n : ℕ, (n + 1) ^ 2 = k :=
  ⟨fun ⟨hk, hsq⟩ ↦ ⟨Nat.sqrt k - 1, by rw [Nat.sub_add_cancel (Nat.sqrt_pos.mpr hk), hsq]⟩,
    fun ⟨n, h⟩ ↦ h ▸ ⟨by positivity, by simp⟩⟩

private lemma qExpansion_coeff_thetaTwo (k : ℕ) :
    (qExpansion 1 thetaTwo).coeff k = thetaTwoCoeff k := by
  classical
  have hana := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos thetaTwo_periodic
    thetaTwo_mdiff thetaTwo_bdd
  refine (UpperHalfPlane.qExpansion_coeff_unique one_pos hana (fun τ ↦ ?_) k).symm
  have hnat := (hasSum_nat_jacobiTheta (τ := 2 * (τ : ℂ))
    (by simpa using mul_pos two_pos τ.im_pos)).mul_left 2
  have hq : ∀ n : ℕ, (2 : ℂ) * cexp ((Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 *
      (2 * (τ : ℂ))) = (2 : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ ((n + 1) ^ 2) := fun n ↦ by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_natCast_mul]
    congr 2; push_cast; ring
  simp_rw [hq] at hnat
  rw [show 2 * ((jacobiTheta (2 * (τ : ℂ)) - 1) / 2) = thetaTwo τ - 1 by simp [thetaTwo]; ring]
    at hnat
  have hinj : Function.Injective (fun n : ℕ ↦ (n + 1) ^ 2) := fun a b hab ↦ by
    have : a + 1 = b + 1 := by nlinarith
    omega
  have hre : HasSum (fun m : ℕ ↦ (if ∃ n : ℕ, (n + 1) ^ 2 = m then (2 : ℂ) else 0) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (thetaTwo τ - 1) := by
    refine (hinj.hasSum_iff fun m hm ↦ ?_).mp (hnat.congr_fun fun n ↦ by
      simp only [Function.comp_apply]; rw [ite_eq_left ⟨n, rfl⟩])
    have hnex : ¬ ∃ n : ℕ, (n + 1) ^ 2 = m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn⟩; simp [hnex]
  have hzero : HasSum (fun m : ℕ ↦
      (if m = 0 then (1 : ℂ) else 0) * Function.Periodic.qParam 1 (τ : ℂ) ^ m) 1 := by
    convert hasSum_ite_eq 0 (1 : ℂ) using 1; ext m; split_ifs with hm <;> simp [hm]
  have hsum := hzero.add hre
  rw [show (1 : ℂ) + (thetaTwo τ - 1) = thetaTwo τ by ring] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [smul_eq_mul, thetaTwoCoeff, ← thetaTwoCoeff_eq_exists m]
  rcases eq_or_ne m 0 with rfl | hm <;> [simp; simp [hm]]

private lemma thetaTwo_q_coeff_le_two (k : ℕ) (hk : k ≤ 2) :
    (qExpansion 1 thetaTwo).coeff k = (listSeq [1, 2, 0] k : ℂ) := by
  interval_cases k
  · simp [qExpansion_coeff_thetaTwo, thetaTwoCoeff, listSeq]
  · simp [qExpansion_coeff_thetaTwo, thetaTwoCoeff, listSeq]
  · rw [qExpansion_coeff_thetaTwo, thetaTwoCoeff]; norm_num [listSeq]

private lemma sqrtTwoFourThetaForm_q_coeff_le_two (k : ℕ) (hk : k ≤ 2) :
    (qExpansion 1 sqrtTwoFourThetaForm).coeff k = (listSeq [1, 8, 24] k : ℂ) := by
  have hq : qExpansion 1 sqrtTwoFourThetaForm = qExpansion 1 thetaTwo ^ 4 := by
    have hcoe : (sqrtTwoFourThetaForm : ℍ → ℂ) = thetaTwo ^ 4 := by ext τ; simp [thetaTwo]
    rw [hcoe, TauCeti.UpperHalfPlane.qExpansion_pow (UpperHalfPlane.analyticAt_cuspFunction_zero
      one_pos thetaTwo_periodic thetaTwo_mdiff thetaTwo_bdd) 4]
  have hsq : ∀ j ≤ 2, (qExpansion 1 thetaTwo ^ 2).coeff j =
      (seqMul (listSeq [1, 2, 0]) (listSeq [1, 2, 0]) j : ℂ) := fun j hj ↦ by
    rw [pow_two]; exact coeff_mul_intSeq thetaTwo_q_coeff_le_two thetaTwo_q_coeff_le_two hj
  rw [hq, show (4 : ℕ) = 2 + 2 by rfl, pow_add, coeff_mul_intSeq hsq hsq hk]
  interval_cases k <;> norm_num [seqMul, listSeq, Finset.sum_range_succ]

/-- The constant `q`-expansion coefficient of `sqrtTwoFourThetaForm` is `1`. -/
theorem qExpansion_coeff_zero_sqrtTwoFourThetaForm :
    (qExpansion 1 sqrtTwoFourThetaForm).coeff 0 = 1 := by
  simpa [listSeq] using sqrtTwoFourThetaForm_q_coeff_le_two 0 (by decide)

/-- The `q¹`-expansion coefficient of `sqrtTwoFourThetaForm` is `8`. -/
theorem qExpansion_coeff_one_sqrtTwoFourThetaForm :
    (qExpansion 1 sqrtTwoFourThetaForm).coeff 1 = 8 := by
  simpa [listSeq] using sqrtTwoFourThetaForm_q_coeff_le_two 1 (by decide)

/-- The `q²`-expansion coefficient of `sqrtTwoFourThetaForm` is `24`. -/
theorem qExpansion_coeff_two_sqrtTwoFourThetaForm :
    (qExpansion 1 sqrtTwoFourThetaForm).coeff 2 = 24 := by
  simpa [listSeq] using sqrtTwoFourThetaForm_q_coeff_le_two 2 (by decide)

/-- Conjugating `Γ₀(4)` by `T^{1/2} = !![1, 1/2; 0, 1]` preserves `Γ₀(4)`. -/
theorem gamma0_four_le_conjAct_halfShift :
    (Gamma0 4).map (mapGL ℝ) ≤
      ConjAct.toConjAct
          (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
            (Matrix.GeneralLinearGroup.upperRightHom (1 / 2 : ℚ)))⁻¹ •
        ((Gamma0 4).map (mapGL ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  obtain ⟨k, hk⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  have hmod : (γ 0 0 % 2) * (γ 1 1 % 2) % 2 = 1 := by
    have h1 : γ 0 0 * γ 1 1 = 1 + 2 * (2 * k * γ 0 1) := by linear_combination hdet + γ 0 1 * hk
    rw [← Int.mul_emod, h1]; omega
  have hodd : γ 0 0 % 2 = 1 ∧ γ 1 1 % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (γ 0 0) with h0 | h0 <;>
      rcases Int.emod_two_eq_zero_or_one (γ 1 1) with h1' | h1' <;> simp [h0, h1'] at hmod ⊢
  obtain ⟨m, hm⟩ : ∃ m : ℤ, γ 1 1 - γ 0 0 = 2 * m := ⟨(γ 1 1 - γ 0 0) / 2, by omega⟩
  have hdet' : (!![γ 0 0 + 2 * k, m - k + γ 0 1; 4 * k, γ 1 1 - 2 * k]).det = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination hdet + γ 0 1 * hk + 2 * k * hm
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0 + 2 * k, m - k + γ 0 1; 4 * k, γ 1 1 - 2 * k], hdet'⟩
  refine ⟨γ', CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr ⟨k, by simp [γ']⟩, ?_⟩
  rw [eq_comm, mul_inv_eq_iff_eq_mul]
  have hγ10 : (γ 1 0 : ℝ) = 4 * (k : ℝ) := by exact_mod_cast hk
  have hγdiff : (γ 1 1 : ℝ) - (γ 0 0 : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
  have h00 : ((γ' 0 0 : ℤ) : ℝ) = ((γ 0 0 + 2 * k : ℤ) : ℝ) := rfl
  have h01 : ((γ' 0 1 : ℤ) : ℝ) = ((m - k + γ 0 1 : ℤ) : ℝ) := rfl
  have h10 : ((γ' 1 0 : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := rfl
  have h11 : ((γ' 1 1 : ℤ) : ℝ) = ((γ 1 1 - 2 * k : ℤ) : ℝ) := rfl
  push_cast at h00 h01 h10 h11
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11, hγ10] <;> linarith

/-- Weight-`2` modular form on `Γ₀(4)` obtained by slashing `sqrtTwoFourThetaForm` by
`T^{1/2} = !![1, 1/2; 0, 1]`, evaluating to `jacobiTheta (2 * τ + 1) ^ 4`. -/
def sqrtTwoFourThetaHalfShiftForm : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2 :=
  ModularForm.restrict gamma0_four_le_conjAct_halfShift
    (ModularForm.translate sqrtTwoFourThetaForm
      (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (Matrix.GeneralLinearGroup.upperRightHom (1 / 2 : ℚ))))

/-- Explicit defining formula for `ModularForm.sqrtTwoFourThetaHalfShiftForm`. -/
theorem sqrtTwoFourThetaHalfShiftForm_def :
    (sqrtTwoFourThetaHalfShiftForm : ℍ → ℂ) =
      ⇑sqrtTwoFourThetaForm ∣[(2 : ℤ)] (Matrix.GeneralLinearGroup.upperRightHom (1 / 2 : ℚ)) := by
  rw [sqrtTwoFourThetaHalfShiftForm, ModularForm.coe_restrict, ModularForm.coe_translate,
    ModularForm.rat_slash]

/-- Pointwise evaluation of `ModularForm.sqrtTwoFourThetaHalfShiftForm` as
`jacobiTheta (2 * τ + 1) ^ 4`. -/
@[simp, grind =]
theorem sqrtTwoFourThetaHalfShiftForm_apply (τ : ℍ) :
    sqrtTwoFourThetaHalfShiftForm τ = jacobiTheta (2 * τ + 1) ^ 4 := by
  have hfun := congrFun sqrtTwoFourThetaHalfShiftForm_def τ
  have hmap : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (Matrix.GeneralLinearGroup.upperRightHom (1 / 2 : ℚ)) =
      Matrix.GeneralLinearGroup.upperRightHom (1 / 2 : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  change (sqrtTwoFourThetaHalfShiftForm : ℍ → ℂ) τ = _
  rw [hfun, ModularForm.rat_slash, hmap, TauCeti.ModularForm.slash_upperRightHom_apply,
    sqrtTwoFourThetaForm_apply, UpperHalfPlane.coe_vadd]; push_cast; ring_nf

/-- The `q`-expansion of `sqrtTwoFourThetaHalfShiftForm` equals
`(qExpansion 1 sqrtTwoFourThetaForm).rescale (-1)`. -/
theorem qExpansion_sqrtTwoFourThetaHalfShiftForm :
    qExpansion 1 sqrtTwoFourThetaHalfShiftForm =
      (qExpansion 1 sqrtTwoFourThetaForm).rescale (-1) := by
  have hper4 := TauCeti.one_mem_strictPeriods_Gamma0_map 4
  have hana : AnalyticAt ℂ (cuspFunction 1 sqrtTwoFourThetaHalfShiftForm) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero sqrtTwoFourThetaHalfShiftForm one_pos hper4
  ext n
  let c : ℕ → ℂ := fun m ↦ ((qExpansion 1 sqrtTwoFourThetaForm).rescale (-1)).coeff m
  refine (UpperHalfPlane.qExpansion_coeff_unique one_pos hana (c := c) (fun τ ↦ ?_) n).symm
  have hsum := ModularForm.hasSum_qExpansion sqrtTwoFourThetaForm one_pos hper4 ((1 / 2 : ℝ) +ᵥ τ)
  have hq : Function.Periodic.qParam 1 (((1 / 2 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      -Function.Periodic.qParam 1 (τ : ℂ) := by
    rw [UpperHalfPlane.coe_vadd]
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 + (τ : ℂ)) =
        (Real.pi : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I * τ by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [show sqrtTwoFourThetaForm ((1 / 2 : ℝ) +ᵥ τ) = sqrtTwoFourThetaHalfShiftForm τ by
    rw [sqrtTwoFourThetaForm_apply, sqrtTwoFourThetaHalfShiftForm_apply, UpperHalfPlane.coe_vadd]
    push_cast; ring_nf] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [hq, neg_eq_neg_one_mul, mul_pow]; simp only [c, PowerSeries.coeff_rescale, smul_eq_mul]; ring

private lemma sqrtTwoFourThetaHalfShiftForm_q_coeff_le_two (k : ℕ) (hk : k ≤ 2) :
    (qExpansion 1 sqrtTwoFourThetaHalfShiftForm).coeff k = (listSeq [1, -8, 24] k : ℂ) := by
  rw [qExpansion_sqrtTwoFourThetaHalfShiftForm, PowerSeries.coeff_rescale,
    sqrtTwoFourThetaForm_q_coeff_le_two k hk]
  interval_cases k <;> norm_num [listSeq]

/-- The constant `q`-expansion coefficient of `sqrtTwoFourThetaHalfShiftForm` is `1`. -/
theorem qExpansion_coeff_zero_sqrtTwoFourThetaHalfShiftForm :
    (qExpansion 1 sqrtTwoFourThetaHalfShiftForm).coeff 0 = 1 := by
  simpa [listSeq] using sqrtTwoFourThetaHalfShiftForm_q_coeff_le_two 0 (by decide)

/-- The `q¹`-expansion coefficient of `sqrtTwoFourThetaHalfShiftForm` is `-8`. -/
theorem qExpansion_coeff_one_sqrtTwoFourThetaHalfShiftForm :
    (qExpansion 1 sqrtTwoFourThetaHalfShiftForm).coeff 1 = -8 := by
  simpa [listSeq] using sqrtTwoFourThetaHalfShiftForm_q_coeff_le_two 1 (by decide)

/-- The `q²`-expansion coefficient of `sqrtTwoFourThetaHalfShiftForm` is `24`. -/
theorem qExpansion_coeff_two_sqrtTwoFourThetaHalfShiftForm :
    (qExpansion 1 sqrtTwoFourThetaHalfShiftForm).coeff 2 = 24 := by
  simpa [listSeq] using sqrtTwoFourThetaHalfShiftForm_q_coeff_le_two 2 (by decide)

private lemma gamma0_four_le_gamma0_two : (Gamma0 4).map (mapGL ℝ) ≤ (Gamma0 2).map (mapGL ℝ) :=
  Subgroup.map_mono (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd (by decide : 2 ∣ 4))

private lemma gamma0_four_le_conjAct_scaleGL_two :
    (Gamma0 4).map (mapGL ℝ) ≤
      ConjAct.toConjAct (TauCeti.scaleGL 2)⁻¹ • ((Gamma0 2).map (mapGL ℝ)) := by
  simpa using TauCeti.Gamma0_map_le_conjAct_scaleGL 2 2

private lemma jacobiTheta_hahnE2_sturm (f : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2)
    (c₁ : ℂ) (sgn c₂ : ℤ) (hs : ∀ k ≤ 2, (qExpansion 1 f).coeff k = (listSeq [1, c₂, 24] k : ℂ))
    (hc0 : (3⁻¹ : ℂ) * (c₁ + (sgn : ℂ)) = 1) (hc1 : (3⁻¹ : ℂ) * ((sgn : ℂ) * 24) = (c₂ : ℂ))
    (τ : ℍ) :
    f τ = (c₁ * hahnE2Form (TauCeti.scaleGL 2 • τ) + (sgn : ℂ) * hahnE2Form τ) / 3 := by
  let rhs : ModularForm ((Gamma0 4).map (mapGL ℝ)) (2 : ℕ) :=
    (3⁻¹ : ℂ) • (c₁ • TauCeti.ModularForm.levelRaise 2 gamma0_four_le_conjAct_scaleGL_two
        hahnE2Form + (sgn : ℂ) • hahnE2Form.restrict gamma0_four_le_gamma0_two)
  have hper2 := TauCeti.one_mem_strictPeriods_Gamma0_map 2
  have hper4 := TauCeti.one_mem_strictPeriods_Gamma0_map 4
  have heq : f = rhs := by
    refine eq_of_qExpansion_coeff_eq_Gamma0_four fun i hi ↦ ?_
    have hi1 : i ≤ 1 := by norm_num at hi; omega
    dsimp only [rhs]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hper4, FunLike.coe_add,
      ModularForm.qExpansion_add one_pos hper4, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos hper4, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos hper4,
      TauCeti.ModularForm.qExpansion_levelRaise hper2 _ hahnE2Form, qExpansion_restrict,
      hs i (by omega), PowerSeries.coeff_smul, map_add, PowerSeries.coeff_smul,
      PowerSeries.coeff_smul, PowerSeries.coeff_expand, hahnE2Form_q_coeff_le_one i hi1,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    interval_cases i
    · simp [hahnE2Form_q_coeff_le_one 0 (by decide), listSeq, hc0]
    · simp [show ¬ 2 ∣ 1 by decide, listSeq, hc1]
  have hpt := congrFun (congrArg DFunLike.coe heq) τ; dsimp only [rhs] at hpt
  rw [smul_apply, add_apply, smul_apply, smul_apply, TauCeti.ModularForm.levelRaise_apply,
    coe_restrict, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hpt
  linear_combination hpt

/-- Level-4 Sturm identity `jacobiTheta (2 * τ) ^ 4 = (2 * hahnE2Form (2τ) + hahnE2Form τ) / 3`. -/
theorem jacobiTheta_two_mul_pow_four_eq (τ : ℍ) :
    jacobiTheta (2 * τ) ^ 4 = (2 * hahnE2Form (TauCeti.scaleGL 2 • τ) + hahnE2Form τ) / 3 := by
  simpa using jacobiTheta_hahnE2_sturm sqrtTwoFourThetaForm 2 1 8
    sqrtTwoFourThetaForm_q_coeff_le_two (by norm_num) (by norm_num) τ

/-- Level-4 Sturm identity
`jacobiTheta (2 * τ + 1) ^ 4 = (4 * hahnE2Form (2τ) - hahnE2Form τ) / 3`. -/
theorem jacobiTheta_two_mul_add_one_pow_four_eq (τ : ℍ) :
    jacobiTheta (2 * τ + 1) ^ 4 = (4 * hahnE2Form (TauCeti.scaleGL 2 • τ) - hahnE2Form τ) / 3 := by
  have h := jacobiTheta_hahnE2_sturm sqrtTwoFourThetaHalfShiftForm 4 (-1) (-8)
    sqrtTwoFourThetaHalfShiftForm_q_coeff_le_two (by norm_num) (by norm_num) τ
  rw [sqrtTwoFourThetaHalfShiftForm_apply] at h; linear_combination h

/-- Level-4 Sturm identity `hahnQForm τ = jacobiTheta (2 * τ + 1) ^ 8`. -/
theorem hahnQForm_eq_jacobiTheta_two_mul_add_one_pow_eight (τ : ℍ) :
    hahnQForm τ = jacobiTheta (2 * τ + 1) ^ 8 := by
  let lhs : ModularForm ((Gamma0 4).map (mapGL ℝ)) (4 : ℕ) :=
    hahnQForm.restrict gamma0_four_le_gamma0_two
  let rhs : ModularForm ((Gamma0 4).map (mapGL ℝ)) (4 : ℕ) :=
    ModularForm.mcast (by decide) (sqrtTwoFourThetaHalfShiftForm.pow 2)
  have heq : lhs = rhs := by
    refine eq_of_qExpansion_coeff_eq_Gamma0_four fun i hi ↦ ?_
    have hi2 : i ≤ 2 := by norm_num at hi; omega
    dsimp only [lhs, rhs]
    rw [qExpansion_restrict, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 4),
      hahnQForm_q_coeff_le_two i hi2, pow_two,
      coeff_mul_intSeq sqrtTwoFourThetaHalfShiftForm_q_coeff_le_two
        sqrtTwoFourThetaHalfShiftForm_q_coeff_le_two hi2]
    interval_cases i <;> norm_num [seqMul, listSeq, Finset.sum_range_succ]
  have hpt := congrFun (congrArg DFunLike.coe heq) τ; dsimp only [lhs, rhs] at hpt
  rw [coe_restrict, mcast_pow_apply, sqrtTwoFourThetaHalfShiftForm_apply, ← pow_mul] at hpt
  exact hpt

/-! ### 5. Level-3 Sturm Identities and Special Values at `I` and `3 * I` -/

private lemma eq_of_qExpansion_coeff_eq_Gamma0_three {k : ℕ}
    {f g : ModularForm ((Gamma0 3).map (mapGL ℝ)) (k : ℤ)}
    (h : ∀ i < k / 3 + 1, (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) : f = g := by
  refine ModularForm.eq_of_coeff_eq_of_lt_sturmLength f g ?_
  rw [strictWidthInfty_Gamma0_map_eq_one 3, sturmLength_Gamma0_three k]; exact h

private lemma levelThreeE2Form_q_coeff_le_five (k : ℕ) (hk : k ≤ 5) :
    (qExpansion 1 levelThreeE2Form).coeff k = (listSeq [1, 12, 36, 12, 84, 72] k : ℂ) := by
  interval_cases k
  all_goals simp [qExpansion_coeff_levelThreeE2Form, listSeq, sigma_small_vals]
  all_goals norm_num

/-- Level-3 Sturm identity `E₄ τ + 9 * E₄ (3τ) = 10 * levelThreeE2Form τ ^ 2`. -/
theorem E₄_add_nine_mul_E₄_three_mul (τ : ℍ) :
    E₄ τ + 9 * E₄ (TauCeti.scaleGL 3 • τ) = 10 * levelThreeE2Form τ ^ 2 := by
  let lhs : ModularForm ((Gamma0 3).map (mapGL ℝ)) (4 : ℕ) :=
    (9 : ℂ) • TauCeti.ModularForm.levelRaise 3 (gamma0_map_le_conjAct_scaleGL 3) E₄ +
      (1 : ℂ) • E₄.restrict (Subgroup.map_le_range _ _)
  let rhs : ModularForm ((Gamma0 3).map (mapGL ℝ)) (4 : ℕ) :=
    (10 : ℂ) • ModularForm.mcast (by decide) (levelThreeE2Form.pow 2)
  have heq : lhs = rhs := by
    refine eq_of_qExpansion_coeff_eq_Gamma0_three fun i hi ↦ ?_
    have hi1 : i ≤ 1 := by norm_num at hi; omega
    dsimp only [lhs, rhs]
    rw [qExpansion_smul_levelRaise_add_smul, qExpansion_smul_mcast_pow, map_add,
      PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      PowerSeries.coeff_expand, E₄_q_coeff_le_five i (by omega), pow_two,
      coeff_mul_intSeq (fun k hk ↦ levelThreeE2Form_q_coeff_le_five k (by omega))
        (fun k hk ↦ levelThreeE2Form_q_coeff_le_five k (by omega)) hi1,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    interval_cases i
    · simp [E₄_q_coeff_le_five 0 (by decide)]; norm_num [seqMul, listSeq]
    · simp [show ¬ 3 ∣ 1 by decide]; norm_num [seqMul, listSeq, Finset.sum_range_succ]
  have hpt := congrFun (congrArg DFunLike.coe heq) τ
  dsimp only [lhs, rhs] at hpt
  rw [add_apply, smul_apply, smul_apply, coe_restrict, TauCeti.ModularForm.levelRaise_apply,
    smul_eq_mul, smul_eq_mul, one_mul, smul_apply, mcast_pow_apply, smul_eq_mul] at hpt
  linear_combination hpt

private lemma qExpansion_levelThree_lin (c1 c2 c3 : ℂ) :
    qExpansion 1 ((c1 • E₆.restrict (Subgroup.map_le_range _ _) +
        c2 • ModularForm.mcast (by decide) (levelThreeE2Form.pow 3) +
        c3 • ModularForm.mcast (by decide)
          (levelThreeE2Form.mul (E₄.restrict (Subgroup.map_le_range _ _))) :
        ModularForm ((Gamma0 3).map (mapGL ℝ)) 6)) =
      c1 • qExpansion 1 E₆ + c2 • qExpansion 1 levelThreeE2Form ^ 3 +
        c3 • (qExpansion 1 levelThreeE2Form * qExpansion 1 E₄) := by
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map 3
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos hper, FunLike.coe_add,
    ModularForm.qExpansion_add one_pos hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper, qExpansion_smul_mcast_pow, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper, qExpansion_mcast_mul hper, qExpansion_restrict,
    qExpansion_restrict]

private lemma levelThree_H_qExpansion_coeff (k : ℕ) (hk : k ≤ 5) :
    (k ≤ 2 → (qExpansion 1 (((-1 : ℂ) • E₆.restrict (Subgroup.map_le_range _ _) +
        (35 : ℂ) • ModularForm.mcast (by decide) (levelThreeE2Form.pow 3) +
        (-7 : ℂ) • ModularForm.mcast (by decide)
          (levelThreeE2Form.mul (E₄.restrict (Subgroup.map_le_range _ _))) :
        ModularForm ((Gamma0 3).map (mapGL ℝ)) 6))).coeff k = 27 * (listSeq [1, 0, 0] k : ℂ)) ∧
    (qExpansion 1 (((2 : ℂ) • E₆.restrict (Subgroup.map_le_range _ _) +
        (-9 : ℂ) • ModularForm.mcast (by decide) (levelThreeE2Form.pow 3) +
        (7 : ℂ) • ModularForm.mcast (by decide)
          (levelThreeE2Form.mul (E₄.restrict (Subgroup.map_le_range _ _))) :
        ModularForm ((Gamma0 3).map (mapGL ℝ)) 6))).coeff k =
      432 * (listSeq [0, 1, -6, 9, 4, 6] k : ℂ) := by
  let sB := listSeq [1, 12, 36, 12, 84, 72]
  let sE4 := listSeq [1, 240, 2160, 6720, 17520, 30240]
  let sE6 := listSeq [1, -504, -16632, -122976, -532728, -1575504]
  have hB2 : ∀ j ≤ 5, (qExpansion 1 levelThreeE2Form ^ 2).coeff j = (seqMul sB sB j : ℂ) := by
    intro j hj; rw [pow_two]
    exact coeff_mul_intSeq levelThreeE2Form_q_coeff_le_five levelThreeE2Form_q_coeff_le_five hj
  have hB3 : ∀ j ≤ 5, (qExpansion 1 levelThreeE2Form ^ 3).coeff j =
      (seqMul (seqMul sB sB) sB j : ℂ) := fun j hj ↦ by
    rw [pow_succ]; exact coeff_mul_intSeq hB2 levelThreeE2Form_q_coeff_le_five hj
  have hBE4 : ∀ j ≤ 5, (qExpansion 1 levelThreeE2Form * qExpansion 1 E₄).coeff j =
      (seqMul sB sE4 j : ℂ) := fun j hj ↦
    coeff_mul_intSeq levelThreeE2Form_q_coeff_le_five E₄_q_coeff_le_five hj
  rw [qExpansion_levelThree_lin, qExpansion_levelThree_lin]
  simp only [map_add, PowerSeries.coeff_smul, E₆_q_coeff_le_five k hk, hB3 k hk, hBE4 k hk,
    smul_eq_mul]
  constructor
  · intro hk2
    have hint : (-1 : ℤ) * sE6 k + 35 * seqMul (seqMul sB sB) sB k + (-7) * seqMul sB sE4 k =
        27 * listSeq [1, 0, 0] k := by interval_cases k <;> decide
    exact_mod_cast hint
  · have hint : (2 : ℤ) * sE6 k + (-9) * seqMul (seqMul sB sB) sB k + 7 * seqMul sB sE4 k =
        432 * listSeq [0, 1, -6, 9, 4, 6] k := by interval_cases k <;> decide
    exact_mod_cast hint

/-- Level-3 Sturm identity
`27 * E₆ (3τ) = -E₆ τ + 35 * levelThreeE2Form τ ^ 3 - 7 * levelThreeE2Form τ * E₄ τ`. -/
theorem twentyseven_mul_E₆_three_mul (τ : ℍ) :
    27 * E₆ (TauCeti.scaleGL 3 • τ) =
      -E₆ τ + 35 * levelThreeE2Form τ ^ 3 - 7 * levelThreeE2Form τ * E₄ τ := by
  let lhs : ModularForm ((Gamma0 3).map (mapGL ℝ)) (6 : ℕ) :=
    (27 : ℂ) • TauCeti.ModularForm.levelRaise 3 (gamma0_map_le_conjAct_scaleGL 3) E₆
  let rhs : ModularForm ((Gamma0 3).map (mapGL ℝ)) (6 : ℕ) :=
    (-1 : ℂ) • E₆.restrict (Subgroup.map_le_range _ _) +
      (35 : ℂ) • ModularForm.mcast (by decide) (levelThreeE2Form.pow 3) +
      (-7 : ℂ) • ModularForm.mcast (by decide)
        (levelThreeE2Form.mul (E₄.restrict (Subgroup.map_le_range _ _)))
  have heq : lhs = rhs := by
    refine eq_of_qExpansion_coeff_eq_Gamma0_three fun i hi ↦ ?_
    have hi2 : i ≤ 2 := by norm_num at hi; omega
    have hlhs : qExpansion 1 lhs = (27 : ℂ) • (qExpansion 1 E₆).expand 3 (by decide) := by
      dsimp only [lhs]
      rw [FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 3),
        TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL _ E₆]
    rw [hlhs, PowerSeries.coeff_smul, PowerSeries.coeff_expand, smul_eq_mul,
      (levelThree_H_qExpansion_coeff i (by omega)).1 hi2]
    interval_cases i
    · simp [E₆_q_coeff_le_five 0 (by decide), listSeq]
    · simp [show ¬ 3 ∣ 1 by decide, listSeq]
    · simp [show ¬ 3 ∣ 2 by decide, listSeq]
  have hpt := congrFun (congrArg DFunLike.coe heq) τ
  dsimp only [lhs, rhs] at hpt
  rw [smul_apply, TauCeti.ModularForm.levelRaise_apply, smul_eq_mul, add_apply, add_apply,
    smul_apply, coe_restrict, smul_apply, mcast_pow_apply, smul_apply, mcast_mul_apply,
    coe_restrict, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hpt
  linear_combination hpt

private lemma shiftedDiscriminant_coeff_le_four (k : ℕ) (hk : k ≤ 4) :
    shiftedDiscriminantPowerSeries.coeff k = (listSeq [1, -24, 252, -1472, 4830] k : ℂ) := by
  let sE4 := listSeq [1, 240, 2160, 6720, 17520, 30240]
  let sE6 := listSeq [1, -504, -16632, -122976, -532728, -1575504]
  have hE4sq : ∀ j ≤ 5, (qExpansion 1 E₄ ^ 2).coeff j = (seqMul sE4 sE4 j : ℂ) := fun j hj ↦ by
    rw [pow_two]; exact coeff_mul_intSeq E₄_q_coeff_le_five E₄_q_coeff_le_five hj
  have hE4cube : ∀ j ≤ 5, (qExpansion 1 E₄ ^ 3).coeff j = (seqMul (seqMul sE4 sE4) sE4 j : ℂ) :=
    fun j hj ↦ by rw [pow_succ]; exact coeff_mul_intSeq hE4sq E₄_q_coeff_le_five hj
  have hE6sq : ∀ j ≤ 5, (qExpansion 1 E₆ ^ 2).coeff j = (seqMul sE6 sE6 j : ℂ) := fun j hj ↦ by
    rw [pow_two]; exact coeff_mul_intSeq E₆_q_coeff_le_five E₆_q_coeff_le_five hj
  rw [coeff_shiftedDiscriminantPowerSeries, coe_ramanujanTau,
    TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq, PowerSeries.coeff_smul,
    map_sub, smul_eq_mul, hE4cube (k + 1) (by omega), hE6sq (k + 1) (by omega)]
  have hint : seqMul (seqMul sE4 sE4) sE4 (k + 1) - seqMul sE6 sE6 (k + 1) =
      1728 * listSeq [1, -24, 252, -1472, 4830] k := by interval_cases k <;> decide
  have hintC : ((seqMul (seqMul sE4 sE4) sE4 (k + 1) : ℤ) : ℂ) - (seqMul sE6 sE6 (k + 1) : ℂ) =
      1728 * (listSeq [1, -24, 252, -1472, 4830] k : ℂ) := by exact_mod_cast hint
  rw [hintC]; ring

private lemma coeff_X_pow_four_mul {F : PowerSeries ℂ} (i : ℕ) :
    (PowerSeries.X ^ 4 * F).coeff i = if i < 4 then 0 else F.coeff (i - 4) := by
  have hpow : (PowerSeries.X : PowerSeries ℂ) ^ 4 * F =
      PowerSeries.X * (PowerSeries.X * (PowerSeries.X * (PowerSeries.X * F))) := by ring
  rcases i with _ | _ | _ | _ | m
  · simp [PowerSeries.coeff_mul]
  · rw [hpow, PowerSeries.coeff_succ_X_mul]; simp [PowerSeries.coeff_mul]
  · rw [hpow, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    simp [PowerSeries.coeff_mul]
  · rw [hpow, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul]; simp [PowerSeries.coeff_mul]
  · rw [hpow, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]; simp

/-- Level-3 Sturm identity
`432^4 * (discriminant τ * discriminant (3τ)) =
  (2 * E₆ τ - 9 * levelThreeE2Form τ ^ 3 + 7 * levelThreeE2Form τ * E₄ τ)^4`. -/
theorem discriminant_mul_discriminant_three_mul_eq (τ : ℍ) :
    432 ^ 4 * (discriminant τ * discriminant (TauCeti.scaleGL 3 • τ)) =
      (2 * E₆ τ - 9 * levelThreeE2Form τ ^ 3 + 7 * levelThreeE2Form τ * E₄ τ) ^ 4 := by
  let ΔMF : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  let lhs : ModularForm ((Gamma0 3).map (mapGL ℝ)) (24 : ℕ) :=
    (432 ^ 4 : ℂ) • ModularForm.mcast (by decide) ((ΔMF.restrict (Subgroup.map_le_range _ _)).mul
      (TauCeti.ModularForm.levelRaise 3 (gamma0_map_le_conjAct_scaleGL 3) ΔMF))
  let H : ModularForm ((Gamma0 3).map (mapGL ℝ)) (6 : ℕ) :=
    (2 : ℂ) • E₆.restrict (Subgroup.map_le_range _ _) +
      (-9 : ℂ) • ModularForm.mcast (by decide) (levelThreeE2Form.pow 3) +
      (7 : ℂ) • ModularForm.mcast (by decide)
        (levelThreeE2Form.mul (E₄.restrict (Subgroup.map_le_range _ _)))
  let rhs : ModularForm ((Gamma0 3).map (mapGL ℝ)) (24 : ℕ) :=
    ModularForm.mcast (by decide) (H.pow 4)
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map 3
  have heq : lhs = rhs := by
    refine eq_of_qExpansion_coeff_eq_Gamma0_three fun i hi ↦ ?_
    have hi9 : i < 9 := by norm_num at hi; omega
    have hlhs_q : qExpansion 1 lhs = (432 ^ 4 : ℂ) • (PowerSeries.X ^ 4 *
        (shiftedDiscriminantPowerSeries *
          shiftedDiscriminantPowerSeries.expand 3 (by decide))) := by
      have hexp : (qExpansion 1 discriminant).expand 3 (by decide) =
          PowerSeries.X ^ 3 * shiftedDiscriminantPowerSeries.expand 3 (by decide) := by
        rw [qExpansion_discriminant_eq_X_mul_shifted, map_mul, PowerSeries.expand_X]
      dsimp only [lhs]
      rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hper, qExpansion_mcast_mul hper,
        qExpansion_restrict,
        TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL _ ΔMF,
        show (ΔMF : ℍ → ℂ) = ModularForm.discriminant from CuspForm.coe_discriminant,
        hexp, qExpansion_discriminant_eq_X_mul_shifted]
      congr 1; ring
    let H₁ : PowerSeries ℂ := PowerSeries.mk fun m ↦ (qExpansion 1 H).coeff (m + 1)
    have hH_fac : qExpansion 1 H = PowerSeries.X * H₁ := by
      ext m; rcases m with _ | m
      · have h0 := (levelThree_H_qExpansion_coeff 0 (by decide)).2
        change (qExpansion 1 H).coeff 0 = _ at h0
        simpa [PowerSeries.coeff_mul, listSeq, mul_zero] using h0
      · simp [H₁, PowerSeries.coeff_succ_X_mul]
    have hrhs_q : qExpansion 1 rhs = PowerSeries.X ^ 4 * H₁ ^ 4 := by
      dsimp only [rhs]
      rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos hper, hH_fac, mul_pow]
    rw [hlhs_q, hrhs_q, PowerSeries.coeff_smul, coeff_X_pow_four_mul, coeff_X_pow_four_mul]
    split_ifs with h4
    · simp
    · have hm4 : i - 4 ≤ 4 := by omega
      let sΔ := listSeq [1, -24, 252, -1472, 4830]
      let sΔ3 := listSeq [1, 0, 0, -24, 0]
      let sH1 := listSeq [1, -6, 9, 4, 6]
      have hΔ3 : ∀ j ≤ 4, (shiftedDiscriminantPowerSeries.expand 3 (by decide)).coeff j =
          (sΔ3 j : ℂ) := fun j hj ↦ by
        rw [PowerSeries.coeff_expand]
        interval_cases j <;> simp [sΔ3, listSeq]
      have hH1_div : ∀ j ≤ 4, ((432⁻¹ : ℂ) • H₁).coeff j = (sH1 j : ℂ) := fun j hj ↦ by
        have h := (levelThree_H_qExpansion_coeff (j + 1) (by omega)).2
        rw [PowerSeries.coeff_smul, smul_eq_mul, show H₁.coeff j = (qExpansion 1 H).coeff (j + 1)
          from PowerSeries.coeff_mk _ _, h]
        have heq_l : listSeq [0, 1, -6, 9, 4, 6] (j + 1) = sH1 j := by interval_cases j <;> decide
        rw [heq_l]; ring
      have hH2 : ∀ j ≤ 4, (((432⁻¹ : ℂ) • H₁) ^ 2).coeff j = (seqMul sH1 sH1 j : ℂ) :=
        fun j hj ↦ by rw [pow_two]; exact coeff_mul_intSeq hH1_div hH1_div hj
      have hrhs_m : (H₁ ^ 4).coeff (i - 4) =
          (432 : ℂ) ^ 4 * (seqMul (seqMul sH1 sH1) (seqMul sH1 sH1) (i - 4) : ℂ) := by
        rw [show H₁ ^ 4 = (432 : ℂ) ^ 4 • ((432⁻¹ : ℂ) • H₁) ^ 4 by
            rw [smul_pow, smul_smul]; norm_num, PowerSeries.coeff_smul, smul_eq_mul,
          show ((432⁻¹ : ℂ) • H₁) ^ 4 = ((432⁻¹ : ℂ) • H₁) ^ 2 * ((432⁻¹ : ℂ) • H₁) ^ 2 by ring,
          coeff_mul_intSeq hH2 hH2 hm4]
      rw [coeff_mul_intSeq shiftedDiscriminant_coeff_le_four hΔ3 hm4, hrhs_m, smul_eq_mul]
      have heq_int : seqMul sΔ sΔ3 (i - 4) =
          seqMul (seqMul sH1 sH1) (seqMul sH1 sH1) (i - 4) := by
        have hm' : i - 4 = 0 ∨ i - 4 = 1 ∨ i - 4 = 2 ∨ i - 4 = 3 ∨ i - 4 = 4 := by omega
        rcases hm' with hm | hm | hm | hm | hm <;> rw [hm] <;> decide
      rw [heq_int]
  have hpt := congrFun (congrArg DFunLike.coe heq) τ; dsimp only [lhs, rhs] at hpt
  rw [smul_apply, mcast_mul_apply, coe_restrict, TauCeti.ModularForm.levelRaise_apply, smul_eq_mul,
    mcast_pow_apply] at hpt
  have hHτ : H τ = 2 * E₆ τ - 9 * levelThreeE2Form τ ^ 3 + 7 * levelThreeE2Form τ * E₄ τ := by
    dsimp only [H]; rw [add_apply, add_apply, smul_apply, coe_restrict, smul_apply, mcast_pow_apply,
      smul_apply, mcast_mul_apply, coe_restrict, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  rw [hHτ] at hpt; exact hpt

/-- `E₆` vanishes at `UpperHalfPlane.I`. -/
theorem E₆_I_eq_zero : E₆ UpperHalfPlane.I = 0 := TauCeti.ModularForm.E₆_I

private lemma qParam_one_I :
    Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ) = (Real.exp (-2 * Real.pi) : ℂ) := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, UpperHalfPlane.coe_I]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * Complex.I = ((-2 * Real.pi : ℝ) : ℂ) by
    rw [mul_assoc, Complex.I_mul_I]; push_cast; ring, Complex.ofReal_exp]

private lemma hasSum_real_of_qExpansion_I {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (hper : (1 : ℝ) ∈ Γ.strictPeriods) (f : ModularForm Γ k) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, (qExpansion 1 f).coeff n = (c n : ℂ)) :
    (f UpperHalfPlane.I).im = 0 ∧
      HasSum (fun n : ℕ ↦ c n * Real.exp (-2 * Real.pi) ^ n) (f UpperHalfPlane.I).re := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hper⟩
  have hsum := ModularForm.hasSum_qExpansion f one_pos hper UpperHalfPlane.I
  have hsum' : HasSum (fun n : ℕ ↦ ((c n * Real.exp (-2 * Real.pi) ^ n : ℝ) : ℂ))
      (f UpperHalfPlane.I) := by
    refine hsum.congr_fun fun n ↦ ?_; rw [hc n, qParam_one_I]; push_cast; rfl
  refine ⟨?_, ?_⟩
  · have him := Complex.imCLM.hasSum hsum'
    simp only [Complex.imCLM_apply, Complex.ofReal_im] at him; exact him.unique hasSum_zero
  · simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hsum'

private lemma e4_I_hasSum :
    (E₄ UpperHalfPlane.I).im = 0 ∧
      HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 240 * (σ 3 n : ℝ)) *
        Real.exp (-2 * Real.pi) ^ n) (E₄ UpperHalfPlane.I).re := by
  refine hasSum_real_of_qExpansion_I one_mem_strictPeriods_SL E₄
    (fun n ↦ if n = 0 then 1 else 240 * (σ 3 n : ℝ)) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [E₄_q_coeff_zero]
  · simp [hn, TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn]

/-- The imaginary part of `E₄ UpperHalfPlane.I` vanishes. -/
theorem E₄_I_im : (E₄ UpperHalfPlane.I).im = 0 := e4_I_hasSum.1

/-- The real part of `E₄ UpperHalfPlane.I` is strictly positive. -/
theorem E₄_I_re_gt_zero : 0 < (E₄ UpperHalfPlane.I).re := by
  have htail := (hasSum_nat_add_iff' 1).mpr e4_I_hasSum.2
  simp only [Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one] at htail
  linarith [htail.nonneg fun _ ↦ by positivity]

private lemma three_mul_sigma_one_div_three_lt {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    3 * σ 1 (n / 3) < σ 1 n := by
  have hsub : (n / 3).divisors.image (3 * ·) ⊆ n.divisors := fun d hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩; rw [Nat.mem_divisors] at ha ⊢
    exact ⟨by simpa [Nat.mul_div_cancel' h3] using mul_dvd_mul_left 3 ha.1, hn.ne'⟩
  have hnot : 1 ∉ (n / 3).divisors.image (3 * ·) := by
    rw [Finset.mem_image]; rintro ⟨a, -, ha⟩; omega
  have hle := Finset.sum_le_sum_of_subset
    (Finset.insert_subset_iff.mpr ⟨Nat.one_mem_divisors.mpr hn.ne', hsub⟩) (f := fun x : ℕ ↦ x)
  rw [Finset.sum_insert hnot,
    Finset.sum_image (f := fun x : ℕ ↦ x) (fun _ _ _ _ hab ↦ by omega)] at hle
  have h3s : (∑ x ∈ (n / 3).divisors, 3 * x) = 3 * σ 1 (n / 3) := by
    rw [ArithmeticFunction.sigma_apply, ← Finset.mul_sum]; simp only [pow_one]
  have hsig : σ 1 n = ∑ d ∈ n.divisors, d := by
    rw [ArithmeticFunction.sigma_apply]; simp only [pow_one]
  omega

private lemma levelThreeE2Form_I_hasSum :
    (levelThreeE2Form UpperHalfPlane.I).im = 0 ∧
      HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else
          12 * ((σ 1 n : ℝ) - if 3 ∣ n then 3 * (σ 1 (n / 3) : ℝ) else 0)) *
        Real.exp (-2 * Real.pi) ^ n) (levelThreeE2Form UpperHalfPlane.I).re := by
  refine hasSum_real_of_qExpansion_I (TauCeti.one_mem_strictPeriods_Gamma0_map 3)
    levelThreeE2Form (fun n ↦ if n = 0 then 1 else
      12 * ((σ 1 n : ℝ) - if 3 ∣ n then 3 * (σ 1 (n / 3) : ℝ) else 0)) fun n ↦ ?_
  rw [qExpansion_coeff_levelThreeE2Form]; split_ifs <;> simp

/-- The imaginary part of `levelThreeE2Form UpperHalfPlane.I` vanishes. -/
theorem levelThreeE2Form_I_im : (levelThreeE2Form UpperHalfPlane.I).im = 0 :=
  levelThreeE2Form_I_hasSum.1

private lemma one_le_levelThreeE2Form_I_re : 1 ≤ (levelThreeE2Form UpperHalfPlane.I).re := by
  have htail := (hasSum_nat_add_iff' 1).mpr levelThreeE2Form_I_hasSum.2
  simp only [Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one] at htail
  have hnn : 0 ≤ (levelThreeE2Form UpperHalfPlane.I).re - 1 := by
    refine htail.nonneg fun n ↦ mul_nonneg ?_ (pow_nonneg (Real.exp_pos _).le _)
    rw [ite_eq_right (Nat.succ_ne_zero n)]; refine mul_nonneg (by norm_num) ?_
    split_ifs with h3
    · have hle : (3 * σ 1 ((n + 1) / 3) : ℝ) ≤ (σ 1 (n + 1) : ℝ) :=
        by exact_mod_cast (three_mul_sigma_one_div_three_lt (Nat.succ_pos n) h3).le
      linarith
    · simp
  linarith

/-- The real part of `levelThreeE2Form UpperHalfPlane.I` is strictly positive. -/
theorem levelThreeE2Form_I_re_pos : 0 < (levelThreeE2Form UpperHalfPlane.I).re :=
  lt_of_lt_of_le one_pos one_le_levelThreeE2Form_I_re

private lemma nat_pow_four_le_twenty_one_mul_two_pow (n : ℕ) : n ^ 4 ≤ 21 * 2 ^ n := by
  rcases lt_or_ge n 6 with hn | hn
  · interval_cases n <;> norm_num
  · induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have hadd : (d + 6 + 1) ^ 4 + (d ^ 4 + 20 * d ^ 3 + 138 * d ^ 2 + 356 * d + 191) =
          2 * (d + 6) ^ 4 := by ring
      have hstep : (d + 6 + 1) ^ 4 ≤ 2 * (d + 6) ^ 4 := by omega
      calc (d + 6 + 1) ^ 4 ≤ 2 * (d + 6) ^ 4 := hstep
        _ ≤ 2 * (21 * 2 ^ (d + 6)) := Nat.mul_le_mul_left 2 ih
        _ = 21 * 2 ^ (d + 6 + 1) := by ring

private lemma sigma_three_le_pow_four {n : ℕ} (hn : 0 < n) : σ 3 n ≤ n ^ 4 := by
  rw [ArithmeticFunction.sigma_apply]
  have hsum : (∑ d ∈ n.divisors, d ^ 3) ≤ ∑ _d ∈ n.divisors, n ^ 3 :=
    Finset.sum_le_sum fun d hd ↦ Nat.pow_le_pow_left (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) 3
  rw [Finset.sum_const, smul_eq_mul] at hsum
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦ Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1⟩
  have hcard : n.divisors.card ≤ n := by
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
  calc (∑ d ∈ n.divisors, d ^ 3) ≤ n.divisors.card * n ^ 3 := hsum
    _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hcard
    _ = n ^ 4 := by ring

private lemma E₄_I_re_lt : (E₄ UpperHalfPlane.I).re < 9 / 4 := by
  have htail := (hasSum_nat_add_iff' 2).mpr e4_I_hasSum.2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte, pow_zero,
    mul_one, one_ne_zero, pow_one, ArithmeticFunction.sigma_one, Nat.cast_one] at htail
  set q : ℝ := Real.exp (-2 * Real.pi)
  have hexp6 : (387 : ℝ) < Real.exp 6 := by
    rw [show Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 by rw [← Real.exp_natCast_mul]; norm_num]
    have h2 : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    linarith [show (387 : ℝ) < (2.7 : ℝ) ^ 6 by norm_num]
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 / 387 := by
    rw [show q = (Real.exp (2 * Real.pi))⁻¹ by
        rw [show q = Real.exp (-(2 * Real.pi)) by dsimp only [q]; ring_nf, Real.exp_neg], one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (hexp6.trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three])))
  have hgeom : HasSum (fun n : ℕ ↦ 5040 * (2 * q) ^ 2 * (2 * q) ^ n)
      (5040 * (2 * q) ^ 2 * (1 - 2 * q)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hbound : ∀ n : ℕ, (if n + 2 = 0 then (1 : ℝ) else 240 * (σ 3 (n + 2) : ℝ)) * q ^ (n + 2) ≤
      5040 * (2 * q) ^ 2 * (2 * q) ^ n := fun n ↦ by
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    have hs : (σ 3 (n + 2) : ℝ) ≤ 21 * (2 : ℝ) ^ (n + 2) := by
      exact_mod_cast (sigma_three_le_pow_four (Nat.succ_pos _)).trans
        (nat_pow_four_le_twenty_one_mul_two_pow (n + 2))
    calc 240 * (σ 3 (n + 2) : ℝ) * q ^ (n + 2) ≤ 240 * (21 * (2 : ℝ) ^ (n + 2)) * q ^ (n + 2) := by
          gcongr
      _ = 5040 * (2 * q) ^ 2 * (2 * q) ^ n := by rw [mul_pow, mul_pow, pow_add]; ring
  have htail_le := hasSum_le hbound htail hgeom
  have hterm2 : 5040 * (2 * q) ^ 2 * (1 - 2 * q)⁻¹ ≤ 1 / 4 := by
    have hnum : 5040 * (2 * q) ^ 2 ≤ 5040 * (1 / 150 : ℝ) ^ 2 := by
      have : 2 * q ≤ 1 / 150 := by linarith
      gcongr
    have h1m : 0 < 1 - 2 * q := by linarith
    have hinv : (1 - 2 * q)⁻¹ ≤ (149 / 150 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith [mul_le_mul hnum hinv (inv_nonneg.mpr h1m.le) (by positivity),
      show 5040 * (1 / 150 : ℝ) ^ 2 * (149 / 150 : ℝ)⁻¹ < 1 / 4 by norm_num]
  linarith

private lemma I_real_coords :
    levelThreeE2Form UpperHalfPlane.I = ((levelThreeE2Form UpperHalfPlane.I).re : ℂ) ∧
      E₄ UpperHalfPlane.I = ((E₄ UpperHalfPlane.I).re : ℂ) :=
  ⟨Complex.ext rfl levelThreeE2Form_I_im, Complex.ext rfl E₄_I_im⟩

/-- Exact algebraic relation at `τ = I`:
`(levelThreeE2Form I).re ^ 2 / (E₄ I).re = (3 + 2 * Real.sqrt 3) / 9`. -/
theorem levelThreeE2Form_I_sq_div_E₄_I :
    (levelThreeE2Form UpperHalfPlane.I).re ^ 2 / (E₄ UpperHalfPlane.I).re =
      (3 + 2 * Real.sqrt 3) / 9 := by
  set x : ℝ := (levelThreeE2Form UpperHalfPlane.I).re
  set y : ℝ := (E₄ UpperHalfPlane.I).re
  have hy_pos : 0 < y := E₄_I_re_gt_zero
  have hx_coe : levelThreeE2Form UpperHalfPlane.I = (x : ℂ) := I_real_coords.1
  have hy_coe : E₄ UpperHalfPlane.I = (y : ℂ) := I_real_coords.2
  have h1 := E₄_add_nine_mul_E₄_three_mul UpperHalfPlane.I
  have h2 := twentyseven_mul_E₆_three_mul UpperHalfPlane.I
  have h3 := discriminant_mul_discriminant_three_mul_eq UpperHalfPlane.I
  rw [hx_coe, hy_coe] at h1
  rw [hx_coe, hy_coe, E₆_I_eq_zero] at h2 h3
  have hy₃ : E₄ (TauCeti.scaleGL 3 • UpperHalfPlane.I) = (10 * (x : ℂ) ^ 2 - (y : ℂ)) / 9 := by
    linear_combination h1 / 9
  have hz₃ : E₆ (TauCeti.scaleGL 3 • UpperHalfPlane.I) =
      (35 * (x : ℂ) ^ 3 - 7 * (x : ℂ) * (y : ℂ)) / 27 := by linear_combination h2 / 27
  have hΔI : discriminant UpperHalfPlane.I = ((y : ℂ) ^ 3) / 1728 := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, hy_coe, E₆_I_eq_zero]; ring
  rw [hΔI, discriminant_eq_E₄_cube_sub_E₆_sq (TauCeti.scaleGL 3 • UpperHalfPlane.I), hy₃, hz₃]
    at h3
  set uC : ℂ := 9 * ((x : ℂ) ^ 2 / (y : ℂ))
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hx2 : (x : ℂ) ^ 2 = (uC / 9) * (y : ℂ) := by dsimp [uC]; field_simp [hyC]
  have h3' : 16 * (-225 * uC ^ 3 + 1710 * uC ^ 2 - 1539 * uC - 729) =
      9 * uC ^ 2 * (uC - 7) ^ 4 := by
    have hdiv := congrArg (· * (729 / (y : ℂ) ^ 6)) h3
    rw [show 2 * (0 : ℂ) - 9 * (x : ℂ) ^ 3 + 7 * (x : ℂ) * (y : ℂ) =
        (x : ℂ) * (7 * (y : ℂ) - 9 * (x : ℂ) ^ 2) by ring,
      show ((x : ℂ) * (7 * (y : ℂ) - 9 * (x : ℂ) ^ 2)) ^ 4 =
        ((x : ℂ) ^ 2) ^ 2 * (7 * (y : ℂ) - 9 * (x : ℂ) ^ 2) ^ 4 by ring,
      show ((35 * (x : ℂ) ^ 3 - 7 * (x : ℂ) * (y : ℂ)) / 27) ^ 2 =
        (x : ℂ) ^ 2 * (35 * (x : ℂ) ^ 2 - 7 * (y : ℂ)) ^ 2 / 729 by ring, hx2] at hdiv
    field_simp [hyC] at hdiv ⊢; linear_combination (16 / (432 ^ 4 * 729 : ℂ)) * hdiv
  have hpolyC : (uC ^ 2 - 6 * uC - 3) * (uC ^ 4 - 22 * uC ^ 3 + 165 * uC ^ 2 - 48 * uC - 432) =
      0 := by linear_combination -h3' / 9
  dsimp only [uC] at hpolyC
  have hpolyR : ((9 * (x ^ 2 / y)) ^ 2 - 6 * (9 * (x ^ 2 / y)) - 3) *
      ((9 * (x ^ 2 / y)) ^ 4 - 22 * (9 * (x ^ 2 / y)) ^ 3 +
        165 * (9 * (x ^ 2 / y)) ^ 2 - 48 * (9 * (x ^ 2 / y)) - 432) = 0 := by exact_mod_cast hpolyC
  set u : ℝ := 9 * (x ^ 2 / y)
  have hu_gt : 4 < u := by
    have hxsq : 1 ≤ x ^ 2 := by nlinarith [one_le_levelThreeE2Form_I_re]
    rw [show u = 9 * x ^ 2 / y by ring, lt_div_iff₀ hy_pos]; nlinarith [E₄_I_re_lt]
  have hQ_pos : 0 < u ^ 4 - 22 * u ^ 3 + 165 * u ^ 2 - 48 * u - 432 := by
    have h4 : 0 < 44 * u ^ 2 - 48 * u - 432 := by nlinarith
    rw [show u ^ 4 - 22 * u ^ 3 + 165 * u ^ 2 - 48 * u - 432 =
      u ^ 2 * (u - 11) ^ 2 + (44 * u ^ 2 - 48 * u - 432) by ring]; positivity
  have hquad : u ^ 2 - 6 * u - 3 = 0 := (mul_eq_zero.mp hpolyR).resolve_right hQ_pos.ne'
  have hu3 : u - 3 = Real.sqrt 12 := by
    rw [← show (u - 3) ^ 2 = 12 by linear_combination hquad, Real.sqrt_sq (by linarith)]
  rw [show Real.sqrt 12 = 2 * Real.sqrt 3 by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]] at hu3
  have hu_val : u = 3 + 2 * Real.sqrt 3 := by linarith
  dsimp only [u] at hu_val; linarith

/-- Value of `E₄ (3i)` in terms of `E₄ i`. -/
theorem E₄_three_mul_I :
    E₄ (TauCeti.scaleGL 3 • UpperHalfPlane.I) =
      (((21 + 20 * Real.sqrt 3) / 81 : ℝ) : ℂ) * E₄ UpperHalfPlane.I := by
  set x : ℝ := (levelThreeE2Form UpperHalfPlane.I).re
  set y : ℝ := (E₄ UpperHalfPlane.I).re
  have hratC : (x : ℂ) ^ 2 = (((3 + 2 * Real.sqrt 3) / 9 : ℝ) : ℂ) * (y : ℂ) := by
    exact_mod_cast (div_eq_iff E₄_I_re_gt_zero.ne').mp levelThreeE2Form_I_sq_div_E₄_I
  have h1 := E₄_add_nine_mul_E₄_three_mul UpperHalfPlane.I
  rw [I_real_coords.1, I_real_coords.2, hratC] at h1
  have hc : (((21 + 20 * Real.sqrt 3) / 81 : ℝ) : ℂ) =
      (10 * (((3 + 2 * Real.sqrt 3) / 9 : ℝ) : ℂ) - 1) / 9 := by push_cast; ring
  rw [I_real_coords.2, hc]; linear_combination h1 / 9

/-- Value of `E₆ (3i)` in terms of `E₄ i`. -/
theorem E₆_three_mul_I :
    E₆ (TauCeti.scaleGL 3 • UpperHalfPlane.I) =
      (((14 * (3 + 5 * Real.sqrt 3) * Real.sqrt (3 + 2 * Real.sqrt 3) / 729 : ℝ) *
        Real.sqrt (E₄ UpperHalfPlane.I).re : ℝ) : ℂ) * E₄ UpperHalfPlane.I := by
  set x : ℝ := (levelThreeE2Form UpperHalfPlane.I).re
  set y : ℝ := (E₄ UpperHalfPlane.I).re
  have hrat : x ^ 2 = (3 + 2 * Real.sqrt 3) / 9 * y :=
    (div_eq_iff E₄_I_re_gt_zero.ne').mp levelThreeE2Form_I_sq_div_E₄_I
  have hx_val : x = Real.sqrt (3 + 2 * Real.sqrt 3) * Real.sqrt y / 3 := by
    refine (sq_eq_sq₀ levelThreeE2Form_I_re_pos.le (by positivity)).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt E₄_I_re_gt_zero.le, hrat]; ring
  have h2 := twentyseven_mul_E₆_three_mul UpperHalfPlane.I
  rw [I_real_coords.1, I_real_coords.2, E₆_I_eq_zero, neg_zero, zero_add] at h2
  have hvalC : (35 * (x : ℂ) ^ 3 - 7 * (x : ℂ) * (y : ℂ)) / 27 =
      (((14 * (3 + 5 * Real.sqrt 3) * Real.sqrt (3 + 2 * Real.sqrt 3) / 729 : ℝ) *
        Real.sqrt y : ℝ) : ℂ) * (y : ℂ) := by
    exact_mod_cast (show (35 * x ^ 3 - 7 * x * y) / 27 =
        (14 * (3 + 5 * Real.sqrt 3) * Real.sqrt (3 + 2 * Real.sqrt 3) / 729 * Real.sqrt y) * y by
      rw [show 35 * x ^ 3 - 7 * x * y = 7 * x * (5 * x ^ 2 - y) by ring, hrat, hx_val]; ring)
  rw [I_real_coords.2]; linear_combination h2 / 27 + hvalC

/-- Value of `discriminant (3i)` in terms of `E₄ i`. -/
theorem discriminant_three_mul_I :
    discriminant (TauCeti.scaleGL 3 • UpperHalfPlane.I) =
      (((7 - 4 * Real.sqrt 3) / 34012224 : ℝ) : ℂ) * E₄ UpperHalfPlane.I ^ 3 := by
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, E₄_three_mul_I, E₆_three_mul_I, I_real_coords.2]
  set y : ℝ := (E₄ UpperHalfPlane.I).re
  have hR : (((21 + 20 * Real.sqrt 3) / 81 * y) ^ 3 -
      ((14 * (3 + 5 * Real.sqrt 3) * Real.sqrt (3 + 2 * Real.sqrt 3) / 729 *
        Real.sqrt y) * y) ^ 2) / 1728 = (7 - 4 * Real.sqrt 3) / 34012224 * y ^ 3 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt (3 + 2 * Real.sqrt 3) ^ 2 = 3 + 2 * Real.sqrt 3 :=
      Real.sq_sqrt (by positivity)
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt E₄_I_re_gt_zero.le
    calc (((21 + 20 * Real.sqrt 3) / 81 * y) ^ 3 -
            ((14 * (3 + 5 * Real.sqrt 3) * Real.sqrt (3 + 2 * Real.sqrt 3) / 729 *
              Real.sqrt y) * y) ^ 2) / 1728
        = ((21 + 20 * Real.sqrt 3) ^ 3 * y ^ 3 - 196 * (3 + 5 * Real.sqrt 3) ^ 2 *
            Real.sqrt (3 + 2 * Real.sqrt 3) ^ 2 * Real.sqrt y ^ 2 * y ^ 2) / (531441 * 1728) := by
          ring
      _ = ((9261 + 26460 * Real.sqrt 3 + 25200 * Real.sqrt 3 ^ 2 +
              8000 * Real.sqrt 3 ^ 2 * Real.sqrt 3) * y ^ 3 -
            196 * (9 + 30 * Real.sqrt 3 + 25 * Real.sqrt 3 ^ 2) * (3 + 2 * Real.sqrt 3) *
              y ^ 3) / (531441 * 1728) := by rw [hsq2, hsqy]; ring
      _ = ((84861 + 50460 * Real.sqrt 3) * y ^ 3 - (84672 + 50568 * Real.sqrt 3) * y ^ 3) /
            (531441 * 1728) := by rw [hsq3]; ring_nf; rw [hsq3]; ring
      _ = (7 - 4 * Real.sqrt 3) / 34012224 * y ^ 3 := by ring
  exact_mod_cast hR

/-! ### 6. Rational-Coefficient Level-One Eisenstein Polynomial Lift -/

private lemma evalE₄E₆_C (c : ℂ) :
    evalE₄E₆ (MvPolynomial.C c) = algebraMap ℂ (DirectSum ℤ (ModularForm 𝒮ℒ)) c :=
  evalE₄E₆.commutes c

private lemma isWeightedHomogeneous_X_pow_mul {R : Type*} [CommSemiring R] (a b : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ)
      (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b : MvPolynomial (Fin 2) R)
      (4 * a + 6 * b) := by
  convert ((MvPolynomial.isWeightedHomogeneous_X R (![4, 6] : Fin 2 → ℕ) 0).pow a).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (![4, 6] : Fin 2 → ℕ) 1).pow b) using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring

private lemma evalE₄E₆_X_pow_mul_eq_of {a b k : ℕ} (hab : 4 * a + 6 * b = k) :
    evalE₄E₆ ((MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b :
        MvPolynomial (Fin 2) ℚ).map (algebraMap ℚ ℂ)) =
      DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ)
        (ModularForm.mcast (by omega) ((E₄.pow a).mul (E₆.pow b))) := by
  rw [map_mul, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X, map_mul, map_pow, map_pow,
    evalE₄E₆_X_zero, evalE₄E₆_X_one, ModularForm.directSum_of_pow, ModularForm.directSum_of_pow,
    DirectSum.of_mul_of]
  refine DirectSum.of_eq_of_gradedMonoid_eq
    (ModularForm.gradedMonoid_eq_of_cast (show ((a : ℤ) * 4 + (b : ℤ) * 6 : ℤ) = k by omega) ?_)
  ext τ; rfl

private lemma evalE₄E₆_C_mul_X_pow_mul {a b k : ℕ} (hab : 4 * a + 6 * b = k) (c : ℚ) :
    evalE₄E₆ ((MvPolynomial.C c *
        (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b) :
          MvPolynomial (Fin 2) ℚ).map (algebraMap ℚ ℂ)) =
      DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ)
        (algebraMap ℚ ℂ c • ModularForm.mcast (by omega) ((E₄.pow a).mul (E₆.pow b))) := by
  rw [map_mul, MvPolynomial.map_C, map_mul, evalE₄E₆_C, evalE₄E₆_X_pow_mul_eq_of hab,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, DirectSum.of_smul]

/-- Any level-one modular form of weight `k : ℕ` whose `q`-expansion has rational coefficients
is the image under `evalE₄E₆` of a weighted homogeneous polynomial in `MvPolynomial (Fin 2) ℚ`
of weight `k` for weights `(4, 6)`. -/
theorem exists_mvPolynomial_rat_of_qExpansion_mem_range (k : ℕ) (f : ModularForm 𝒮ℒ k)
    (hf : qExpansion 1 f ∈ (PowerSeries.map (algebraMap ℚ ℂ)).range) :
    ∃ P : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) P k ∧
      evalE₄E₆ (P.map (algebraMap ℚ ℂ)) = DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) f := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  by_cases hodd : Odd k
  · exact ⟨0, MvPolynomial.isWeightedHomogeneous_zero ℚ _ k,
      by simp [levelOne_odd_weight_eq_zero hodd.natCast f]⟩
  obtain rfl | h2 := eq_or_ne k 2
  · exact ⟨0, MvPolynomial.isWeightedHomogeneous_zero ℚ _ 2,
      by simp [rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f]⟩
  obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
  let a : ℕ := (m + m) / 4 - (m + m) % 4 / 2
  let b : ℕ := (m + m) % 4 / 2
  have hab : 4 * a + 6 * b = m + m := by omega
  let mon : ModularForm 𝒮ℒ ((m + m : ℕ) : ℤ) :=
    ModularForm.mcast (by push_cast; omega) ((E₄.pow a).mul (E₆.pow b))
  have hmon_q : qExpansion 1 mon = qExpansion 1 E₄ ^ a * qExpansion 1 E₆ ^ b := by
    dsimp only [mon]
    rw [ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL (E₄.pow a) (E₆.pow b),
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hmon0 : (qExpansion 1 mon).coeff 0 = 1 := by
    rw [hmon_q, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_pow, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, E₄_q_coeff_zero, E₆_q_coeff_zero,
      one_pow, one_pow, one_mul]
  have hmon_mem : qExpansion 1 mon ∈ (PowerSeries.map (algebraMap ℚ ℂ)).range := by
    rw [hmon_q]
    exact mul_mem
      (pow_mem (TauCeti.ModularForm.qExpansion_E_mem_range_map (algebraMap ℚ ℂ) (by decide : 3 ≤ 4))
        a)
      (pow_mem (TauCeti.ModularForm.qExpansion_E_mem_range_map (algebraMap ℚ ℂ) (by decide : 3 ≤ 6))
        b)
  obtain ⟨F, hF⟩ := RingHom.mem_range.mp hf
  let c₀ : ℚ := F.coeff 0
  have hc₀ : algebraMap ℚ ℂ c₀ = (qExpansion 1 f).coeff 0 := by rw [← hF, PowerSeries.coeff_map]
  let g : ModularForm 𝒮ℒ ((m + m : ℕ) : ℤ) := f - (qExpansion 1 f).coeff 0 • mon
  have hg0 : (qExpansion 1 g).coeff 0 = 0 := by
    dsimp only [g]
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_sub,
      PowerSeries.coeff_smul, hmon0, smul_eq_mul, mul_one, sub_self]
  have hg_mem : qExpansion 1 g ∈ (PowerSeries.map (algebraMap ℚ ℂ)).range := by
    dsimp only [g]
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.smul_eq_C_mul, ← hc₀, ← PowerSeries.map_C]
    exact sub_mem hf (mul_mem (RingHom.mem_range_self _ _) hmon_mem)
  rcases lt_or_ge (m + m) 12 with h12 | h12
  · have hgC : toCuspForm g hg0 = 0 :=
      rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega)) _
    have hf_eq : f = algebraMap ℚ ℂ c₀ • mon := by
      have hg0' : g = 0 := by ext τ; simpa using congrFun (congrArg DFunLike.coe hgC) τ
      rw [hc₀]; exact sub_eq_zero.mp hg0'
    refine ⟨MvPolynomial.C c₀ * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b),
      (hab ▸ isWeightedHomogeneous_X_pow_mul a b).C_mul c₀, ?_⟩
    rw [evalE₄E₆_C_mul_X_pow_mul hab c₀, ← hf_eq]
  · have hk_eq : ((m + m : ℕ) : ℤ) - 12 = ((m + m - 12 : ℕ) : ℤ) := by omega
    let h : ModularForm 𝒮ℒ ((m + m - 12 : ℕ) : ℤ) :=
      ModularForm.mcast hk_eq (CuspForm.discriminantEquiv (toCuspForm g hg0))
    have hΔg : qExpansion 1 discriminant * qExpansion 1 h = qExpansion 1 g := by
      dsimp only [h]
      rw [ModularForm.qExpansion_mcast, ← qExpansion_eq_qExpansion_discriminant_mul g hg0]
    have hh_mem : qExpansion 1 h ∈ (PowerSeries.map (algebraMap ℚ ℂ)).range := by
      rw [PowerSeries.mem_map_range] at hg_mem ⊢
      refine PowerSeries.coeff_mem_of_coeff_mul_mem (m := 1) (D := qExpansion 1 discriminant)
        (fun i hi ↦ by
          rw [Nat.lt_one_iff.mp hi, TauCeti.ModularForm.discriminant_qExpansion_coeff_zero])
        discriminant_qExpansion_coeff_one (fun i ↦ ?_) (by simpa [mul_comm] using hΔg.symm ▸ hg_mem)
      simpa using TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_mem (N := 1)
        (R := (algebraMap ℚ ℂ).range) i
    obtain ⟨P₀, hP₀_wh, hP₀_eval⟩ := ih (m + m - 12) (by omega) h hh_mem
    let Drat : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.C (1 / 1728 : ℚ) * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2)
    have hDrat_wh : MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) Drat 12 :=
      .C_mul (.sub (by simpa using isWeightedHomogeneous_X_pow_mul (R := ℚ) 3 0)
        (by simpa using isWeightedHomogeneous_X_pow_mul (R := ℚ) 0 2)) _
    have hDrat_eval : evalE₄E₆ (Drat.map (algebraMap ℚ ℂ)) =
        DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant := by
      simp only [Drat, map_mul, MvPolynomial.map_C, map_sub, map_pow, MvPolynomial.map_X,
        evalE₄E₆_C, evalE₄E₆_X_zero, evalE₄E₆_X_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, discriminant_eq_E₄_cube_sub_E₆_sq_graded]; norm_num
    refine ⟨MvPolynomial.C c₀ * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) + Drat * P₀,
      ((hab ▸ isWeightedHomogeneous_X_pow_mul a b).C_mul c₀).add
        (by simpa [show 12 + (m + m - 12) = m + m by omega] using hDrat_wh.mul hP₀_wh), ?_⟩
    rw [map_add, map_add, evalE₄E₆_C_mul_X_pow_mul hab c₀, map_mul, map_mul, hDrat_eval, hP₀_eval]
    have hcusp : DirectSum.of (ModularForm 𝒮ℒ) ((m + m : ℕ) : ℤ) g =
        DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant *
          DirectSum.of (ModularForm 𝒮ℒ) ((m + m - 12 : ℕ) : ℤ) h := by
      have hg_to : DirectSum.of (ModularForm 𝒮ℒ) ((m + m : ℕ) : ℤ) g =
          DirectSum.of (ModularForm 𝒮ℒ) ((m + m : ℕ) : ℤ)
            (CuspForm.toModularFormₗ (toCuspForm g hg0)) := rfl
      rw [hg_to, CuspForm.toModularFormₗ_eq_coe, cuspForm_eq_discriminant_mul]
      congr 1; exact DirectSum.of_eq_of_gradedMonoid_eq
        (ModularForm.gradedMonoid_eq_of_cast hk_eq (by ext τ; rfl))
    rw [← hcusp, ← map_add]; congr 1; ext τ; simp [g, hc₀, mon]

end ModularForm

end
