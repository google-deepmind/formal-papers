module

public import PaperLib.NumberTheory.ModularForms.EtaPartition
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke

import PaperLib.NumberTheory.ModularForms.BolIdentity
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere

/-!
# Weight-$4$ Faber Basis, Bol--Hecke Relations, and the Harvey--Moore Identity

This module proves Zagier's formulation of the Harvey--Moore identity for the weight-$(-2)$ weakly
holomorphic modular form $f(\tau) = E_4(\tau) E_6(\tau) / \Delta(\tau) = \sum_{n=-1}^\infty
c(n) q^n$ (`ModularForm.e4MulE6DivDiscriminant` from
`PaperLib.NumberTheory.ModularForms.EtaPartition`). Using $S_4(\mathrm{SL}_2(\mathbb{Z})) = 0$,
we build the monic integral weight-$4$ Faber basis $F_n(\tau) = E_4(\tau) P_n(j(\tau)) \in
M_4^!(\mathrm{SL}_2(\mathbb{Z}))$, identify $F_1 = -D^3 f$ via Bol's identity, extend level-one
Hecke operators $T_n$ to Laurent $q$-expansions to obtain $T_n F_1 = n^3 F_n$ and Zagier's
divisor-sum formula, and establish both formal and analytic Zagier kernel and Harvey--Moore
identities (with exact polar term $q_1 / (q_2 - q_1)$).

## Main declarations

* `ModularForm.e4MulE6DivDiscriminant_mul_E₄`, `ModularForm.shiftedHarveyMooreSeries`: Ramanujan
  bridge $f E_4 = -D j$ and shifted series $q f(q)$ for `ModularForm.e4MulE6DivDiscriminant`.
* `ModularForm.eq_smul_E₄_of_weight_four_neg_coeff_zero`,
  `ModularForm.eq_zero_of_weight_four_nonpos_coeff_zero`: weight-$4$ principal-part uniqueness.
* `ModularForm.weightFourFaberPoly`, `ModularForm.weightFourFaber`,
  `ModularForm.eq_weightFourFaber_iff`: integral weight-$4$ Faber polynomials and basis $F_n$.
* `ModularForm.laurentQExpansion_iterate_normalizedDerivOfComplex_coeff`,
  `ModularForm.weightFourFaber_one_eq_neg_bol`: $D^r$ on Laurent $q$-expansions and $F_1 = -D^3 f$.
* `ModularForm.laurentQExpansion_heckeSlashLevelOne_coeff`,
  `ModularForm.heckeSlashLevelOne_weightFourFaber_one`,
  `ModularForm.laurentQExpansion_weightFourFaber_coeff_natCast`: $T_n$ on Laurent $q$-expansions,
  $T_n F_1 = n^3 F_n$, and Zagier's formula.
* `ModularForm.weightFourFaber_generating_series_mul`,
  `ModularForm.hasSum_weightFourFaber_eq_harveyMoore_kernel`, `ModularForm.harveyMoore_identity`,
  `ModularForm.harveyMoore_polar_sign_ne`: Zagier kernel and Harvey--Moore identities.
-/

public noncomputable section

open Filter Function Polynomial Topology UpperHalfPlane
open Derivative EisensteinSeries TauCeti.UpperHalfPlane
open scoped ArithmeticFunction.sigma LaurentSeries Manifold MatrixGroups ModularForm PowerSeries

namespace ModularForm

local notation "𝕢" => Function.Periodic.qParam
local notation "j" => TauCeti.ModularForm.j
local notation "lqExp" => TauCeti.UpperHalfPlane.laurentQExpansion 1
local notation "cf" => UpperHalfPlane.cuspFunction 1

/-! ### 1. The Weight-$(-2)$ Weakly Holomorphic Seed Form $E_4 E_6 / \Delta$ -/

private lemma periodic_of_SL_slash_eq {k : ℤ} {g : ℍ → ℂ} (hinv : ∀ γ : SL(2, ℤ), g ∣[k] γ = g) :
    Function.Periodic (g ∘ ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    have hT := congrFun (hinv ModularGroup.T) τ
    rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul] at hT
    simpa [show denom ModularGroup.T τ = 1 by simp [denom, ModularGroup.coe_T]] using hT

private lemma meromorphicAt_of_analyticAt_qParam_pow_mul {k : ℕ} {g : ℍ → ℂ}
    (hk : AnalyticAt ℂ (cf fun τ : ℍ ↦ 𝕢 1 τ ^ k * g τ) 0) : MeromorphicAt (cf g) 0 := by
  refine ((analyticAt_id.pow k).meromorphicAt.inv.mul hk.meromorphicAt).congr (EventuallyEq.symm ?_)
  filter_upwards [cuspFunction_qParam_pow_mul_eventuallyEq one_pos k g, self_mem_nhdsWithin]
    with q h1 hq; simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, id_eq]
  rw [h1, inv_mul_cancel_left₀ (pow_ne_zero k hq)]

private lemma analyticAt_cuspFunction_smul {g : ℍ → ℂ} (c : ℂ) (hg : AnalyticAt ℂ (cf g) 0) :
    AnalyticAt ℂ (cf (c • g)) 0 :=
  (hg.const_smul (c := c)).congr (cuspFunction_eventuallyEq_nhds_of_continuousAt
    (cuspFunction_map_eventuallyEq (c • ·) g) (hg.const_smul (c := c)).continuousAt).symm

private lemma analyticAt_cuspFunction_sub {f g : ℍ → ℂ} (hf : AnalyticAt ℂ (cf f) 0)
    (hg : AnalyticAt ℂ (cf g) 0) : AnalyticAt ℂ (cf (f - g)) 0 :=
  (hf.sub hg).congr (cuspFunction_eventuallyEq_nhds_of_continuousAt
    (cuspFunction_map₂_eventuallyEq (· - ·) f g) (hf.sub hg).continuousAt).symm

private lemma meromorphicAt_cuspFunction_smul {g : ℍ → ℂ} (c : ℂ) (hg : MeromorphicAt (cf g) 0) :
    MeromorphicAt (cf (c • g)) 0 :=
  (show c • g = (fun _ ↦ c) * g by ext; simp) ▸
    meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const c) hg

private lemma periodic_qParam_pow (k : ℕ) :
    Function.Periodic ((fun τ : ℍ ↦ 𝕢 1 τ ^ k) ∘ ofComplex) 1 := fun z ↦ by
  have h1 := periodic_qParam_comp_ofComplex (h := 1) z
  simp only [Function.comp_apply, Complex.ofReal_one] at h1 ⊢; rw [h1]

private lemma isBoundedAtImInfty_of_analyticAt_cuspFunction {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (hgan : AnalyticAt ℂ (cf g) 0) :
    IsBoundedAtImInfty g :=
  ((hgan.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    fun τ ↦ eq_cuspFunction τ one_ne_zero hgper).isBigO_one ℝ

/-- Ramanujan bridge $f(\tau) E_4(\tau) = -D j(\tau)$ for $f = E_4 E_6 / \Delta$. -/
theorem e4MulE6DivDiscriminant_mul_E₄ (τ : ℍ) : e4MulE6DivDiscriminant τ * E₄ τ = -D j τ := by
  rw [e4MulE6DivDiscriminant_apply, normalizedDerivOfComplex_j]; ring

/-- `ModularForm.e4MulE6DivDiscriminant` is `1`-periodic on `ℂ` via `UpperHalfPlane.ofComplex`. -/
theorem periodic_e4MulE6DivDiscriminant :
    Function.Periodic (e4MulE6DivDiscriminant ∘ ofComplex) 1 :=
  periodic_of_SL_slash_eq e4MulE6DivDiscriminant_slash

private lemma tendsto_qParam_mul_e4MulE6DivDiscriminant_atImInfty :
    Tendsto (fun τ : ℍ ↦ 𝕢 1 τ * e4MulE6DivDiscriminant τ) atImInfty (𝓝 1) := by
  have h := ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).mul
    (EisensteinSeries.tendsto_E_atImInfty (k := 6))).div
      TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty one_ne_zero
  simp only [mul_one, div_one] at h
  refine h.congr fun τ ↦ ?_; simp only [Pi.div_apply, e4MulE6DivDiscriminant_apply]
  field_simp [Function.Periodic.qParam_ne_zero, ModularForm.discriminant_ne_zero]

private lemma analyticAt_cuspFunction_qParam_mul_e4MulE6DivDiscriminant :
    AnalyticAt ℂ (cf fun τ : ℍ ↦ 𝕢 1 τ * e4MulE6DivDiscriminant τ) 0 :=
  analyticAt_cuspFunction_zero one_pos
    ((periodic_qParam_comp_ofComplex (h := 1)).mul periodic_e4MulE6DivDiscriminant)
    ((Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul
      mdifferentiable_e4MulE6DivDiscriminant)
    (tendsto_qParam_mul_e4MulE6DivDiscriminant_atImInfty.isBigO_one ℝ)

private lemma laurentQExpansion_e4MulE6DivDiscriminant_eq :
    lqExp e4MulE6DivDiscriminant = HahnSeries.single (-1) 1 *
      (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * e4MulE6DivDiscriminant τ) : LaurentSeries ℂ) := by
  simpa only [Nat.cast_one, pow_one] using
    laurentQExpansion_eq_of_analyticAt_qParam_pow_mul one_pos (k := 1)
      (by simpa only [pow_one] using analyticAt_cuspFunction_qParam_mul_e4MulE6DivDiscriminant)

private lemma qExpansion_qParam_mul_e4MulE6DivDiscriminant_coeff (k : ℕ) :
    (qExpansion 1 fun τ : ℍ ↦ 𝕢 1 τ * e4MulE6DivDiscriminant τ).coeff k =
      (lqExp e4MulE6DivDiscriminant).coeff ((k : ℤ) - 1) := by
  rw [laurentQExpansion_e4MulE6DivDiscriminant_eq, HahnSeries.coeff_single_mul, one_mul,
    show ((k : ℤ) - 1) - -1 = (k : ℕ) by omega, LaurentSeries.coeff_coe_powerSeries]

/-- Every Laurent $q$-coefficient of `e4MulE6DivDiscriminant` below `-1` vanishes. -/
@[simp, grind =]
theorem laurentQExpansion_e4MulE6DivDiscriminant_coeff_of_lt {m : ℤ} (hm : m < -1) :
    (lqExp e4MulE6DivDiscriminant).coeff m = 0 := by
  rw [laurentQExpansion_e4MulE6DivDiscriminant_coeff, e4MulE6DivDeltaCoeff_of_lt_neg_one hm,
    Int.cast_zero]

/-- The polar $q^{-1}$-coefficient $c(-1)$ of `e4MulE6DivDiscriminant` equals `1`. -/
@[simp, grind =]
theorem laurentQExpansion_e4MulE6DivDiscriminant_coeff_neg_one :
    (lqExp e4MulE6DivDiscriminant).coeff (-1) = 1 := by
  rw [laurentQExpansion_e4MulE6DivDiscriminant_coeff, e4MulE6DivDeltaCoeff_neg_one, Int.cast_one]

/-- The constant Laurent $q$-coefficient $c(0)$ of `e4MulE6DivDiscriminant` equals `-240`. -/
@[simp, grind =]
theorem laurentQExpansion_e4MulE6DivDiscriminant_coeff_zero :
    (lqExp e4MulE6DivDiscriminant).coeff 0 = -240 := by
  rw [laurentQExpansion_e4MulE6DivDiscriminant_coeff, e4MulE6DivDeltaCoeff_zero]; norm_num

/-- The $q^1$-coefficient $c(1)$ of `e4MulE6DivDiscriminant` equals `-141444`. -/
theorem laurentQExpansion_e4MulE6DivDiscriminant_coeff_one :
    (lqExp e4MulE6DivDiscriminant).coeff 1 = -141444 := by
  rw [laurentQExpansion_e4MulE6DivDiscriminant_coeff, e4MulE6DivDeltaCoeff_one]; norm_num

/-- The shifted power series $\widetilde{f}(q) = \sum_{k=0}^\infty c(k - 1)\,q^k = q\,f(q)$. -/
def shiftedHarveyMooreSeries : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ (lqExp e4MulE6DivDiscriminant).coeff ((k : ℤ) - 1)

/-- Defining formula for `ModularForm.shiftedHarveyMooreSeries`. -/
theorem shiftedHarveyMooreSeries_def :
    shiftedHarveyMooreSeries =
      PowerSeries.mk fun k ↦ (lqExp e4MulE6DivDiscriminant).coeff ((k : ℤ) - 1) := by
  rw [shiftedHarveyMooreSeries]

/-- Coefficient evaluation of `ModularForm.shiftedHarveyMooreSeries`. -/
@[simp, grind =]
theorem coeff_shiftedHarveyMooreSeries (k : ℕ) :
    shiftedHarveyMooreSeries.coeff k = (lqExp e4MulE6DivDiscriminant).coeff ((k : ℤ) - 1) := by
  rw [shiftedHarveyMooreSeries, PowerSeries.coeff_mk]

/-- The constant coefficient of `ModularForm.shiftedHarveyMooreSeries` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_shiftedHarveyMooreSeries :
    PowerSeries.constantCoeff shiftedHarveyMooreSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftedHarveyMooreSeries]; simp

/-- `ModularForm.shiftedHarveyMooreSeries` equals the `q`-expansion of `q * f`. -/
theorem shiftedHarveyMooreSeries_eq_qExpansion :
    shiftedHarveyMooreSeries = qExpansion 1 fun τ : ℍ ↦ 𝕢 1 τ * e4MulE6DivDiscriminant τ :=
  PowerSeries.ext fun k ↦ by
    rw [coeff_shiftedHarveyMooreSeries, qExpansion_qParam_mul_e4MulE6DivDiscriminant_coeff]

/-! ### 2. Weight-$4$ Weakly Holomorphic Uniqueness -/

/-- Any weight-$4$ weakly holomorphic modular form with zero negative coefficients is a multiple of
`E₄`. -/
theorem eq_smul_E₄_of_weight_four_neg_coeff_zero {g : ℍ → ℂ} (hg : MDiff g)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[(4 : ℤ)] γ = g) (hmer : MeromorphicAt (cuspFunction 1 g) 0)
    (hneg : ∀ m : ℤ, m < 0 → (lqExp g).coeff m = 0) : g = (lqExp g).coeff 0 • ⇑E₄ := by
  have han : AnalyticAt ℂ (cf g) 0 := by
    simpa only [pow_zero, one_mul] using
      analyticAt_cuspFunction_qParam_pow_mul hmer (k := 0) (by
        rw [Nat.cast_zero, neg_zero, ← orderTop_laurentQExpansion hmer,
          HahnSeries.le_orderTop_iff_forall]
        exact fun m hm ↦ hneg m (WithTop.coe_lt_coe.mp hm))
  let G : ModularForm 𝒮ℒ 4 :=
    { toFun := g, holo' := hg
      slash_action_eq' _ hγ := by obtain ⟨γ, rfl⟩ := hγ; exact hinv γ
      bdd_at_cusps' hc := by
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]; exact fun γ _ ↦ by
          rw [hinv γ]; exact isBoundedAtImInfty_of_analyticAt_cuspFunction
            (periodic_of_SL_slash_eq hinv) han }
  set c0 : ℂ := (qExpansion 1 G).coeff 0
  have hc0 : c0 = (lqExp g).coeff 0 := by
    change (qExpansion 1 g).coeff 0 = _
    rw [laurentQExpansion_of_analyticAt han, PowerSeries.coeff_coe]; simp
  have hC0 : ModularForm.toCuspForm (G - c0 • E₄) (by
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_sub,
        PowerSeries.coeff_smul, EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
        smul_eq_mul, mul_one, sub_self]) = 0 :=
    (rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))) _
  have hfun : ⇑G = ⇑(c0 • E₄) := congrArg DFunLike.coe <| sub_eq_zero.mp <| ModularForm.ext
    fun τ ↦ by simpa using congrArg (fun f : CuspForm 𝒮ℒ 4 ↦ f τ) hC0
  rwa [show ⇑G = g from rfl, FunLike.coe_smul, hc0] at hfun

/-- Any weight-$4$ weakly holomorphic modular form with zero nonpositive coefficients vanishes. -/
theorem eq_zero_of_weight_four_nonpos_coeff_zero {g : ℍ → ℂ} (hg : MDiff g)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[(4 : ℤ)] γ = g) (hmer : MeromorphicAt (cuspFunction 1 g) 0)
    (h0 : ∀ m : ℤ, m ≤ 0 → (lqExp g).coeff m = 0) : g = 0 := by
  rw [eq_smul_E₄_of_weight_four_neg_coeff_zero hg hinv hmer fun m hm ↦ h0 m hm.le, h0 0 le_rfl,
    zero_smul]

/-! ### 3. Weight-$4$ Faber Polynomials and Weakly Holomorphic Basis -/

/-- The $n$-th integral weight-$4$ Faber polynomial $P_n(X) \in \mathbb{Z}[X]$ characterized by
$E_4(\tau)\,P_n(j(\tau)) = q^{-n} + O(q)$ for $n \ge 1$ and $P_0(X) = 1$. -/
def weightFourFaberPoly : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => jFaberPoly (n + 1) -
      ∑ k ∈ (Finset.range (n + 1)).attach,
        C (240 * (σ 3 (n + 1 - k.val) : ℤ)) * weightFourFaberPoly k.val
termination_by n => n
decreasing_by have hk := Finset.mem_range.mp k.property; omega

/-- At $n = 0$, `weightFourFaberPoly 0` equals `1`. -/
@[simp, grind =]
theorem weightFourFaberPoly_zero : weightFourFaberPoly 0 = 1 := by rw [weightFourFaberPoly]

/-- Recursive formula for `ModularForm.weightFourFaberPoly` at `n + 1`. -/
theorem weightFourFaberPoly_succ (n : ℕ) :
    weightFourFaberPoly (n + 1) = jFaberPoly (n + 1) -
      ∑ k ∈ Finset.range (n + 1), C (240 * (σ 3 (n + 1 - k) : ℤ)) * weightFourFaberPoly k := by
  rw [weightFourFaberPoly, Finset.sum_attach (Finset.range (n + 1)) fun k ↦
    C (240 * (σ 3 (n + 1 - k) : ℤ)) * weightFourFaberPoly k]

/-- Closed form $P_1(X) = X - 984$ in $\mathbb{Z}[X]$. -/
@[simp, grind =]
theorem weightFourFaberPoly_one : weightFourFaberPoly 1 = X - 984 := by
  rw [weightFourFaberPoly_succ, Finset.range_one, Finset.sum_singleton, jFaberPoly_one,
    weightFourFaberPoly_zero, mul_one, Nat.sub_zero,
    show σ 3 1 = 1 by simp [ArithmeticFunction.sigma_apply]]
  change (X - 744 : ℤ[X]) - C (240 * (1 : ℤ)) = X - 984; simp only [mul_one, map_ofNat]; ring

/-- Closed form $P_2(X) = X^2 - 1728 X + 393768$ in $\mathbb{Z}[X]$. -/
theorem weightFourFaberPoly_two : weightFourFaberPoly 2 = X ^ 2 - 1728 * X + 393768 := by
  rw [weightFourFaberPoly_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    jFaberPoly_two, weightFourFaberPoly_zero, weightFourFaberPoly_one, mul_one]
  simp only [Nat.sub_zero, show 1 + 1 - 1 = 1 from rfl,
    show σ 3 1 = 1 by simp [ArithmeticFunction.sigma_apply],
    show σ 3 2 = 9 by norm_num [ArithmeticFunction.sigma_apply, Nat.prime_two.divisors]]
  change (X ^ 2 - 1488 * X + 159768 : ℤ[X]) -
    (C (240 * (9 : ℤ)) + C (240 * (1 : ℤ)) * (X - 984)) = _
  simp only [map_mul, map_ofNat, map_one]; ring

private lemma coeff_weightFourFaberPoly_aux (n : ℕ) :
    (weightFourFaberPoly n).coeff n = 1 ∧ ∀ i > n, (weightFourFaberPoly n).coeff i = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · exact ⟨by simp, fun i hi ↦ by rw [weightFourFaberPoly_zero, coeff_one, ite_eq_right hi.ne']⟩
    · have hsum {i : ℕ} (hi : n + 1 ≤ i) :
          (∑ k ∈ Finset.range (n + 1),
            C (240 * (σ 3 (n + 1 - k) : ℤ)) * weightFourFaberPoly k).coeff i = 0 := by
        rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk; rw [coeff_C_mul, (ih k this).2 i (by omega), mul_zero]
      exact ⟨by rw [weightFourFaberPoly_succ, coeff_sub, jFaberPoly_def, coeff_faberPoly_self,
          hsum le_rfl, sub_zero], fun i hi ↦ by
        rw [weightFourFaberPoly_succ, coeff_sub, jFaberPoly_def, coeff_faberPoly_of_lt _ hi,
          hsum hi.le, sub_zero]⟩

/-- Every `ModularForm.weightFourFaberPoly n` is monic in `ℤ[X]`. -/
theorem monic_weightFourFaberPoly (n : ℕ) : (weightFourFaberPoly n).Monic := by
  rw [Monic, leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦ (coeff_weightFourFaberPoly_aux n).2 _ hi)
    (by rw [(coeff_weightFourFaberPoly_aux n).1]; decide), (coeff_weightFourFaberPoly_aux n).1]

/-- `ModularForm.weightFourFaberPoly n` has `natDegree` equal to `n`. -/
@[simp, grind =]
theorem natDegree_weightFourFaberPoly (n : ℕ) : (weightFourFaberPoly n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦ (coeff_weightFourFaberPoly_aux n).2 _ hi)
    (by rw [(coeff_weightFourFaberPoly_aux n).1]; decide)

/-- The $n$-th canonical weight-$4$ weakly holomorphic modular form
$F_n(\tau) = E_4(\tau)\,P_n(j(\tau)) \in M_4^!(\mathrm{SL}_2(\mathbb{Z}))$. -/
def weightFourFaber (n : ℕ) (τ : ℍ) : ℂ := E₄ τ * aeval (j τ) (weightFourFaberPoly n)

/-- Function-level defining formula for `ModularForm.weightFourFaber`. -/
theorem weightFourFaber_def (n : ℕ) :
    weightFourFaber n = fun τ : ℍ ↦ E₄ τ * aeval (j τ) (weightFourFaberPoly n) := by
  ext τ; rw [weightFourFaber]

/-- Pointwise evaluation of `ModularForm.weightFourFaber`. -/
theorem weightFourFaber_apply (n : ℕ) (τ : ℍ) :
    weightFourFaber n τ = E₄ τ * aeval (j τ) (weightFourFaberPoly n) := by rw [weightFourFaber]

/-- At $n = 0$, `weightFourFaber 0` is the weight-$4$ Eisenstein series $E_4$. -/
@[simp, grind =]
theorem weightFourFaber_zero : weightFourFaber 0 = ⇑E₄ := by ext τ; simp [weightFourFaber_apply]

/-- Closed form $F_1(\tau) = E_4(\tau)(j(\tau) - 984)$. -/
theorem weightFourFaber_one_apply (τ : ℍ) : weightFourFaber 1 τ = E₄ τ * (j τ - 984) := by
  simp [weightFourFaber_apply, map_ofNat]

/-- Closed form $F_2(\tau) = E_4(\tau)(j(\tau)^2 - 1728\,j(\tau) + 393768)$. -/
theorem weightFourFaber_two_apply (τ : ℍ) :
    weightFourFaber 2 τ = E₄ τ * (j τ ^ 2 - 1728 * j τ + 393768) := by
  simp [weightFourFaber_apply, weightFourFaberPoly_two, map_ofNat]

/-- Every `weightFourFaber n` is holomorphic on `ℍ`. -/
theorem mdifferentiable_weightFourFaber (n : ℕ) : MDiff (weightFourFaber n) :=
  (ModularFormClass.holo E₄).mul (Polynomial.mdifferentiable_aeval_j (weightFourFaberPoly n))

private lemma E₄_mul_aeval_j_slash (P : ℤ[X]) (γ : SL(2, ℤ)) :
    (⇑E₄ * fun τ : ℍ ↦ aeval (j τ) P) ∣[(4 : ℤ)] γ = ⇑E₄ * fun τ : ℍ ↦ aeval (j τ) P := by
  have hE₄ : (⇑E₄ ∣[(4 : ℤ)] γ) = ⇑E₄ :=
    SlashInvariantForm.slash_action_eqn E₄ _ (⟨γ, rfl⟩ : _ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)))
  have hP : (fun τ : ℍ ↦ aeval (j τ) P) ∣[(0 : ℤ)] γ = fun τ : ℍ ↦ aeval (j τ) P := by
    ext τ; rw [ModularForm.SL_slash_apply, TauCeti.ModularForm.j_smul_SL2Z, neg_zero, zpow_zero,
      mul_one]
  simpa only [add_zero, hE₄, hP] using
    ModularForm.mul_slash_SL2 4 0 γ ⇑E₄ (fun τ : ℍ ↦ aeval (j τ) P)

/-- Every `weightFourFaber n` is slash-invariant of weight `4` under `SL(2, ℤ)`. -/
theorem weightFourFaber_slash (n : ℕ) (γ : SL(2, ℤ)) :
    weightFourFaber n ∣[(4 : ℤ)] γ = weightFourFaber n :=
  E₄_mul_aeval_j_slash (weightFourFaberPoly n) γ

/-- The cusp function of `weightFourFaber n` is meromorphic at `q = 0`. -/
theorem meromorphicAt_cuspFunction_weightFourFaber (n : ℕ) :
    MeromorphicAt (cuspFunction 1 (weightFourFaber n)) 0 :=
  meromorphicAt_cuspFunction_mul
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos
      one_mem_strictPeriods_SL).meromorphicAt
    (Polynomial.meromorphicAt_cuspFunction_aeval_j (weightFourFaberPoly n))

private lemma coeff_coe_powerSeries_mul_of_nonpos (P : PowerSeries ℂ) {L : LaurentSeries ℂ}
    {n : ℕ} (hL : ∀ m : ℤ, m ≤ 0 → L.coeff m = if m = -(n : ℤ) then 1 else 0)
    {m : ℤ} (hm : m ≤ 0) :
    ((P : LaurentSeries ℂ) * L).coeff m =
      if m + (n : ℤ) < 0 then 0 else P.coeff (m + (n : ℤ)).natAbs := by
  set R : LaurentSeries ℂ := L - HahnSeries.single (-(n : ℤ)) 1
  have hR : (1 : WithTop ℤ) ≤ R.orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]; intro k hk
    rw [HahnSeries.coeff_sub, hL k (by have := WithTop.coe_lt_coe.mp hk; omega),
      HahnSeries.coeff_single]; split_ifs <;> simp
  have hP0 : (0 : WithTop ℤ) ≤ (P : LaurentSeries ℂ).orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun k hk ↦ by
      rw [PowerSeries.coeff_coe, ite_eq_left (WithTop.coe_lt_coe.mp hk)]
  have hPR : ((P : LaurentSeries ℂ) * R).coeff m = 0 := by
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : m < 1)).trans_le ?_)
    simpa using (add_le_add hP0 hR).trans HahnSeries.orderTop_add_le_mul
  rw [show L = HahnSeries.single (-(n : ℤ)) 1 + R by simp [R], mul_add, HahnSeries.coeff_add,
    hPR, add_zero, mul_comm, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
    PowerSeries.coeff_coe]

private lemma meromorphicAt_and_laurentQExpansion_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, MeromorphicAt (cf (F i)) 0) :
    MeromorphicAt (cf (∑ i ∈ s, F i)) 0 ∧ lqExp (∑ i ∈ s, F i) = ∑ i ∈ s, lqExp (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Pi.zero_def]
    exact ⟨meromorphicAt_cuspFunction_const 0, by simp⟩
  | insert a t ha iht =>
    have hma := hF a (Finset.mem_insert_self a t)
    have iht' := iht fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨meromorphicAt_cuspFunction_add hma iht'.1, by
      rw [laurentQExpansion_add hma iht'.1, iht'.2]⟩

/-- For `n : ℕ` and `m ≤ 0`, `(lqExp (weightFourFaber n)).coeff m = if m = -n then 1 else 0`. -/
theorem laurentQExpansion_weightFourFaber_coeff_of_nonpos (n : ℕ) {m : ℤ} (hm : m ≤ 0) :
    (lqExp (weightFourFaber n)).coeff m = if m = -(n : ℤ) then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    have hE₄_an := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
    rcases n with _ | n
    · rw [weightFourFaber_zero, laurentQExpansion_of_analyticAt hE₄_an,
        PowerSeries.coeff_coe]
      rcases lt_or_eq_of_le hm with hlt | rfl
      · simp [hlt, hlt.ne]
      · simp [EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩]
    · have hdecomp : weightFourFaber (n + 1) =
          (⇑E₄ * fun τ : ℍ ↦ aeval (j τ) (jFaberPoly (n + 1))) -
            ∑ k ∈ Finset.range (n + 1), (240 * (σ 3 (n + 1 - k) : ℂ)) • weightFourFaber k := by
        ext τ; simp [weightFourFaber_apply, weightFourFaberPoly_succ, mul_sub, Finset.mul_sum,
          map_ofNat, mul_assoc, mul_left_comm (E₄ τ)]
      have hmer1 := meromorphicAt_cuspFunction_mul hE₄_an.meromorphicAt
        (Polynomial.meromorphicAt_cuspFunction_aeval_j (jFaberPoly (n + 1)))
      have hsm := meromorphicAt_and_laurentQExpansion_finset_sum (Finset.range (n + 1))
        (fun k ↦ (240 * (σ 3 (n + 1 - k) : ℂ)) • weightFourFaber k) fun k _ ↦
          meromorphicAt_cuspFunction_smul _ (meromorphicAt_cuspFunction_weightFourFaber k)
      rw [hdecomp, laurentQExpansion_sub hmer1 hsm.1, HahnSeries.coeff_sub, hsm.2,
        HahnSeries.coeff_sum, laurentQExpansion_mul hE₄_an.meromorphicAt
          (Polynomial.meromorphicAt_cuspFunction_aeval_j (jFaberPoly (n + 1))),
        laurentQExpansion_of_analyticAt hE₄_an, coeff_coe_powerSeries_mul_of_nonpos
          (qExpansion 1 E₄)
          (fun r hr ↦ laurentQExpansion_aeval_j_jFaberPoly_coeff_of_nonpos (n + 1) hr) hm]
      have hsum_val : (∑ k ∈ Finset.range (n + 1),
          (lqExp ((240 * (σ 3 (n + 1 - k) : ℂ)) • weightFourFaber k)).coeff m) =
            if m + (n : ℤ) < 0 then 0
            else 240 * (σ 3 (m + ((n + 1 : ℕ) : ℤ)).natAbs : ℂ) := by
        simp_rw [laurentQExpansion_smul (meromorphicAt_cuspFunction_weightFourFaber _),
          HahnSeries.coeff_smul, smul_eq_mul]
        split_ifs with hlt
        · exact Finset.sum_eq_zero fun k hk ↦ by
            have := Finset.mem_range.mp hk
            rw [ih k this hm, ite_eq_right (by omega), mul_zero]
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
          have hk : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single k (fun b hb hbk ↦ by
              rw [ih b (Finset.mem_range.mp hb) hm, ite_eq_right (by omega), mul_zero])
            (absurd hk), ih k (Finset.mem_range.mp hk) hm, ite_eq_left rfl, mul_one]; congr 3; omega
      rw [hsum_val]
      rcases lt_trichotomy (m + ((n + 1 : ℕ) : ℤ)) 0 with hlt | heq | hgt
      · rw [ite_eq_left hlt, ite_eq_left (by omega), sub_zero, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), sub_zero, heq, Int.natAbs_zero,
          EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩, ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (by omega), sub_self]

/-- Uniqueness of `weightFourFaber n` among weight-$4$ weakly holomorphic modular forms. -/
theorem eq_weightFourFaber_of_nonpos_coeff (n : ℕ) {g : ℍ → ℂ} (hg : MDiff g)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[(4 : ℤ)] γ = g) (hmer : MeromorphicAt (cuspFunction 1 g) 0)
    (hcoeff : ∀ m : ℤ, m ≤ 0 → (lqExp g).coeff m = if m = -(n : ℤ) then 1 else 0) :
    g = weightFourFaber n := by
  refine sub_eq_zero.mp <| eq_zero_of_weight_four_nonpos_coeff_zero
    (hg.sub (mdifferentiable_weightFourFaber n))
    (fun γ ↦ by rw [SlashAction.sub_slash, hinv γ, weightFourFaber_slash])
    (meromorphicAt_cuspFunction_sub hmer (meromorphicAt_cuspFunction_weightFourFaber n))
    fun m hm ↦ ?_
  rw [laurentQExpansion_sub hmer (meromorphicAt_cuspFunction_weightFourFaber n),
    HahnSeries.coeff_sub, hcoeff m hm, laurentQExpansion_weightFourFaber_coeff_of_nonpos n hm,
    sub_self]

/-- Characterization `g = weightFourFaber n` by nonpositive Laurent $q$-coefficients. -/
theorem eq_weightFourFaber_iff (n : ℕ) {g : ℍ → ℂ} (hg : MDiff g)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[(4 : ℤ)] γ = g) (hmer : MeromorphicAt (cuspFunction 1 g) 0) :
    g = weightFourFaber n ↔
      ∀ m : ℤ, m ≤ 0 → (lqExp g).coeff m = if m = -(n : ℤ) then 1 else 0 :=
  ⟨by rintro rfl m hm; exact laurentQExpansion_weightFourFaber_coeff_of_nonpos n hm,
    eq_weightFourFaber_of_nonpos_coeff n hg hinv hmer⟩

/-- Polynomial uniqueness characterization of `ModularForm.weightFourFaberPoly n` in `ℤ[X]`. -/
theorem eq_weightFourFaberPoly_iff (n : ℕ) (P : ℤ[X]) :
    P = weightFourFaberPoly n ↔
      ∀ m : ℤ, m ≤ 0 →
        (lqExp fun τ : ℍ ↦ E₄ τ * aeval (j τ) P).coeff m = if m = -(n : ℤ) then 1 else 0 := by
  have hE₄_an := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  set g : ℍ → ℂ := ⇑E₄ * fun τ : ℍ ↦ aeval (j τ) P
  change P = weightFourFaberPoly n ↔ ∀ m : ℤ, m ≤ 0 → (lqExp g).coeff m = _
  rw [← eq_weightFourFaber_iff n ((ModularFormClass.holo E₄).mul
      (Polynomial.mdifferentiable_aeval_j P)) (E₄_mul_aeval_j_slash P)
    (meromorphicAt_cuspFunction_mul hE₄_an.meromorphicAt
      (Polynomial.meromorphicAt_cuspFunction_aeval_j P))]
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
  refine Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
  rw [← sub_eq_zero, ← Polynomial.map_sub]
  set Q : ℂ[X] := (P - weightFourFaberPoly n).map (Int.castRingHom ℂ)
  refine Q.eq_zero_of_infinite_isRoot ((TauCeti.ModularForm.infinite_range_j.sdiff
    (Set.finite_singleton 0)).mono ?_)
  rintro w ⟨⟨τ, rfl⟩, hw0⟩
  have hτ : aeval (j τ) P = aeval (j τ) (weightFourFaberPoly n) :=
    mul_left_cancel₀ (mt (TauCeti.ModularForm.j_eq_zero_iff τ).mpr hw0) (congrFun h τ)
  change Q.IsRoot (j τ)
  rw [IsRoot.def, show Q = (P - weightFourFaberPoly n).map (algebraMap ℤ ℂ) from rfl, eval_map,
    ← aeval_def, map_sub, hτ, sub_self]

/-! ### 4. Normalized Derivatives on Laurent $q$-Expansions and Bol's Identity -/

private lemma periodic_normalizedDerivOfComplex {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) : Function.Periodic (D g ∘ ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    simp only [normalizedDerivOfComplex, coe_vadd, Complex.ofReal_one]
    congr 1; have hd := congrArg (fun φ ↦ deriv φ (τ : ℂ)) (funext hgper)
    rwa [deriv_comp_add_const, add_comm] at hd

private lemma periodic_iterate_normalizedDerivOfComplex {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (r : ℕ) :
    Function.Periodic ((D^[r] g) ∘ ofComplex) 1 := by
  induction r with
  | zero => exact hgper
  | succ r ih => rw [Function.iterate_succ_apply']; exact periodic_normalizedDerivOfComplex ih

private lemma normalizedDerivOfComplex_qParam_pow (k : ℕ) :
    D (fun τ : ℍ ↦ 𝕢 1 τ ^ k) = (k : ℂ) • fun τ : ℍ ↦ 𝕢 1 τ ^ k := by
  have hDq : D (fun τ : ℍ ↦ 𝕢 1 τ) = fun τ : ℍ ↦ 𝕢 1 τ := by
    ext τ; have heq : (fun τ : ℍ ↦ 𝕢 1 τ) ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] 𝕢 1 := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      simp [ofComplex_apply_of_im_pos hw]
    rw [normalizedDerivOfComplex, heq.deriv_eq, TauCeti.Periodic.deriv_qParam,
      Complex.ofReal_one, div_one]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rcases k with _ | k
  · ext τ; simp [pow_zero]
  · rw [show (fun τ : ℍ ↦ 𝕢 1 τ ^ (k + 1)) = (fun τ : ℍ ↦ 𝕢 1 τ) ^ (k + 1) from rfl,
      normalizedDerivOfComplex_pow (fun τ : ℍ ↦ 𝕢 1 τ) (k + 1)
        (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe),
      hDq, Nat.add_sub_cancel]
    ext τ; simp only [Pi.mul_apply, Pi.natCast_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    rw [pow_succ, mul_assoc]

private lemma exists_poleOrder_bound {g : ℍ → ℂ} :
    ∃ k : ℕ, ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cf g) 0 := by
  cases hn : meromorphicOrderAt (cf g) 0 using WithTop.recTopCoe with
  | top => exact ⟨0, le_top⟩
  | coe n => exact ⟨(-n).toNat, WithTop.coe_le_coe.mpr (by omega)⟩

private lemma analyticAt_cuspFunction_qParam_pow_mul_D {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (hghol : MDiff g)
    (hgmer : MeromorphicAt (cf g) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cf g) 0) :
    AnalyticAt ℂ (cf fun τ : ℍ ↦ 𝕢 1 τ ^ k * D g τ) 0 ∧
      qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ ^ k * D g τ) =
        PowerSeries.X * d⁄dX (qExpansion 1 fun τ : ℍ ↦ 𝕢 1 τ ^ k * g τ) -
          (k : ℂ) • qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ ^ k * g τ) := by
  set G : ℍ → ℂ := fun τ ↦ 𝕢 1 τ ^ k * g τ
  have hqhol : MDiff fun τ : ℍ ↦ 𝕢 1 τ ^ k :=
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).pow k
  have hGper : Function.Periodic (G ∘ ofComplex) 1 := (periodic_qParam_pow k).mul hgper
  have hGhol : MDiff G := hqhol.mul hghol
  have hGan := analyticAt_cuspFunction_qParam_pow_mul hgmer hk
  have hGbdd := isBoundedAtImInfty_of_analyticAt_cuspFunction hGper hGan
  have hDGan := analyticAt_cuspFunction_zero one_pos (periodic_normalizedDerivOfComplex hGper)
    (normalizedDerivOfComplex_mdifferentiable hGhol)
    (isBoundedAtImInfty_normalizedDerivOfComplex hGhol hGbdd)
  have hkGan := analyticAt_cuspFunction_smul (k : ℂ) hGan
  have hprod : (fun τ : ℍ ↦ 𝕢 1 τ ^ k * D g τ) = D G - (k : ℂ) • G := by
    have hmul := normalizedDerivOfComplex_mul (fun τ : ℍ ↦ 𝕢 1 τ ^ k) g hqhol hghol
    rw [normalizedDerivOfComplex_qParam_pow] at hmul; ext τ; have hτ := congrFun hmul τ
    simp only [G, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hτ ⊢
    linear_combination -hτ
  refine ⟨hprod.symm ▸ analyticAt_cuspFunction_sub hDGan hkGan, ?_⟩
  rw [hprod, UpperHalfPlane.qExpansion_sub hDGan hkGan,
    qExpansion_normalizedDerivOfComplex hGper hGhol hGbdd, UpperHalfPlane.qExpansion_smul hGan]

/-- The cusp function of `D g` is meromorphic at `q = 0`. -/
theorem meromorphicAt_cuspFunction_normalizedDerivOfComplex {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (hghol : MDiff g)
    (hgmer : MeromorphicAt (cuspFunction 1 g) 0) : MeromorphicAt (cuspFunction 1 (D g)) 0 := by
  obtain ⟨k, hk⟩ := exists_poleOrder_bound (g := g)
  exact meromorphicAt_of_analyticAt_qParam_pow_mul
    (analyticAt_cuspFunction_qParam_pow_mul_D hgper hghol hgmer hk).1

/-- Laurent $q$-coefficients of `D g`: `(lqExp (D g)).coeff m = (m : ℂ) * (lqExp g).coeff m`. -/
theorem laurentQExpansion_normalizedDerivOfComplex_coeff {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (hghol : MDiff g)
    (hgmer : MeromorphicAt (cuspFunction 1 g) 0) (m : ℤ) :
    (lqExp (D g)).coeff m = (m : ℂ) * (lqExp g).coeff m := by
  obtain ⟨k, hk⟩ := exists_poleOrder_bound (g := g)
  obtain ⟨han, hq⟩ := analyticAt_cuspFunction_qParam_pow_mul_D hgper hghol hgmer hk
  rw [laurentQExpansion_eq_of_analyticAt_qParam_pow_mul one_pos han,
    laurentQExpansion_eq one_pos hgmer hk, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, one_mul, one_mul, sub_neg_eq_add, PowerSeries.coeff_coe,
    PowerSeries.coeff_coe]
  split_ifs with hlt
  · ring
  · rw [hq, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m + (k : ℤ) = (n : ℤ) := ⟨(m + k).natAbs, by omega⟩
    have hm : (m : ℂ) = (n : ℂ) - (k : ℂ) := by
      have : (m : ℂ) + (k : ℂ) = (n : ℂ) := by exact_mod_cast hn
      linear_combination this
    rw [show (m + (k : ℤ)).natAbs = n by omega, hm]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

/-- The cusp function of `D^[r] g` is meromorphic at `q = 0` for every `r : ℕ`. -/
theorem meromorphicAt_cuspFunction_iterate_normalizedDerivOfComplex {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (hghol : MDiff g)
    (hgmer : MeromorphicAt (cuspFunction 1 g) 0) (r : ℕ) :
    MeromorphicAt (cuspFunction 1 (D^[r] g)) 0 := by
  induction r with
  | zero => exact hgmer
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact meromorphicAt_cuspFunction_normalizedDerivOfComplex
      (periodic_iterate_normalizedDerivOfComplex hgper r)
      (iterate_normalizedDerivOfComplex_mdifferentiable hghol r) ih

/-- Laurent $q$-coefficients of `D^[r] g`: `(lqExp (D^[r] g)).coeff m = m^r * (lqExp g).coeff m`. -/
theorem laurentQExpansion_iterate_normalizedDerivOfComplex_coeff {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (hghol : MDiff g)
    (hgmer : MeromorphicAt (cuspFunction 1 g) 0) (r : ℕ) (m : ℤ) :
    (lqExp (D^[r] g)).coeff m = (m : ℂ) ^ r * (lqExp g).coeff m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', laurentQExpansion_normalizedDerivOfComplex_coeff
        (periodic_iterate_normalizedDerivOfComplex hgper r)
        (iterate_normalizedDerivOfComplex_mdifferentiable hghol r)
        (meromorphicAt_cuspFunction_iterate_normalizedDerivOfComplex hgper hghol hgmer r) m,
      ih, pow_succ']; ring

/-- **Bol's identity**: `weightFourFaber 1 = -(D^[3] e4MulE6DivDiscriminant)`. -/
theorem weightFourFaber_one_eq_neg_bol :
    weightFourFaber 1 = -(D^[3] e4MulE6DivDiscriminant) := by
  symm
  have hmerD := meromorphicAt_cuspFunction_iterate_normalizedDerivOfComplex
    periodic_e4MulE6DivDiscriminant mdifferentiable_e4MulE6DivDiscriminant
    meromorphicAt_cuspFunction_e4MulE6DivDiscriminant 3
  refine eq_weightFourFaber_of_nonpos_coeff 1
    (iterate_normalizedDerivOfComplex_mdifferentiable
      mdifferentiable_e4MulE6DivDiscriminant 3).neg
    (fun γ ↦ by
      have hbol := bol_identity_SL_slash mdifferentiable_e4MulE6DivDiscriminant 2 γ
      rw [show (-(2 : ℕ) : ℤ) = (-2 : ℤ) from rfl, show ((2 : ℕ) : ℤ) + 2 = (4 : ℤ) from rfl,
        e4MulE6DivDiscriminant_slash γ] at hbol; rw [SlashAction.neg_slash, ← hbol])
    (meromorphicAt_cuspFunction_neg hmerD) fun m hm ↦ ?_
  rw [laurentQExpansion_neg hmerD, HahnSeries.coeff_neg,
    laurentQExpansion_iterate_normalizedDerivOfComplex_coeff periodic_e4MulE6DivDiscriminant
      mdifferentiable_e4MulE6DivDiscriminant
      meromorphicAt_cuspFunction_e4MulE6DivDiscriminant 3 m]
  rcases lt_trichotomy m (-1) with hlt | rfl | hgt
  · rw [laurentQExpansion_e4MulE6DivDiscriminant_coeff_of_lt hlt, mul_zero, neg_zero,
      ite_eq_right (by omega)]
  · norm_num
  · obtain rfl : m = 0 := by omega
    norm_num

/-- `(lqExp (weightFourFaber 1)).coeff m = -(m ^ 3) * c(m)` for every `m : ℤ`. -/
theorem laurentQExpansion_weightFourFaber_one_coeff (m : ℤ) :
    (lqExp (weightFourFaber 1)).coeff m =
      -((m : ℂ) ^ 3) * (lqExp e4MulE6DivDiscriminant).coeff m := by
  have hmerD := meromorphicAt_cuspFunction_iterate_normalizedDerivOfComplex
    periodic_e4MulE6DivDiscriminant mdifferentiable_e4MulE6DivDiscriminant
    meromorphicAt_cuspFunction_e4MulE6DivDiscriminant 3
  rw [weightFourFaber_one_eq_neg_bol, laurentQExpansion_neg hmerD, HahnSeries.coeff_neg,
    laurentQExpansion_iterate_normalizedDerivOfComplex_coeff periodic_e4MulE6DivDiscriminant
      mdifferentiable_e4MulE6DivDiscriminant
      meromorphicAt_cuspFunction_e4MulE6DivDiscriminant 3 m, neg_mul]

/-! ### 5. Level-One Hecke Action on Weakly Holomorphic Forms and Zagier's Formula -/

private lemma qParam_one_scaleGL_smul {a : ℕ} [NeZero a] (τ : ℍ) :
    𝕢 1 ((TauCeti.scaleGL a • τ : ℍ) : ℂ) = 𝕢 1 (τ : ℂ) ^ a := by
  rw [TauCeti.coe_scaleGL_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]; congr 1; ring

private lemma qParam_one_upperTriRep_smul_pow {d : ℕ} (hd : 0 < d) (b : Fin d) (w : ℍ) :
    𝕢 1 ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (HeckeRing.GL2.upperTriRep d b) • w : ℍ) : ℂ) ^ d = 𝕢 1 (w : ℂ) := by
  rw [HeckeRing.GL2.qParam_one_upperTriRep_smul, mul_pow,
    show 𝕢 (d : ℝ) (w : ℂ) ^ d = 𝕢 1 (w : ℂ) by
      simpa only [mul_one] using TauCeti.Periodic.qParam_nat_mul_pow (h := 1) hd.ne' (w : ℂ),
    show 𝕢 (d : ℝ) (b : ℂ) ^ d = 1 by
      simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul, Complex.ofReal_natCast]
      rw [show (d : ℂ) * (2 * Real.pi * Complex.I * (b : ℂ) / (d : ℂ)) =
          (b : ℕ) * (2 * Real.pi * Complex.I) by field_simp [Nat.cast_ne_zero.mpr hd.ne'],
        Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow], mul_one]

private lemma periodic_slash_natDiagGL_d_one {k : ℤ} {a : ℕ} [NeZero a] {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) :
    Function.Periodic ((f ∣[k] (HeckeRing.GLn.natDiagGL 2 ![a, 1] : GL (Fin 2) ℚ)) ∘ ofComplex)
      1 := by
  have hfshift := periodic_comp_ofComplex_iff.mp hfper
  have hfshift_nat : ∀ (m : ℕ) (w : ℍ), f ((m : ℝ) +ᵥ w) = f w := fun m ↦ by
    induction m with
    | zero => intro w; simp
    | succ m ih =>
      intro w; rw [show ((m + 1 : ℕ) : ℝ) +ᵥ w = (1 : ℝ) +ᵥ ((m : ℝ) +ᵥ w) by
        rw [vadd_vadd]; push_cast; ring_nf, hfshift, ih]
  exact UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    rw [TauCeti.slash_natDiagGL_d_one_apply, TauCeti.slash_natDiagGL_d_one_apply,
      TauCeti.scaleGL_smul_vadd, mul_one, hfshift_nat]

private lemma analyticAt_cuspFunction_qParam_pow_mul_heckeSlashLevelOne (k : ℤ) (n : ℕ) [NeZero n]
    {g : ℍ → ℂ} (hgper : Function.Periodic (g ∘ ofComplex) 1) (hghol : MDiff g)
    (hgmer : MeromorphicAt (cf g) 0) {N : ℕ}
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cf g) 0) :
    AnalyticAt ℂ (cf fun τ : ℍ ↦ 𝕢 1 τ ^ (n * N) * TauCeti.heckeSlashLevelOne k n g τ) 0 ∧
      ∀ r : ℕ,
        (qExpansion 1 fun τ : ℍ ↦ 𝕢 1 τ ^ (n * N) * TauCeti.heckeSlashLevelOne k n g τ).coeff r =
          ∑ p ∈ n.divisorsAntidiagonal,
            if (p.1 : ℤ) ∣ ((r : ℤ) - ((n * N : ℕ) : ℤ)) then
              (p.1 : ℂ) ^ (k - 1) *
                (lqExp g).coeff (((r : ℤ) - ((n * N : ℕ) : ℤ)) / (p.1 : ℤ) * (p.2 : ℤ))
            else 0 := by
  let G (d : ℕ) : ℍ → ℂ := fun τ ↦ 𝕢 1 τ ^ (d * (d * N)) * g τ
  let H (p : ℕ × ℕ) : ℍ → ℂ :=
    HeckeRing.GL2.heckeSlashUpperTri k p.2 (G p.2) ∣[k]
      (HeckeRing.GLn.natDiagGL 2 ![p.1, 1] : GL (Fin 2) ℚ)
  have hK_le {d : ℕ} (hd : 0 < d) :
      ((-(d * (d * N) : ℕ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cf g) 0 :=
    le_trans (WithTop.coe_le_coe.mpr (by
      have := Nat.le_mul_of_pos_left N (Nat.mul_pos hd hd); rw [← mul_assoc]; omega)) hN
  have hsum_eq : (fun τ : ℍ ↦ 𝕢 1 τ ^ (n * N) * TauCeti.heckeSlashLevelOne k n g τ) =
      ∑ p ∈ n.divisorsAntidiagonal, H p := by
    ext τ
    rw [TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash, Finset.sum_apply,
      Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have : NeZero p.1 := ⟨Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp⟩
    have hd : 0 < p.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    simp only [H, TauCeti.slash_natDiagGL_d_one_apply, HeckeRing.GL2.heckeSlashUpperTri_apply,
      HeckeRing.GL2.slash_upperTriRep_apply, G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpow : 𝕢 1 ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (HeckeRing.GL2.upperTriRep p.2 b) • (TauCeti.scaleGL p.1 • τ) : ℍ) : ℂ) ^
        (p.2 * (p.2 * N)) = 𝕢 1 (τ : ℂ) ^ (n * N) := by
      rw [pow_mul, qParam_one_upperTriRep_smul_pow hd b, qParam_one_scaleGL_smul, ← pow_mul,
        ← mul_assoc, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    rw [hpow]; ring
  have hH_props (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) :
      Function.Periodic (H p ∘ ofComplex) 1 ∧ MDiff (H p) ∧ IsBoundedAtImInfty (H p) ∧
        ∀ τ : ℍ, HasSum (fun r : ℕ ↦
          (if p.1 ∣ r then (p.1 : ℂ) ^ (k - 1) * (qExpansion 1 (G p.2)).coeff (p.2 * (r / p.1))
            else 0) • 𝕢 1 (τ : ℂ) ^ r) (H p τ) := by
    have : NeZero p.1 := ⟨Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp⟩
    have ha : 0 < p.1 := Nat.pos_of_ne_zero (NeZero.ne p.1)
    have hd : 0 < p.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hGper : Function.Periodic (G p.2 ∘ ofComplex) 1 := (periodic_qParam_pow _).mul hgper
    have hGhol : MDiff (G p.2) := ((Function.Periodic.differentiable_qParam.mdifferentiable.comp
      mdifferentiable_coe).pow _).mul hghol
    have hGbdd := isBoundedAtImInfty_of_analyticAt_cuspFunction hGper
      (analyticAt_cuspFunction_qParam_pow_mul hgmer (hK_le hd))
    have hUper := HeckeRing.GL2.periodic_heckeSlashUpperTri k p.2 hGper
    have hUhol := HeckeRing.GL2.mdifferentiable_heckeSlashUpperTri k p.2 hGhol
    have hUbdd := HeckeRing.GL2.isBoundedAtImInfty_heckeSlashUpperTri k p.2 hGbdd
    refine ⟨periodic_slash_natDiagGL_d_one hUper,
      by change MDiff (HeckeRing.GL2.heckeSlashUpperTri k p.2 (G p.2) ∣[k]
          (HeckeRing.GLn.natDiagGL 2 ![p.1, 1] : GL (Fin 2) ℚ))
         rw [ModularForm.rat_slash]; exact hUhol.slash k _,
      UpperHalfPlane.IsBoundedAtImInfty.rat_slash k (by
        rw [HeckeRing.GLn.natDiagGL_coe 2 ![p.1, 1] (fun i ↦ by fin_cases i <;> simp [ha])]
        simp) hUbdd,
      fun τ ↦ by
        simpa only [Nat.cast_one, HeckeRing.GL2.qExpansion_coeff_heckeSlashUpperTri k p.2 hd
          (by simpa only [Function.Periodic, Function.comp_apply] using hGper) hGhol hGbdd] using
          TauCeti.hasSum_slash_natDiagGL_d_one (d := p.1) k (N := 1) one_pos
            (by simpa using hUper) hUhol hUbdd τ⟩
  have han : AnalyticAt ℂ (cf (∑ p ∈ n.divisorsAntidiagonal, H p)) 0 :=
    analyticAt_cuspFunction_zero one_pos
      (fun z ↦ by
        simp only [Function.comp_apply, Finset.sum_apply]
        exact Finset.sum_congr rfl fun p hp ↦ (hH_props p hp).1 z)
      (MDifferentiable.sum fun p hp ↦ (hH_props p hp).2.1)
      (Filter.BoundedAtFilter.sum fun p hp ↦ (hH_props p hp).2.2.1)
  refine ⟨hsum_eq.symm ▸ han, fun r ↦ ?_⟩
  rw [hsum_eq, ← qExpansion_coeff_unique one_pos han (fun τ ↦ by
    rw [Finset.sum_apply]
    exact (hasSum_sum fun p hp ↦ (hH_props p hp).2.2.2 τ).congr_fun fun m ↦ Finset.sum_smul ..) r]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have had : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have ha0 : (p.1 : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
  have hd : 0 < p.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
  have hdvd_iff : p.1 ∣ r ↔ (p.1 : ℤ) ∣ ((r : ℤ) - ((n * N : ℕ) : ℤ)) := by
    rw [show (r : ℤ) - ((n * N : ℕ) : ℤ) = (r : ℤ) - (p.1 : ℤ) * ((p.2 * N : ℕ) : ℤ) by
      rw [← had]; push_cast; ring, dvd_sub_left (dvd_mul_right _ _), Int.ofNat_dvd]
  by_cases hdv : p.1 ∣ r
  · rw [ite_eq_left hdv, ite_eq_left (hdvd_iff.mp hdv)]
    congr 1; rw [← laurentQExpansion_coeff_natCast_sub one_pos hgmer (hK_le hd)]
    congr 1; obtain ⟨q, rfl⟩ := hdv
    rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero
        (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)),
      show (((p.1 * q : ℕ) : ℤ) - ((n * N : ℕ) : ℤ)) =
        (p.1 : ℤ) * ((q : ℤ) - ((p.2 * N : ℕ) : ℤ)) by rw [← had]; push_cast; ring,
      Int.mul_ediv_cancel_left _ ha0]; push_cast; ring
  · rw [ite_eq_right hdv, ite_eq_right (mt hdvd_iff.mpr hdv)]

/-- The cusp function of `TauCeti.heckeSlashLevelOne k n g` is meromorphic at `q = 0`. -/
theorem meromorphicAt_cuspFunction_heckeSlashLevelOne (k : ℤ) (n : ℕ) [NeZero n] {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (hghol : MDiff g)
    (hgmer : MeromorphicAt (cuspFunction 1 g) 0) :
    MeromorphicAt (cuspFunction 1 (TauCeti.heckeSlashLevelOne k n g)) 0 :=
  let ⟨_, hN⟩ := exists_poleOrder_bound (g := g)
  meromorphicAt_of_analyticAt_qParam_pow_mul
    (analyticAt_cuspFunction_qParam_pow_mul_heckeSlashLevelOne k n hgper hghol hgmer hN).1

/-- **Laurent $q$-expansion formula for the level-one Hecke slash operator** on any `1`-periodic
holomorphic function `g` meromorphic at `q = 0`. -/
theorem laurentQExpansion_heckeSlashLevelOne_coeff (k : ℤ) (n : ℕ) [NeZero n] {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) 1) (hghol : MDiff g)
    (hgmer : MeromorphicAt (cuspFunction 1 g) 0) (m : ℤ) :
    (lqExp (TauCeti.heckeSlashLevelOne k n g)).coeff m =
      ∑ p ∈ n.divisorsAntidiagonal,
        if (p.1 : ℤ) ∣ m then
          (p.1 : ℂ) ^ (k - 1) * (lqExp g).coeff (m / (p.1 : ℤ) * (p.2 : ℤ))
        else 0 := by
  obtain ⟨N, hN⟩ := exists_poleOrder_bound (g := g)
  obtain ⟨han, hcoeff⟩ :=
    analyticAt_cuspFunction_qParam_pow_mul_heckeSlashLevelOne k n hgper hghol hgmer hN
  rw [laurentQExpansion_eq_of_analyticAt_qParam_pow_mul one_pos han,
    HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, PowerSeries.coeff_coe]
  split_ifs with hlt
  · symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
    split_ifs with hdv
    · have ha_pos : 0 < (p.1 : ℤ) :=
        Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp))
      have hd_pos : 0 < (p.2 : ℤ) :=
        Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp))
      obtain ⟨q, rfl⟩ := hdv
      rw [Int.mul_ediv_cancel_left q ha_pos.ne',
        laurentQExpansion_coeff_eq_zero_of_lt_neg hN (by
          have : ((n * N : ℕ) : ℤ) = (p.1 : ℤ) * (p.2 : ℤ) * (N : ℤ) := by
            rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]; push_cast; ring
          have : q < -((p.2 : ℤ) * (N : ℤ)) := by nlinarith
          have : (1 : ℤ) ≤ (p.2 : ℤ) * (p.2 : ℤ) := by nlinarith
          nlinarith), mul_zero]
    · rfl
  · rw [hcoeff, show ((m + ((n * N : ℕ) : ℤ)).natAbs : ℤ) - ((n * N : ℕ) : ℤ) = m by omega]

/-- **Hecke generation of the weight-$4$ Faber basis**: `T_n F_1 = n ^ 3 • F_n` for `n ≥ 1`. -/
theorem heckeSlashLevelOne_weightFourFaber_one (n : ℕ) [NeZero n] :
    TauCeti.heckeSlashLevelOne 4 n (weightFourFaber 1) = (n : ℂ) ^ 3 • weightFourFaber n := by
  have hn0 : (n : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hper1 := periodic_of_SL_slash_eq (weightFourFaber_slash 1)
  have hmerT := meromorphicAt_cuspFunction_heckeSlashLevelOne 4 n hper1
    (mdifferentiable_weightFourFaber 1) (meromorphicAt_cuspFunction_weightFourFaber 1)
  have hscaled : ((n : ℂ) ^ 3)⁻¹ • TauCeti.heckeSlashLevelOne 4 n (weightFourFaber 1) =
      weightFourFaber n := by
    refine eq_weightFourFaber_of_nonpos_coeff n
      ((TauCeti.mdifferentiable_heckeSlashLevelOne 4 n
        (mdifferentiable_weightFourFaber 1)).const_smul _)
      (fun γ ↦ by
        rw [ModularForm.SL_smul_slash, ModularForm.SL_slash]
        exact congrArg _ (TauCeti.heckeSlashLevelOne_slash_eq 4 n
          (fun g hg ↦ by obtain ⟨γ', rfl⟩ := hg; exact weightFourFaber_slash 1 γ') ⟨γ, rfl⟩))
      (meromorphicAt_cuspFunction_smul _ hmerT) fun m hm ↦ ?_
    rw [laurentQExpansion_smul hmerT, HahnSeries.coeff_smul, smul_eq_mul,
      laurentQExpansion_heckeSlashLevelOne_coeff 4 n hper1 (mdifferentiable_weightFourFaber 1)
        (meromorphicAt_cuspFunction_weightFourFaber 1) m,
      Finset.sum_congr (s₁ := n.divisorsAntidiagonal) rfl fun p hp ↦ show
        (if (p.1 : ℤ) ∣ m then
          (p.1 : ℂ) ^ (4 - 1 : ℤ) * (lqExp (weightFourFaber 1)).coeff (m / (p.1 : ℤ) * (p.2 : ℤ))
        else 0) = if p = (n, 1) ∧ m = -(n : ℤ) then (n : ℂ) ^ 3 else 0 by
      have had : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have ha_pos : 0 < (p.1 : ℤ) := Int.natCast_pos.mpr
        (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp))
      have hd_pos : 0 < (p.2 : ℤ) := Int.natCast_pos.mpr
        (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp))
      by_cases hdv : (p.1 : ℤ) ∣ m
      · obtain ⟨q, rfl⟩ := hdv
        have hq0 : q ≤ 0 := by nlinarith
        rw [ite_eq_left ⟨q, rfl⟩, Int.mul_ediv_cancel_left q ha_pos.ne',
          laurentQExpansion_weightFourFaber_coeff_of_nonpos 1 (by nlinarith), Nat.cast_one]
        by_cases hneg1 : q * (p.2 : ℤ) = -1
        · have hq1 : q = -1 := by nlinarith
          have hp2 : p.2 = 1 := by
            have : (p.2 : ℤ) = 1 := by nlinarith
            omega
          have hp1 : p.1 = n := by rw [← had, hp2, mul_one]
          rw [ite_eq_left hneg1, ite_eq_left ⟨Prod.ext hp1 hp2, by rw [hp1, hq1]; ring⟩,
            hp1, mul_one, show (4 - 1 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
        · rw [ite_eq_right hneg1, mul_zero, ite_eq_right]
          rintro ⟨hpeq, hmeq⟩
          rw [congrArg Prod.fst hpeq] at hmeq
          exact hneg1 (by rw [show q = -1 by nlinarith, congrArg Prod.snd hpeq]; ring)
      · rw [ite_eq_right hdv, ite_eq_right]
        rintro ⟨hpeq, rfl⟩; exact hdv ⟨-1, by rw [congrArg Prod.fst hpeq]; ring⟩]
    by_cases hmn : m = -(n : ℤ)
    · simp [hmn, NeZero.ne n]
    · simp [hmn]
  rw [← hscaled, smul_smul, mul_inv_cancel₀ hn0, one_smul]

/-- **Zagier's Fourier coefficient formula for `weightFourFaber n`**: for every `n ≥ 1` and `m : ℕ`,
`(lqExp (weightFourFaber n)).coeff m = - ∑_{d ∣ gcd(n, m)} (m / d)^3 c((n / d)(m / d))`. -/
theorem laurentQExpansion_weightFourFaber_coeff_natCast (n : ℕ) [NeZero n] (m : ℕ) :
    (lqExp (weightFourFaber n)).coeff (m : ℤ) =
      -∑ d ∈ (Nat.gcd n m).divisors,
        ((m / d : ℕ) : ℂ) ^ 3 *
          (lqExp e4MulE6DivDiscriminant).coeff (((n / d * (m / d) : ℕ) : ℤ)) := by
  have hn0 : (n : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hT := congrArg (fun φ : ℍ → ℂ ↦ (lqExp φ).coeff (m : ℤ))
    (heckeSlashLevelOne_weightFourFaber_one n)
  rw [laurentQExpansion_smul (meromorphicAt_cuspFunction_weightFourFaber n),
    HahnSeries.coeff_smul, smul_eq_mul, laurentQExpansion_heckeSlashLevelOne_coeff 4 n
      (periodic_of_SL_slash_eq (weightFourFaber_slash 1)) (mdifferentiable_weightFourFaber 1)
      (meromorphicAt_cuspFunction_weightFourFaber 1) (m : ℤ)] at hT
  refine mul_left_cancel₀ hn0 (hT.symm.trans ?_)
  rw [Finset.sum_congr rfl fun p _ ↦ show
      (if (p.1 : ℤ) ∣ (m : ℤ) then
        (p.1 : ℂ) ^ (4 - 1 : ℤ) *
          (lqExp (weightFourFaber 1)).coeff ((m : ℤ) / (p.1 : ℤ) * (p.2 : ℤ))
      else 0) =
      if p.1 ∣ m then
        -((p.1 : ℂ) ^ 3 * ((p.2 * (m / p.1) : ℕ) : ℂ) ^ 3 *
          (lqExp e4MulE6DivDiscriminant).coeff (((p.2 * (m / p.1) : ℕ) : ℤ)))
      else 0 by
    by_cases hdv : p.1 ∣ m
    · rw [ite_eq_left (Int.ofNat_dvd.mpr hdv), ite_eq_left hdv,
        ← Int.natCast_ediv, ← Nat.cast_mul, laurentQExpansion_weightFourFaber_one_coeff,
        show (4 - 1 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, mul_comm (m / p.1) p.2,
        Int.cast_natCast]; ring
    · rw [ite_eq_right (mt Int.ofNat_dvd.mp hdv), ite_eq_right hdv],
    Nat.sum_divisorsAntidiagonal_ite_dvd (NeZero.ne n) m
      (fun a r ↦ -((a : ℂ) ^ 3 * (r : ℂ) ^ 3 * (lqExp e4MulE6DivDiscriminant).coeff (r : ℤ))),
    Nat.gcd_comm, Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdgcd := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
  rw [show m * n / d ^ 2 = n / d * (m / d) by
      rw [sq, mul_comm m n, Nat.div_mul_div_comm hdgcd.1 hdgcd.2],
    show (d : ℂ) ^ 3 * ((n / d * (m / d) : ℕ) : ℂ) ^ 3 = (n : ℂ) ^ 3 * ((m / d : ℕ) : ℂ) ^ 3 by
      rw [← mul_pow, ← mul_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc,
        Nat.mul_div_cancel' hdgcd.1], mul_assoc]

/-- For every `n : ℕ`, the $q^1$-coefficient of `weightFourFaber n` equals `-c(n)`. -/
theorem laurentQExpansion_weightFourFaber_coeff_one (n : ℕ) :
    (lqExp (weightFourFaber n)).coeff 1 = -(lqExp e4MulE6DivDiscriminant).coeff (n : ℤ) := by
  rcases n with _ | n
  · rw [weightFourFaber_zero, laurentQExpansion_of_analyticAt
      (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL),
      Nat.cast_zero, laurentQExpansion_e4MulE6DivDiscriminant_coeff_zero,
      show (1 : ℤ) = (1 : ℕ) from rfl, LaurentSeries.coeff_coe_powerSeries,
      E₄_qExpansion_coeff_one]; norm_num
  · simpa [Nat.gcd_one_right] using laurentQExpansion_weightFourFaber_coeff_natCast (n + 1) 1

/-- Convergent $q$-expansion of `weightFourFaber n τ - q ^ (-n)` at every `τ : ℍ` for `n ≥ 1`. -/
theorem hasSum_weightFourFaber_sub_inv_qParam_pow (n : ℕ) [NeZero n] (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (lqExp (weightFourFaber n)).coeff ((m + 1 : ℕ) : ℤ) * 𝕢 1 τ ^ (m + 1))
      (weightFourFaber n τ - 𝕢 1 τ ^ (-(n : ℤ))) := by
  let qInv : ℍ → ℂ := fun w ↦ 𝕢 1 w ^ (-(n : ℤ))
  let g : ℍ → ℂ := weightFourFaber n - qInv
  have h1fun : (fun w : ℍ ↦ 𝕢 1 w ^ n * qInv w) = 1 := by
    ext w; simp [qInv, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero n (Function.Periodic.qParam_ne_zero _))]
  have hqinv_an : AnalyticAt ℂ (cf fun w : ℍ ↦ 𝕢 1 w ^ n * qInv w) 0 := by
    rw [h1fun, cuspFunction_one]; exact analyticAt_const
  have hqinv_mer := meromorphicAt_of_analyticAt_qParam_pow_mul hqinv_an
  have hgmer := meromorphicAt_cuspFunction_sub (meromorphicAt_cuspFunction_weightFourFaber n)
    hqinv_mer
  have hglq : lqExp g = lqExp (weightFourFaber n) - HahnSeries.single (-(n : ℤ)) 1 := by
    rw [laurentQExpansion_sub (meromorphicAt_cuspFunction_weightFourFaber n) hqinv_mer,
      laurentQExpansion_eq_of_analyticAt_qParam_pow_mul one_pos hqinv_an,
      h1fun, UpperHalfPlane.qExpansion_one]; simp
  have hgan : AnalyticAt ℂ (cf g) 0 := by
    simpa only [pow_zero, one_mul] using
      analyticAt_cuspFunction_qParam_pow_mul hgmer (k := 0) (by
        rw [Nat.cast_zero, neg_zero, ← orderTop_laurentQExpansion hgmer,
          HahnSeries.le_orderTop_iff_forall]
        intro m hm
        rw [hglq, HahnSeries.coeff_sub,
          laurentQExpansion_weightFourFaber_coeff_of_nonpos n (WithTop.coe_lt_coe.mp hm).le,
          HahnSeries.coeff_single]; split_ifs <;> simp)
  have hgper : Function.Periodic (g ∘ ofComplex) 1 :=
    (periodic_of_SL_slash_eq (weightFourFaber_slash n)).sub fun z ↦ by
      have h1 := periodic_qParam_comp_ofComplex (h := 1) z
      simp only [qInv, Function.comp_apply, Complex.ofReal_one] at h1 ⊢; rw [h1]
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos hgper
    ((mdifferentiable_weightFourFaber n).sub
      ((show qInv = fun w : ℍ ↦ (𝕢 1 w ^ n)⁻¹ by ext w; simp [qInv, zpow_neg, zpow_natCast]).symm
        ▸ ((Function.Periodic.differentiable_qParam.mdifferentiable.comp
          mdifferentiable_coe).pow n).inv
            fun _ ↦ pow_ne_zero n (Function.Periodic.qParam_ne_zero _)))
    (isBoundedAtImInfty_of_analyticAt_cuspFunction hgper hgan) τ
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, show (qExpansion 1 g).coeff 0 = 0 by
      have h1 := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff 0)
        (laurentQExpansion_of_analyticAt hgan)
      rw [PowerSeries.coeff_coe, hglq, HahnSeries.coeff_sub,
        laurentQExpansion_weightFourFaber_coeff_of_nonpos n le_rfl, HahnSeries.coeff_single] at h1
      simpa [show (0 : ℤ) ≠ -(n : ℤ) by have := NeZero.ne n; omega] using h1.symm,
    zero_smul, sub_zero] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hcm := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff ((m + 1 : ℕ) : ℤ))
    (laurentQExpansion_of_analyticAt hgan)
  rw [LaurentSeries.coeff_coe_powerSeries, hglq, HahnSeries.coeff_sub,
    HahnSeries.coeff_single, ite_eq_right (by omega), sub_zero] at hcm
  rw [smul_eq_mul, ← hcm]

/-! ### 6. Bivariate Zagier Kernel Identity and Full Harvey--Moore Identity -/

private lemma coeff_shiftedJ_succ (k : ℕ) :
    shiftedJPowerSeries.coeff (k + 1) = (jLaurentIntCoeff k : ℂ) := by
  rw [shiftedJPowerSeries_def, map_add, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero k), zero_add, PowerSeries.coeff_mk]

private lemma laurentQExpansion_j_eq_simplePole :
    lqExp j = HahnSeries.single (-1) 1 +
      (PowerSeries.mk (fun k : ℕ ↦ (jLaurentIntCoeff k : ℂ)) : LaurentSeries ℂ) := by
  ext m; rw [HahnSeries.coeff_add, HahnSeries.coeff_single, PowerSeries.coeff_coe]
  rcases lt_trichotomy m (-1) with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, ite_eq_left (by omega), zero_add]
    exact laurentQExpansion_coeff_eq_zero_of_lt_neg
      (by rw [TauCeti.ModularForm.meromorphicOrderAt_cuspFunction_j]; rfl) hlt
  · simp [TauCeti.ModularForm.laurentQExpansion_j_coeff_neg_one]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.natAbs, by omega⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add, Int.natAbs_natCast,
      PowerSeries.coeff_mk, cast_jLaurentIntCoeff]

private lemma coeff_laurent_j_mul_weightFourFaber_nonpos (n : ℕ) {m : ℤ} (hm : m ≤ 0) :
    (lqExp (j * weightFourFaber n)).coeff m =
      (if m = -((n + 1 : ℕ) : ℤ) then 1 else 0) +
        (if m + (n : ℤ) < 0 then 0 else (jLaurentIntCoeff (m + (n : ℤ)).natAbs : ℂ)) +
        (if m = 0 then (lqExp (weightFourFaber n)).coeff 1 else 0) := by
  rw [laurentQExpansion_mul TauCeti.ModularForm.meromorphicAt_cuspFunction_j
      (meromorphicAt_cuspFunction_weightFourFaber n),
    laurentQExpansion_j_eq_simplePole, add_mul, HahnSeries.coeff_add,
    HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
    coeff_coe_powerSeries_mul_of_nonpos _
      (fun r hr ↦ laurentQExpansion_weightFourFaber_coeff_of_nonpos n hr) hm]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [ite_eq_right (by omega : (0 : ℤ) ≠ -((n + 1 : ℕ) : ℤ))]; simp [add_comm]
  · rw [ite_eq_right hlt.ne, add_zero,
      laurentQExpansion_weightFourFaber_coeff_of_nonpos n (by omega)]
    have heq : (m + 1 = -(n : ℤ)) ↔ (m = -((n + 1 : ℕ) : ℤ)) := by omega
    by_cases h : m = -((n + 1 : ℕ) : ℤ)
    · rw [ite_eq_left (heq.mpr h), ite_eq_left h]; split_ifs <;> simp
    · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]; split_ifs <;> simp

private lemma meromorphicAt_and_lqExp_jConv (n : ℕ) :
    MeromorphicAt (cf
        (∑ r ∈ Finset.range (n + 1), (jLaurentIntCoeff r : ℂ) • weightFourFaber (n - r))) 0 ∧
      lqExp (∑ r ∈ Finset.range (n + 1), (jLaurentIntCoeff r : ℂ) • weightFourFaber (n - r)) =
        ∑ r ∈ Finset.range (n + 1), (jLaurentIntCoeff r : ℂ) • lqExp (weightFourFaber (n - r)) := by
  have h := meromorphicAt_and_laurentQExpansion_finset_sum (Finset.range (n + 1))
    (fun r ↦ (jLaurentIntCoeff r : ℂ) • weightFourFaber (n - r)) fun r _ ↦
      meromorphicAt_cuspFunction_smul _ (meromorphicAt_cuspFunction_weightFourFaber (n - r))
  exact ⟨h.1, h.2.trans (Finset.sum_congr rfl fun r _ ↦
    laurentQExpansion_smul (meromorphicAt_cuspFunction_weightFourFaber (n - r)) _)⟩

private lemma weightFourFaber_generating_step (n : ℕ) :
    weightFourFaber (n + 1) +
        (∑ r ∈ Finset.range (n + 1), (jLaurentIntCoeff r : ℂ) • weightFourFaber (n - r)) -
        j * weightFourFaber n =
      ((lqExp e4MulE6DivDiscriminant).coeff (n : ℤ)) • ⇑E₄ := by
  let S : ℍ → ℂ := ∑ r ∈ Finset.range (n + 1), (jLaurentIntCoeff r : ℂ) • weightFourFaber (n - r)
  let G : ℍ → ℂ := weightFourFaber (n + 1) + S - j * weightFourFaber n
  have hSmer := meromorphicAt_and_lqExp_jConv n
  have hjF_mer := meromorphicAt_cuspFunction_mul
    TauCeti.ModularForm.meromorphicAt_cuspFunction_j (meromorphicAt_cuspFunction_weightFourFaber n)
  have hGmer := meromorphicAt_cuspFunction_sub
    (meromorphicAt_cuspFunction_add (meromorphicAt_cuspFunction_weightFourFaber (n + 1)) hSmer.1)
    hjF_mer
  have hGcoeff {m : ℤ} (hm : m ≤ 0) :
      (lqExp G).coeff m = if m = 0 then (lqExp e4MulE6DivDiscriminant).coeff (n : ℤ) else 0 := by
    rw [show G = weightFourFaber (n + 1) + S - j * weightFourFaber n from rfl,
      laurentQExpansion_sub
        (meromorphicAt_cuspFunction_add (meromorphicAt_cuspFunction_weightFourFaber (n + 1))
          hSmer.1) hjF_mer,
      laurentQExpansion_add (meromorphicAt_cuspFunction_weightFourFaber (n + 1)) hSmer.1,
      HahnSeries.coeff_sub, HahnSeries.coeff_add, hSmer.2, HahnSeries.coeff_sum,
      laurentQExpansion_weightFourFaber_coeff_of_nonpos (n + 1) hm,
      coeff_laurent_j_mul_weightFourFaber_nonpos n hm]
    have hSval :
        (∑ r ∈ Finset.range (n + 1),
          ((jLaurentIntCoeff r : ℂ) • lqExp (weightFourFaber (n - r))).coeff m) =
        if m + (n : ℤ) < 0 then 0 else (jLaurentIntCoeff (m + (n : ℤ)).natAbs : ℂ) := by
      simp_rw [HahnSeries.coeff_smul, smul_eq_mul,
        laurentQExpansion_weightFourFaber_coeff_of_nonpos _ hm]
      split_ifs with hlt
      · exact Finset.sum_eq_zero fun r hr ↦ by
          have := Finset.mem_range.mp hr; rw [ite_eq_right (by omega), mul_zero]
      · set r0 : ℕ := (m + (n : ℤ)).natAbs
        rw [Finset.sum_eq_single r0 (fun r hr hne ↦ by
            have := Finset.mem_range.mp hr; rw [ite_eq_right (by omega), mul_zero])
          (absurd (Finset.mem_range.mpr (by omega))), ite_eq_left (by omega), mul_one]
    rw [hSval, laurentQExpansion_weightFourFaber_coeff_one n]; split_ifs <;> ring
  have hGeq := eq_smul_E₄_of_weight_four_neg_coeff_zero (g := G)
    (((mdifferentiable_weightFourFaber (n + 1)).add
      (MDifferentiable.sum fun r _ ↦ (mdifferentiable_weightFourFaber (n - r)).const_smul _)).sub
      (TauCeti.ModularForm.j_mdifferentiable.mul (mdifferentiable_weightFourFaber n)))
    (fun γ ↦ by
      have hj0 : j ∣[(0 : ℤ)] γ = j := by
        ext w; rw [ModularForm.SL_slash_apply, TauCeti.ModularForm.j_smul_SL2Z, neg_zero, zpow_zero,
          mul_one]
      have hjF := ModularForm.mul_slash_SL2 0 4 γ j (weightFourFaber n)
      simp only [zero_add, hj0, weightFourFaber_slash] at hjF
      rw [show G = weightFourFaber (n + 1) + S - j * weightFourFaber n from rfl,
        SlashAction.sub_slash, SlashAction.add_slash, weightFourFaber_slash, hjF,
        show S = ∑ r ∈ Finset.range (n + 1), _ from rfl, SlashAction.sum_slash]
      congr 2; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [ModularForm.SL_smul_slash, weightFourFaber_slash])
    hGmer fun m hm ↦ by rw [hGcoeff hm.le, ite_eq_right hm.ne]
  rwa [hGcoeff le_rfl, ite_eq_left rfl] at hGeq

private lemma coeff_mk_mul_shiftedJ_sub {R : Type*} [CommRing R] (φ : ℂ →+* R) (a : ℕ → R)
    (b : R) (n : ℕ) :
    PowerSeries.coeff (n + 1)
        ((PowerSeries.mk a) * (PowerSeries.map φ shiftedJPowerSeries -
          PowerSeries.C b * PowerSeries.X)) =
      a (n + 1) + (∑ r ∈ Finset.range (n + 1), φ (jLaurentIntCoeff r : ℂ) * a (n - r)) -
        b * a n := by
  rw [mul_sub, map_sub, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    show shiftedJPowerSeries.coeff 0 = 1 by simp [shiftedJPowerSeries_def], map_one, mul_one,
    add_comm, mul_comm (PowerSeries.C b), ← mul_assoc, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, mul_comm (a n) b]
  congr 2; rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have := Finset.mem_range.mp hr
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_map,
    show n + 1 - (n + 1 - 1 - r) = r + 1 by omega, show n + 1 - 1 - r = n - r by omega,
    coeff_shiftedJ_succ, mul_comm]

/-- **Formal bivariate Zagier kernel identity** in `PowerSeries ℂ`: for every `τ₂ : ℍ`,
`(∑_{n ≥ 0} F_n(τ₂) q₁^n) * (q₁ j(q₁) - j(τ₂) q₁) = E_4(τ₂) * (q₁ f(q₁))`. -/
theorem weightFourFaber_generating_series_mul (τ₂ : ℍ) :
    (PowerSeries.mk fun n ↦ weightFourFaber n τ₂) *
        (shiftedJPowerSeries - PowerSeries.C (j τ₂) * PowerSeries.X) =
      PowerSeries.C (E₄ τ₂) * shiftedHarveyMooreSeries := by
  refine PowerSeries.ext fun k ↦ ?_; rcases k with _ | n
  · simp [shiftedJPowerSeries_def]
  · have h := coeff_mk_mul_shiftedJ_sub (RingHom.id ℂ) (fun m ↦ weightFourFaber m τ₂) (j τ₂) n
    simp only [PowerSeries.map_id, id_eq, RingHom.id_apply] at h
    rw [h, PowerSeries.coeff_C_mul, coeff_shiftedHarveyMooreSeries,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, mul_comm (E₄ τ₂)]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (weightFourFaber_generating_step n) τ₂

/-- Every `SL(2, ℤ)`-orbit in `ℍ` has bounded imaginary part. -/
theorem exists_im_smul_le (τ₂ : ℍ) : ∃ M : ℝ, ∀ γ : SL(2, ℤ), (γ • τ₂).im ≤ M :=
  let ⟨γ₀, hγ₀⟩ := ModularGroup.exists_max_im τ₂; ⟨(γ₀ • τ₂).im, hγ₀⟩

/-- For every `τ₂ : ℍ`, `{τ₁ | ∀ γ : SL(2, ℤ), (γ • τ₂).im < τ₁.im}` is nonempty. -/
theorem exists_forall_im_smul_lt (τ₂ : ℍ) : ∃ τ₁ : ℍ, ∀ γ : SL(2, ℤ), (γ • τ₂).im < τ₁.im := by
  obtain ⟨γ₀, hγ₀⟩ := ModularGroup.exists_max_im τ₂
  have hpos : 0 < (γ₀ • τ₂).im + 1 := by linarith [(γ₀ • τ₂).im_pos]
  exact ⟨⟨Complex.I * (((γ₀ • τ₂).im + 1 : ℝ) : ℂ), by simpa using hpos⟩,
    fun γ ↦ by simpa using lt_of_le_of_lt (hγ₀ γ) (lt_add_one _)⟩

/-- **Analytic Zagier kernel identity**: whenever `∀ γ : SL(2, ℤ), (γ • τ₂).im < τ₁.im`,
`∑_{n=0}^∞ F_n(τ₂) q₁^n = f(τ₁) E_4(τ₂) / (j(τ₁) - j(τ₂))`. -/
theorem hasSum_weightFourFaber_eq_harveyMoore_kernel {τ₁ τ₂ : ℍ}
    (hdom : ∀ γ : SL(2, ℤ), (γ • τ₂).im < τ₁.im) :
    HasSum (fun n : ℕ ↦ weightFourFaber n τ₂ * 𝕢 1 τ₁ ^ n)
      (e4MulE6DivDiscriminant τ₁ * E₄ τ₂ / (j τ₁ - j τ₂)) := by
  obtain ⟨γ₀, hγ₀⟩ := ModularGroup.exists_max_im τ₂
  set A : ℝ := (γ₀ • τ₂).im
  have hApos : 0 < A := (γ₀ • τ₂).im_pos
  let K : ℍ → ℂ := fun z ↦ e4MulE6DivDiscriminant z * E₄ τ₂ / (j z - j τ₂)
  have hjne {z : ℍ} (hz : A < z.im) : j z - j τ₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    obtain ⟨γ, hγ⟩ := TauCeti.ModularGroup.j_eq_j_iff.mp h.symm
    have hle := hγ₀ γ; rw [hγ] at hle; linarith
  have hKper (z : ℍ) (_ : A < z.im) : K ((1 : ℝ) +ᵥ z) = K z := by
    simp only [K, periodic_comp_ofComplex_iff.mp periodic_e4MulE6DivDiscriminant z,
      show j ((1 : ℝ) +ᵥ z) = j z by
        rw [← modular_T_smul]; exact TauCeti.ModularForm.j_smul_SL2Z ModularGroup.T z]
  have hKdiff : DifferentiableOn ℂ (cf K) (Metric.ball 0 (Real.exp (-2 * Real.pi * A / 1))) :=
    differentiableOn_cuspFunction_of_lt_im one_pos hApos.le hKper
      (fun z hz ↦ ((mdifferentiable_e4MulE6DivDiscriminant z).mul mdifferentiableAt_const).div
        ((TauCeti.ModularForm.j_mdifferentiable z).sub mdifferentiableAt_const) (hjne hz))
      (by
        have hdiv := (tendsto_qParam_mul_e4MulE6DivDiscriminant_atImInfty.mul
          (tendsto_const_nhds (x := E₄ τ₂))).div
          (TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty.sub
            ((tendsto_const_nhds (x := j τ₂)).mul (qParam_tendsto_atImInfty one_pos))) (by norm_num)
        simp only [one_mul, mul_zero, sub_zero, div_one] at hdiv
        exact (hdiv.congr' ((atImInfty_mem _).mpr ⟨A + 1, fun z hz ↦ by
          change (𝕢 1 z * e4MulE6DivDiscriminant z * E₄ τ₂) / (𝕢 1 z * j z - j τ₂ * 𝕢 1 z) = K z
          have hne := hjne (by linarith); simp only [K]
          field_simp [Function.Periodic.qParam_ne_zero, hne]⟩)).isBigO_one ℝ)
  have hKan : AnalyticAt ℂ (cf K) 0 :=
    (hKdiff.analyticOnNhd Metric.isOpen_ball) 0 (by simp [Metric.mem_ball, Real.exp_pos])
  have hqj := TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j
  have hq := analyticAt_cuspFunction_qParam 1
  have hcq := analyticAt_cuspFunction_smul (j τ₂) hq
  have hfunB : (fun z : ℍ ↦ 𝕢 1 z * j z - j τ₂ * 𝕢 1 z) =
      (fun z : ℍ ↦ 𝕢 1 z * j z) - (j τ₂) • fun z : ℍ ↦ 𝕢 1 z := by ext z; simp
  have hB_eq : qExpansion 1 (fun z : ℍ ↦ 𝕢 1 z * j z - j τ₂ * 𝕢 1 z) =
      shiftedJPowerSeries - PowerSeries.C (j τ₂) * PowerSeries.X := by
    rw [hfunB, UpperHalfPlane.qExpansion_sub hqj hcq, UpperHalfPlane.qExpansion_smul hq,
      qExpansion_qParam one_pos, PowerSeries.smul_eq_C_mul]
    congr 1; refine PowerSeries.ext fun k ↦ ?_; rcases k with _ | k
    · simp [TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero, shiftedJPowerSeries_def]
    · rw [coeff_shiftedJ_succ, cast_jLaurentIntCoeff,
        show (k : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 by omega,
        TauCeti.ModularForm.laurentQExpansion_j_coeff_natCast_sub_one]
  have hqK : qExpansion 1 K = PowerSeries.mk fun n ↦ weightFourFaber n τ₂ := by
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [shiftedJPowerSeries_def]))
      |>.mul_right_cancel (Eq.trans ?_ (weightFourFaber_generating_series_mul τ₂).symm)
    rw [← hB_eq, ← UpperHalfPlane.qExpansion_mul hKan (hfunB.symm ▸ analyticAt_cuspFunction_sub hqj
      hcq), shiftedHarveyMooreSeries_eq_qExpansion, ← PowerSeries.smul_eq_C_mul,
      ← UpperHalfPlane.qExpansion_smul analyticAt_cuspFunction_qParam_mul_e4MulE6DivDiscriminant]
    refine qExpansion_congr ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * A / 1)))]
      with q hq0 hqA
    have hq0' : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
    have him : A < (Function.Periodic.invQParam 1 q).im := by
      have : ‖q‖ < Real.exp (-2 * Real.pi * A / 1) := mem_ball_zero_iff.mp hqA
      rwa [← Function.Periodic.norm_qParam_lt_iff one_pos,
        Function.Periodic.qParam_right_inv one_ne_zero hq0']
    rw [cuspFunction_of_ne_zero hq0', cuspFunction_of_ne_zero hq0',
      ofComplex_apply_of_im_pos (hApos.trans him)]
    have hne := hjne (z := ⟨Function.Periodic.invQParam 1 q, hApos.trans him⟩) him
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, K]; field_simp [hne]
  have hts := Complex.hasSum_taylorSeries_on_ball hKdiff
    (by rw [Metric.mem_ball, dist_zero_right]
        exact (Function.Periodic.norm_qParam_lt_iff one_pos A (τ₁ : ℂ)).mpr (hdom γ₀))
  have hKval : cf K (𝕢 1 (τ₁ : ℂ)) = K τ₁ := cuspFunction_qParam_of_lt_im one_pos hKper (hdom γ₀)
  rw [hKval] at hts
  refine hts.congr_fun fun n ↦ ?_
  have hcn : (qExpansion 1 K).coeff n = weightFourFaber n τ₂ := by rw [hqK, PowerSeries.coeff_mk]
  rw [UpperHalfPlane.qExpansion_coeff] at hcn; simp only [sub_zero, smul_eq_mul]; rw [← hcn]; ring

/-- **Formal bivariate Harvey--Moore / Zagier kernel identity** in
`PowerSeries (LaurentSeries ℂ)`. -/
theorem laurentQExpansion_weightFourFaber_generating_mul_sub :
    (PowerSeries.mk fun n ↦ lqExp (weightFourFaber n)) *
        (PowerSeries.map HahnSeries.C shiftedJPowerSeries -
          PowerSeries.C (lqExp j) * PowerSeries.X) =
      PowerSeries.C (lqExp E₄) * PowerSeries.map HahnSeries.C shiftedHarveyMooreSeries := by
  have hE₄_an := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  refine PowerSeries.ext fun k ↦ ?_; rcases k with _ | n
  · rw [mul_sub, map_sub, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_mk, PowerSeries.coeff_map,
      show shiftedJPowerSeries.coeff 0 = 1 by simp [shiftedJPowerSeries_def], map_one, mul_one,
      mul_comm (PowerSeries.C (lqExp j)), ← mul_assoc, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_zero_mul_X, zero_mul, sub_zero, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, coeff_shiftedHarveyMooreSeries, Nat.cast_zero, zero_sub,
      laurentQExpansion_e4MulE6DivDiscriminant_coeff_neg_one, map_one, mul_one,
      weightFourFaber_zero]
  · rw [coeff_mk_mul_shiftedJ_sub HahnSeries.C (fun m ↦ lqExp (weightFourFaber m)) (lqExp j) n,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_map, coeff_shiftedHarveyMooreSeries,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, mul_comm (lqExp E₄), HahnSeries.C_mul_eq_smul]
    simp_rw [HahnSeries.C_mul_eq_smul]
    have hSmer := meromorphicAt_and_lqExp_jConv n
    have hjF_mer := meromorphicAt_cuspFunction_mul TauCeti.ModularForm.meromorphicAt_cuspFunction_j
      (meromorphicAt_cuspFunction_weightFourFaber n)
    have h := congrArg lqExp (weightFourFaber_generating_step n)
    rwa [laurentQExpansion_sub
        (meromorphicAt_cuspFunction_add (meromorphicAt_cuspFunction_weightFourFaber (n + 1))
          hSmer.1) hjF_mer,
      laurentQExpansion_add (meromorphicAt_cuspFunction_weightFourFaber (n + 1)) hSmer.1,
      hSmer.2, laurentQExpansion_mul TauCeti.ModularForm.meromorphicAt_cuspFunction_j
        (meromorphicAt_cuspFunction_weightFourFaber n),
      laurentQExpansion_smul hE₄_an.meromorphicAt] at h

/-- Inner `HasSum` for the Harvey--Moore double sum at each positive `n` and every `τ₂ : ℍ`. -/
theorem hasSum_harveyMoore_inner (n : ℕ) [NeZero n] (τ₂ : ℍ) :
    HasSum (fun m : ℕ ↦ (∑ d ∈ (Nat.gcd n (m + 1)).divisors, (((m + 1) / d : ℕ) : ℂ) ^ 3 *
      (lqExp e4MulE6DivDiscriminant).coeff (((n / d * ((m + 1) / d) : ℕ) : ℤ))) * 𝕢 1 τ₂ ^ (m + 1))
      (𝕢 1 τ₂ ^ (-(n : ℤ)) - weightFourFaber n τ₂) := by
  have h := (hasSum_weightFourFaber_sub_inv_qParam_pow n τ₂).neg; rw [neg_sub] at h
  exact h.congr_fun fun m ↦ by
    rw [laurentQExpansion_weightFourFaber_coeff_natCast n (m + 1), neg_mul, neg_neg]

/-- Outer `HasSum` for the Harvey--Moore identity in `∀ γ : SL(2, ℤ), (γ • τ₂).im < τ₁.im`. -/
theorem hasSum_harveyMoore_outer {τ₁ τ₂ : ℍ} (hdom : ∀ γ : SL(2, ℤ), (γ • τ₂).im < τ₁.im) :
    HasSum (fun n : ℕ ↦ (∑' m : ℕ, (∑ d ∈ (Nat.gcd (n + 1) (m + 1)).divisors,
      (((m + 1) / d : ℕ) : ℂ) ^ 3 * (lqExp e4MulE6DivDiscriminant).coeff
        ((((n + 1) / d * ((m + 1) / d) : ℕ) : ℤ))) * 𝕢 1 τ₂ ^ (m + 1)) * 𝕢 1 τ₁ ^ (n + 1))
      (𝕢 1 τ₁ / (𝕢 1 τ₂ - 𝕢 1 τ₁) + E₄ τ₂ -
        e4MulE6DivDiscriminant τ₁ * E₄ τ₂ / (j τ₁ - j τ₂)) := by
  have hker := hasSum_weightFourFaber_eq_harveyMoore_kernel hdom
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, weightFourFaber_zero, pow_zero, mul_one]
    at hker
  have hlt : (τ₂ : ℂ).im < (τ₁ : ℂ).im := by simpa using hdom 1
  have hq2_ne : 𝕢 1 (τ₂ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hnorm : ‖𝕢 1 (τ₁ : ℂ) / 𝕢 1 (τ₂ : ℂ)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hq2_ne),
      Function.Periodic.norm_qParam, Function.Periodic.norm_qParam]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hgeom : HasSum (fun n : ℕ ↦ 𝕢 1 (τ₂ : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) * 𝕢 1 (τ₁ : ℂ) ^ (n + 1))
      (𝕢 1 (τ₁ : ℂ) / (𝕢 1 (τ₂ : ℂ) - 𝕢 1 (τ₁ : ℂ))) := by
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (𝕢 1 (τ₁ : ℂ) / 𝕢 1 (τ₂ : ℂ))
    have hne : 𝕢 1 (τ₂ : ℂ) - 𝕢 1 (τ₁ : ℂ) ≠ 0 := fun h ↦ by
      rw [(sub_eq_zero.mp h).symm, div_self hq2_ne, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    rw [show (𝕢 1 (τ₁ : ℂ) / 𝕢 1 (τ₂ : ℂ)) * (1 - 𝕢 1 (τ₁ : ℂ) / 𝕢 1 (τ₂ : ℂ))⁻¹ =
        𝕢 1 (τ₁ : ℂ) / (𝕢 1 (τ₂ : ℂ) - 𝕢 1 (τ₁ : ℂ)) by field_simp [hq2_ne, hne]] at hg
    exact hg.congr_fun fun n ↦ by rw [← pow_succ', div_pow, zpow_neg, zpow_natCast, div_eq_inv_mul]
  have hdiff := hgeom.sub hker
  rw [show 𝕢 1 (τ₁ : ℂ) / (𝕢 1 (τ₂ : ℂ) - 𝕢 1 (τ₁ : ℂ)) -
      (e4MulE6DivDiscriminant τ₁ * E₄ τ₂ / (j τ₁ - j τ₂) - E₄ τ₂) =
      𝕢 1 (τ₁ : ℂ) / (𝕢 1 (τ₂ : ℂ) - 𝕢 1 (τ₁ : ℂ)) + E₄ τ₂ -
        e4MulE6DivDiscriminant τ₁ * E₄ τ₂ / (j τ₁ - j τ₂) by ring] at hdiff
  exact hdiff.congr_fun fun n ↦ by rw [(hasSum_harveyMoore_inner (n + 1) τ₂).tsum_eq, sub_mul]

/-- **The Harvey--Moore identity**: for `τ₁, τ₂ : ℍ` with `∀ γ : SL(2, ℤ), (γ • τ₂).im < τ₁.im`,
$f(\tau_1) E_4(\tau_2) / (j(\tau_1) - j(\tau_2)) = q_1 / (q_2 - q_1) + E_4(\tau_2)
- \sum_{n \ge 1} \sum_{m \ge 1} \sum_{d \mid \gcd(n, m)} (m / d)^3 c(n m / d^2)\, q_2^m q_1^n$. -/
theorem harveyMoore_identity {τ₁ τ₂ : ℍ} (hdom : ∀ γ : SL(2, ℤ), (γ • τ₂).im < τ₁.im) :
    e4MulE6DivDiscriminant τ₁ * E₄ τ₂ / (j τ₁ - j τ₂) =
      𝕢 1 τ₁ / (𝕢 1 τ₂ - 𝕢 1 τ₁) + E₄ τ₂ -
        ∑' n : ℕ, (∑' m : ℕ, (∑ d ∈ (Nat.gcd (n + 1) (m + 1)).divisors,
          (((m + 1) / d : ℕ) : ℂ) ^ 3 * (lqExp e4MulE6DivDiscriminant).coeff
            ((((n + 1) / d * ((m + 1) / d) : ℕ) : ℤ))) * 𝕢 1 τ₂ ^ (m + 1)) * 𝕢 1 τ₁ ^ (n + 1) := by
  linear_combination (hasSum_harveyMoore_outer hdom).tsum_eq

/-- **Polar sign witness**: for `τ₂.im < τ₁.im`, `q₁ / (q₂ - q₁) ≠ q₁ / (q₁ - q₂)`. -/
theorem harveyMoore_polar_sign_ne {τ₁ τ₂ : ℍ} (h : τ₂.im < τ₁.im) :
    𝕢 1 (τ₁ : ℂ) / (𝕢 1 (τ₂ : ℂ) - 𝕢 1 (τ₁ : ℂ)) ≠
      𝕢 1 (τ₁ : ℂ) / (𝕢 1 (τ₁ : ℂ) - 𝕢 1 (τ₂ : ℂ)) := by
  have hlt : (τ₂ : ℂ).im < (τ₁ : ℂ).im := h
  have hnorm_lt : ‖𝕢 1 (τ₁ : ℂ)‖ < ‖𝕢 1 (τ₂ : ℂ)‖ := by
    rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hne : 𝕢 1 (τ₂ : ℂ) - 𝕢 1 (τ₁ : ℂ) ≠ 0 := fun h0 ↦
    lt_irrefl _ ((sub_eq_zero.mp h0).symm ▸ hnorm_lt)
  intro heq
  rw [show 𝕢 1 (τ₁ : ℂ) / (𝕢 1 (τ₁ : ℂ) - 𝕢 1 (τ₂ : ℂ)) =
      -(𝕢 1 (τ₁ : ℂ) / (𝕢 1 (τ₂ : ℂ) - 𝕢 1 (τ₁ : ℂ))) by rw [← div_neg, neg_sub]] at heq
  have hzero : 𝕢 1 (τ₁ : ℂ) / (𝕢 1 (τ₂ : ℂ) - 𝕢 1 (τ₁ : ℂ)) = 0 :=
    mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination heq)
  exact div_ne_zero (Function.Periodic.qParam_ne_zero _) hne hzero

/-- **Refutation of the opposite-sign polar term**: replacing `q₁ / (q₂ - q₁)` by
`q₁ / (q₁ - q₂)` makes the Harvey--Moore identity false on the Zagier region. -/
theorem harveyMoore_identity_wrong_sign_false {τ₁ τ₂ : ℍ}
    (hdom : ∀ γ : SL(2, ℤ), (γ • τ₂).im < τ₁.im) :
    e4MulE6DivDiscriminant τ₁ * E₄ τ₂ / (j τ₁ - j τ₂) ≠
      𝕢 1 τ₁ / (𝕢 1 τ₁ - 𝕢 1 τ₂) + E₄ τ₂ -
        ∑' n : ℕ, (∑' m : ℕ, (∑ d ∈ (Nat.gcd (n + 1) (m + 1)).divisors,
          (((m + 1) / d : ℕ) : ℂ) ^ 3 * (lqExp e4MulE6DivDiscriminant).coeff
            ((((n + 1) / d * ((m + 1) / d) : ℕ) : ℤ))) * 𝕢 1 τ₂ ^ (m + 1)) * 𝕢 1 τ₁ ^ (n + 1) := by
  rw [harveyMoore_identity hdom]
  exact fun heq ↦ harveyMoore_polar_sign_ne (by simpa using hdom 1) (by linear_combination heq)

end ModularForm

end
