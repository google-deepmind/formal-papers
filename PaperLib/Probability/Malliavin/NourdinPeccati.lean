module

public import PaperLib.Probability.Malliavin.ClarkOconeStein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.Malliavin.DerivativeSkorokhod.ChainRule
import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
import PaperLib.Probability.SteinMethod.NormalEquation.Basic
import PaperLib.Probability.SteinMethod.NormalEquation.Characterization
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Malliavin–Stein Covariance Identity and Nourdin–Peccati Normal Approximation Bounds

Spectral theory of `ProbabilityTheory.pseudoInvOU` (`K_OU = (-L)⁻¹`), inverse-OU Dirichlet duality
on `D^{1,2}(γ^ι)`, the Malliavin–Stein covariance identity, single Wiener chaos specializations of
`ProbabilityTheory.malliavinSteinWeight`, and unconditional Nourdin–Peccati `C¹`, Lipschitz, and
`1`-Wasserstein normal approximation bounds with `[Nonempty ι]` separation witnesses.

## Main declarations

* **Spectral `pseudoInvOU` & Dirichlet duality**: `ProbabilityTheory.norm_pseudoInvOU_le_one`,
  `ProbabilityTheory.isSelfAdjoint_pseudoInvOU`, `ProbabilityTheory.inner_pseudoInvOU_left`,
  `ProbabilityTheory.pseudoInvOU_const`, `ProbabilityTheory.pseudoInvOU_zero_chaos`,
  `ProbabilityTheory.integral_pseudoInvOU_eq_zero`, `ProbabilityTheory.wienerChaosProj_pseudoInvOU`,
  `ProbabilityTheory.pseudoInvOU_wienerChaosProj`,
  `ProbabilityTheory.pseudoInvOU_eq_inv_smul_of_mem_wienerChaosSubmodule`,
  `ProbabilityTheory.inMalliavinSobolev_pseudoInvOU`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_malliavinDeriv_pseudoInvOU`,
  `ProbabilityTheory.sum_norm_malliavinDeriv_pseudoInvOU_sq_le_variance`,
  `ProbabilityTheory.sum_integral_hasMalliavinDerivative_mul_pseudoInvOU_eq`,
  `ProbabilityTheory.sum_integral_malliavinDeriv_mul_pseudoInvOU_eq`.
* **Malliavin–Stein covariance & chaos**:
  `ProbabilityTheory.integral_malliavinSteinWeight_eq_integral_sq`,
  `ProbabilityTheory.integral_malliavinSteinWeight_eq_variance`,
  `ProbabilityTheory.integral_mul_comp_eq_integral_deriv_comp_mul_malliavinSteinWeight`,
  `ProbabilityTheory.inMalliavinSobolev_of_mem_wienerChaosSubmodule`,
  `ProbabilityTheory.integral_eq_zero_of_mem_wienerChaosSubmodule`,
  `ProbabilityTheory.malliavinDeriv_pseudoInvOU_of_mem_wienerChaosSubmodule`,
  `ProbabilityTheory.malliavinSteinWeight_ae_eq_of_mem_wienerChaosSubmodule`.
* **Nourdin–Peccati bounds & witnesses**:
  `ProbabilityTheory.abs_integral_comp_sub_gaussianReal_le_of_stein_eq`,
  `ProbabilityTheory.hasFiniteMoment_one_map_lp`,
  `ProbabilityTheory.hasFiniteMoment_one_gaussianReal`,
  `ProbabilityTheory.wassersteinEDist_one_map_gaussianReal_le_of_contDiff_lipschitz`,
  `ProbabilityTheory.integral_abs_one_sub_malliavinSteinWeight_le_sqrt`,
  `ProbabilityTheory.abs_integral_comp_sub_gaussianReal_le_sqrt_two_div_pi`,
  `ProbabilityTheory.abs_integral_comp_sub_gaussianReal_le_two_mul`,
  `ProbabilityTheory.abs_integral_map_sub_gaussianReal_le_of_lipschitzWith_one`,
  `ProbabilityTheory.abs_integral_map_sub_gaussianReal_le_of_lipschitzWith`,
  `ProbabilityTheory.wassersteinEDist_one_map_gaussianReal_le`,
  `ProbabilityTheory.wassersteinEDist_one_map_gaussianReal_le_integral_abs`,
  `ProbabilityTheory.wassersteinEDist_one_map_gaussianReal_le_sqrt_integral_sq`,
  `ProbabilityTheory.wassersteinEDist_one_map_gaussianReal_le_of_mem_wienerChaosSubmodule`,
  `ProbabilityTheory.exists_malliavinSteinWeight_eq_one_and_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology lp

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

/-! ### 1. Spectral Properties of `pseudoInvOU` -/

section SpectralPseudoInvOU

variable {ι : Type*} [Fintype ι]

/-- `pseudoInvOU ι` is a linear contraction on `L²(γ^ι)`: `‖pseudoInvOU ι‖ ≤ 1`. -/
theorem norm_pseudoInvOU_le_one : ‖pseudoInvOU ι‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦ ?_
  rw [one_mul, ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr.norm_map (pseudoInvOU ι F),
    ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr.norm_map F]
  refine lp.norm_mono two_ne_zero fun a ↦ ?_
  rw [gaussianHermitePiBasis_repr_pseudoInvOU]
  split_ifs with h0
  · simp
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpos : (1 : ℝ) ≤ (multiIndexDeg a : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpos) (norm_nonneg _)).trans_eq
      (one_mul _)

/-- Symmetric inner-product pairing for `pseudoInvOU ι` on `L²(γ^ι)`. -/
theorem inner_pseudoInvOU_left (F G : Lp ℝ 2 γ^[ι]) :
    inner ℝ (pseudoInvOU ι F) G = inner ℝ F (pseudoInvOU ι G) := by
  let b := TauCeti.gaussianHermitePiBasis ℝ ι
  rw [← b.repr.inner_map_map (pseudoInvOU ι F) G,
    ← b.repr.inner_map_map F (pseudoInvOU ι G), lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun a ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  dsimp only [b]
  rw [gaussianHermitePiBasis_repr_pseudoInvOU, gaussianHermitePiBasis_repr_pseudoInvOU]
  split_ifs <;> ring

/-- `pseudoInvOU ι` is self-adjoint on `L²(γ^ι)`. -/
theorem isSelfAdjoint_pseudoInvOU : IsSelfAdjoint (pseudoInvOU ι) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr inner_pseudoInvOU_left

/-- `pseudoInvOU ι` annihilates the zeroth Wiener chaos projection. -/
@[simp]
theorem pseudoInvOU_zero_chaos (F : Lp ℝ 2 γ^[ι]) :
    pseudoInvOU ι (wienerChaosProj ι 0 F) = 0 := by
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective
  ext a
  rw [gaussianHermitePiBasis_repr_pseudoInvOU, map_zero, FunLike.coe_zero, Pi.zero_apply]
  split_ifs with h0
  · rfl
  · have ha : a ∉ multiIndexFiber ι 0 := by
      rw [mem_multiIndexFiber_iff, ← multiIndexDeg_apply]
      exact h0
    rw [gaussianHermitePiBasis_repr_wienerChaosProj, ite_eq_right ha, mul_zero]

/-- `pseudoInvOU ι` annihilates constant functions in `L²(γ^ι)`. -/
@[simp]
theorem pseudoInvOU_const (c : ℝ) : pseudoInvOU ι (Lp.const 2 γ^[ι] c) = 0 := by
  have hproj : wienerChaosProj ι 0 (Lp.const 2 γ^[ι] c) = Lp.const 2 γ^[ι] c := by
    rw [wienerChaosProj_zero_apply]
    congr 1
    rw [integral_congr_ae (Lp.coeFn_const 2 γ^[ι] c)]
    simp
  rw [← hproj, pseudoInvOU_zero_chaos]

/-- Every element in the range of `pseudoInvOU ι` is centered under `γ^ι`. -/
@[simp]
theorem integral_pseudoInvOU_eq_zero (F : Lp ℝ 2 γ^[ι]) :
    ∫ x, pseudoInvOU ι F x ∂γ^[ι] = 0 := by
  rw [← gaussianHermitePiBasis_repr_zero, gaussianHermitePiBasis_repr_pseudoInvOU,
    multiIndexDeg_zero, ite_eq_left rfl]

/-- Commutation of `wienerChaosProj ι n` with `pseudoInvOU ι`:
`wienerChaosProj ι n (pseudoInvOU ι F) = if n = 0 then 0 else n⁻¹ • wienerChaosProj ι n F`. -/
theorem wienerChaosProj_pseudoInvOU (n : ℕ) (F : Lp ℝ 2 γ^[ι]) :
    wienerChaosProj ι n (pseudoInvOU ι F) =
      if n = 0 then 0 else (n : ℝ)⁻¹ • wienerChaosProj ι n F := by
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective
  ext a
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, gaussianHermitePiBasis_repr_wienerChaosProj,
      gaussianHermitePiBasis_repr_pseudoInvOU, map_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases ha : a ∈ multiIndexFiber ι 0
    · have h0 : multiIndexDeg a = 0 := by
        rw [multiIndexDeg_apply]; exact mem_multiIndexFiber_iff.mp ha
      rw [ite_eq_left ha, ite_eq_left h0]
    · rw [ite_eq_right ha]
  · rw [ite_eq_right hn, gaussianHermitePiBasis_repr_wienerChaosProj,
      gaussianHermitePiBasis_repr_pseudoInvOU, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, gaussianHermitePiBasis_repr_wienerChaosProj]
    by_cases ha : a ∈ multiIndexFiber ι n
    · have hdeg : multiIndexDeg a = n := by
        rw [multiIndexDeg_apply]; exact mem_multiIndexFiber_iff.mp ha
      rw [ite_eq_left ha, ite_eq_left ha, hdeg, ite_eq_right hn]
    · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]

/-- Eigenvalue action of `pseudoInvOU ι` on the `n`-th Wiener chaos projection. -/
theorem pseudoInvOU_wienerChaosProj (n : ℕ) (F : Lp ℝ 2 γ^[ι]) :
    pseudoInvOU ι (wienerChaosProj ι n F) =
      if n = 0 then 0 else (n : ℝ)⁻¹ • wienerChaosProj ι n F := by
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective
  ext a
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, gaussianHermitePiBasis_repr_pseudoInvOU,
      gaussianHermitePiBasis_repr_wienerChaosProj, map_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases h0 : multiIndexDeg a = 0
    · rw [ite_eq_left h0]
    · have ha : a ∉ multiIndexFiber ι 0 := by
        rw [mem_multiIndexFiber_iff, ← multiIndexDeg_apply]; exact h0
      rw [ite_eq_right h0, ite_eq_right ha, mul_zero]
  · rw [ite_eq_right hn, gaussianHermitePiBasis_repr_pseudoInvOU,
      gaussianHermitePiBasis_repr_wienerChaosProj, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, gaussianHermitePiBasis_repr_wienerChaosProj]
    by_cases ha : a ∈ multiIndexFiber ι n
    · have hdeg : multiIndexDeg a = n := by
        rw [multiIndexDeg_apply]; exact mem_multiIndexFiber_iff.mp ha
      rw [hdeg, ite_eq_right hn, ite_eq_left ha]
    · rw [ite_eq_right ha, mul_zero, mul_zero, ite_self]

/-- On any nonzero Wiener chaos `wienerChaosSubmodule ι n` (`n ≠ 0`), `pseudoInvOU ι` acts as
scalar multiplication by `n⁻¹`. -/
theorem pseudoInvOU_eq_inv_smul_of_mem_wienerChaosSubmodule {n : ℕ} (hn : n ≠ 0)
    {F : Lp ℝ 2 γ^[ι]} (hF : F ∈ wienerChaosSubmodule ι n) :
    pseudoInvOU ι F = (n : ℝ)⁻¹ • F := by
  rw [← wienerChaosProj_eq_self_of_mem hF, pseudoInvOU_wienerChaosProj, ite_eq_right hn]

/-- Every observable in a nonzero Wiener chaos `wienerChaosSubmodule ι n` (`n ≠ 0`) is centered:
`∫ x, F x ∂γ^ι = 0`. -/
theorem integral_eq_zero_of_mem_wienerChaosSubmodule {n : ℕ} (hn : n ≠ 0)
    {F : Lp ℝ 2 γ^[ι]} (hF : F ∈ wienerChaosSubmodule ι n) :
    ∫ x, F x ∂γ^[ι] = 0 := by
  have h0not : (0 : ι → ℕ) ∉ multiIndexFiber ι n := by
    rw [mem_multiIndexFiber_iff]; simpa using hn.symm
  rw [← gaussianHermitePiBasis_repr_zero, ← wienerChaosProj_eq_self_of_mem hF,
    gaussianHermitePiBasis_repr_wienerChaosProj, ite_eq_right h0not]

private lemma summable_degree_mul_norm_repr_pseudoInvOU_sq (F : Lp ℝ 2 γ^[ι]) :
    Summable (fun a : ι → ℕ ↦
      (∑ i : ι, (a i : ℝ)) *
        ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr (pseudoInvOU ι F) a‖ ^ 2) := by
  let B := TauCeti.gaussianHermitePiBasis ℝ ι
  have hparseval : Summable (fun a : ι → ℕ ↦ ‖B.repr F a‖ ^ 2) := by
    simpa only [B.repr_apply_apply] using (B.hasSum_norm_inner_sq F).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_) hparseval
  dsimp only [B]
  rw [gaussianHermitePiBasis_repr_pseudoInvOU]
  split_ifs with h0
  · rw [norm_zero, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
  · have hdeg_eq : (∑ i : ι, (a i : ℝ)) = (multiIndexDeg a : ℝ) := by
      rw [multiIndexDeg_apply, Nat.cast_sum]
    have hpos : (1 : ℝ) ≤ (multiIndexDeg a : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hne : (multiIndexDeg a : ℝ) ≠ 0 := by positivity
    rw [hdeg_eq, norm_mul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow,
      ← mul_assoc]
    have hmul : (multiIndexDeg a : ℝ) * ((multiIndexDeg a : ℝ) ^ 2)⁻¹ =
        (multiIndexDeg a : ℝ)⁻¹ := by field_simp
    rw [hmul]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpos) (sq_nonneg _)).trans_eq
      (one_mul _)

end SpectralPseudoInvOU

/-! ### 2. Malliavin–Sobolev Regularity and Inverse-OU Dirichlet Duality -/

section InverseOUDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `pseudoInvOU ι` maps every `F ∈ L²(γ^ι)` into the Malliavin–Sobolev space `D^{1,2}(γ^ι)`. -/
theorem inMalliavinSobolev_pseudoInvOU (F : Lp ℝ 2 γ^[ι]) :
    InMalliavinSobolev (pseudoInvOU ι F) :=
  (inMalliavinSobolev_iff_summable (pseudoInvOU ι F)).mpr
    (summable_degree_mul_norm_repr_pseudoInvOU_sq F)

/-- Multivariate Hermite coordinate formula for the weak Malliavin derivative of `pseudoInvOU ι F`:
`⟨Ψ_b, (D K_OU F)_i⟩ = √(b_i + 1) * (|b| + 1)⁻¹ * ⟨Ψ_{b + e_i}, F⟩`. -/
theorem gaussianHermitePiBasis_repr_malliavinDeriv_pseudoInvOU
    (F : Lp ℝ 2 γ^[ι]) (i : ι) (b : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (malliavinDeriv (pseudoInvOU ι F) i) b =
      Real.sqrt ((b i + 1 : ℕ) : ℝ) * ((multiIndexDeg b + 1 : ℕ) : ℝ)⁻¹ *
        (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (Function.update b i (b i + 1)) := by
  have hmal := (inMalliavinSobolev_pseudoInvOU F).hasMalliavinDerivative
  rw [hmal.gaussianHermitePiBasis_repr_eq i b, gaussianHermitePiBasis_repr_pseudoInvOU,
    multiIndexDeg_update_succ, ite_eq_right (Nat.succ_ne_zero _), mul_assoc]

/-- Variance gradient bound for `pseudoInvOU ι F`:
`∑ i : ι, ‖malliavinDeriv (pseudoInvOU ι F) i‖ ^ 2 ≤ Var[F; γ^ι]`. -/
theorem sum_norm_malliavinDeriv_pseudoInvOU_sq_le_variance (F : Lp ℝ 2 γ^[ι]) :
    ∑ i : ι, ‖malliavinDeriv (pseudoInvOU ι F) i‖ ^ 2 ≤ Var[F; γ^[ι]] := by
  let B := TauCeti.gaussianHermitePiBasis ℝ ι
  have hmal := (inMalliavinSobolev_pseudoInvOU F).hasMalliavinDerivative
  rw [hmal.sum_norm_sq_eq_tsum, variance_eq_norm_sub_wienerChaosProj_zero_sq]
  have hrhs_hasSum : HasSum (fun a : ι → ℕ ↦ ‖B.repr (F - wienerChaosProj ι 0 F) a‖ ^ 2)
      (‖F - wienerChaosProj ι 0 F‖ ^ 2) := by
    simpa only [B.repr_apply_apply] using B.hasSum_norm_inner_sq (F - wienerChaosProj ι 0 F)
  refine hasSum_le (fun a ↦ ?_) (summable_degree_mul_norm_repr_pseudoInvOU_sq F).hasSum hrhs_hasSum
  dsimp only [B]
  rw [gaussianHermitePiBasis_repr_pseudoInvOU, map_sub, FunLike.coe_sub, Pi.sub_apply,
    gaussianHermitePiBasis_repr_wienerChaosProj]
  by_cases h0 : multiIndexDeg a = 0
  · rw [ite_eq_left h0, norm_zero, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
  · have ha : a ∉ multiIndexFiber ι 0 := by
      rw [mem_multiIndexFiber_iff, ← multiIndexDeg_apply]; exact h0
    rw [ite_eq_right h0, ite_eq_right ha, sub_zero]
    have hdeg_eq : (∑ i : ι, (a i : ℝ)) = (multiIndexDeg a : ℝ) := by
      rw [multiIndexDeg_apply, Nat.cast_sum]
    have hpos : (1 : ℝ) ≤ (multiIndexDeg a : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hne : (multiIndexDeg a : ℝ) ≠ 0 := by positivity
    rw [hdeg_eq, norm_mul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow,
      ← mul_assoc]
    have hmul : (multiIndexDeg a : ℝ) * ((multiIndexDeg a : ℝ) ^ 2)⁻¹ =
        (multiIndexDeg a : ℝ)⁻¹ := by field_simp
    rw [hmul]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpos) (sq_nonneg _)).trans_eq
      (one_mul _)

/-- **Inverse-OU Dirichlet duality (`HasMalliavinDerivative` form)**: for any centered
`F ∈ L²(γ^ι)` (`∫ F dγ^ι = 0`) and any `G` with weak Malliavin derivative `DG`,
`∑ i : ι, ∫ DG i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^ι = ∫ G x * F x ∂γ^ι`. -/
theorem sum_integral_hasMalliavinDerivative_mul_pseudoInvOU_eq
    {F G : Lp ℝ 2 γ^[ι]} {DG : ι → Lp ℝ 2 γ^[ι]}
    (hmean : ∫ x, F x ∂γ^[ι] = 0) (hG : HasMalliavinDerivative G DG) :
    ∑ i : ι, ∫ x, DG i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι] =
      ∫ x, G x * F x ∂γ^[ι] := by
  let B := TauCeti.gaussianHermitePiBasis ℝ ι
  have hcoord : ∀ i : ι, HasSum
      (fun a : ι → ℕ ↦ (a i : ℝ) *
        (if multiIndexDeg a = 0 then 0 else (multiIndexDeg a : ℝ)⁻¹) *
        (B.repr G a * B.repr F a))
      (∫ x, DG i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι]) := fun i ↦ by
    have hin_eq : ∫ x, DG i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι] =
        inner ℝ (DG i) (malliavinDeriv (pseudoInvOU ι F) i) := by
      rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [hin_eq, ← B.repr.inner_map_map]
    have hlp := lp.hasSum_inner (𝕜 := ℝ) (B.repr (DG i))
      (B.repr (malliavinDeriv (pseudoInvOU ι F) i))
    let f : (ι → ℕ) → (ι → ℕ) := fun b ↦ Function.update b i (b i + 1)
    rw [← hasSum_update_succ_iff i (fun a ha ↦ by simp [ha])]
    refine hlp.congr_fun fun b ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [B]
    rw [hG.gaussianHermitePiBasis_repr_eq i b,
      gaussianHermitePiBasis_repr_malliavinDeriv_pseudoInvOU F i b]
    have hfb_i : f b i = b i + 1 := Function.update_self i (b i + 1) b
    have hfb_deg : multiIndexDeg (f b) = multiIndexDeg b + 1 := multiIndexDeg_update_succ b i
    change (f b i : ℝ) * (if multiIndexDeg (f b) = 0 then 0 else (multiIndexDeg (f b) : ℝ)⁻¹) *
        (B.repr G (f b) * B.repr F (f b)) =
      (Real.sqrt ((b i + 1 : ℕ) : ℝ) * ((multiIndexDeg b + 1 : ℕ) : ℝ)⁻¹ * B.repr F (f b)) *
        (Real.sqrt ((b i + 1 : ℕ) : ℝ) * B.repr G (f b))
    rw [hfb_i, hfb_deg, ite_eq_right (Nat.succ_ne_zero _)]
    have hsq : Real.sqrt ((b i + 1 : ℕ) : ℝ) * Real.sqrt ((b i + 1 : ℕ) : ℝ) =
        ((b i + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    linear_combination ((multiIndexDeg b + 1 : ℕ) : ℝ)⁻¹ * B.repr F (f b) * B.repr G (f b) *
      hsq.symm
  have hsum_lhs := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have hsum_rhs : HasSum (fun a : ι → ℕ ↦ B.repr G a * B.repr F a)
      (∫ x, G x * F x ∂γ^[ι]) := by
    have hin_GF : ∫ x, G x * F x ∂γ^[ι] = inner ℝ F G := by
      rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
    rw [hin_GF, ← B.repr.inner_map_map F G]
    refine (lp.hasSum_inner (𝕜 := ℝ) (B.repr F) (B.repr G)).congr_fun fun a ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
  have hF0 : B.repr F 0 = 0 := by rw [gaussianHermitePiBasis_repr_zero, hmean]
  refine hsum_lhs.unique (hsum_rhs.congr_fun fun a ↦ ?_)
  by_cases ha0 : multiIndexDeg a = 0
  · rcases multiIndexDeg_eq_zero_iff.mp ha0 with rfl
    simp [hF0]
  · simp_rw [ite_eq_right ha0]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hdeg_eq : (∑ i : ι, (a i : ℝ)) = (multiIndexDeg a : ℝ) := by
      rw [multiIndexDeg_apply, Nat.cast_sum]
    rw [hdeg_eq, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ha0), one_mul]

/-- **Inverse-OU Dirichlet duality**: for any centered `F ∈ L²(γ^ι)` (`∫ F dγ^ι = 0`) and any
`G ∈ D^{1,2}(γ^ι)`,
`∑ i : ι, ∫ malliavinDeriv G i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^ι = ∫ G x * F x ∂γ^ι`. -/
theorem sum_integral_malliavinDeriv_mul_pseudoInvOU_eq
    {F G : Lp ℝ 2 γ^[ι]} (hmean : ∫ x, F x ∂γ^[ι] = 0) (hG : InMalliavinSobolev G) :
    ∑ i : ι, ∫ x, malliavinDeriv G i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι] =
      ∫ x, G x * F x ∂γ^[ι] :=
  sum_integral_hasMalliavinDerivative_mul_pseudoInvOU_eq hmean hG.hasMalliavinDerivative

end InverseOUDuality

/-! ### 3. Malliavin–Stein Covariance Identity and Single Wiener Chaos -/

section MalliavinSteinCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second-moment identity for the Malliavin–Stein weight of a centered `F ∈ D^{1,2}(γ^ι)`:
`∫ x, malliavinSteinWeight F x ∂γ^ι = ∫ x, (F x) ^ 2 ∂γ^ι`. -/
theorem integral_malliavinSteinWeight_eq_integral_sq
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0) :
    ∫ x, malliavinSteinWeight F x ∂γ^[ι] = ∫ x, (F x) ^ 2 ∂γ^[ι] := by
  have hint_i : ∀ i : ι,
      Integrable (fun x ↦ malliavinDeriv F i x * malliavinDeriv (pseudoInvOU ι F) i x) γ^[ι] :=
    fun i ↦ (Lp.memLp (malliavinDeriv F i)).integrable_mul
      (Lp.memLp (malliavinDeriv (pseudoInvOU ι F) i))
  rw [malliavinSteinWeight_def, integral_finsetSum Finset.univ fun i _ ↦ hint_i i,
    sum_integral_malliavinDeriv_mul_pseudoInvOU_eq hmean hF]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (sq (F x)).symm)

/-- Variance identity for the Malliavin–Stein weight of a centered `F ∈ D^{1,2}(γ^ι)`:
`∫ x, malliavinSteinWeight F x ∂γ^ι = Var[F; γ^ι]`. -/
theorem integral_malliavinSteinWeight_eq_variance
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0) :
    ∫ x, malliavinSteinWeight F x ∂γ^[ι] = Var[F; γ^[ι]] := by
  rw [integral_malliavinSteinWeight_eq_integral_sq hF hmean,
    variance_of_integral_eq_zero (Lp.aestronglyMeasurable F).aemeasurable hmean]

/-- **Malliavin–Stein covariance identity**: for centered `F ∈ D^{1,2}(γ^ι)` and `ψ ∈ C¹(ℝ)` with
bounded first derivative,
`∫ x, F x * ψ (F x) ∂γ^ι = ∫ x, deriv ψ (F x) * malliavinSteinWeight F x ∂γ^ι`. -/
theorem integral_mul_comp_eq_integral_deriv_comp_mul_malliavinSteinWeight
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    ∫ x, F x * ψ (F x) ∂γ^[ι] =
      ∫ x, deriv ψ (F x) * malliavinSteinWeight F x ∂γ^[ι] := by
  have hcomp_lp := memLp_comp_of_contDiff_bounded_deriv hψ hB (Lp.memLp F)
  have hd_lp := fun i ↦ memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
    (Lp.aestronglyMeasurable F) (Lp.memLp (malliavinDeriv F i))
  have hchain := hF.hasMalliavinDerivative.comp_contDiff_bounded_deriv hψ hB
  have hduality := sum_integral_hasMalliavinDerivative_mul_pseudoInvOU_eq hmean hchain
  have hrhs_eq : ∫ x, (hcomp_lp.toLp (fun x ↦ ψ (F x))) x * F x ∂γ^[ι] =
      ∫ x, F x * ψ (F x) ∂γ^[ι] := by
    refine integral_congr_ae ?_
    filter_upwards [hcomp_lp.coeFn_toLp] with x hx
    rw [hx, mul_comm]
  have hlhs_eq : (∑ i : ι,
      ∫ x, ((hd_lp i).toLp (fun x ↦ deriv ψ (F x) * malliavinDeriv F i x)) x *
        malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι]) =
      ∫ x, deriv ψ (F x) * malliavinSteinWeight F x ∂γ^[ι] := by
    have hterm : ∀ i : ι,
        ∫ x, ((hd_lp i).toLp (fun x ↦ deriv ψ (F x) * malliavinDeriv F i x)) x *
          malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι] =
        ∫ x, deriv ψ (F x) *
          (malliavinDeriv F i x * malliavinDeriv (pseudoInvOU ι F) i x) ∂γ^[ι] := fun i ↦ by
      refine integral_congr_ae ?_
      filter_upwards [(hd_lp i).coeFn_toLp] with x hx
      rw [hx, mul_assoc]
    have hint_i : ∀ i : ι, Integrable (fun x ↦ deriv ψ (F x) *
        (malliavinDeriv F i x * malliavinDeriv (pseudoInvOU ι F) i x)) γ^[ι] := fun i ↦
      ((hd_lp i).integrable_mul (Lp.memLp (malliavinDeriv (pseudoInvOU ι F) i))).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply, mul_assoc])
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [malliavinSteinWeight_apply, Finset.mul_sum])
  exact hrhs_eq.symm.trans (hduality.symm.trans hlhs_eq)

/-- Every element of a fixed Wiener chaos `wienerChaosSubmodule ι n` belongs to
`D^{1,2}(γ^ι)`. -/
theorem inMalliavinSobolev_of_mem_wienerChaosSubmodule {n : ℕ} {F : Lp ℝ 2 γ^[ι]}
    (hF : F ∈ wienerChaosSubmodule ι n) : InMalliavinSobolev F := by
  rw [inMalliavinSobolev_iff_summable]
  refine summable_of_ne_finset_zero (s := multiIndexFiber ι n) fun a ha ↦ ?_
  rw [← wienerChaosProj_eq_self_of_mem hF, gaussianHermitePiBasis_repr_wienerChaosProj,
    ite_eq_right ha]
  simp

/-- On `wienerChaosSubmodule ι n` (`n ≠ 0`), `malliavinDeriv (pseudoInvOU ι F) i =
n⁻¹ • malliavinDeriv F i`. -/
theorem malliavinDeriv_pseudoInvOU_of_mem_wienerChaosSubmodule {n : ℕ} (hn : n ≠ 0)
    {F : Lp ℝ 2 γ^[ι]} (hF : F ∈ wienerChaosSubmodule ι n) (i : ι) :
    malliavinDeriv (pseudoInvOU ι F) i = (n : ℝ)⁻¹ • malliavinDeriv F i := by
  have hmal : HasMalliavinDerivative ((n : ℝ)⁻¹ • F) ((n : ℝ)⁻¹ • malliavinDeriv F) :=
    (inMalliavinSobolev_of_mem_wienerChaosSubmodule hF).hasMalliavinDerivative.smul (n : ℝ)⁻¹
  rw [pseudoInvOU_eq_inv_smul_of_mem_wienerChaosSubmodule hn hF, hmal.malliavinDeriv_eq,
    Pi.smul_apply]

/-- On `wienerChaosSubmodule ι n` (`n ≠ 0`), the Malliavin–Stein weight simplifies almost
everywhere to `n⁻¹ * ∑ i : ι, (malliavinDeriv F i x) ^ 2`. -/
theorem malliavinSteinWeight_ae_eq_of_mem_wienerChaosSubmodule {n : ℕ} (hn : n ≠ 0)
    {F : Lp ℝ 2 γ^[ι]} (hF : F ∈ wienerChaosSubmodule ι n) :
    malliavinSteinWeight F =ᵐ[γ^[ι]]
      fun x ↦ (n : ℝ)⁻¹ * ∑ i : ι, (malliavinDeriv F i x) ^ 2 := by
  have hsmul : ∀ᵐ x ∂γ^[ι], ∀ i : ι,
      malliavinDeriv (pseudoInvOU ι F) i x = (n : ℝ)⁻¹ * malliavinDeriv F i x :=
    ae_all_iff.mpr fun i ↦ by
      rw [malliavinDeriv_pseudoInvOU_of_mem_wienerChaosSubmodule hn hF i]
      filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (malliavinDeriv F i)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hsmul] with x hx
  rw [malliavinSteinWeight_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i]; ring

end MalliavinSteinCovariance

/-! ### 4. Stein Expectation Bridge, Kantorovich–Rubinstein `W₁` Transfer, and Witnesses -/

section SteinAndWassersteinBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **General Malliavin–Stein expectation bound**: given a centered `F ∈ D^{1,2}(γ^ι)`, an
integrable observable `h(F)`, and any `C¹(ℝ)` solution `f` to Stein's equation
`f'(y) - y * f(y) = h(y) - ∫ h dγ` satisfying `∀ y, |deriv f y| ≤ K`,
`|(∫ x, h (F x) ∂γ^ι) - ∫ z, h z ∂N(0, 1)| ≤ K * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^ι`. -/
theorem abs_integral_comp_sub_gaussianReal_le_of_stein_eq
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0)
    {h f : ℝ → ℝ} {K : ℝ}
    (hh_F : Integrable (fun x ↦ h (F x)) γ^[ι])
    (hf_c1 : ContDiff ℝ 1 f)
    (hstein : ∀ y, deriv f y - y * f y = h y - ∫ z, h z ∂(gaussianReal 0 1))
    (hf_deriv : ∀ y, |deriv f y| ≤ K) :
    |(∫ x, h (F x) ∂γ^[ι]) - ∫ z, h z ∂(gaussianReal 0 1)| ≤
      K * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι] := by
  have hfF_lp : MemLp (fun x ↦ f (F x)) 2 γ^[ι] :=
    memLp_comp_of_contDiff_bounded_deriv hf_c1 ⟨K, hf_deriv⟩ (Lp.memLp F)
  have hint_Ff : Integrable (fun x ↦ F x * f (F x)) γ^[ι] :=
    (Lp.memLp F).integrable_mul hfF_lp
  have hint_df : Integrable (fun x ↦ deriv f (F x)) γ^[ι] :=
    Integrable.of_bound
      ((hf_c1.continuous_deriv le_rfl).comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)) K
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_deriv (F x))
  have hint_dfW : Integrable (fun x ↦ deriv f (F x) * malliavinSteinWeight F x) γ^[ι] :=
    ((integrable_malliavinSteinWeight F).norm.const_mul K).mono'
      (((hf_c1.continuous_deriv le_rfl).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable F)).mul (integrable_malliavinSteinWeight F).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hf_deriv (F x)) (abs_nonneg _))
  have hint_diff : Integrable (fun x ↦ deriv f (F x) * (1 - malliavinSteinWeight F x)) γ^[ι] :=
    (hint_df.sub hint_dfW).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hcov := integral_mul_comp_eq_integral_deriv_comp_mul_malliavinSteinWeight hF hmean hf_c1
    ⟨K, hf_deriv⟩
  have hstein_int : (∫ x, h (F x) ∂γ^[ι]) - ∫ z, h z ∂(gaussianReal 0 1) =
      ∫ x, deriv f (F x) * (1 - malliavinSteinWeight F x) ∂γ^[ι] := by
    have hconst : ∫ z, h z ∂(gaussianReal 0 1) =
        ∫ _ : ι → ℝ, (∫ z, h z ∂(gaussianReal 0 1)) ∂γ^[ι] := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst, ← integral_sub hh_F (integrable_const _)]
    simp_rw [fun x ↦ (hstein (F x)).symm]
    rw [integral_sub hint_df hint_Ff, hcov, ← integral_sub hint_df hint_dfW]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hint_abs : Integrable (fun x ↦ |1 - malliavinSteinWeight F x|) γ^[ι] :=
    ((integrable_const (1 : ℝ)).sub (integrable_malliavinSteinWeight F)).abs
  rw [hstein_int, ← Real.norm_eq_abs]
  calc ‖∫ x, deriv f (F x) * (1 - malliavinSteinWeight F x) ∂γ^[ι]‖
      ≤ ∫ x, ‖deriv f (F x) * (1 - malliavinSteinWeight F x)‖ ∂γ^[ι] :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, K * |1 - malliavinSteinWeight F x| ∂γ^[ι] :=
        integral_mono hint_diff.norm (hint_abs.const_mul K) fun x ↦ by
          dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hf_deriv (F x)) (abs_nonneg _)
    _ = K * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι] := integral_const_mul K _

end SteinAndWassersteinBridges

section KantorovichRubinsteinTransfer

/-- The standard Gaussian measure `gaussianReal 0 1` on `ℝ` has finite first moment. -/
theorem hasFiniteMoment_one_gaussianReal :
    TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
    measurable_edist_right.aestronglyMeasurable]
  exact (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
    (.of_forall fun y ↦ by simp [edist_comm 0 y, eDist_eq_eNorm_sub])).mp
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)

variable {ι : Type*} [Fintype ι]

/-- For every `F ∈ L²(γ^ι)`, the pushforward law `γ^ι.map F` on `ℝ` has finite first moment. -/
theorem hasFiniteMoment_one_map_lp (F : Lp ℝ 2 γ^[ι]) :
    TauCeti.HasFiniteMoment 1 (γ^[ι].map F) := by
  have hFm : AEMeasurable F γ^[ι] := (Lp.aestronglyMeasurable F).aemeasurable
  rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hFm 0]
  exact (memLp_congr_eNorm (Lp.aestronglyMeasurable F)
    (measurable_edist_left.comp_aemeasurable hFm).aestronglyMeasurable
    (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).mp ((Lp.memLp F).mono_exponent one_le_two)

/-- **Smooth-Lipschitz Kantorovich–Rubinstein `1`-Wasserstein transfer**: if `C : ℝ` bounds
`|(∫ x, h (F x) ∂γ^ι) - ∫ z, h z ∂N(0, 1)|` for every `1`-Lipschitz `C^∞` test function
`h : ℝ → ℝ`, then the same bound holds for every `1`-Lipschitz `h : ℝ → ℝ`, and
`TauCeti.wassersteinEDist 1 (γ^ι.map F) (gaussianReal 0 1) ≤ ENNReal.ofReal C`. -/
theorem wassersteinEDist_one_map_gaussianReal_le_of_contDiff_lipschitz
    (F : Lp ℝ 2 γ^[ι]) {C : ℝ}
    (hsmooth : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → LipschitzWith 1 h →
      |(∫ x, h (F x) ∂γ^[ι]) - ∫ z, h z ∂(gaussianReal 0 1)| ≤ C) :
    (∀ h : ℝ → ℝ, LipschitzWith 1 h →
        |(∫ z, h z ∂(γ^[ι].map F)) - ∫ z, h z ∂(gaussianReal 0 1)| ≤ C) ∧
      TauCeti.wassersteinEDist 1 (γ^[ι].map F) (gaussianReal 0 1) ≤ ENNReal.ofReal C := by
  have hFm : AEMeasurable F γ^[ι] := (Lp.aestronglyMeasurable F).aemeasurable
  have hmF := hasFiniteMoment_one_map_lp F
  have hmγ := hasFiniteMoment_one_gaussianReal
  have hall : ∀ h : ℝ → ℝ, LipschitzWith 1 h →
      |(∫ z, h z ∂(γ^[ι].map F)) - ∫ z, h z ∂(gaussianReal 0 1)| ≤ C := by
    intro h hlip
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨g, hg_smooth, hg_lip, hg_dist⟩ :=
      hlip.exists_contDiff_lipschitzWith_dist_lt (half_pos hε)
    have hint_hF : Integrable h (γ^[ι].map F) := hmF.integrable_of_lipschitzWith hlip
    have hint_gF : Integrable g (γ^[ι].map F) := hmF.integrable_of_lipschitzWith hg_lip
    have hint_hγ : Integrable h (gaussianReal 0 1) := hmγ.integrable_of_lipschitzWith hlip
    have hint_gγ : Integrable g (gaussianReal 0 1) := hmγ.integrable_of_lipschitzWith hg_lip
    have hdiff_pt : ∀ z : ℝ, |h z - g z| ≤ ε / 2 := fun z ↦ by
      rw [abs_sub_comm, ← Real.dist_eq]; exact (hg_dist z).le
    have herr1 : |(∫ z, h z ∂(γ^[ι].map F)) - ∫ z, g z ∂(γ^[ι].map F)| ≤ ε / 2 := by
      rw [← integral_sub hint_hF hint_gF, ← Real.norm_eq_abs]
      calc ‖∫ z, (h z - g z) ∂(γ^[ι].map F)‖
          ≤ ∫ z, ‖h z - g z‖ ∂(γ^[ι].map F) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : ℝ, (ε / 2) ∂(γ^[ι].map F) :=
            integral_mono (hint_hF.sub hint_gF).norm (integrable_const (ε / 2)) fun z ↦ by
              dsimp only
              rw [Real.norm_eq_abs]
              exact hdiff_pt z
        _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
    have herr2 : |(∫ z, g z ∂(gaussianReal 0 1)) - ∫ z, h z ∂(gaussianReal 0 1)| ≤ ε / 2 := by
      rw [← integral_sub hint_gγ hint_hγ, ← Real.norm_eq_abs]
      calc ‖∫ z, (g z - h z) ∂(gaussianReal 0 1)‖
          ≤ ∫ z, ‖g z - h z‖ ∂(gaussianReal 0 1) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : ℝ, (ε / 2) ∂(gaussianReal 0 1) :=
            integral_mono (hint_gγ.sub hint_hγ).norm (integrable_const (ε / 2)) fun z ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_sub_comm]
              exact hdiff_pt z
        _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
    have hmain : |(∫ z, g z ∂(γ^[ι].map F)) - ∫ z, g z ∂(gaussianReal 0 1)| ≤ C := by
      rw [integral_map hFm hg_lip.continuous.aestronglyMeasurable]
      exact hsmooth g hg_smooth hg_lip
    have htri : |(∫ z, h z ∂(γ^[ι].map F)) - ∫ z, h z ∂(gaussianReal 0 1)| ≤
        |(∫ z, h z ∂(γ^[ι].map F)) - ∫ z, g z ∂(γ^[ι].map F)| +
          (|(∫ z, g z ∂(γ^[ι].map F)) - ∫ z, g z ∂(gaussianReal 0 1)| +
            |(∫ z, g z ∂(gaussianReal 0 1)) - ∫ z, h z ∂(gaussianReal 0 1)|) := by
      have hid_eq : (∫ z, h z ∂(γ^[ι].map F)) - ∫ z, h z ∂(gaussianReal 0 1) =
          ((∫ z, h z ∂(γ^[ι].map F)) - ∫ z, g z ∂(γ^[ι].map F)) +
            (((∫ z, g z ∂(γ^[ι].map F)) - ∫ z, g z ∂(gaussianReal 0 1)) +
              ((∫ z, g z ∂(gaussianReal 0 1)) - ∫ z, h z ∂(gaussianReal 0 1))) := by ring
      rw [hid_eq]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    linarith
  refine ⟨hall, ?_⟩
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmF hmγ]
  exact iSup₂_le fun h hlip ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hall h hlip))

end KantorovichRubinsteinTransfer

section NourdinPeccatiBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `L¹ ≤ L²` Cauchy–Schwarz bound for the Malliavin–Stein discrepancy `1 - malliavinSteinWeight F`
under `γ^ι` when `malliavinSteinWeight F ∈ L²(γ^ι)`. -/
theorem integral_abs_one_sub_malliavinSteinWeight_le_sqrt
    {F : Lp ℝ 2 γ^[ι]} (hW : MemLp (malliavinSteinWeight F) 2 γ^[ι]) :
    ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι] ≤
      Real.sqrt (∫ x, (1 - malliavinSteinWeight F x) ^ 2 ∂γ^[ι]) := by
  let g : (ι → ℝ) → ℝ := fun x ↦ |1 - malliavinSteinWeight F x|
  have hg_lp : MemLp g 2 γ^[ι] := ((memLp_const (1 : ℝ)).sub hW).abs
  have hvar := variance_nonneg g γ^[ι]
  rw [variance_eq_sub hg_lp] at hvar
  have hsq_le : (∫ x, g x ∂γ^[ι]) ^ 2 ≤ ∫ x, (1 - malliavinSteinWeight F x) ^ 2 ∂γ^[ι] := by
    have heq : ∫ x, (g ^ 2) x ∂γ^[ι] = ∫ x, (1 - malliavinSteinWeight F x) ^ 2 ∂γ^[ι] :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [g, Pi.pow_apply]; exact sq_abs _)
    linarith
  have hnn : 0 ≤ ∫ x, g x ∂γ^[ι] := integral_nonneg fun _ ↦ abs_nonneg _
  simpa only [g, Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq_le

/-- For the zero observable `0 : Lp ℝ 2 γ^ι`, `malliavinSteinWeight 0 =ᵐ[γ^ι] 0`. -/
theorem malliavinSteinWeight_zero_ae_eq :
    malliavinSteinWeight (0 : Lp ℝ 2 γ^[ι]) =ᵐ[γ^[ι]] 0 := by
  have hm0 : malliavinDeriv (0 : Lp ℝ 2 γ^[ι]) = 0 := HasMalliavinDerivative.zero.malliavinDeriv_eq
  have hz : ∀ᵐ x ∂γ^[ι], ∀ i : ι, malliavinDeriv (0 : Lp ℝ 2 γ^[ι]) i x = 0 :=
    ae_all_iff.mpr fun i ↦ by rw [hm0, Pi.zero_apply]; exact Lp.coeFn_zero ℝ 2 γ^[ι]
  filter_upwards [hz] with x hx
  rw [malliavinSteinWeight_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hx i, zero_mul]

/-- For `F = 0` in `L²(γ^ι)`, the `L¹` Malliavin–Stein discrepancy equals `1`. -/
theorem integral_abs_one_sub_malliavinSteinWeight_zero :
    ∫ x, |1 - malliavinSteinWeight (0 : Lp ℝ 2 γ^[ι]) x| ∂γ^[ι] = 1 := by
  have hcongr : (fun x ↦ |1 - malliavinSteinWeight (0 : Lp ℝ 2 γ^[ι]) x|) =ᵐ[γ^[ι]]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [malliavinSteinWeight_zero_ae_eq (ι := ι)] with x hx
    rw [hx, Pi.zero_apply, sub_zero, abs_one]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- For the first-chaos coordinate Gaussian basis element
`F = TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i₀ 1)`, its weak Malliavin derivative satisfies
`malliavinDeriv F i = if i = i₀ then Lp.const 2 γ^ι 1 else 0`. -/
theorem malliavinDeriv_gaussianHermitePiBasis_single_one (i₀ i : ι) :
    malliavinDeriv (TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i₀ 1)) i =
      if i = i₀ then Lp.const 2 γ^[ι] 1 else 0 := by
  let B := TauCeti.gaussianHermitePiBasis ℝ ι; let e₀ : ι → ℕ := Pi.single i₀ 1
  have hmal := (inMalliavinSobolev_hermitePiFun e₀).hasMalliavinDerivative
  apply B.repr.injective; ext b; dsimp only [B]
  rw [hmal.gaussianHermitePiBasis_repr_eq i b, (TauCeti.gaussianHermitePiBasis ℝ ι).repr_self,
    lp.single_apply]
  by_cases hi : i = i₀
  · rw [ite_eq_left hi, ← gaussianHermitePiBasis_zero_eq_const,
      (TauCeti.gaussianHermitePiBasis ℝ ι).repr_self, lp.single_apply]
    by_cases hb0 : b = 0
    · subst hb0
      have hupd : Function.update (0 : ι → ℕ) i ((0 : ι → ℕ) i + 1) = e₀ := by
        ext j; by_cases hj : j = i
        · subst hj; simp [e₀, hi]
        · simp [e₀, hj, show j ≠ i₀ from hi ▸ hj]
      rw [hupd]; simp
    · have hne : Function.update b i (b i + 1) ≠ e₀ := fun heq ↦ hb0 <| by
        ext j; rw [Pi.zero_apply]; by_cases hj : j = i
        · subst hj; have h1 := congrFun heq j
          simp only [Function.update_self, e₀, hi, Pi.single_eq_same] at h1
          exact Nat.succ.inj (hi ▸ h1)
        · have hji₀ : j ≠ i₀ := hi ▸ hj
          have h2 := congrFun heq j
          simpa only [Function.update_of_ne hj, e₀, Pi.single_eq_of_ne hji₀] using h2
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hb0, mul_zero]
  · rw [ite_eq_right hi, map_zero, FunLike.coe_zero, Pi.zero_apply]
    have hne : Function.update b i (b i + 1) ≠ e₀ := fun heq ↦ by
      have h1 := congrFun heq i
      simp only [Function.update_self, e₀, Pi.single_eq_of_ne hi] at h1
      exact Nat.succ_ne_zero _ h1
    rw [Pi.single_eq_of_ne hne, mul_zero]

/-- For the first-chaos coordinate Gaussian basis element
`F = TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i₀ 1)`, `malliavinSteinWeight F =ᵐ[γ^ι] 1`. -/
theorem malliavinSteinWeight_gaussianHermitePiBasis_single_one_ae_eq (i₀ : ι) :
    malliavinSteinWeight (TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i₀ 1)) =ᵐ[γ^[ι]]
      fun _ ↦ (1 : ℝ) := by
  let F := TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i₀ 1)
  have hmem : F ∈ wienerChaosSubmodule ι 1 :=
    gaussianHermitePiBasis_mem_wienerChaosSubmodule (by simp [mem_multiIndexFiber_iff])
  have hcoord : ∀ᵐ x ∂γ^[ι], ∀ i : ι, malliavinDeriv F i x = if i = i₀ then 1 else 0 :=
    ae_all_iff.mpr fun i ↦ by
      dsimp only [F]
      rw [malliavinDeriv_gaussianHermitePiBasis_single_one i₀ i]
      split_ifs with hi
      · filter_upwards [Lp.coeFn_const 2 γ^[ι] (1 : ℝ)] with x hx
        rw [hx, Function.const_apply]
      · filter_upwards [Lp.coeFn_zero ℝ 2 γ^[ι]] with x hx
        rw [hx, Pi.zero_apply]
  filter_upwards [malliavinSteinWeight_ae_eq_of_mem_wienerChaosSubmodule one_ne_zero hmem,
    hcoord] with x hW hx
  rw [hW, Nat.cast_one, inv_one, one_mul, Finset.sum_eq_single i₀]
  · rw [hx i₀, ite_eq_left rfl, one_pow]
  · intro i _ hi; rw [hx i, ite_eq_right hi, zero_pow two_ne_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))

/-- For `F = TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i₀ 1)`, the `L¹` Malliavin–Stein
discrepancy vanishes identically: `∫ x, |1 - malliavinSteinWeight F x| ∂γ^ι = 0`. -/
theorem integral_abs_one_sub_malliavinSteinWeight_gaussianHermitePiBasis_single_one (i₀ : ι) :
    ∫ x, |1 - malliavinSteinWeight (TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i₀ 1)) x|
      ∂γ^[ι] = 0 := by
  have h0 : (fun x ↦
      |1 - malliavinSteinWeight (TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i₀ 1)) x|)
      =ᵐ[γ^[ι]] fun _ ↦ (0 : ℝ) :=
    (malliavinSteinWeight_gaussianHermitePiBasis_single_one_ae_eq i₀).mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [hx, sub_self, abs_zero]
  rw [integral_congr_ae h0, integral_zero]

/-- Combined nontrivial separation witness on `[Nonempty ι]`: there exist centered observables
`F₁, F₂ ∈ D^{1,2}(γ^ι)` on `(ι → ℝ, γ^ι)` with `malliavinSteinWeight F₁ =ᵐ[γ^ι] 1`
(`∫ |1 - W_{F₁}| dγ^ι = 0`) and `malliavinSteinWeight F₂ =ᵐ[γ^ι] 0`
(`∫ |1 - W_{F₂}| dγ^ι = 1`). -/
theorem exists_malliavinSteinWeight_eq_one_and_eq_zero [Nonempty ι] :
    ∃ F₁ F₂ : Lp ℝ 2 γ^[ι],
      InMalliavinSobolev F₁ ∧ (∫ x, F₁ x ∂γ^[ι] = 0) ∧
      (malliavinSteinWeight F₁ =ᵐ[γ^[ι]] fun _ ↦ (1 : ℝ)) ∧
      (∫ x, |1 - malliavinSteinWeight F₁ x| ∂γ^[ι] = 0) ∧
      InMalliavinSobolev F₂ ∧ (∫ x, F₂ x ∂γ^[ι] = 0) ∧
      (malliavinSteinWeight F₂ =ᵐ[γ^[ι]] 0) ∧
      (∫ x, |1 - malliavinSteinWeight F₂ x| ∂γ^[ι] = 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let F₁ : Lp ℝ 2 γ^[ι] := TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i₀ 1)
  have hmem₁ : F₁ ∈ wienerChaosSubmodule ι 1 :=
    gaussianHermitePiBasis_mem_wienerChaosSubmodule (by simp [mem_multiIndexFiber_iff])
  have hz_int : ∫ x, (0 : Lp ℝ 2 γ^[ι]) x ∂γ^[ι] = 0 := by
    rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 γ^[ι])]; simp
  exact ⟨F₁, 0, inMalliavinSobolev_of_mem_wienerChaosSubmodule hmem₁,
    integral_eq_zero_of_mem_wienerChaosSubmodule one_ne_zero hmem₁,
    malliavinSteinWeight_gaussianHermitePiBasis_single_one_ae_eq i₀,
    integral_abs_one_sub_malliavinSteinWeight_gaussianHermitePiBasis_single_one i₀,
    ⟨0, HasMalliavinDerivative.zero⟩, hz_int,
    malliavinSteinWeight_zero_ae_eq,
    integral_abs_one_sub_malliavinSteinWeight_zero⟩

/-- **Sharp `C¹` Nourdin–Peccati expectation bound**: for centered `F ∈ D^{1,2}(γ^ι)` and
`h ∈ C¹(ℝ)` with `|deriv h y| ≤ L`,
`|(∫ x, h (F x) ∂γ^ι) - ∫ z, h z ∂N(0, 1)| ≤ √(2 / π) L ∫ x, |1 - W_F(x)| ∂γ^ι`. -/
theorem abs_integral_comp_sub_gaussianReal_le_sqrt_two_div_pi
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0)
    {h : ℝ → ℝ} {L : ℝ} (hh : ContDiff ℝ 1 h) (hL : ∀ y, |deriv h y| ≤ L) :
    |(∫ x, h (F x) ∂γ^[ι]) - ∫ z, h z ∂(gaussianReal 0 1)| ≤
      Real.sqrt (2 / Real.pi) * L * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι] := by
  have hh_F : Integrable (fun x ↦ h (F x)) γ^[ι] :=
    (memLp_comp_of_contDiff_bounded_deriv hh ⟨L, hL⟩ (Lp.memLp F)).integrable one_le_two
  have hlip : LipschitzWith ⟨L, (abs_nonneg (deriv h 0)).trans (hL 0)⟩ h :=
    lipschitzWith_of_nnNorm_deriv_le (hh.differentiable one_ne_zero) fun y ↦ by
      change ‖deriv h y‖ ≤ L; rw [Real.norm_eq_abs]; exact hL y
  have hh_γ : Integrable h (gaussianReal 0 1) :=
    integrable_gaussianReal_of_lipschitzWith hlip 0 1
  exact abs_integral_comp_sub_gaussianReal_le_of_stein_eq hF hmean hh_F
    (contDiff_one_normalSteinSol hh.continuous hh_γ)
    (normalSteinOp_normalSteinSol hh.continuous hh_γ)
    (fun y ↦ (abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hlip y).trans_eq rfl)

/-- **`C¹` Nourdin–Peccati expectation bound (`2 L` constant)**: for centered `F ∈ D^{1,2}(γ^ι)`
and `h ∈ C¹(ℝ)` with `|deriv h y| ≤ L`,
`|(∫ x, h (F x) ∂γ^ι) - ∫ z, h z ∂N(0, 1)| ≤ 2 L ∫ x, |1 - W_F(x)| ∂γ^ι`. -/
theorem abs_integral_comp_sub_gaussianReal_le_two_mul
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0)
    {h : ℝ → ℝ} {L : ℝ} (hh : ContDiff ℝ 1 h) (hL : ∀ y, |deriv h y| ≤ L) :
    |(∫ x, h (F x) ∂γ^[ι]) - ∫ z, h z ∂(gaussianReal 0 1)| ≤
      2 * L * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι] := by
  have hsqrt : Real.sqrt (2 / Real.pi) ≤ 2 :=
    (Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr Real.two_le_pi)).trans one_le_two
  exact (abs_integral_comp_sub_gaussianReal_le_sqrt_two_div_pi hF hmean hh hL).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsqrt ((abs_nonneg (deriv h 0)).trans (hL 0)))
      (integral_nonneg fun _ ↦ abs_nonneg _))

private lemma lipschitzWith_one_and_wassersteinEDist_le
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0) :
    (∀ h : ℝ → ℝ, LipschitzWith 1 h →
        |(∫ z, h z ∂(γ^[ι].map F)) - ∫ z, h z ∂(gaussianReal 0 1)| ≤
          Real.sqrt (2 / Real.pi) * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι]) ∧
      TauCeti.wassersteinEDist 1 (γ^[ι].map F) (gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι]) :=
  wassersteinEDist_one_map_gaussianReal_le_of_contDiff_lipschitz F fun h hh_inf hlip ↦ by
    have hderiv : ∀ y, |deriv h y| ≤ 1 := fun y ↦ by
      rw [← Real.norm_eq_abs, ← NNReal.coe_one]; exact norm_deriv_le_of_lipschitz hlip
    exact (abs_integral_comp_sub_gaussianReal_le_sqrt_two_div_pi hF hmean
      (hh_inf.of_le (by simp)) hderiv).trans_eq (by rw [mul_one])

/-- **`1`-Lipschitz Nourdin–Peccati expectation bound**: for centered `F ∈ D^{1,2}(γ^ι)` and any
`1`-Lipschitz `h : ℝ → ℝ`,
`|(∫ z, h z ∂(γ^ι.map F)) - ∫ z, h z ∂N(0, 1)| ≤ √(2 / π) ∫ x, |1 - W_F(x)| ∂γ^ι`. -/
theorem abs_integral_map_sub_gaussianReal_le_of_lipschitzWith_one
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |(∫ z, h z ∂(γ^[ι].map F)) - ∫ z, h z ∂(gaussianReal 0 1)| ≤
      Real.sqrt (2 / Real.pi) * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι] :=
  (lipschitzWith_one_and_wassersteinEDist_le hF hmean).1 h hh

/-- **`K`-Lipschitz Nourdin–Peccati expectation bound**: for centered `F ∈ D^{1,2}(γ^ι)` and any
`K`-Lipschitz `h : ℝ → ℝ`,
`|(∫ z, h z ∂(γ^ι.map F)) - ∫ z, h z ∂N(0, 1)| ≤ √(2 / π) K ∫ x, |1 - W_F(x)| ∂γ^ι`. -/
theorem abs_integral_map_sub_gaussianReal_le_of_lipschitzWith
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0)
    {K : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith K h) :
    |(∫ z, h z ∂(γ^[ι].map F)) - ∫ z, h z ∂(gaussianReal 0 1)| ≤
      Real.sqrt (2 / Real.pi) * (K : ℝ) * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι] := by
  by_cases hK : K = 0
  · subst hK
    have hconst : h = fun _ ↦ h 0 :=
      funext fun z ↦ dist_le_zero.mp (by simpa using hh.dist_le_mul z 0)
    have hFm : AEMeasurable F γ^[ι] := (Lp.aestronglyMeasurable F).aemeasurable
    rw [hconst, integral_map hFm continuous_const.aestronglyMeasurable, integral_const,
      probReal_univ, one_smul, integral_const, probReal_univ, one_smul, sub_self, abs_zero,
      NNReal.coe_zero, mul_zero, zero_mul]
  · have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    let g : ℝ → ℝ := fun z ↦ (K : ℝ)⁻¹ * h z
    have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, show g x - g y = (K : ℝ)⁻¹ * (h x - h y) from
        (mul_sub _ _ _).symm, abs_mul, abs_of_pos (inv_pos.mpr hKpos), ← Real.dist_eq]
      exact (mul_le_mul_of_nonneg_left (hh.dist_le_mul x y) (inv_nonneg.mpr hKpos.le)).trans_eq
        (inv_mul_cancel_left₀ hKpos.ne' _)
    have hh_pt : ∀ z, h z = (K : ℝ) * g z :=
      fun z ↦ (mul_inv_cancel_left₀ hKpos.ne' (h z)).symm
    simp_rw [hh_pt]
    rw [integral_const_mul (K : ℝ) g, integral_const_mul (K : ℝ) g, ← mul_sub, abs_mul,
      abs_of_pos hKpos]
    exact (mul_le_mul_of_nonneg_left
      (abs_integral_map_sub_gaussianReal_le_of_lipschitzWith_one hF hmean hg_lip)
      hKpos.le).trans_eq (by ring)

/-- **Quantitative Nourdin–Peccati `1`-Wasserstein bound**: for centered `F ∈ D^{1,2}(γ^ι)`,
`W₁(γ^ι.map F, N(0, 1)) ≤ √(2 / π) ∫ x, |1 - W_F(x)| ∂γ^ι`. -/
theorem wassersteinEDist_one_map_gaussianReal_le
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0) :
    TauCeti.wassersteinEDist 1 (γ^[ι].map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * ∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι]) :=
  (lipschitzWith_one_and_wassersteinEDist_le hF hmean).2

/-- **Unweighted Nourdin–Peccati `1`-Wasserstein bound**: for centered `F ∈ D^{1,2}(γ^ι)`,
`W₁(γ^ι.map F, N(0, 1)) ≤ ∫ x, |1 - W_F(x)| ∂γ^ι`. -/
theorem wassersteinEDist_one_map_gaussianReal_le_integral_abs
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0) :
    TauCeti.wassersteinEDist 1 (γ^[ι].map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (∫ x, |1 - malliavinSteinWeight F x| ∂γ^[ι]) := by
  have hsqrt : Real.sqrt (2 / Real.pi) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
  exact (wassersteinEDist_one_map_gaussianReal_le hF hmean).trans
    (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right hsqrt (integral_nonneg fun _ ↦ abs_nonneg _)).trans_eq
        (one_mul _)))

/-- **`L²` Nourdin–Peccati `1`-Wasserstein bound**: for centered `F ∈ D^{1,2}(γ^ι)` with
`malliavinSteinWeight F ∈ L²(γ^ι)`,
`W₁(γ^ι.map F, N(0, 1)) ≤ √(2 / π) √(∫ x, (1 - W_F(x))² ∂γ^ι)`. -/
theorem wassersteinEDist_one_map_gaussianReal_le_sqrt_integral_sq
    {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (hmean : ∫ x, F x ∂γ^[ι] = 0)
    (hW : MemLp (malliavinSteinWeight F) 2 γ^[ι]) :
    TauCeti.wassersteinEDist 1 (γ^[ι].map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal
        (Real.sqrt (2 / Real.pi) * Real.sqrt (∫ x, (1 - malliavinSteinWeight F x) ^ 2 ∂γ^[ι])) :=
  (wassersteinEDist_one_map_gaussianReal_le hF hmean).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (integral_abs_one_sub_malliavinSteinWeight_le_sqrt hW) (Real.sqrt_nonneg _)))

/-- **Single-chaos Nourdin–Peccati `1`-Wasserstein bound**: for `F ∈ wienerChaosSubmodule ι n` with
`n ≠ 0`, `W₁(γ^ι.map F, N(0, 1)) ≤ √(2 / π) ∫ x, |1 - n⁻¹ ∑ i, (D_i F(x))²| ∂γ^ι`. -/
theorem wassersteinEDist_one_map_gaussianReal_le_of_mem_wienerChaosSubmodule
    {n : ℕ} (hn : n ≠ 0) {F : Lp ℝ 2 γ^[ι]} (hF : F ∈ wienerChaosSubmodule ι n) :
    TauCeti.wassersteinEDist 1 (γ^[ι].map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
        ∫ x, |1 - (n : ℝ)⁻¹ * ∑ i : ι, (malliavinDeriv F i x) ^ 2| ∂γ^[ι]) := by
  have hcongr : (fun x ↦ |1 - malliavinSteinWeight F x|) =ᵐ[γ^[ι]]
      fun x ↦ |1 - (n : ℝ)⁻¹ * ∑ i : ι, (malliavinDeriv F i x) ^ 2| :=
    (malliavinSteinWeight_ae_eq_of_mem_wienerChaosSubmodule hn hF).mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [hx]
  rw [← integral_congr_ae hcongr]
  exact wassersteinEDist_one_map_gaussianReal_le
    (inMalliavinSobolev_of_mem_wienerChaosSubmodule hF)
    (integral_eq_zero_of_mem_wienerChaosSubmodule hn hF)
end NourdinPeccatiBounds
end ProbabilityTheory
