module

public import PaperLib.Dynamics.NonautonomousDichotomy.CaratheodorySmooth
public import PaperLib.Dynamics.NonautonomousDichotomy.HyperbolicLyapunovCone
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Radial Cutoffs, Contractive Diffeomorphisms, and Taylor Jet Bounds for Normal Forms

This module builds the radial bump cutoffs, contractive near-identity global $C^\infty$
diffeomorphisms and uniform derivative bounds, Taylor jet vanishing criteria, and quantitative
Taylor remainder estimates used in the nonautonomous Sternberg polynomial normal-form reduction
(`HomologicalEquation` and `PolynomialNormalForm`).

## Main declarations

- `Dynamics.normFormRadialBump`: smooth radial cutoff $\chi_\rho : E \to [0, 1]$ on a
  finite-dimensional real normed space equal to $1$ on `closedBall 0 (ρ / 2)` and $0$ outside
  `ball 0 ρ`, with derivative scaling bounds `normFormRadialBump_exists_iteratedFDeriv_bound`.
- `Dynamics.normFormNearIdInv`: global $C^\infty$ inverse of a contractive near-identity map
  $y \mapsto y + \psi(y)$ with $\sup \|D\psi\| \le 1 / 3$, with joint continuity and uniform
  iterated Fréchet derivative bounds `normFormNearIdInv_exists_iteratedFDeriv_bound`.
- `Dynamics.normFormIteratedFDeriv_eq_zero_of_isLittleO_pow`: $C^k$ jet vanishing criterion from
  `f =o[𝓝 0] (‖·‖^k)`.
- `Dynamics.normFormTaylorBoundOfJetZero`: quantitative Taylor bound `‖g y‖ ≤ M * ‖y‖ ^ (m + 1)`
  when all jets up to order `m` vanish at `0`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Pointwise Topology

namespace Dynamics

section RadialBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Radial `ContDiffBump` object on `(0 : E)` with inner radius `ρ / 2` and outer radius `ρ`. -/
@[simp] noncomputable def normFormRadialBumpObj (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : E) where
  rIn := ρ / 2
  rOut := ρ
  rIn_pos := half_pos hρ
  rIn_lt_rOut := half_lt_self hρ

/-- Smooth radial cutoff $\chi_\rho : E \to \mathbb{R}$ (`0 < ρ`) equal to `1` on
`Metric.closedBall 0 (ρ / 2)` and `0` outside `Metric.ball 0 ρ`. -/
noncomputable def normFormRadialBump (ρ : ℝ) (hρ : 0 < ρ) (x : E) : ℝ :=
  (normFormRadialBumpObj (E := E) ρ hρ) x

lemma normFormRadialBump_contDiff {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ∞} :
    ContDiff ℝ n (normFormRadialBump ρ hρ : E → ℝ) :=
  (normFormRadialBumpObj (E := E) ρ hρ).contDiff

lemma normFormRadialBump_one_of_mem_closedBall {ρ : ℝ} (hρ : 0 < ρ) {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) (ρ / 2)) :
    normFormRadialBump ρ hρ x = 1 :=
  (normFormRadialBumpObj (E := E) ρ hρ).one_of_mem_closedBall hx

lemma normFormRadialBump_eventuallyEq_one {ρ : ℝ} (hρ : 0 < ρ) :
    (normFormRadialBump ρ hρ : E → ℝ) =ᶠ[𝓝 (0 : E)] 1 :=
  (normFormRadialBumpObj (E := E) ρ hρ).eventuallyEq_one

lemma normFormRadialBump_zero_of_le_norm {ρ : ℝ} (hρ : 0 < ρ) {x : E} (hx : ρ ≤ ‖x‖) :
    normFormRadialBump ρ hρ x = 0 :=
  (normFormRadialBumpObj (E := E) ρ hρ).zero_of_le_dist (by rwa [dist_zero_right])

lemma normFormRadialBump_nonneg {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    0 ≤ normFormRadialBump ρ hρ x :=
  (normFormRadialBumpObj (E := E) ρ hρ).nonneg' x

lemma normFormRadialBump_le_one {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    normFormRadialBump ρ hρ x ≤ 1 :=
  (normFormRadialBumpObj (E := E) ρ hρ).le_one

lemma normFormRadialBump_norm_le_one {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    ‖normFormRadialBump ρ hρ x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (normFormRadialBump_nonneg hρ x)]
  exact normFormRadialBump_le_one hρ x

/-- Scaling identity relating `normFormRadialBump ρ hρ` to `normFormRadialBump 1 zero_lt_one`. -/
lemma normFormRadialBump_eq_comp_smul {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    normFormRadialBump ρ hρ x = normFormRadialBump 1 zero_lt_one (ρ⁻¹ • x) := by
  dsimp only [normFormRadialBump, ContDiffBump.toFun, Function.comp_apply, normFormRadialBumpObj]
  rw [sub_zero, sub_zero]
  have h1 : ρ / (ρ / 2) = (1 : ℝ) / ((1 : ℝ) / 2) := by field_simp [hρ.ne']
  have h2 : (ρ / 2)⁻¹ • x = ((1 : ℝ) / 2)⁻¹ • (ρ⁻¹ • x) := by
    rw [smul_smul]; congr 1; field_simp [hρ.ne']
  rw [h1, h2]

/-- Derivative scaling bound for `normFormRadialBump ρ hρ`:
`‖iteratedFDeriv ℝ j (normFormRadialBump ρ hρ) x‖ ≤ C_j * ρ⁻¹ ^ j`. -/
lemma normFormRadialBump_exists_iteratedFDeriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (x : E),
      ‖iteratedFDeriv ℝ j (normFormRadialBump ρ hρ : E → ℝ) x‖ ≤ C * (ρ⁻¹) ^ j := by
  let b₁ : E → ℝ := normFormRadialBump 1 zero_lt_one
  have hb₁_cd : ContDiff ℝ (⊤ : ℕ∞) b₁ := normFormRadialBump_contDiff zero_lt_one
  have hj_le : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by norm_cast; exact le_top
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one)
    ((hb₁_cd.continuous_iteratedFDeriv hj_le).norm).continuousOn
  set C := ‖iteratedFDeriv ℝ j b₁ z₀‖ + 1
  refine ⟨C, by positivity, fun ρ hρ x ↦ ?_⟩
  have hb₁_all : ∀ y : E, ‖iteratedFDeriv ℝ j b₁ y‖ ≤ C := fun y ↦ by
    by_cases hy : ‖y‖ ≤ 1
    · exact (hz₀ (mem_closedBall_zero_iff.mpr hy)).trans (by linarith)
    · have hopen := (isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy)
      have hev : b₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen] with w hw
        exact normFormRadialBump_zero_of_le_norm zero_lt_one (le_of_lt hw)
      simp only [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero, norm_zero]
      positivity
  have hfun : (normFormRadialBump ρ hρ : E → ℝ) =
      b₁ ∘ (ρ⁻¹ • ContinuousLinearMap.id ℝ E) := by
    ext y; exact normFormRadialBump_eq_comp_smul hρ y
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hb₁_cd x (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin]
  have hid_norm : ‖ρ⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ ρ⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hρ.le) ContinuousLinearMap.norm_id_le
  exact mul_le_mul (hb₁_all _) (pow_le_pow_left₀ (norm_nonneg _) hid_norm j)
    (by positivity) (by positivity)

end RadialBump

section NearIdContraction

variable {E : Type*} [NormedAddCommGroup E]

/-- Contraction mapping `w ↦ z - ψ w` associated with a near-identity perturbation `y + ψ y`. -/
@[simp] def normFormNearIdFixedMap (ψ : E → E) (z w : E) : E := z - ψ w

lemma contractingWith_nearIdFixedMap {ψ : E → E} (hψ : LipschitzWith (1 / 3 : ℝ≥0) ψ)
    (z : E) : ContractingWith (1 / 3 : ℝ≥0) (normFormNearIdFixedMap ψ z) := by
  refine ⟨by norm_num, fun w₁ w₂ ↦ ?_⟩
  have h1 : dist (normFormNearIdFixedMap ψ z w₁) (normFormNearIdFixedMap ψ z w₂) =
      dist (ψ w₁) (ψ w₂) := by
    simp only [normFormNearIdFixedMap, dist_eq_norm,
      show z - ψ w₁ - (z - ψ w₂) = -(ψ w₁ - ψ w₂) by abel, norm_neg]
  rw [edist_dist, h1, ← edist_dist]
  exact hψ w₁ w₂

end NearIdContraction

section NearIdLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `ψ : E → E` is differentiable with `∀ y, ‖fderiv ℝ ψ y‖ ≤ 1 / 3`, then `ψ` is
`(1 / 3)`-Lipschitz. -/
lemma normFormNearIdInv_lipschitz {ψ : E → E} (hd : Differentiable ℝ ψ)
    (hb : ∀ y : E, ‖fderiv ℝ ψ y‖ ≤ 1 / 3) :
    LipschitzWith (1 / 3 : ℝ≥0) ψ :=
  lipschitzWith_of_nnNorm_fderiv_le hd fun y ↦ by
    rw [← NNReal.coe_le_coe]; simpa using hb y

end NearIdLipschitz

section NearIdDiffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma invertible_id_add_of_opNorm_lt_one {L : E →L[ℝ] E} (hL : ‖L‖ < 1) :
    (ContinuousLinearMap.id ℝ E + L).IsInvertible := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hinj : LinearMap.ker ((ContinuousLinearMap.id ℝ E + L) : E →ₗ[ℝ] E) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    change v + L v = 0 at hv
    by_contra hv0
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h1 : ‖v‖ = ‖L v‖ := by
      calc ‖v‖ = ‖-L v‖ := congrArg norm (eq_neg_of_add_eq_zero_left hv)
        _ = ‖L v‖ := norm_neg _
    have h2 : ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    nlinarith
  have hsurj : LinearMap.range ((ContinuousLinearMap.id ℝ E + L) : E →ₗ[ℝ] E) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker
      ((ContinuousLinearMap.id ℝ E + L) : E →ₗ[ℝ] E)
    rw [hinj, finrank_bot, add_zero] at hrn
    exact hrn
  exact ⟨ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.id ℝ E + L) hinj hsurj,
    ContinuousLinearEquiv.coe_ofBijective _ hinj hsurj⟩

/-- Global inverse of `y ↦ y + ψ y` for a `(1 / 3)`-Lipschitz perturbation `ψ` on `E`, defined
as the unique Banach fixed point of `w ↦ z - ψ w`. -/
noncomputable def normFormNearIdInv (ψ : E → E) (hψ : LipschitzWith (1 / 3 : ℝ≥0) ψ) (z : E) : E :=
  let _ := FiniteDimensional.completeSpace ℝ E
  (contractingWith_nearIdFixedMap hψ z).fixedPoint (normFormNearIdFixedMap ψ z)

/-- Right-inverse identity `(normFormNearIdInv ψ hψ z) + ψ (normFormNearIdInv ψ hψ z) = z`. -/
@[simp] lemma normFormNearIdInv_add_apply {ψ : E → E} (hψ : LipschitzWith (1 / 3 : ℝ≥0) ψ)
    (z : E) : normFormNearIdInv ψ hψ z + ψ (normFormNearIdInv ψ hψ z) = z := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hfp : normFormNearIdFixedMap ψ z (normFormNearIdInv ψ hψ z) =
      normFormNearIdInv ψ hψ z :=
    (contractingWith_nearIdFixedMap hψ z).fixedPoint_isFixedPt
  dsimp only [normFormNearIdFixedMap] at hfp
  exact eq_sub_iff_add_eq.mp hfp.symm

/-- Left-inverse identity `normFormNearIdInv ψ hψ (y + ψ y) = y`. -/
@[simp] lemma normFormNearIdInv_apply_add {ψ : E → E} (hψ : LipschitzWith (1 / 3 : ℝ≥0) ψ)
    (y : E) : normFormNearIdInv ψ hψ (y + ψ y) = y := by
  let _ := FiniteDimensional.completeSpace ℝ E
  symm
  refine (contractingWith_nearIdFixedMap hψ (y + ψ y)).fixedPoint_unique ?_
  change (y + ψ y) - ψ y = y
  abel

lemma normFormNearIdInv_zero {ψ : E → E} (hψ : LipschitzWith (1 / 3 : ℝ≥0) ψ) (hψ0 : ψ 0 = 0) :
    normFormNearIdInv ψ hψ 0 = 0 := by
  have h := normFormNearIdInv_apply_add hψ 0
  rw [zero_add, hψ0] at h
  exact h

lemma normFormNearIdInv_sub_le {ψ : E → E} (hψ : LipschitzWith (1 / 3 : ℝ≥0) ψ) (z₁ z₂ : E) :
    ‖normFormNearIdInv ψ hψ z₁ - normFormNearIdInv ψ hψ z₂‖ ≤ (3 / 2 : ℝ) * ‖z₁ - z₂‖ := by
  set y₁ := normFormNearIdInv ψ hψ z₁
  set y₂ := normFormNearIdInv ψ hψ z₂
  have hz₁ : z₁ = y₁ + ψ y₁ := (normFormNearIdInv_add_apply hψ z₁).symm
  have hz₂ : z₂ = y₂ + ψ y₂ := (normFormNearIdInv_add_apply hψ z₂).symm
  have hlip : ‖ψ y₁ - ψ y₂‖ ≤ (1 / 3 : ℝ) * ‖y₁ - y₂‖ := by
    simpa [dist_eq_norm] using hψ.dist_le_mul y₁ y₂
  have htri : ‖y₁ - y₂‖ ≤ ‖z₁ - z₂‖ + ‖ψ y₁ - ψ y₂‖ := by
    calc ‖y₁ - y₂‖ = ‖(z₁ - z₂) - (ψ y₁ - ψ y₂)‖ := by
            rw [hz₁, hz₂]; congr 1; abel
      _ ≤ ‖z₁ - z₂‖ + ‖ψ y₁ - ψ y₂‖ := norm_sub_le _ _
  linarith

lemma normFormNearIdInv_norm_le_two {ψ : E → E} (hψ : LipschitzWith (1 / 3 : ℝ≥0) ψ)
    (hψ0 : ψ 0 = 0) (z : E) : ‖normFormNearIdInv ψ hψ z‖ ≤ 2 * ‖z‖ := by
  have h := normFormNearIdInv_sub_le hψ z 0
  rw [normFormNearIdInv_zero hψ hψ0, sub_zero, sub_zero] at h
  linarith [norm_nonneg z]

/-- If `ψ : E → E` is `C^n` (`n ≠ 0`) with `∀ y, ‖fderiv ℝ ψ y‖ ≤ 1 / 3`, then
`normFormNearIdInv ψ _` is `C^n` on all of `E`. -/
theorem normFormNearIdInv_contDiff {n : ℕ∞} {ψ : E → E} (hn : n ≠ 0) (hψ_cd : ContDiff ℝ n ψ)
    (hb : ∀ y : E, ‖fderiv ℝ ψ y‖ ≤ 1 / 3) :
    ContDiff ℝ n (normFormNearIdInv ψ (normFormNearIdInv_lipschitz
      (hψ_cd.differentiable (mod_cast hn)) hb)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set hlip := normFormNearIdInv_lipschitz (hψ_cd.differentiable (mod_cast hn)) hb
  set Φ : E → E := fun y ↦ y + ψ y
  have hΦ_cd : ContDiff ℝ n Φ := contDiff_id.add hψ_cd
  rw [contDiff_iff_contDiffAt]
  intro z
  set y := normFormNearIdInv ψ hlip z
  have hyz : Φ y = z := normFormNearIdInv_add_apply hlip z
  obtain ⟨e, he⟩ := invertible_id_add_of_opNorm_lt_one (L := fderiv ℝ ψ y)
    ((hb y).trans_lt (by norm_num))
  have hΦ_fd : HasFDerivAt Φ (e : E →L[ℝ] E) y := by
    rw [he]
    exact (hasFDerivAt_id y).add ((hψ_cd.differentiable (mod_cast hn) y).hasFDerivAt)
  have hloc := (hΦ_cd.contDiffAt (x := y)).to_localInverse hΦ_fd (mod_cast hn)
  rw [hyz] at hloc
  refine hloc.congr_of_eventuallyEq ?_
  have hev := ((hΦ_cd.contDiffAt (x := y)).hasStrictFDerivAt hΦ_fd
    (mod_cast hn)).eventually_left_inverse
  have hinv_lip : LipschitzWith (3 / 2 : ℝ≥0) (normFormNearIdInv ψ hlip) :=
    lipschitzWith_iff_dist_le_mul.mpr fun z₁ z₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
      exact normFormNearIdInv_sub_le hlip z₁ z₂
  have hcont_at : ContinuousAt (normFormNearIdInv ψ hlip) z := hinv_lip.continuous.continuousAt
  have htend : Tendsto (normFormNearIdInv ψ hlip) (𝓝 z) (𝓝 y) := hcont_at
  filter_upwards [htend.eventually hev] with z' hz'
  have hΦinv : Φ (normFormNearIdInv ψ hlip z') = z' := normFormNearIdInv_add_apply hlip z'
  have hz'' : (hΦ_cd.contDiffAt (x := y)).localInverse hΦ_fd (mod_cast hn)
      (Φ (normFormNearIdInv ψ hlip z')) = normFormNearIdInv ψ hlip z' := hz'
  rw [hΦinv] at hz''
  exact hz''.symm

/-- Joint continuity of `(t, z) ↦ normFormNearIdInv (ψ t) (hlip t) z` when `(t, y) ↦ ψ t y` is
jointly continuous. -/
lemma normFormNearIdInv_continuous_uncurry {ψ : ℝ → E → E}
    (hlip : ∀ t, LipschitzWith (1 / 3 : ℝ≥0) (ψ t))
    (hcont : Continuous (Function.uncurry ψ)) :
    Continuous (Function.uncurry fun t z ↦ normFormNearIdInv (ψ t) (hlip t) z) := by
  rw [Metric.continuous_iff]
  rintro ⟨t₀, z₀⟩ ε hε
  set y₀ := normFormNearIdInv (ψ t₀) (hlip t₀) z₀
  have hy₀ : y₀ + ψ t₀ y₀ = z₀ := normFormNearIdInv_add_apply (hlip t₀) z₀
  obtain ⟨δ₁, hδ₁, hψ_cont⟩ := Metric.continuous_iff.mp hcont (t₀, y₀) (ε / 4) (by positivity)
  set δ := min δ₁ (ε / 4)
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ, fun ⟨t, z⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have ht_lt : dist t t₀ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hz_lt : ‖z - z₀‖ < ε / 4 := by
    simpa [dist_eq_norm] using (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 : ‖normFormNearIdInv (ψ t) (hlip t) z - normFormNearIdInv (ψ t) (hlip t) z₀‖ ≤
      (3 / 2 : ℝ) * ‖z - z₀‖ := normFormNearIdInv_sub_le (hlip t) z z₀
  have h2 : ‖normFormNearIdInv (ψ t) (hlip t) z₀ - y₀‖ ≤
      (3 / 2 : ℝ) * ‖z₀ - (y₀ + ψ t y₀)‖ := by
    have := normFormNearIdInv_sub_le (hlip t) z₀ (y₀ + ψ t y₀)
    rwa [normFormNearIdInv_apply_add (hlip t) y₀] at this
  have h3 : z₀ - (y₀ + ψ t y₀) = ψ t₀ y₀ - ψ t y₀ := by rw [← hy₀]; abel
  have hψ_lt : ‖ψ t₀ y₀ - ψ t y₀‖ < ε / 4 := by
    have hp : dist (t, y₀) (t₀, y₀) < δ₁ := by simpa [Prod.dist_eq] using ht_lt
    simpa [Function.uncurry, dist_eq_norm, norm_sub_rev] using @hψ_cont (t, y₀) hp
  rw [dist_eq_norm]
  calc ‖normFormNearIdInv (ψ t) (hlip t) z - y₀‖
    _ ≤ ‖normFormNearIdInv (ψ t) (hlip t) z - normFormNearIdInv (ψ t) (hlip t) z₀‖ +
          ‖normFormNearIdInv (ψ t) (hlip t) z₀ - y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (3 / 2 : ℝ) * ‖z - z₀‖ + (3 / 2 : ℝ) * ‖ψ t₀ y₀ - ψ t y₀‖ := by
          rw [h3] at h2; exact add_le_add h1 h2
    _ < (3 / 2 : ℝ) * (ε / 4) + (3 / 2 : ℝ) * (ε / 4) := by linarith
    _ < ε := by linarith

end NearIdDiffeo

section TaylorJetVanishing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma iteratedFDeriv_swap_zero_one {m : ℕ} {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E → F'} {x : E}
    (hf : ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞) f x) (v : Fin (m + 2) → E) :
    iteratedFDeriv ℝ (m + 2) f x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) f x v := by
  have hCD : ContDiffAt ℝ ((2 : ℕ) : ℕ∞) (iteratedFDeriv ℝ m f) x := by
    have hle : ((2 : ℕ) : ℕ∞ω) + (m : ℕ∞ω) ≤ ((m + 2 : ℕ) : ℕ∞ω) := by norm_cast; omega
    exact hf.iteratedFDeriv_right hle
  have hsym : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ m f) x :=
    hCD.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact le_rfl)
  have h_eq : ∀ w : Fin (m + 2) → E,
      iteratedFDeriv ℝ (m + 2) f x w =
        fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x (w 0) (w 1) (Fin.tail (Fin.tail w)) := by
    intro w
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_eq_comp_left]
    let iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F').symm
    have hfd : fderiv ℝ (fun y ↦ iso (fderiv ℝ (iteratedFDeriv ℝ m f) y)) x =
        (iso : (E →L[ℝ] E [×m]→L[ℝ] F') →L[ℝ] (E [×(m + 1)]→L[ℝ] F')).comp
          (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x) := by
      simpa [Function.comp_def] using
        iso.toContinuousLinearEquiv.comp_fderiv (f := fderiv ℝ (iteratedFDeriv ℝ m f)) (x := x)
    change (fderiv ℝ (fun y ↦ iso (fderiv ℝ (iteratedFDeriv ℝ m f) y)) x (w 0)) (Fin.tail w) = _
    rw [hfd]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearMap.comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply, iso]
    rfl
  rw [h_eq (v ∘ Equiv.swap 0 1), h_eq v]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have htail : Fin.tail (Fin.tail (v ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail v) := by
    ext i
    simp only [Fin.tail, Function.comp_apply]
    have h0 : Fin.succ (Fin.succ i) ≠ 0 := Fin.succ_ne_zero _
    have h1 : Fin.succ (Fin.succ i) ≠ 1 := fun heq ↦
      Fin.succ_ne_zero i (Fin.succ_inj.mp heq)
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [htail, hsym.eq (v 1) (v 0)]

/-- For a `C^m` function on a neighborhood of `x`, `iteratedFDeriv ℝ m f x` is invariant under
permutations of its arguments. -/
lemma normFormIteratedFDeriv_comp_perm {m : ℕ} {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E → F'} {x : E}
    (hf : ContDiffAt ℝ (m : ℕ∞) f x) (v : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v := by
  induction m generalizing f x with
  | zero =>
      congr 1; exact Subsingleton.elim _ _
  | succ m ih =>
      rcases m with _ | m
      · congr 1; ext i; rw [Fin.eq_zero i]; simp [Fin.eq_zero (σ 0)]
      · have hfix0 : ∀ (τ : Equiv.Perm (Fin (m + 2))) (hτ0 : τ 0 = 0) (w : Fin (m + 2) → E),
            iteratedFDeriv ℝ (m + 2) f x (w ∘ τ) = iteratedFDeriv ℝ (m + 2) f x w := by
          intro τ hτ0 w
          have hτ_symm0 : τ.symm 0 = 0 := τ.symm_apply_eq.mpr hτ0.symm
          set τ' : Equiv.Perm (Fin (m + 1)) :=
            { toFun := fun i ↦ Fin.pred (τ i.succ) (fun h ↦
                Fin.succ_ne_zero i (τ.injective (h.trans hτ0.symm)))
              invFun := fun i ↦ Fin.pred (τ.symm i.succ) (fun h ↦
                Fin.succ_ne_zero i (τ.symm.injective (h.trans hτ_symm0.symm)))
              left_inv := fun i ↦ by apply Fin.ext; simp [Equiv.symm_apply_apply]
              right_inv := fun i ↦ by apply Fin.ext; simp [Equiv.apply_symm_apply] }
          have htail_τ : ∀ u : Fin (m + 2) → E,
              Fin.tail (u ∘ τ) = (Fin.tail u) ∘ τ' := fun u ↦ by
            ext i; simp [Fin.tail, τ']
          have hcd_m1 : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞) f x := hf.of_le (by norm_cast; omega)
          obtain ⟨U, hU_nhds, hU_cd⟩ := hcd_m1.contDiffOn (m := (m + 1 : ℕ)) le_rfl (by simp)
          obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hU_nhds
          let domLM (e : Equiv.Perm (Fin (m + 1))) :
              (E [×(m + 1)]→L[ℝ] F') →ₗ[ℝ] (E [×(m + 1)]→L[ℝ] F') :=
            { toFun := fun M ↦ M.domDomCongr e
              map_add' := fun M₁ M₂ ↦ by ext u; simp
              map_smul' := fun c M ↦ by ext u; simp }
          let domL : (E [×(m + 1)]→L[ℝ] F') →L[ℝ] (E [×(m + 1)]→L[ℝ] F') :=
            (domLM τ').mkContinuous 1 fun M ↦ by simp [domLM]
          let domL_inv : (E [×(m + 1)]→L[ℝ] F') →L[ℝ] (E [×(m + 1)]→L[ℝ] F') :=
            (domLM τ'.symm).mkContinuous 1 fun M ↦ by simp [domLM]
          let domEquiv : (E [×(m + 1)]→L[ℝ] F') ≃L[ℝ] (E [×(m + 1)]→L[ℝ] F') :=
            { toLinearEquiv :=
                { toFun := domL
                  invFun := domL_inv
                  left_inv := fun M ↦ by
                    ext u; change M (fun i ↦ u (τ'.symm (τ' i))) = M u
                    rw [show (fun i ↦ u (τ'.symm (τ' i))) = u from
                      funext fun i ↦ congrArg u (τ'.symm_apply_apply i)]
                  right_inv := fun M ↦ by
                    ext u; change M (fun i ↦ u (τ' (τ'.symm i))) = M u
                    rw [show (fun i ↦ u (τ' (τ'.symm i))) = u from
                      funext fun i ↦ congrArg u (τ'.apply_symm_apply i)]
                  map_add' := domL.map_add
                  map_smul' := domL.map_smul }
              continuous_toFun := domL.continuous
              continuous_invFun := domL_inv.continuous }
          have hev_eq : (fun y ↦ domEquiv (iteratedFDeriv ℝ (m + 1) f y)) =ᶠ[𝓝 x]
              iteratedFDeriv ℝ (m + 1) f := by
            filter_upwards [hU₀_open.mem_nhds hxU₀] with y hy
            ext u
            have hfy : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞) f y :=
              (hU_cd y (hU₀_sub hy)).contDiffAt (mem_of_superset (hU₀_open.mem_nhds hy) hU₀_sub)
            exact ih hfy u τ'
          have hfd_eq : fderiv ℝ (domEquiv ∘ iteratedFDeriv ℝ (m + 1) f) x =
              fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x := hev_eq.fderiv_eq
          rw [domEquiv.comp_fderiv] at hfd_eq
          have h0 := congrArg (fun M : E →L[ℝ] (E [×(m + 1)]→L[ℝ] F') ↦ M (w 0) (Fin.tail w))
            hfd_eq
          change (domEquiv (fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x (w 0))) (Fin.tail w) =
            fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x (w 0) (Fin.tail w) at h0
          have hdom : ∀ M : E [×(m + 1)]→L[ℝ] F', domEquiv M = M.domDomCongr τ' := fun _ ↦ rfl
          rw [hdom, ContinuousMultilinearMap.domDomCongr_apply] at h0
          rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, Function.comp_apply,
            hτ0, htail_τ]
          exact h0
        rcases eq_or_ne (σ 0) 0 with h0 | hne0
        · exact hfix0 σ h0 v
        · set j := σ 0
          set τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1 * Equiv.swap 1 j * σ
          have hτ0 : τ 0 = 0 := by
            dsimp only [τ]
            simp only [Equiv.Perm.mul_apply, j, Equiv.swap_apply_right]
          have hswap1j0 : (Equiv.swap (1 : Fin (m + 2)) j) 0 = 0 :=
            Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hne0.symm
          have hdecomp : σ = Equiv.swap 1 j * Equiv.swap 0 1 * τ := by
            ext i
            dsimp only [τ]
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_self]
          rw [hdecomp]
          change iteratedFDeriv ℝ (m + 2) f x (((v ∘ Equiv.swap 1 j) ∘ Equiv.swap 0 1) ∘ τ) = _
          rw [hfix0 τ hτ0 _, iteratedFDeriv_swap_zero_one hf _,
            hfix0 (Equiv.swap 1 j) hswap1j0 v]

/-- Finite-difference polarization identity for a symmetric continuous multilinear map `L`:
if `L (fun _ ↦ y) = 0` for every `y : E`, then `L = 0`. -/
lemma normFormEqZeroOfSymmDiagEqZero {m : ℕ} {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {L : E [×m]→L[ℝ] F'}
    (hsym : ∀ (v : Fin m → E) (σ : Equiv.Perm (Fin m)), L (v ∘ σ) = L v)
    (hdiag : ∀ y : E, L (fun _ ↦ y) = 0) : L = 0 := by
  ext v
  rw [zero_apply]
  have hsum : (∑ S : Finset (Fin m), ((-1 : ℝ) ^ (m - S.card)) •
      L (fun _ ↦ ∑ j ∈ S, v j)) = ((Nat.factorial m : ℝ)) • L v := by
    have hexpand : ∀ S : Finset (Fin m),
        L (fun _ : Fin m ↦ ∑ j ∈ S, v j) =
          ∑ f : Fin m → Fin m, if (∀ i, f i ∈ S) then L (v ∘ f) else 0 := fun S ↦ by
      have h1 : (fun _ : Fin m ↦ ∑ j ∈ S, v j) =
          fun _ ↦ ∑ j ∈ Finset.univ, if j ∈ S then v j else 0 := by
        ext i; simp [Finset.sum_ite_mem]
      rw [h1, ContinuousMultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : ∀ i, f i ∈ S
      · simp [hf, Function.comp_def]
      · simp only [hf, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ := not_forall.mp hf
        exact L.map_coord_zero i₀ (ite_eq_right fun h ↦ (hi₀ h).elim)
    simp_rw [hexpand, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ f : Fin m → Fin m,
        (∑ S : Finset (Fin m), ((-1 : ℝ) ^ (m - S.card)) •
          (if ∀ i, f i ∈ S then L (v ∘ f) else 0)) =
          if Bijective f then L v else 0 := fun f ↦ by
      set R : Finset (Fin m) := Finset.univ.image f
      have hsub_iff : ∀ S : Finset (Fin m), (∀ i, f i ∈ S) ↔ R ⊆ S := fun S ↦ by
        simp [R, Finset.subset_iff]
      have hcoeff : ∀ S : Finset (Fin m),
          ((-1 : ℝ) ^ (m - S.card)) • (if ∀ i, f i ∈ S then L (v ∘ f) else 0) =
            (if R ⊆ S then (-1 : ℝ) ^ (m - S.card) else 0) • L (v ∘ f) := fun S ↦ by
        by_cases hS : ∀ i, f i ∈ S
        · simp [hS, (hsub_iff S).mp hS]
        · simp [hS, mt (hsub_iff S).mpr hS]
      simp_rw [hcoeff, ← Finset.sum_smul]
      by_cases hbij : Bijective f
      · have hR : R = Finset.univ := by
          ext j
          simp only [R, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact hbij.surjective j
        have honly : (∑ S : Finset (Fin m), if R ⊆ S then (-1 : ℝ) ^ (m - S.card) else 0) = 1 := by
          rw [hR, Finset.sum_eq_single Finset.univ]
          · simp
          · intro S _ hSne
            exact ite_eq_right fun h ↦
              (hSne (Finset.eq_univ_iff_forall.mpr fun x ↦ h (Finset.mem_univ x))).elim
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ite_eq_left hbij, honly, one_smul]
        exact hsym v (Equiv.ofBijective f hbij)
      · rw [ite_eq_right hbij]
        have hne : R ≠ Finset.univ := by
          intro hR
          apply hbij
          have hsurj : Surjective f := fun j ↦ by
            have := hR ▸ Finset.mem_univ j
            simpa [R] using this
          exact (Finite.injective_iff_surjective.mpr hsurj).bijective_of_finite
        set U : Finset (Fin m) := Finset.univ \ R
        have hU_ne : U.Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hsub
          exact hne (Finset.eq_univ_of_forall fun j ↦ hsub (Finset.mem_univ j))
        have hpow : (∑ S : Finset (Fin m), if R ⊆ S then (-1 : ℝ) ^ (m - S.card) else 0) =
            ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun S _ ↦ S \ R) ?_ ?_ ?_ ?_
          · intro S _
            simp [U, Finset.mem_powerset]
          · intro S₁ hS₁ S₂ hS₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
            calc S₁ = (S₁ \ R) ∪ R := (Finset.sdiff_union_of_subset hS₁).symm
              _ = (S₂ \ R) ∪ R := by rw [heq]
              _ = S₂ := Finset.sdiff_union_of_subset hS₂
          · intro T hT
            rw [Finset.mem_powerset] at hT
            refine ⟨T ∪ R, by simp, ?_⟩
            have hdisj : Disjoint T R := Finset.disjoint_left.mpr fun x hx ↦
              (Finset.mem_sdiff.mp (hT hx)).2
            exact Finset.union_sdiff_cancel_right hdisj
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            have h1 : (S \ R).card = S.card - R.card := Finset.card_sdiff_of_subset hS
            have h2 : U.card = m - R.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
                Fintype.card_fin]
            have h3 : R.card ≤ S.card := Finset.card_le_card hS
            have h4 : S.card ≤ m := by
              simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
            congr 1; omega
        have hbinom : (∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card)) = 0 := by
          have heq : ∀ T ∈ U.powerset,
              (-1 : ℝ) ^ (U.card - T.card) = (-1 : ℝ) ^ U.card * ((-1 : ℤ) ^ T.card : ℤ) := by
            intro T hT
            have hle : T.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
            push_cast
            have hsign : ∀ k : ℕ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := fun k ↦ by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
            calc (-1 : ℝ) ^ (U.card - T.card)
              _ = (-1 : ℝ) ^ (U.card - T.card) * ((-1 : ℝ) ^ T.card * (-1 : ℝ) ^ T.card) := by
                  rw [hsign, mul_one]
              _ = (-1 : ℝ) ^ U.card * (-1 : ℝ) ^ T.card := by
                  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
          rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, ← Int.cast_sum,
            Finset.sum_powerset_neg_one_pow_card_of_nonempty hU_ne, Int.cast_zero, mul_zero]
        rw [hpow, hbinom, zero_smul]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hcard_bij : (Finset.univ.filter (fun f : Fin m → Fin m ↦ Bijective f)).card =
        Nat.factorial m := by
      classical
      have hcard_eq : (Finset.univ.filter (fun f : Fin m → Fin m ↦ Bijective f)).card =
          (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
        symm
        refine Finset.card_bij (fun (e : Equiv.Perm (Fin m)) _ ↦ (e : Fin m → Fin m)) ?_ ?_ ?_
        · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩
        · intro e₁ _ e₂ _ h; exact DFunLike.coe_injective h
        · intro f hf
          exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
      rw [hcard_eq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hcard_bij, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [hdiag, smul_zero, Finset.sum_const_zero] at hsum
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1 := congrArg ((Nat.factorial m : ℝ)⁻¹ • ·) hsum.symm
  simpa [smul_smul, hfac] using h1

/-- If `f : E → F'` is `C^m` on a neighborhood of `0`, `iteratedFDeriv ℝ j f 0 = 0` for all `j < m`,
and `f =o[𝓝 0] (fun y ↦ ‖y‖ ^ m)`, then `iteratedFDeriv ℝ m f 0 = 0`. -/
lemma normFormIteratedFDeriv_eq_zero_of_isLittleO {m : ℕ} {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {f : E → F'}
    (hf : ContDiffAt ℝ (m : ℕ∞) f 0)
    (hlow : ∀ j < m, iteratedFDeriv ℝ j f 0 = 0)
    (ho : f =o[𝓝 (0 : E)] fun y : E ↦ ‖y‖ ^ m) :
    iteratedFDeriv ℝ m f 0 = 0 := by
  induction m with
  | zero =>
      ext v
      rw [iteratedFDeriv_zero_apply, zero_apply]
      have h0 : Tendsto f (𝓝 (0 : E)) (𝓝 0) := by
        simpa [pow_zero, Asymptotics.isLittleO_one_iff] using ho
      exact tendsto_nhds_unique hf.continuousAt.tendsto h0
  | succ m _ =>
      refine normFormEqZeroOfSymmDiagEqZero
        (fun v σ ↦ normFormIteratedFDeriv_comp_perm hf v σ) fun y ↦ ?_
      by_cases hy : y = 0
      · subst hy; exact ContinuousMultilinearMap.map_zero _
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := (m + 1 : ℕ)) le_rfl (by simp)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
      have hcont : ContinuousAt (iteratedFDeriv ℝ (m + 1) f) 0 := by
        have hle : ((0 : ℕ) : ℕ∞ω) + ((m + 1 : ℕ) : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by simp
        exact (hf.iteratedFDeriv_right hle).continuousAt
      have hcont_eval : ContinuousAt (fun z ↦ iteratedFDeriv ℝ (m + 1) f z (fun _ ↦ y)) 0 :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ E) F'
          (fun _ ↦ y)).continuous.continuousAt.comp hcont
      set c₀ := ‖iteratedFDeriv ℝ (m + 1) f 0 (fun _ ↦ y)‖ + 1
      obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp
        (hcont_eval.eventually (Metric.ball_mem_nhds _ one_pos))
      set δ₀ := min (δ / ‖y‖) (η / ‖y‖)
      have hδ₀_pos : 0 < δ₀ := lt_min (div_pos hδ_pos hy_pos) (div_pos hη_pos hy_pos)
      have hball_rad : ∀ {r t s : ℝ}, |t| < r / ‖y‖ → s ∈ Icc (0 : ℝ) 1 →
          (s * t) • y ∈ Metric.ball 0 r := fun {r t s} ht hs ↦ by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, mul_assoc]
        exact (mul_le_of_le_one_left (by positivity) hs.2).trans_lt
          ((mul_lt_mul_of_pos_right ht hy_pos).trans_eq (div_mul_cancel₀ r hy_pos.ne'))
      have hcd_all : ∀ {t : ℝ}, |t| < δ₀ → ∀ s ∈ Icc (0 : ℝ) 1,
          ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞) f (0 + s • (t • y)) := fun ht s hs ↦ by
        rw [zero_add, smul_smul]
        have hmem := hball_rad (ht.trans_le (min_le_left _ _)) hs
        exact (hU_cd _ (hδ_sub hmem)).contDiffAt
          (mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) hδ_sub)
      have ht_ev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < δ₀ :=
        (continuous_abs.tendsto (0 : ℝ)).eventually (Iio_mem_nhds (by simpa using hδ₀_pos))
      have hrem_tend : Tendsto (fun t : ℝ ↦
          ∫ s in (0 : ℝ)..1, (1 - s) ^ m • iteratedFDeriv ℝ (m + 1) f ((s * t) • y) (fun _ ↦ y))
          (𝓝 (0 : ℝ))
          (𝓝 (∫ s in (0 : ℝ)..1, (1 - s) ^ m • iteratedFDeriv ℝ (m + 1) f 0 (fun _ ↦ y))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ c₀) ?_ ?_ (intervalIntegrable_const (c := c₀)) ?_
        · filter_upwards [ht_ev] with t ht
          have hcont_s : ContinuousOn (fun s : ℝ ↦
              (1 - s) ^ m • iteratedFDeriv ℝ (m + 1) f ((s * t) • y) (fun _ ↦ y)) (Icc 0 1) := by
            intro s hs
            have hcd_s : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞) f ((s * t) • y) := by
              simpa [zero_add, smul_smul] using hcd_all ht s hs
            have hle : ((0 : ℕ) : ℕ∞ω) + ((m + 1 : ℕ) : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by simp
            have hca' : ContinuousAt (fun r : ℝ ↦ iteratedFDeriv ℝ (m + 1) f ((r * t) • y)) s :=
              ContinuousAt.comp (g := iteratedFDeriv ℝ (m + 1) f)
                (f := fun r : ℝ ↦ (r * t) • y) (hcd_s.iteratedFDeriv_right hle).continuousAt
                ((continuousAt_id.mul continuousAt_const).smul continuousAt_const)
            have hcb : ContinuousAt (fun r : ℝ ↦ iteratedFDeriv ℝ (m + 1) f ((r * t) • y)
                (fun _ ↦ y)) s :=
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ E) F'
                (fun _ ↦ y)).continuous.continuousAt.comp hca'
            exact (((continuous_const.sub continuous_id).pow m).continuousAt.smul
              hcb).continuousWithinAt
          rw [uIoc_of_le (zero_le_one' ℝ)]
          exact (hcont_s.aestronglyMeasurable (μ := volume) measurableSet_Icc).mono_set
            Ioc_subset_Icc_self
        · filter_upwards [ht_ev] with t ht
          refine Eventually.of_forall fun s hs ↦ ?_
          have hs_icc : s ∈ Icc (0 : ℝ) 1 :=
            Ioc_subset_Icc_self (uIoc_of_le (zero_le_one' ℝ) ▸ hs)
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hs_icc.2) m)]
          have h1m : (1 - s) ^ m ≤ 1 :=
            pow_le_one₀ (sub_nonneg.mpr hs_icc.2) (by linarith [hs_icc.1])
          have hdist : ‖iteratedFDeriv ℝ (m + 1) f ((s * t) • y) (fun _ ↦ y) -
              iteratedFDeriv ℝ (m + 1) f 0 (fun _ ↦ y)‖ < 1 := by
            simpa [dist_eq_norm] using hη (hball_rad (ht.trans_le (min_le_right _ _)) hs_icc)
          have hnorm : ‖iteratedFDeriv ℝ (m + 1) f ((s * t) • y) (fun _ ↦ y)‖ ≤ c₀ := by
            have := norm_sub_norm_le (iteratedFDeriv ℝ (m + 1) f ((s * t) • y) (fun _ ↦ y))
              (iteratedFDeriv ℝ (m + 1) f 0 (fun _ ↦ y))
            dsimp only [c₀]; linarith
          exact (mul_le_mul h1m hnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul c₀)
        · filter_upwards with s _
          have hc : Continuous (fun t : ℝ ↦ (s * t) • y) :=
            (continuous_const.mul continuous_id).smul continuous_const
          exact tendsto_const_nhds.smul
            (hcont_eval.tendsto.comp (by simpa only [mul_zero, zero_smul] using hc.tendsto 0))
      have hrem_eq : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
          ((Nat.factorial m : ℝ)⁻¹ * t ^ (m + 1))⁻¹ • f (t • y) =
            ∫ s in (0 : ℝ)..1,
              (1 - s) ^ m • iteratedFDeriv ℝ (m + 1) f ((s * t) • y) (fun _ ↦ y) := by
        filter_upwards [nhdsWithin_le_nhds ht_ev, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
        have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := m) (x := (0 : E))
          (y := t • y) (f := f) (fun s hs ↦ hcd_all ht s hs)
        rw [zero_add, Finset.sum_eq_zero (fun k hk ↦ by
          rw [hlow k (Finset.mem_range.mp hk), zero_apply, smul_zero]), zero_add] at htay
        simp_rw [zero_add, smul_smul] at htay
        have hmult : (∫ s in (0 : ℝ)..1,
            (1 - s) ^ m • iteratedFDeriv ℝ (m + 1) f ((s * t) • y) (fun _ ↦ t • y)) =
            t ^ (m + 1) • ∫ s in (0 : ℝ)..1,
              (1 - s) ^ m • iteratedFDeriv ℝ (m + 1) f ((s * t) • y) (fun _ ↦ y) := by
          rw [← intervalIntegral.integral_smul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
            smul_comm, smul_smul]
        rw [htay, hmult, smul_smul, smul_smul,
          show ((Nat.factorial m : ℝ)⁻¹ * t ^ (m + 1))⁻¹ * (Nat.factorial m : ℝ)⁻¹ *
            t ^ (m + 1) = 1 by field_simp, one_smul]
      have ho_t : Tendsto (fun t : ℝ ↦ ((Nat.factorial m : ℝ)⁻¹ * t ^ (m + 1))⁻¹ • f (t • y))
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h0_within : Tendsto (fun t : ℝ ↦ t • y) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ t • y) := continuous_id.smul continuous_const
          have h0 : Tendsto (fun t : ℝ ↦ t • y) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa only [zero_smul] using hc.tendsto 0
          exact h0.mono_left nhdsWithin_le_nhds
        have hcomp := ho.comp_tendsto h0_within
        have hpow_eq : (fun t : ℝ ↦ ‖t • y‖ ^ (m + 1)) =O[𝓝[≠] (0 : ℝ)]
            fun t : ℝ ↦ (Nat.factorial m : ℝ)⁻¹ * t ^ (m + 1) := by
          refine Asymptotics.IsBigO.of_bound
            ((Nat.factorial m : ℝ) * ‖y‖ ^ (m + 1)) (Eventually.of_forall fun t ↦ ?_)
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_smul, Real.norm_eq_abs,
            mul_pow, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, abs_pow]
          have : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
          exact le_of_eq (by field_simp)
        have hcomb := (hcomp.trans_isBigO hpow_eq).norm_norm
        rw [Asymptotics.isLittleO_iff_tendsto' (by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0) hzero
          exact absurd hzero (norm_ne_zero_iff.mpr (mul_ne_zero
            (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
            (pow_ne_zero _ ht0))))] at hcomb
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact hcomb.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t _
          rw [Function.comp_apply, norm_smul, norm_inv, div_eq_inv_mul])
      have hint_eq : (∫ s in (0 : ℝ)..1, (1 - s) ^ m • iteratedFDeriv ℝ (m + 1) f 0 (fun _ ↦ y)) =
          ((m + 1 : ℝ)⁻¹) • iteratedFDeriv ℝ (m + 1) f 0 (fun _ ↦ y) := by
        rw [intervalIntegral.integral_smul_const,
          intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ m) 1,
          sub_zero, sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, one_pow,
          one_div]
      have hzero : ((m + 1 : ℝ)⁻¹) • iteratedFDeriv ℝ (m + 1) f 0 (fun _ ↦ y) = 0 := by
        rw [← hint_eq]
        exact tendsto_nhds_unique (hrem_tend.mono_left nhdsWithin_le_nhds) (ho_t.congr' hrem_eq)
      exact (smul_eq_zero.mp hzero).resolve_left (inv_ne_zero (by positivity))

/-- If `f : E → F'` is `C^k` at `0` and `f =o[𝓝 0] (fun y ↦ ‖y‖ ^ k)`, then all iterated Fréchet
derivatives of `f` at `0` of order `j ≤ k` vanish. -/
lemma normFormIteratedFDeriv_eq_zero_of_isLittleO_pow {k : ℕ} {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {f : E → F'}
    (hf : ContDiffAt ℝ (k : ℕ∞) f 0)
    (ho : f =o[𝓝 (0 : E)] fun y : E ↦ ‖y‖ ^ k) :
    ∀ j ≤ k, iteratedFDeriv ℝ j f 0 = 0 := by
  intro j hjk
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      refine normFormIteratedFDeriv_eq_zero_of_isLittleO
        (hf.of_le (by norm_cast)) (fun i hi ↦ ih i hi (hi.le.trans hjk)) ?_
      refine ho.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : E) one_pos] with y hy
      rw [mem_ball_zero_iff] at hy
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), one_mul]
      exact pow_le_pow_of_le_one (norm_nonneg y) hy.le hjk

/-- Quantitative Taylor remainder estimate: if `g : E → F'` is `C^{m+1}`, all iterated Fréchet
derivatives of `g` at `0` up to order `m` vanish, and `‖iteratedFDeriv ℝ (m + 1) g z‖ ≤ M` for
all `z`, then `‖g y‖ ≤ M * ‖y‖ ^ (m + 1)` for all `y : E`. -/
lemma normFormTaylorBoundOfJetZero {m : ℕ} {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {g : E → F'} {M : ℝ}
    (hg : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g)
    (hjet : ∀ j ≤ m, iteratedFDeriv ℝ j g 0 = 0)
    (hbound : ∀ z : E, ‖iteratedFDeriv ℝ (m + 1) g z‖ ≤ M) (y : E) :
    ‖g y‖ ≤ M * ‖y‖ ^ (m + 1) := by
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := m) (x := (0 : E))
    (y := y) (f := g) (fun s _ ↦ hg.contDiffAt)
  rw [zero_add, Finset.sum_eq_zero (fun j hj ↦ by
    rw [hjet j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), zero_apply, smul_zero]),
    zero_add] at htay
  rw [htay, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hint_le : ‖∫ s in (0 : ℝ)..1,
      (1 - s) ^ m • iteratedFDeriv ℝ (m + 1) g (0 + s • y) (fun _ ↦ y)‖ ≤
      M * ‖y‖ ^ (m + 1) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖y‖ ^ (m + 1)) ?_).trans_eq
      (by simp)
    intro s hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (uIoc_of_le (zero_le_one' ℝ) ▸ hs)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hs_icc.2) m)]
    have h1m : (1 - s) ^ m ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hs_icc.2) (by linarith [hs_icc.1])
    have hval : ‖iteratedFDeriv ℝ (m + 1) g (0 + s • y) (fun _ ↦ y)‖ ≤ M * ‖y‖ ^ (m + 1) := by
      calc ‖iteratedFDeriv ℝ (m + 1) g (0 + s • y) (fun _ ↦ y)‖
        _ ≤ ‖iteratedFDeriv ℝ (m + 1) g (0 + s • y)‖ * ∏ _ : Fin (m + 1), ‖y‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M * ‖y‖ ^ (m + 1) := by
            rw [Finset.prod_const, Finset.card_fin]
            exact mul_le_mul_of_nonneg_right (hbound _) (pow_nonneg (norm_nonneg _) _)
    exact (mul_le_mul h1m hval (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfac_inv : (Nat.factorial m : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (mod_cast Nat.factorial_pos m)
  exact (mul_le_mul hfac_inv hint_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end TaylorJetVanishing

section NearIdInvBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Explicit Fréchet derivative formula for `normFormNearIdInv ψ hlip`:
`fderiv ℝ (normFormNearIdInv ψ hlip) z = (id + fderiv ℝ ψ (normFormNearIdInv ψ hlip z))⁻¹`. -/
lemma normFormNearIdInv_fderiv_eq {ψ : E → E} (hψ_cd : ContDiff ℝ 1 ψ)
    (hb : ∀ y : E, ‖fderiv ℝ ψ y‖ ≤ 1 / 3) (z : E) :
    fderiv ℝ (normFormNearIdInv ψ
      (normFormNearIdInv_lipschitz (hψ_cd.differentiable one_ne_zero) hb)) z =
      (ContinuousLinearMap.id ℝ E + fderiv ℝ ψ (normFormNearIdInv ψ
        (normFormNearIdInv_lipschitz (hψ_cd.differentiable one_ne_zero) hb) z)).inverse := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set hlip := normFormNearIdInv_lipschitz (hψ_cd.differentiable one_ne_zero) hb
  set Φinv := normFormNearIdInv ψ hlip
  set Φ : E → E := fun y ↦ y + ψ y
  set y := Φinv z
  have hΦ_diff : DifferentiableAt ℝ Φ y :=
    differentiableAt_id.add ((hψ_cd.differentiable one_ne_zero) y)
  have hinv_diff : DifferentiableAt ℝ Φinv z :=
    ((normFormNearIdInv_contDiff one_ne_zero hψ_cd hb).differentiable one_ne_zero) z
  obtain ⟨e, he⟩ := invertible_id_add_of_opNorm_lt_one ((hb y).trans_lt (by norm_num))
  have hΦ_fd : fderiv ℝ Φ y = ContinuousLinearMap.id ℝ E + fderiv ℝ ψ y :=
    ((hasFDerivAt_id y).add (((hψ_cd.differentiable one_ne_zero) y).hasFDerivAt)).fderiv
  have hid : fderiv ℝ (Φ ∘ Φinv) z = ContinuousLinearMap.id ℝ E := by
    rw [show Φ ∘ Φinv = id by ext w; exact normFormNearIdInv_add_apply hlip w, fderiv_id]
  rw [fderiv_comp z (by simpa [Φinv, y] using hΦ_diff) hinv_diff, hΦ_fd] at hid
  have h1 : (e : E →L[ℝ] E).comp (fderiv ℝ Φinv z) = ContinuousLinearMap.id ℝ E := by
    rw [he]; exact hid
  have h2 := congrArg (ContinuousLinearMap.comp (e.symm : E →L[ℝ] E)) h1
  rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_id,
    show (e.symm : E →L[ℝ] E).comp (e : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E by ext v; simp,
    ContinuousLinearMap.id_comp] at h2
  rw [h2, ← he, ContinuousLinearMap.inverse_equiv]

/-- Operator norm bound `‖fderiv ℝ (normFormNearIdInv ψ hlip) z‖ ≤ 3 / 2`. -/
lemma normFormNearIdInv_norm_fderiv_le {ψ : E → E} (hψ_cd : ContDiff ℝ 1 ψ)
    (hb : ∀ y : E, ‖fderiv ℝ ψ y‖ ≤ 1 / 3) (z : E) :
    ‖fderiv ℝ (normFormNearIdInv ψ
      (normFormNearIdInv_lipschitz (hψ_cd.differentiable one_ne_zero) hb)) z‖ ≤ 3 / 2 := by
  set hlip := normFormNearIdInv_lipschitz (hψ_cd.differentiable one_ne_zero) hb
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hd : DifferentiableAt ℝ (normFormNearIdInv ψ hlip) z :=
    ((normFormNearIdInv_contDiff one_ne_zero hψ_cd hb).differentiable one_ne_zero) z
  have h1 := ((hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z) (by simp)).tendsto_slope_zero)
  refine le_of_tendsto (by simpa [Function.comp_apply, one_smul, zero_add] using h1.norm) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  calc |t|⁻¹ * ‖normFormNearIdInv ψ hlip (z + t • v) - normFormNearIdInv ψ hlip z‖
    _ ≤ |t|⁻¹ * ((3 / 2 : ℝ) * ‖(z + t • v) - z‖) :=
        mul_le_mul_of_nonneg_left (normFormNearIdInv_sub_le hlip _ _) (by positivity)
    _ = (3 / 2 : ℝ) * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; field_simp

/-- Uniform bound on `‖iteratedFDeriv ℝ j (normFormNearIdInv ψ hlip) z‖` for `1 ≤ j ≤ r` in terms
of a uniform derivative bound `B` on `ψ`. -/
lemma normFormNearIdInv_exists_iteratedFDeriv_bound (r : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ψ : E → E} (hψ_cd : ContDiff ℝ (max 1 r : ℕ∞) ψ)
      (hb : ∀ y : E, ‖fderiv ℝ ψ y‖ ≤ 1 / 3),
      (∀ i, 1 ≤ i → i ≤ r → ∀ y : E, ‖iteratedFDeriv ℝ i ψ y‖ ≤ B) →
      ∀ j, 1 ≤ j → j ≤ r → ∀ z : E, ‖iteratedFDeriv ℝ j (normFormNearIdInv ψ
        (normFormNearIdInv_lipschitz (hψ_cd.differentiable (by simp)) hb)) z‖ ≤ C := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hclm_inv_bounds : ∀ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (L : E →L[ℝ] E),
      ‖L‖ ≤ 1 / 3 →
        ‖iteratedFDeriv ℝ m (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
          (ContinuousLinearMap.id ℝ E + L)‖ ≤ K := fun m ↦ by
    have hcomp : IsCompact ((fun L : E →L[ℝ] E ↦ ContinuousLinearMap.id ℝ E + L) ''
        Metric.closedBall (0 : E →L[ℝ] E) (1 / 3)) :=
      (isCompact_closedBall (0 : E →L[ℝ] E) (1 / 3)).image (continuous_const.add continuous_id)
    have hcont : ContinuousOn (fun A : E →L[ℝ] E ↦
        ‖iteratedFDeriv ℝ m (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) A‖)
        ((fun L : E →L[ℝ] E ↦ ContinuousLinearMap.id ℝ E + L) ''
          Metric.closedBall (0 : E →L[ℝ] E) (1 / 3)) := by
      rintro A ⟨L, hL, rfl⟩
      have hL' : ‖L‖ ≤ 1 / 3 := by simpa [mem_closedBall_zero_iff] using hL
      have hinv : (ContinuousLinearMap.id ℝ E + L).IsInvertible :=
        invertible_id_add_of_opNorm_lt_one (hL'.trans_lt (by norm_num))
      have hcd : ContDiffAt ℝ (m : ℕ∞)
          (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
          (ContinuousLinearMap.id ℝ E + L) := hinv.contDiffAt_map_inverse
      exact ((hcd.continuousAt_iteratedFDeriv (by norm_cast)).norm).continuousWithinAt
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
    refine ⟨max M 1, by positivity, fun L hL ↦ ?_⟩
    have hM' := hM (ContinuousLinearMap.id ℝ E + L) ⟨L, mem_closedBall_zero_iff.mpr hL, rfl⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hM'
    exact hM'.trans (le_max_left M 1)
  have hbound_step : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {ψ : E → E}
      (hψ_cd : ContDiff ℝ ((max 1 (m + 1) : ℕ) : ℕ∞) ψ)
      (hb : ∀ y : E, ‖fderiv ℝ ψ y‖ ≤ 1 / 3),
      (∀ i, 1 ≤ i → i ≤ m + 1 → ∀ y : E, ‖iteratedFDeriv ℝ i ψ y‖ ≤ B) →
      ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ z : E, ‖iteratedFDeriv ℝ j (normFormNearIdInv ψ
        (normFormNearIdInv_lipschitz (hψ_cd.differentiable (by simp)) hb)) z‖ ≤ C := by
    intro m
    induction m with
    | zero =>
        refine ⟨3 / 2, by norm_num, fun {ψ} hψ_cd hb _ j hj1 hj2 z ↦ ?_⟩
        obtain rfl : j = 1 := by omega
        rw [norm_iteratedFDeriv_one]
        exact normFormNearIdInv_norm_fderiv_le (hψ_cd.of_le (by simp)) hb z
    | succ m ih =>
        obtain ⟨Cprev, hCprev, hprev⟩ := ih
        set B' := max (max B Cprev) 1
        choose Ki hKi_pos hKi_le using fun i : Fin (m + 2) ↦ hclm_inv_bounds i.val
        set Kmax := 1 + ∑ i : Fin (m + 2), Ki i
        have hKmax_pos : 0 < Kmax := by
          have : 0 ≤ ∑ i : Fin (m + 2), Ki i := Finset.sum_nonneg fun i _ ↦ (hKi_pos i).le
          linarith
        set Cg₂ := ((m + 1).factorial : ℝ) * Kmax * B' ^ (m + 1) + 2
        set Cnew := max Cprev (((m + 1).factorial : ℝ) * Cg₂ * B' ^ (m + 1))
        refine ⟨Cnew, lt_of_lt_of_le hCprev (le_max_left _ _),
          fun {ψ} hψ_cd hb hB j hj1 hj2 z ↦ ?_⟩
        have hle_prev : (((max 1 (m + 1) : ℕ) : ℕ∞) : ℕ∞ω) ≤
            (((max 1 (m + 1 + 1) : ℕ) : ℕ∞) : ℕ∞ω) := by norm_cast; omega
        by_cases hj_le : j ≤ m + 1
        · exact (hprev (hψ_cd.of_le hle_prev) hb
            (fun i hi1 him ↦ hB i hi1 (him.trans (Nat.le_succ _))) j hj1 hj_le z).trans
            (le_max_left _ _)
        · obtain rfl : j = m + 2 := by omega
          set hlip := normFormNearIdInv_lipschitz (hψ_cd.differentiable (by simp)) hb
          set Φinv := normFormNearIdInv ψ hlip
          have hfd_norm : ‖iteratedFDeriv ℝ (m + 2) Φinv z‖ =
              ‖iteratedFDeriv ℝ (m + 1) (fderiv ℝ Φinv) z‖ := by
            rw [show m + 2 = (m + 1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv]
          rw [hfd_norm]
          have hle_cd : (((m + 2 : ℕ) : ℕ∞) : ℕ∞ω) ≤
              (((max 1 (m + 1 + 1) : ℕ) : ℕ∞) : ℕ∞ω) := by norm_cast
          have hΦinv_sub_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) Φinv :=
            (normFormNearIdInv_contDiff (by simp) (hψ_cd.of_le hle_cd) hb).of_le
              (by norm_cast; omega)
          have hfderiv_eq : fderiv ℝ Φinv =
              ((ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) ∘ (fun y : E ↦
                ContinuousLinearMap.id ℝ E + fderiv ℝ ψ y)) ∘ Φinv := by
            ext z' v
            exact DFunLike.congr_fun
              (normFormNearIdInv_fderiv_eq (hψ_cd.of_le (by norm_cast)) hb z') v
          rw [hfderiv_eq]
          set g₁ : E → (E →L[ℝ] E) := fun y ↦ ContinuousLinearMap.id ℝ E + fderiv ℝ ψ y
          have hfd_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) (fderiv ℝ ψ) := by
            rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m + 1 : ℕ) from rfl]
            exact ((hψ_cd.of_le hle_cd).fderiv_right (by norm_cast)).of_le le_rfl
          have hg₁_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) g₁ := contDiff_const.add hfd_cd
          set U_inv : Set (E →L[ℝ] E) := Metric.ball (ContinuousLinearMap.id ℝ E) 1
          have hU_open : IsOpen U_inv := Metric.isOpen_ball
          have hU_inv : ∀ A ∈ U_inv, A.IsInvertible := fun A hA ↦ by
            have hlt : ‖A - ContinuousLinearMap.id ℝ E‖ < 1 := by
              simpa [U_inv, Metric.mem_ball, dist_eq_norm] using hA
            rw [show A = ContinuousLinearMap.id ℝ E + (A - ContinuousLinearMap.id ℝ E) by abel]
            exact invertible_id_add_of_opNorm_lt_one hlt
          have hg₂_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω)
              ((ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) ∘ g₁) :=
            contDiff_iff_contDiffAt.mpr fun y ↦
              ((invertible_id_add_of_opNorm_lt_one ((hb y).trans_lt (by norm_num)))
                |>.contDiffAt_map_inverse).comp y hg₁_cd.contDiffAt
          have hinv_open_cd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω)
              (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) U_inv :=
            fun A hA ↦ ((hU_inv A hA).contDiffAt_map_inverse).contDiffWithinAt
          have hg₁_norm_deriv : ∀ y : E, ∀ i, 1 ≤ i → i ≤ m + 1 →
              ‖iteratedFDeriv ℝ i g₁ y‖ ≤ B' ^ i := fun y i hi1 him ↦ by
            have hcd_fd : ContDiffAt ℝ (i : ℕ∞ω) (fderiv ℝ ψ) y :=
              (hfd_cd.of_le (by norm_cast)).contDiffAt
            rw [show g₁ = (fun _ : E ↦ ContinuousLinearMap.id ℝ E) + fderiv ℝ ψ from rfl,
              iteratedFDeriv_add_apply contDiffAt_const hcd_fd,
              iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add,
              norm_iteratedFDeriv_fderiv]
            exact (hB (i + 1) (by omega) (by omega) y).trans
              (((le_max_left B Cprev).trans (le_max_left _ _)).trans
                (le_self_pow₀ (le_max_right _ _) (by omega)))
          have hg₂_bound : ∀ y : E, ∀ i, i ≤ m + 1 →
              ‖iteratedFDeriv ℝ i
                ((ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) ∘ g₁) y‖ ≤ Cg₂ := by
            intro y i him
            rcases eq_or_ne i 0 with rfl | hi0
            · rw [norm_iteratedFDeriv_zero, Function.comp_apply]
              have h0le := hKi_le ⟨0, Nat.zero_lt_succ _⟩ (fderiv ℝ ψ y) (hb y)
              rw [norm_iteratedFDeriv_zero] at h0le
              have hs := Finset.single_le_sum (f := Ki) (fun k _ ↦ (hKi_pos k).le)
                (Finset.mem_univ (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)))
              have h_le1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := mod_cast Nat.factorial_pos _
              have h_le2 : 1 ≤ B' ^ (m + 1) := one_le_pow₀ (le_max_right _ _)
              calc ‖(g₁ y).inverse‖
                _ ≤ Kmax := h0le.trans (by linarith)
                _ = 1 * Kmax * 1 := by ring
                _ ≤ ((m + 1).factorial : ℝ) * Kmax * B' ^ (m + 1) := by gcongr
                _ ≤ Cg₂ := by dsimp only [Cg₂]; linarith
            · have hinv_range : Set.range g₁ ⊆ U_inv := by
                rintro _ ⟨w, rfl⟩
                simp only [U_inv, g₁, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
                exact (hb w).trans_lt (by norm_num)
              have hC_inv : ∀ j, j ≤ i →
                  ‖iteratedFDerivWithin ℝ j
                    (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) U_inv (g₁ y)‖ ≤
                    Kmax := fun j hj ↦ by
                have hj_lt : j < m + 2 := by omega
                rw [iteratedFDerivWithin_of_isOpen j hU_open (hinv_range ⟨y, rfl⟩)]
                have hs := Finset.single_le_sum (f := Ki) (fun k _ ↦ (hKi_pos k).le)
                  (Finset.mem_univ (⟨j, hj_lt⟩ : Fin (m + 2)))
                exact (hKi_le ⟨j, hj_lt⟩ (fderiv ℝ ψ y) (hb y)).trans (by linarith)
              have hstep := norm_iteratedFDeriv_comp_le' hinv_range hU_open.uniqueDiffOn
                (hinv_open_cd.of_le (by norm_cast)) (hg₁_cd.of_le (by norm_cast)) le_rfl y hC_inv
                (fun j hj1 hj ↦ hg₁_norm_deriv y j hj1 (hj.trans him))
              have hfac_le : (i.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) :=
                mod_cast Nat.factorial_le him
              have hpow_le : B' ^ i ≤ B' ^ (m + 1) := pow_le_pow_right₀ (le_max_right _ _) him
              calc ‖iteratedFDeriv ℝ i
                    ((ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) ∘ g₁) y‖
                _ ≤ (i.factorial : ℝ) * Kmax * B' ^ i := hstep
                _ ≤ ((m + 1).factorial : ℝ) * Kmax * B' ^ (m + 1) := by gcongr
                _ ≤ Cg₂ := by dsimp only [Cg₂]; linarith
          have hΦ_norm_deriv : ∀ i, 1 ≤ i → i ≤ m + 1 →
              ‖iteratedFDeriv ℝ i Φinv z‖ ≤ B' ^ i := fun i hi1 him ↦
            (hprev (hψ_cd.of_le hle_prev) hb
              (fun j hj1 hjm ↦ hB j hj1 (hjm.trans (Nat.le_succ _))) i hi1 him z).trans
              (((le_max_right B Cprev).trans (le_max_left _ _)).trans
                (le_self_pow₀ (le_max_right _ _) (by omega)))
          exact (norm_iteratedFDeriv_comp_le hg₂_cd hΦinv_sub_cd le_rfl z
            (fun i hi ↦ hg₂_bound (Φinv z) i hi) hΦ_norm_deriv).trans (le_max_right _ _)
  rcases r with _ | r
  · refine ⟨1, by positivity, fun _ _ _ j hj1 hj0 _ ↦ by omega⟩
  · obtain ⟨C, hC, h⟩ := hbound_step r
    exact ⟨C, hC, fun {ψ} hψ_cd hb hB j hj1 hjr z ↦
      h (hψ_cd.of_le (by norm_cast)) hb hB j hj1 hjr z⟩

end NearIdInvBounds

/-! ### Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive `[Nontrivial]` witness: `normFormNearIdInv` for the zero perturbation is the identity
map on `E`. -/
theorem normFormNearIdInv_zero_map (z : E) :
    normFormNearIdInv (fun _ : E ↦ (0 : E))
      (normFormNearIdInv_lipschitz (differentiable_const 0)
        (fun _ ↦ by simp)) z = z := by
  have h := normFormNearIdInv_add_apply
    (normFormNearIdInv_lipschitz (differentiable_const (0 : E)) (fun _ ↦ by simp)) z
  simpa using h

/-- Negative `[Nontrivial]` witness: on a nontrivial space `E`, `normFormRadialBump 1 zero_lt_one`
is nonconstant (equal to `1` at `0` and `0` outside the unit ball). -/
theorem exists_normFormRadialBump_eq_zero [Nontrivial E] :
    ∃ x : E, normFormRadialBump 1 zero_lt_one x = 0 ∧
      normFormRadialBump 1 zero_lt_one (0 : E) = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨(2 / ‖v‖) • v, normFormRadialBump_zero_of_le_norm zero_lt_one ?_,
    normFormRadialBump_one_of_mem_closedBall zero_lt_one (by simp)⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  norm_num

end Witnesses

end Dynamics

end
