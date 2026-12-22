module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy

import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Symmetry
import PaperLib.Analysis.SemilinearEllipticSplitting.PohozaevBoundedness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Whole-Space Pohozaev Virial Identity

Proves the whole-space Pohozaev identity for every energy-subcritical autonomous weak solution
$v \in H^1(\mathbb{R}^N)$ of $-\Delta v + \lambda v = |v|^{p-2} v$:
$$
  \frac{N - 2}{2} \|\nabla v\|_{L^2(\mathbb{R}^N)}^2
  + \frac{N}{2} \lambda \|v\|_{L^2(\mathbb{R}^N)}^2
  = \frac{N}{p} \int_{\mathbb{R}^N} |v(x)|^p \, dx.
$$

## Proof outline

1. **Global $H^2$ regularity**: Using the global $L^\infty$ bound from
   `TauCeti.exists_ae_abs_value_le_of_isAutonomousLimitSol`, the right-hand side
   $f = |v|^{p-2} v - \lambda v$ lies in $L^2(\mathbb{R}^N)$, so global elliptic regularity
   (`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq`) lifts $v$ to $U \in H^2(\mathbb{R}^N)$.
   In particular, each coordinate derivative $d_j = \partial_j v$ lies in $H^1(\mathbb{R}^N)$ and
   satisfies weak Hessian symmetry $\partial_i d_j = \partial_j d_i$ a.e.
2. **Integration by parts in $H^1(\mathbb{R}^N)$**:
   * Quadratic IBP for any $u \in H^1(\mathbb{R}^N)$ and $\eta \in C_c^\infty(\mathbb{R}^N)$ via
     Meyers--Serrin density (`TauCeti.Wkp.dense_contDiffOn_representatives`).
   * Power IBP for essentially bounded $v \in H^1(\mathbb{R}^N)$ via a $C^1$ truncated primitive
     of $|t|^{p-2} t$ and `TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg`.
3. **Virial cutoff multiplier and dominated convergence**: Testing the weak equation against
   $w_n = \sum_{j=1}^N (\varphi_n(x) x_j) d_j \in H^1(\mathbb{R}^N)$ with
   $\varphi_n(x) = \varphi(x / (n + 1))$ and passing $n \to \infty$ via dominated convergence
   yields the exact Pohozaev identity.

## Main declarations

* `TauCeti.pohozaev_wholeSpace_identity_proof`: complete proof under standard Lean axioms of the
  whole-space
  Pohozaev virial identity.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Bounded multiplication on L² and integration by parts in H¹ -/

private lemma memLp_mul_bounded {N : ℕ} {g : ℝ^[N] → ℝ} (hg_cont : Continuous g) {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ K) (a : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    MemLp (fun x ↦ g x * a x) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
  refine MemLp.of_le ((Lp.memLp a).const_mul K)
    (hg_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable a)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)

private def mulBoundedLpL {N : ℕ} (g : ℝ^[N] → ℝ) (hg_cont : Continuous g) {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ K) :
    Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) →L[ℝ]
      Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
  let L : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    { toFun a := (memLp_mul_bounded hg_cont hK hg a).toLp (fun x ↦ g x * a x)
      map_add' a b := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add a b] with x hx
        simp only [Pi.add_apply, hx, mul_add]
      map_smul' c a := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c a] with x hx
        simp only [Pi.smul_apply, hx, smul_eq_mul]
        ring }
  L.mkContinuous K fun a ↦ by
    change ‖(memLp_mul_bounded hg_cont hK hg a).toLp (fun x ↦ g x * a x)‖ ≤ K * ‖a‖
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hK, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top a).ne) ?_
    calc eLpNorm (fun x ↦ g x * a x) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
        ≤ eLpNorm (K • (a : ℝ^[N] → ℝ)) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
          refine eLpNorm_mono_ae
            (memLp_mul_bounded hg_cont hK hg a).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ ?_)
          simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
          exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)
      _ = ENNReal.ofReal K * eLpNorm a 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK]

private lemma inner_mulBoundedLpL {N : ℕ} (g : ℝ^[N] → ℝ) (hg_cont : Continuous g) {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ K)
    (a b : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    ⟪mulBoundedLpL g hg_cont hK hg a, b⟫_ℝ = ∫ x : ℝ^[N], g x * a x * b x := by
  rw [MeasureTheory.L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ]
  have hcoe : (mulBoundedLpL g hg_cont hK hg a : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ g x * a x := by
    change ((memLp_mul_bounded hg_cont hK hg a).toLp (fun x ↦ g x * a x) : ℝ^[N] → ℝ) =ᵐ[volume] _
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (memLp_mul_bounded hg_cont hK hg a).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hcoe] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx]
  ring

private lemma exists_bound_val_and_grad {N : ℕ} {η : ℝ^[N] → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |η x| ≤ K) ∧ (∀ x, ‖∇ η x‖ ≤ K) := by
  obtain ⟨C₁, hC₁⟩ := hη.continuous.abs.bddAbove_range_of_hasCompactSupport
    (hηc.comp_left abs_zero)
  obtain ⟨C₂, hC₂⟩ := ((hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport ((hηc.fderiv ℝ).norm)
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hC₁ ⟨x, rfl⟩).trans ((le_max_left C₁ C₂).trans (le_max_right 0 _))
  · rw [norm_gradient_eq_norm_fderiv]
    exact (hC₂ ⟨x, rfl⟩).trans ((le_max_right C₁ C₂).trans (le_max_right 0 _))

/-- Quadratic integration by parts in $H^1(\mathbb{R}^N)$:
$\int_{\mathbb{R}^N} \eta u \langle \nabla u, \xi \rangle =
-\frac{1}{2} \int_{\mathbb{R}^N} (\partial_\xi \eta) u^2$. -/
private lemma integral_mul_value_mul_inner_gradient_eq {N : ℕ}
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (ξ : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    ∫ x : ℝ^[N], η x * W1p.value u x * ⟪W1p.gradient u x, ξ⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (W1p.value u x) ^ 2 := by
  obtain ⟨K, hK, hη_le, hgrad_le⟩ := exists_bound_val_and_grad hη hηc
  obtain ⟨L, hη_lip⟩ :=
    (hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
      hηc one_ne_zero
  have hld_eq : ∀ x, lineDeriv ℝ η x ξ = ⟪∇ η x, ξ⟫_ℝ := fun x ↦ by
    rw [(hη.differentiable (by simp) x).lineDeriv_eq_fderiv, inner_gradient_left]
  have hld_cont : Continuous (fun x ↦ lineDeriv ℝ η x ξ) := by
    have : (fun x ↦ lineDeriv ℝ η x ξ) = fun x ↦ ⟪∇ η x, ξ⟫_ℝ := funext hld_eq
    rw [this]
    exact (ContDiff.continuous_gradient hη (by simp)).inner continuous_const
  have hld_le : ∀ x, |lineDeriv ℝ η x ξ| ≤ K * ‖ξ‖ := fun x ↦ by
    rw [hld_eq x]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hgrad_le x) (norm_nonneg _))
  let M₁ := mulBoundedLpL (fun x ↦ lineDeriv ℝ η x ξ) hld_cont
    (mul_nonneg hK (norm_nonneg _)) hld_le
  let M₂ := mulBoundedLpL η hη.continuous hK hη_le
  let Gξ : H¹(⊤Ω[N]) →L[ℝ] Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    ((innerSL ℝ ξ).compLpL 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))).comp W1p.gradient
  let Φ : H¹(⊤Ω[N]) → ℝ := fun w ↦
    ⟪M₁ (W1p.value w), W1p.value w⟫_ℝ + 2 * ⟪M₂ (W1p.value w), Gξ w⟫_ℝ
  have hΦ_cont : Continuous Φ :=
    ((M₁.comp W1p.value).continuous.inner W1p.value.continuous).add
      (continuous_const.mul ((M₂.comp W1p.value).continuous.inner Gξ.continuous))
  have hΦ_eq : ∀ w : H¹(⊤Ω[N]),
      Φ w = (∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (W1p.value w x) ^ 2) +
        2 * ∫ x : ℝ^[N], η x * W1p.value w x * ⟪W1p.gradient w x, ξ⟫_ℝ := fun w ↦ by
    dsimp only [Φ]
    rw [inner_mulBoundedLpL, inner_mulBoundedLpL]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    · congr 1
      have hG : (Gξ w : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ ⟪W1p.gradient w x, ξ⟫_ℝ := by
        have h : (Gξ w : ℝ^[N] → ℝ) =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])]
            fun x ↦ (innerSL ℝ ξ) (W1p.gradient w x) :=
          (innerSL ℝ ξ).coeFn_compLpL (W1p.gradient w)
        simp only [Opens.coe_top, Measure.restrict_univ] at h
        filter_upwards [h] with x hx
        rw [hx, innerSL_apply_apply, real_inner_comm]
      refine integral_congr_ae ?_
      filter_upwards [hG] with x hx
      rw [hx]
  have hsmooth : ∀ w : H¹(⊤Ω[N]),
      (∃ f : ℝ^[N] → ℝ, ContDiffOn ℝ ∞ f (⊤Ω[N] : Set ℝ^[N]) ∧
        (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] f) → Φ w = 0 := by
    rintro w ⟨f, hf, hw⟩
    have hf1 : ContDiffOn ℝ 1 f (⊤Ω[N] : Set ℝ^[N]) := hf.of_le (by simp)
    have hfy : ∀ y ∈ (⊤Ω[N] : Set ℝ^[N]), DifferentiableAt ℝ f y := fun y hy ↦
      (hf1.differentiableOn one_ne_zero y hy).differentiableAt (isOpen_univ.mem_nhds hy)
    have hgrad : ∀ᵐ y ∂volume.restrict (⊤Ω[N] : Set ℝ^[N]),
        innerSL ℝ (W1p.gradient w y) = fderiv ℝ f y :=
      ((W1p.hasWeakFDerivOn w).congr_ae hw).ae_eq_fderiv
        ((hf1.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).locallyIntegrableOn
          isOpen_univ.measurableSet) hfy
    simp only [Opens.coe_top, Measure.restrict_univ] at hw hgrad
    have hf2 : ContDiffOn ℝ 1 (fun x ↦ (f x) ^ 2) Set.univ := hf1.pow 2
    have hderiv2 : ∀ x, fderiv ℝ (fun y ↦ (f y) ^ 2) x ξ = 2 * f x * fderiv ℝ f x ξ := fun x ↦ by
      have hfx := (hfy x trivial).hasFDerivAt
      have hmul : HasFDerivAt (fun y ↦ f y * f y) (f x • fderiv ℝ f x + f x • fderiv ℝ f x) x :=
        hfx.mul hfx
      have hpow : (fun y ↦ (f y) ^ 2) = fun y ↦ f y * f y := funext fun y ↦ pow_two (f y)
      rw [hpow, hmul.fderiv, add_apply, smul_apply, smul_eq_mul]
      ring
    have hibp := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) isOpen_univ hf2
      hη_lip hηc (subset_univ _) ξ
    have he1 : ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (W1p.value w x) ^ 2 =
        ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (f x) ^ 2 :=
      integral_congr_ae (hw.mono fun x hx ↦ by simp only [hx])
    have he2 : 2 * ∫ x : ℝ^[N], η x * W1p.value w x * ⟪W1p.gradient w x, ξ⟫_ℝ =
        ∫ x : ℝ^[N], η x * fderiv ℝ (fun y ↦ (f y) ^ 2) x ξ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hw, hgrad] with x hwx hgx
      rw [hderiv2 x, hwx, ← innerSL_apply_apply ℝ (W1p.gradient w x) ξ, hgx]
      ring
    rw [hΦ_eq w, he1, he2, hibp, neg_add_cancel]
  have h0 : Φ u = 0 :=
    closure_minimal (fun (w : Wkp volume ⊤Ω[N] 2 1) hw ↦ by
      obtain ⟨f, hf, hwf⟩ := hw
      rw [Wkp.value_one] at hwf
      exact hsmooth w ⟨f, hf, hwf⟩)
      (isClosed_eq hΦ_cont continuous_const)
      (Wkp.dense_contDiffOn_representatives (by simp : (2 : ℝ≥0∞) ≠ ⊤) 1 u)
  rw [hΦ_eq u] at h0
  linarith only [h0]

/-! ### Power integration by parts for bounded H¹ functions -/

private def clampedPow (p M s : ℝ) : ℝ :=
  |max (-M) (min s M)| ^ (p - 2) * max (-M) (min s M)

private def clampedPrim (p M t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, clampedPow p M s

private lemma continuous_clampedPow {p M : ℝ} (hp : 2 < p) : Continuous (clampedPow p M) := by
  have hclamp : Continuous (fun s : ℝ ↦ max (-M) (min s M)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact (hclamp.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hclamp

private lemma abs_clampedPow_le {p M : ℝ} (hp : 2 < p) (hM : 0 ≤ M) (s : ℝ) :
    |clampedPow p M s| ≤ M ^ (p - 1) := by
  have hc_abs : |max (-M) (min s M)| ≤ M := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  rw [clampedPow, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |max (-M) (min s M)| ^ (p - 2) * |max (-M) (min s M)|
      ≤ M ^ (p - 2) * M := mul_le_mul
        (Real.rpow_le_rpow (abs_nonneg _) hc_abs (by linarith)) hc_abs (abs_nonneg _)
        (Real.rpow_nonneg hM _)
    _ = M ^ (p - 1) := by
        by_cases hM0 : M = 0
        · simp [hM0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
          calc M ^ (p - 2) * M = M ^ (p - 2) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = M ^ ((p - 2) + 1) := (Real.rpow_add hMpos _ _).symm
            _ = M ^ (p - 1) := by ring_nf

private lemma hasDerivAt_clampedPrim {p M : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (clampedPrim p M) (clampedPow p M t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_clampedPow hp).intervalIntegrable 0 t)
    ((continuous_clampedPow hp).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_clampedPow hp).continuousAt

private lemma contDiff_clampedPrim {p M : ℝ} (hp : 2 < p) : ContDiff ℝ 1 (clampedPrim p M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_clampedPrim hp t).differentiableAt, ?_⟩
  have h : deriv (clampedPrim p M) = clampedPow p M :=
    funext fun t ↦ (hasDerivAt_clampedPrim hp t).deriv
  rw [h]
  exact continuous_clampedPow hp

private lemma nnnorm_deriv_clampedPrim_le {p M : ℝ} (hp : 2 < p) (hM : 0 ≤ M) (t : ℝ) :
    ‖deriv (clampedPrim p M) t‖₊ ≤ (M ^ (p - 1)).toNNReal := by
  rw [(hasDerivAt_clampedPrim hp t).deriv]
  change |clampedPow p M t| ≤ ((M ^ (p - 1)).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hM _)]
  exact abs_clampedPow_le hp hM t

private lemma clampedPow_of_abs_le {p M t : ℝ} (ht : |t| ≤ M) :
    clampedPow p M t = |t| ^ (p - 2) * t := by
  have h1 : -M ≤ t ∧ t ≤ M := abs_le.mp ht
  simp [clampedPow, min_eq_left h1.2, max_eq_right h1.1]

private lemma clampedPrim_of_abs_le {p M t : ℝ} (hp : 2 < p) (hM : 0 ≤ M) (ht : |t| ≤ M) :
    clampedPrim p M t = |t| ^ p / p := by
  have hpos : ∀ u : ℝ, 0 ≤ u → u ≤ M → clampedPrim p M u = u ^ p / p := by
    intro u hu huM
    have hcongr : Set.EqOn (clampedPow p M) (fun r ↦ r ^ (p - 1)) (Set.uIcc 0 u) := by
      intro r hr
      rw [Set.uIcc_of_le hu] at hr
      have hr_abs : |r| ≤ M := by rw [abs_of_nonneg hr.1]; exact hr.2.trans huM
      rw [clampedPow_of_abs_le hr_abs, abs_of_nonneg hr.1]
      by_cases hr0 : r = 0
      · simp [hr0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
        calc r ^ (p - 2) * r = r ^ (p - 2) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = r ^ ((p - 2) + 1) := (Real.rpow_add hrpos _ _).symm
          _ = r ^ (p - 1) := by ring_nf
    rw [clampedPrim, intervalIntegral.integral_congr hcongr,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)),
      show p - 1 + 1 = p by ring, Real.zero_rpow (by linarith : p ≠ 0), sub_zero]
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact hpos t h0 ht
  · have hodd : ∀ r : ℝ, clampedPow p M (-r) = -clampedPow p M r := fun r ↦ by
      have hclamp' : max (-M) (min (-r) M) = -max (-M) (min r M) := by
        rcases le_total r M with h1 | h1 <;> rcases le_total (-M) r with h2 | h2
        · simp [min_eq_left h1, max_eq_right h2, min_eq_left (by linarith : -r ≤ M),
            max_eq_right (by linarith : -M ≤ -r)]
        · simp [min_eq_left (by linarith : r ≤ M), max_eq_left h2,
            min_eq_right (by linarith : M ≤ -r), max_eq_right (by linarith : -M ≤ M)]
        · simp [min_eq_right h1, max_eq_right (by linarith : -M ≤ M),
            min_eq_left (by linarith : -r ≤ M), max_eq_left (by linarith : -r ≤ -M)]
        · have hM0 : M = 0 := by linarith
          have hr0 : r = 0 := by linarith
          simp [hM0, hr0]
      rw [clampedPow, clampedPow, hclamp', abs_neg]
      ring
    have heven : clampedPrim p M t = clampedPrim p M (-t) := by
      rw [clampedPrim, clampedPrim]
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -t) (clampedPow p M)
      simp only [neg_zero, neg_neg, hodd, intervalIntegral.integral_neg] at h1
      rw [intervalIntegral.integral_symm (a := t) (b := 0), ← h1, neg_neg]
    rw [heven, hpos (-t) (by linarith) (by rwa [abs_of_neg h0] at ht), abs_of_neg h0]

/-- Power integration by parts for an essentially bounded $v \in H^1(\mathbb{R}^N)$:
$\int_{\mathbb{R}^N} \eta |v|^{p-2} v \langle \nabla v, \xi \rangle =
-\frac{1}{p} \int_{\mathbb{R}^N} (\partial_\xi \eta) |v|^p$. -/
private lemma integral_mul_abs_rpow_mul_inner_gradient_eq {N : ℕ} {p M : ℝ}
    (hp : 2 < p) (hM : 0 ≤ M) {v : H¹(⊤Ω[N])}
    (hv_bd : ∀ᵐ x : ℝ^[N], |W1p.value v x| ≤ M)
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (ξ : ℝ^[N]) :
    ∫ x : ℝ^[N], η x * (|W1p.value v x| ^ (p - 2) * W1p.value v x) * ⟪W1p.gradient v x, ξ⟫_ℝ =
      -(1 / p) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * |W1p.value v x| ^ p := by
  obtain ⟨L, hη_lip⟩ :=
    (hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
      hηc one_ne_zero
  let uM : H¹(⊤Ω[N]) := W1p.contDiffComp (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    (contDiff_clampedPrim hp) (nnnorm_deriv_clampedPrim_le hp hM)
    intervalIntegral.integral_same v
  have hu_val : (W1p.value uM : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ |W1p.value v x| ^ p / p := by
    have h := W1p.value_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (contDiff_clampedPrim hp) (nnnorm_deriv_clampedPrim_le hp hM)
      intervalIntegral.integral_same v
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h, hv_bd] with x hx hbx
    rw [hx, clampedPrim_of_abs_le hp hM hbx]
  have hu_grad : (W1p.gradient uM : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (|W1p.value v x| ^ (p - 2) * W1p.value v x) • W1p.gradient v x := by
    have h := W1p.gradient_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (contDiff_clampedPrim hp) (nnnorm_deriv_clampedPrim_le hp hM)
      intervalIntegral.integral_same v
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h, hv_bd] with x hx hbx
    rw [hx, (hasDerivAt_clampedPrim hp _).deriv, clampedPow_of_abs_le hbx]
  have hibp := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    uM hη_lip hηc (subset_univ _) ξ
  simp only [Opens.coe_top, setIntegral_univ] at hibp
  have hlhs : ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * W1p.value uM x =
      (1 / p) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * |W1p.value v x| ^ p := by
    have h1 : (∫ x : ℝ^[N], lineDeriv ℝ η x ξ * W1p.value uM x) =
        ∫ x : ℝ^[N], (1 / p) * (lineDeriv ℝ η x ξ * |W1p.value v x| ^ p) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_val] with x hx
      rw [hx]
      ring
    exact h1.trans (integral_const_mul (1 / p) _)
  have hrhs : ∫ x : ℝ^[N], η x * ⟪W1p.gradient uM x, ξ⟫_ℝ =
      ∫ x : ℝ^[N], η x * (|W1p.value v x| ^ (p - 2) * W1p.value v x) *
        ⟪W1p.gradient v x, ξ⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hu_grad] with x hx
    rw [hx, real_inner_smul_left]
    ring
  rw [hlhs, hrhs] at hibp
  linarith only [hibp]

/-! ### Global H² regularity from global L^∞ boundedness -/

private lemma abs_pow_sub_mul_le {p lam M t : ℝ} (hp : 2 < p) (ht : |t| ≤ M) :
    |(|t| ^ (p - 2) * t - lam * t)| ≤ (M ^ (p - 2) + |lam|) * |t| := by
  calc |(|t| ^ (p - 2) * t - lam * t)|
      ≤ |(|t| ^ (p - 2) * t)| + |lam * t| := abs_sub _ _
    _ = |t| ^ (p - 2) * |t| + |lam| * |t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    _ ≤ M ^ (p - 2) * |t| + |lam| * |t| := by
        gcongr
    _ = (M ^ (p - 2) + |lam|) * |t| := by ring

private lemma exists_weakSolutionDirichlet_of_bounded {N : ℕ} {p lam M : ℝ}
    (hp : 2 < p) (hM : 0 ≤ M) {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v)
    (hv_bd : ∀ᵐ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ≤ M) :
    ∃ fLp : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])),
      PDE.IsWeakSolutionDirichlet (fun _ : ℝ^[N] ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 fLp v := by
  let f : ℝ^[N] → ℝ := fun x ↦
    |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x -
      lam * W1p.value (v : H¹(⊤Ω[N])) x
  have hv_m : AEStronglyMeasurable (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    Lp.aestronglyMeasurable (W1p.value (v : H¹(⊤Ω[N])))
  have hf_m : AEStronglyMeasurable f (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    (((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id).sub
      (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hv_m
  let K : ℝ := M ^ (p - 2) + |lam|
  have hK : 0 ≤ K := add_nonneg (Real.rpow_nonneg hM _) (abs_nonneg _)
  have hf_mem : MemLp f 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    refine MemLp.of_le ((Lp.memLp (W1p.value (v : H¹(⊤Ω[N])))).const_mul K) hf_m ?_
    have hv_bd' : ∀ᵐ x ∂volume.restrict (⊤Ω[N] : Set ℝ^[N]),
        |W1p.value (v : H¹(⊤Ω[N])) x| ≤ M := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hv_bd
    filter_upwards [hv_bd'] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    exact abs_pow_sub_mul_le hp hx
  refine ⟨hf_mem.toLp f, ?_⟩
  rw [PDE.isWeakSolutionDirichlet_iff]
  intro w
  have h := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol)) w
  have hint1 : Integrable
      (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
        W1p.value (w : H¹(⊤Ω[N])) x) (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := h.2.1
  have hint2 : Integrable
      (fun x ↦ lam * (W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x))
      (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    have hmul : Integrable
        (fun x ↦ W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x)
        (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
      (Lp.memLp (W1p.value (v : H¹(⊤Ω[N])))).integrable_mul
        (Lp.memLp (W1p.value (w : H¹(⊤Ω[N]))))
    exact hmul.const_mul lam
  have hzero : (∫ x in (⊤Ω[N] : Set ℝ^[N]),
      (0 : ℝ^[N] → ℝ) x * W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x) = 0 := by
    simp only [Pi.zero_apply, zero_mul, integral_zero]
  have h0 := h.2.2
  rw [hzero, add_zero] at h0
  have hinner : ⟪W1p.value (v : H¹(⊤Ω[N])), W1p.value (w : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x in (⊤Ω[N] : Set ℝ^[N]),
        W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x :=
    W1p.inner_value_eq_setIntegral (v : H¹(⊤Ω[N])) (w : H¹(⊤Ω[N]))
  have hcongr : ∫ x in (⊤Ω[N] : Set ℝ^[N]), (hf_mem.toLp f) x * W1p.value (w : H¹(⊤Ω[N])) x =
      ∫ x in (⊤Ω[N] : Set ℝ^[N]), f x * W1p.value (w : H¹(⊤Ω[N])) x :=
    integral_congr_ae (hf_mem.coeFn_toLp.mono fun x hx ↦
      congrArg (· * W1p.value (w : H¹(⊤Ω[N])) x) hx)
  let u : ℝ^[N] → ℝ := W1p.value (v : H¹(⊤Ω[N]))
  let q : ℝ^[N] → ℝ := W1p.value (w : H¹(⊤Ω[N]))
  have hsub : (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x * q x) =
      (∫ x in (⊤Ω[N] : Set ℝ^[N]), |u x| ^ (p - 2) * u x * q x) -
      lam * (∫ x in (⊤Ω[N] : Set ℝ^[N]), u x * q x) := by
    calc (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x * q x)
        = ∫ x in (⊤Ω[N] : Set ℝ^[N]),
            (|u x| ^ (p - 2) * u x * q x - lam * (u x * q x)) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [f, u, q]; ring)
      _ = (∫ x in (⊤Ω[N] : Set ℝ^[N]), |u x| ^ (p - 2) * u x * q x) -
          (∫ x in (⊤Ω[N] : Set ℝ^[N]), lam * (u x * q x)) := integral_sub hint1 hint2
      _ = _ := by rw [integral_const_mul]
  rw [PDE.energyFormH1_one_zero_zero_eq_inner (mu := volume) (Omega := ⊤Ω[N])
      (v : H¹(⊤Ω[N])) (w : H¹(⊤Ω[N])), hcongr, hsub, ← hinner]
  exact eq_sub_of_add_eq h0

private lemma exists_coord_derivs_of_bounded {N : ℕ} {p lam M : ℝ}
    (hp : 2 < p) (hM : 0 ≤ M) {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v)
    (hv_bd : ∀ᵐ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ≤ M) :
    ∃ d : Fin N → H¹(⊤Ω[N]),
      (∀ j : Fin N, (W1p.value (d j) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) ∧
      (∀ i j : Fin N,
        (fun x ↦ ⟪W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ) =ᵐ[volume]
        fun x ↦ ⟪W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) := by
  obtain ⟨fLp, hweak⟩ := exists_weakSolutionDirichlet_of_bounded hp hM hsol hv_bd
  have hA : ∀ ξ : ℝ^[N], (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec 1 ξ) := fun ξ ↦ by
    rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp
  obtain ⟨U, hU⟩ := PDE.UniformlyEllipticOn.exists_lowerOrder_eq (lam := 1) one_pos hA hweak
  let e : Fin N → ℝ^[N] := fun j ↦ EuclideanSpace.basisFun (Fin N) ℝ j
  have hraw : ∀ j : Fin N, ∃ d : H¹(⊤Ω[N]),
      HasWeakLineDerivOn volume ⊤Ω[N] (Wkp.value 2 U) (W1p.value d) (e j) ∧
      ∀ w, (fun x ↦ ⟪W1p.gradient d x, w⟫_ℝ) =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])]
        fun x ↦ ⟪Wkp.iteratedGradient 1 U x w, e j⟫_ℝ :=
    fun j ↦ Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (e j)
  choose d hd_wd hd_grad using hraw
  have hvalU : Wkp.value 2 U = W1p.value (v : H¹(⊤Ω[N])) :=
    (Wkp.value_lowerOrder_one U).symm.trans (congrArg W1p.value hU)
  refine ⟨d, fun j ↦ ?_, fun i j ↦ ?_⟩
  · have hwd_v : HasWeakLineDerivOn volume ⊤Ω[N] (W1p.value (v : H¹(⊤Ω[N])))
        (fun x ↦ ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, e j⟫_ℝ) (e j) := by
      simpa only [innerSL_apply_apply] using
        (W1p.hasWeakFDerivOn (v : H¹(⊤Ω[N]))).hasWeakLineDerivOn (e j)
    have hwd_d : HasWeakLineDerivOn volume ⊤Ω[N] (W1p.value (v : H¹(⊤Ω[N])))
        (W1p.value (d j)) (e j) := hvalU ▸ hd_wd j
    simpa only [Opens.coe_top, Measure.restrict_univ] using hwd_d.ae_eq hwd_v
  · have h1 := hd_grad j (e i)
    have h2 := Wkp.inner_iteratedGradient_one_apply_ae_eq U (e i) (e j)
    have h3 := (hd_grad i (e j)).symm
    simpa only [Opens.coe_top, Measure.restrict_univ] using (h1.trans h2).trans h3

/-! ### Smooth radial cutoffs and dominated convergence -/

private def unitBump (N : ℕ) : ContDiffBump (0 : ℝ^[N]) := ⟨1, 2, one_pos, one_lt_two⟩

private def radCutoff {N : ℕ} (n : ℕ) (x : ℝ^[N]) : ℝ :=
  unitBump N (((n : ℝ) + 1)⁻¹ • x)

private lemma contDiff_radCutoff {N : ℕ} (n : ℕ) : ContDiff ℝ ∞ (radCutoff (N := N) n) :=
  (unitBump N).contDiff.comp (contDiff_const_smul _)

private lemma hasCompactSupport_radCutoff {N : ℕ} (n : ℕ) :
    HasCompactSupport (radCutoff (N := N) n) := by
  have hn : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact (unitBump N).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero (((n : ℝ) + 1)⁻¹) hn)

private lemma radCutoff_nonneg {N : ℕ} (n : ℕ) (x : ℝ^[N]) : 0 ≤ radCutoff n x :=
  (unitBump N).nonneg

private lemma radCutoff_le_one {N : ℕ} (n : ℕ) (x : ℝ^[N]) : radCutoff n x ≤ 1 :=
  (unitBump N).le_one

private lemma radCutoff_eventuallyEq_one {N : ℕ} {n : ℕ} {x : ℝ^[N]}
    (hx : ‖x‖ < (n : ℝ) + 1) : radCutoff n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  apply (unitBump N).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn),
    inv_mul_le_iff₀ hn]
  exact ((mem_ball_zero_iff.1 hy).le).trans (by simp [unitBump])

private lemma radCutoff_eventuallyEq_zero {N : ℕ} {n : ℕ} {x : ℝ^[N]}
    (hx : 2 * ((n : ℝ) + 1) < ‖x‖) : radCutoff n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  apply (unitBump N).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn),
    le_inv_mul_iff₀ hn]
  dsimp only [unitBump]
  linarith [hy]

private lemma exists_norm_fderiv_unitBump_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ^[N], ‖fderiv ℝ (unitBump N) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (((unitBump N).contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (((unitBump N).hasCompactSupport.fderiv ℝ).norm)
  exact ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun x ↦ hC ⟨x, rfl⟩⟩

private lemma norm_mul_gradient_radCutoff_le {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ^[N], ‖fderiv ℝ (unitBump N) x‖ ≤ C) (n : ℕ) (x : ℝ^[N]) :
    ‖x‖ * ‖∇ (radCutoff n) x‖ ≤ 2 * C := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hx : 2 * ((n : ℝ) + 1) < ‖x‖
  · have hfd : fderiv ℝ (radCutoff n) x = 0 := by
      rw [(radCutoff_eventuallyEq_zero hx).fderiv_eq, fderiv_const_apply]
    have hgn : ‖∇ (radCutoff n) x‖ = 0 := by
      rw [norm_gradient_eq_norm_fderiv, hfd, norm_zero]
    rw [hgn, mul_zero]
    linarith
  · push Not at hx
    rw [norm_gradient_eq_norm_fderiv]
    have hfd : fderiv ℝ (radCutoff n) x =
        ((n : ℝ) + 1)⁻¹ • fderiv ℝ (unitBump N) (((n : ℝ) + 1)⁻¹ • x) :=
      fderiv_comp_smul (f := unitBump N) (x := x) ((n : ℝ) + 1)⁻¹
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
    calc ‖x‖ * (((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ (unitBump N) (((n : ℝ) + 1)⁻¹ • x)‖)
        = (‖x‖ * ((n : ℝ) + 1)⁻¹) * ‖fderiv ℝ (unitBump N) (((n : ℝ) + 1)⁻¹ • x)‖ := by ring
      _ ≤ 2 * C := mul_le_mul ((mul_inv_le_iff₀ hn).mpr hx) (hbound _) (norm_nonneg _) zero_le_two

private lemma tendsto_radCutoff {N : ℕ} (x : ℝ^[N]) :
    Tendsto (fun n : ℕ ↦ radCutoff n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
  have hx : ‖x‖ < (n : ℝ) + 1 := by
    have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (radCutoff_eventuallyEq_one hx).eq_of_nhds.symm

private lemma gradient_radCutoff_eventually_zero {N : ℕ} (x : ℝ^[N]) :
    ∀ᶠ n : ℕ in atTop, ∇ (radCutoff n) x = 0 := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
  have hx : ‖x‖ < (n : ℝ) + 1 := by
    have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfd : fderiv ℝ (radCutoff n) x = 0 := by
    rw [(radCutoff_eventuallyEq_one hx).fderiv_eq, fderiv_const_apply]
  rw [← norm_eq_zero, norm_gradient_eq_norm_fderiv, hfd, norm_zero]

private lemma tendsto_integral_radCutoff_mul {N : ℕ} {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[N], radCutoff n x * g x) atTop (𝓝 (∫ x : ℝ^[N], g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
    (fun n ↦ (contDiff_radCutoff n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    hg.norm
    (fun n ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radCutoff_nonneg n x)]
    simpa only [one_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (radCutoff_le_one n x) (abs_nonneg (g x))
  · simpa only [one_mul] using (tendsto_radCutoff x).mul_const (g x)

private lemma tendsto_integral_inner_grad_radCutoff_mul {N : ℕ} {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * g x) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_unitBump_le N
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * g x) atTop
      (𝓝 (∫ _ : ℝ^[N], (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * C) * ‖g x‖)
      (fun n ↦ (((ContDiff.continuous_gradient (contDiff_radCutoff n) (by simp)).inner
        continuous_id).aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (hg.norm.const_mul (2 * C))
      (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |⟪∇ (radCutoff n) x, x⟫_ℝ|
          ≤ ‖∇ (radCutoff n) x‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = ‖x‖ * ‖∇ (radCutoff n) x‖ := mul_comm _ _
        _ ≤ 2 * C := norm_mul_gradient_radCutoff_le hC hbound n x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [gradient_radCutoff_eventually_zero x] with n hn
      simp [hn]
  simpa only [integral_zero] using hlim

private lemma tendsto_integral_grad_radCutoff_cross {N : ℕ} (v : H¹(⊤Ω[N])) :
    Tendsto (fun n : ℕ ↦
      ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_unitBump_le N
  have hgv_m : AEStronglyMeasurable (W1p.gradient v : ℝ^[N] → ℝ^[N]) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient v)
  have hgv_sq : Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient v)).norm.integrable_sq
  have hlim : Tendsto (fun n : ℕ ↦
      ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ)
      atTop (𝓝 (∫ _ : ℝ^[N], (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * C) * ‖W1p.gradient v x‖ ^ 2)
      (fun n ↦ (((ContDiff.continuous_gradient (contDiff_radCutoff n)
          (by simp)).aestronglyMeasurable.inner hgv_m).mul
        (hgv_m.inner continuous_id.aestronglyMeasurable)))
      (hgv_sq.const_mul (2 * C))
      (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      calc |⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ| * |⟪W1p.gradient v x, x⟫_ℝ|
          ≤ (‖∇ (radCutoff n) x‖ * ‖W1p.gradient v x‖) * (‖W1p.gradient v x‖ * ‖x‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (‖x‖ * ‖∇ (radCutoff n) x‖) * ‖W1p.gradient v x‖ ^ 2 := by ring
        _ ≤ (2 * C) * ‖W1p.gradient v x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (norm_mul_gradient_radCutoff_le hC hbound n x) (sq_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [gradient_radCutoff_eventually_zero x] with n hn
      simp [hn]
  simpa only [integral_zero] using hlim

/-! ### Truncated virial identity at radius `n + 1` -/

private def virialWeight {N : ℕ} (n : ℕ) (j : Fin N) (x : ℝ^[N]) : ℝ :=
  radCutoff n x * ⟪x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ

private lemma contDiff_virialWeight {N : ℕ} (n : ℕ) (j : Fin N) :
    ContDiff ℝ ∞ (virialWeight n j) :=
  (contDiff_radCutoff n).mul (contDiff_id.inner ℝ contDiff_const)

private lemma hasCompactSupport_virialWeight {N : ℕ} (n : ℕ) (j : Fin N) :
    HasCompactSupport (virialWeight n j) :=
  (hasCompactSupport_radCutoff n).mul_right

private lemma inner_gradient_virialWeight {N : ℕ} (n : ℕ) (j : Fin N) (x y : ℝ^[N]) :
    ⟪∇ (virialWeight n j) x, y⟫_ℝ =
      ⟪∇ (radCutoff n) x, y⟫_ℝ * ⟪x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ +
        radCutoff n x * ⟪y, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ j
  have h1 : HasFDerivAt (radCutoff n) (fderiv ℝ (radCutoff n) x) x :=
    ((contDiff_radCutoff n).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℝ^[N] ↦ ⟪z, e⟫_ℝ) (innerSL ℝ e) x := by
    have heq : (fun z : ℝ^[N] ↦ ⟪z, e⟫_ℝ) = (innerSL ℝ e : ℝ^[N] → ℝ) := by
      funext z; simp [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ e).hasFDerivAt
  have hprod : HasFDerivAt (virialWeight n j)
      (radCutoff n x • innerSL ℝ e + ⟪x, e⟫_ℝ • fderiv ℝ (radCutoff n) x) x :=
    h1.mul h2
  rw [inner_gradient_left, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, ← inner_gradient_left]
  rw [real_inner_comm e y]
  ring

private lemma lineDeriv_virialWeight {N : ℕ} (n : ℕ) (j : Fin N) (x y : ℝ^[N]) :
    lineDeriv ℝ (virialWeight n j) x y =
      ⟪∇ (radCutoff n) x, y⟫_ℝ * ⟪x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ +
        radCutoff n x * ⟪y, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ := by
  rw [((contDiff_virialWeight n j).differentiable (by simp) x).lineDeriv_eq_fderiv,
    ← inner_gradient_left, inner_gradient_virialWeight]

private lemma sum_lineDeriv_virialWeight {N : ℕ} (n : ℕ) (x : ℝ^[N]) :
    (∑ j : Fin N, lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin N) ℝ j)) =
      (N : ℝ) * radCutoff n x + ⟪∇ (radCutoff n) x, x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hterm : ∀ j : Fin N, lineDeriv ℝ (virialWeight n j) x (b j) =
      ⟪∇ (radCutoff n) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ + radCutoff n x := fun j ↦ by
    have hbb : ⟪b j, b j⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    rw [lineDeriv_virialWeight, show ⟪b j, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ = 1 from hbb,
      mul_one]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hparseval : (∑ j : Fin N, ⟪∇ (radCutoff n) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ) =
      ⟪∇ (radCutoff n) x, x⟫_ℝ := by
    have hp := b.sum_inner_mul_inner (∇ (radCutoff n) x) x
    simpa only [real_inner_comm (b _) x] using hp
  rw [hparseval, add_comm]

private lemma integrable_abs_rpow_of_bounded {N : ℕ} {p M : ℝ} (hp : 2 < p)
    {v : H¹(⊤Ω[N])} (hv_bd : ∀ᵐ x : ℝ^[N], |W1p.value v x| ≤ M) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value v x| ^ p) volume := by
  have hv_sq : Integrable (fun x : ℝ^[N] ↦ (W1p.value v x) ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (Lp.memLp (W1p.value v)).integrable_sq
  have hv_m : AEStronglyMeasurable (W1p.value v : ℝ^[N] → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.value v)
  refine (hv_sq.const_mul (M ^ (p - 2))).mono'
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable hv_m) ?_
  filter_upwards [hv_bd] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  by_cases h0 : W1p.value v x = 0
  · simp [h0, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpos : 0 < |W1p.value v x| := abs_pos.mpr h0
    calc |W1p.value v x| ^ p
        = |W1p.value v x| ^ (p - 2) * |W1p.value v x| ^ (2 : ℝ) := by
          rw [← Real.rpow_add hpos]; congr 1; ring
      _ = |W1p.value v x| ^ (p - 2) * (W1p.value v x) ^ 2 := by
          rw [Real.rpow_two, sq_abs]
      _ ≤ M ^ (p - 2) * (W1p.value v x) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)) (sq_nonneg _)

private lemma integrable_radCutoff_mul {N : ℕ} (n : ℕ) {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦ radCutoff n x * g x) volume :=
  hg.norm.mono'
    ((contDiff_radCutoff n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radCutoff_nonneg n x), Real.norm_eq_abs]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (radCutoff_le_one n x) (abs_nonneg _))

private lemma integrable_inner_grad_radCutoff_mul {N : ℕ} (n : ℕ) {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦ ⟪∇ (radCutoff n) x, x⟫_ℝ * g x) volume := by
  obtain ⟨Cb, hCb, hCb_bound⟩ := exists_norm_fderiv_unitBump_le N
  refine (hg.norm.const_mul (2 * Cb)).mono'
    ((((ContDiff.continuous_gradient (contDiff_radCutoff n) (by simp)).inner
      continuous_id).aestronglyMeasurable).mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |⟪∇ (radCutoff n) x, x⟫_ℝ|
      ≤ ‖∇ (radCutoff n) x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ = ‖x‖ * ‖∇ (radCutoff n) x‖ := mul_comm _ _
    _ ≤ 2 * Cb := norm_mul_gradient_radCutoff_le hCb hCb_bound n x

private lemma integrable_lineDeriv_virialWeight_mul {N : ℕ} (n : ℕ) (j : Fin N)
    {g : ℝ^[N] → ℝ} (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦
      lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin N) ℝ j) * g x) volume := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  obtain ⟨K, _, _, hK_grad⟩ :=
    exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
  have hld_eq : ∀ x, lineDeriv ℝ (virialWeight n j) x (b j) =
      ⟪∇ (virialWeight n j) x, b j⟫_ℝ := fun x ↦ by
    rw [((contDiff_virialWeight n j).differentiable (by simp) x).lineDeriv_eq_fderiv,
      inner_gradient_left]
  have hcont : Continuous (fun x ↦ lineDeriv ℝ (virialWeight n j) x (b j)) := by
    have : (fun x ↦ lineDeriv ℝ (virialWeight n j) x (b j)) =
        fun x ↦ ⟪∇ (virialWeight n j) x, b j⟫_ℝ := funext hld_eq
    rw [this]
    exact (ContDiff.continuous_gradient (contDiff_virialWeight n j) (by simp)).inner
      continuous_const
  refine (hg.norm.const_mul K).mono'
    (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, hld_eq x]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |⟪∇ (virialWeight n j) x, b j⟫_ℝ|
      ≤ ‖∇ (virialWeight n j) x‖ * ‖b j‖ := abs_real_inner_le_norm _ _
    _ = ‖∇ (virialWeight n j) x‖ := by rw [b.orthonormal.1 j, mul_one]
    _ ≤ K := hK_grad x

private lemma sum_integral_lineDeriv_virialWeight_mul {N : ℕ} (n : ℕ)
    {g : ℝ^[N] → ℝ} (hg : Integrable g volume) :
    (∑ j : Fin N, ∫ x : ℝ^[N],
        lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin N) ℝ j) * g x) =
      (N : ℝ) * (∫ x : ℝ^[N], radCutoff n x * g x) +
        ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * g x := by
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ integrable_lineDeriv_virialWeight_mul n j hg)]
  have hcongr :
      (fun x : ℝ^[N] ↦ ∑ j : Fin N,
        lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin N) ℝ j) * g x) =
      fun x ↦ (N : ℝ) * (radCutoff n x * g x) + ⟪∇ (radCutoff n) x, x⟫_ℝ * g x := by
    funext x
    rw [← Finset.sum_mul, sum_lineDeriv_virialWeight]
    ring
  rw [hcongr, integral_add ((integrable_radCutoff_mul n hg).const_mul (N : ℝ))
    (integrable_inner_grad_radCutoff_mul n hg), integral_const_mul]

private lemma virial_mass_term {N : ℕ} (n : ℕ) (v : H¹(⊤Ω[N])) (wj : Fin N → H¹(⊤Ω[N]))
    (hwj_val : ∀ j : Fin N, (W1p.value (wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ virialWeight n j x * ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) :
    ⟪W1p.value v, W1p.value (∑ j : Fin N, wj j)⟫_ℝ =
      (-(N : ℝ) / 2) * (∫ x : ℝ^[N], radCutoff n x * (W1p.value v x) ^ 2) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * (W1p.value v x) ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hv_sq : Integrable (fun x : ℝ^[N] ↦ (W1p.value v x) ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (Lp.memLp (W1p.value v)).integrable_sq
  have hval_sum : W1p.value (∑ j : Fin N, wj j) = ∑ j : Fin N, W1p.value (wj j) :=
    map_sum W1p.value _ _
  rw [hval_sum, inner_sum]
  have hterm : ∀ j : Fin N, ⟪W1p.value v, W1p.value (wj j)⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N],
        lineDeriv ℝ (virialWeight n j) x (b j) * (W1p.value v x) ^ 2 := fun j ↦ by
    have hinner : ⟪W1p.value v, W1p.value (wj j)⟫_ℝ =
        ∫ x : ℝ^[N], W1p.value v x * W1p.value (wj j) x := by
      simpa only [Opens.coe_top, setIntegral_univ] using W1p.inner_value_eq_setIntegral v (wj j)
    rw [hinner]
    have h1 : ∫ x : ℝ^[N], W1p.value v x * W1p.value (wj j) x =
        ∫ x : ℝ^[N], virialWeight n j x * W1p.value v x * ⟪W1p.gradient v x, b j⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hwj_val j] with x hx
      rw [hx]
      ring
    rw [h1]
    exact integral_mul_value_mul_inner_gradient_eq
      (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j) (b j) v
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    sum_integral_lineDeriv_virialWeight_mul n hv_sq]
  ring

private lemma virial_pow_term {N : ℕ} {p M : ℝ} (hp : 2 < p) (hM : 0 ≤ M)
    (n : ℕ) (v : H¹(⊤Ω[N]))
    (hv_bd : ∀ᵐ x : ℝ^[N], |W1p.value v x| ≤ M)
    (wj : Fin N → H¹(⊤Ω[N]))
    (hwj_val : ∀ j : Fin N, (W1p.value (wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ virialWeight n j x *
        ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) :
    ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) *
        W1p.value v x * W1p.value (∑ j : Fin N, wj j) x =
      (-(N : ℝ) / p) * (∫ x : ℝ^[N], radCutoff n x * |W1p.value v x| ^ p) -
        (1 / p) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * |W1p.value v x| ^ p) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hv_pow := integrable_abs_rpow_of_bounded hp hv_bd
  have hv_m : AEStronglyMeasurable (W1p.value v : ℝ^[N] → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.value v)
  have hval_ae : (W1p.value (∑ j : Fin N, wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ ∑ j : Fin N, W1p.value (wj j) x := by
    have hsum : W1p.value (∑ j : Fin N, wj j) = ∑ j : Fin N, W1p.value (wj j) :=
      map_sum W1p.value _ _
    rw [hsum]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin N ↦ W1p.value (wj j))
  have hint_j : ∀ j : Fin N, Integrable
      (fun x ↦ |W1p.value v x| ^ (p - 2) * W1p.value v x * W1p.value (wj j) x) volume :=
    fun j ↦ by
      have hw_m : AEStronglyMeasurable (W1p.value (wj j) : ℝ^[N] → ℝ) volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.aestronglyMeasurable (W1p.value (wj j))
      have hdom : Integrable (fun x : ℝ^[N] ↦ |W1p.value v x| * |W1p.value (wj j) x|) volume := by
        have h : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value v x‖ * ‖W1p.value (wj j) x‖)
            (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
          (Lp.memLp (W1p.value v)).norm.integrable_mul (Lp.memLp (W1p.value (wj j))).norm
        simpa only [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs] using h
      have hpow_m : AEStronglyMeasurable
          (fun x ↦ |W1p.value v x| ^ (p - 2) * W1p.value v x) volume :=
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
          continuous_id).comp_aestronglyMeasurable hv_m
      refine (hdom.const_mul (M ^ (p - 2))).mono' (hpow_m.mul hw_m) ?_
      filter_upwards [hv_bd] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h1 : ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) * W1p.value v x *
        W1p.value (∑ j : Fin N, wj j) x =
      ∑ j : Fin N, ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) *
        W1p.value v x * W1p.value (wj j) x := by
    calc (∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) * W1p.value v x *
            W1p.value (∑ j : Fin N, wj j) x)
        = ∫ x : ℝ^[N], ∑ j : Fin N, |W1p.value v x| ^ (p - 2) *
            W1p.value v x * W1p.value (wj j) x := by
          refine integral_congr_ae ?_
          filter_upwards [hval_ae] with x hx
          rw [hx, Finset.mul_sum]
      _ = ∑ j : Fin N, ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) *
            W1p.value v x * W1p.value (wj j) x :=
          integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)
  have hterm : ∀ j : Fin N, ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) *
      W1p.value v x * W1p.value (wj j) x =
      -(1 / p) * ∫ x : ℝ^[N],
        lineDeriv ℝ (virialWeight n j) x (b j) * |W1p.value v x| ^ p := fun j ↦ by
    have h2 : ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) * W1p.value v x * W1p.value (wj j) x =
        ∫ x : ℝ^[N], virialWeight n j x * (|W1p.value v x| ^ (p - 2) * W1p.value v x) *
          ⟪W1p.gradient v x, b j⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hwj_val j] with x hx
      rw [hx]
      ring
    rw [h2]
    exact integral_mul_abs_rpow_mul_inner_gradient_eq hp hM hv_bd
      (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j) (b j)
  rw [h1, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    sum_integral_lineDeriv_virialWeight_mul n hv_pow]
  ring

private lemma virial_grad_term_A {N : ℕ} (n : ℕ) (v : H¹(⊤Ω[N])) (d : Fin N → H¹(⊤Ω[N]))
    (hd_val : ∀ j : Fin N, (W1p.value (d j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hd_symm : ∀ i j : Fin N,
      (fun x ↦ ⟪W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) :
    (∑ j : Fin N, ∫ x : ℝ^[N], virialWeight n j x *
        ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ) =
      (-(N : ℝ) / 2) * (∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient v x‖ ^ 2) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * ‖W1p.gradient v x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgv_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient v x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient v)).norm.integrable_sq
  have hint_ij : ∀ j i : Fin N, Integrable
      (fun x : ℝ^[N] ↦ virialWeight n j x * W1p.value (d i) x *
        ⟪W1p.gradient (d i) x, b j⟫_ℝ) volume := fun j i ↦ by
    obtain ⟨K, _, hK_val, _⟩ :=
      exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
    have ha_m : AEStronglyMeasurable (W1p.value (d i) : ℝ^[N] → ℝ) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (W1p.value (d i))
    have hb_m : AEStronglyMeasurable (W1p.gradient (d i) : ℝ^[N] → ℝ^[N]) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (W1p.gradient (d i))
    have hdom : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value (d i) x‖ * ‖W1p.gradient (d i) x‖)
        volume := by
      have h : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value (d i) x‖ * ‖W1p.gradient (d i) x‖)
          (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
        (Lp.memLp (W1p.value (d i))).norm.integrable_mul (Lp.memLp (W1p.gradient (d i))).norm
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
    refine (hdom.const_mul K).mono'
      (((contDiff_virialWeight n j).continuous.aestronglyMeasurable.mul ha_m).mul
        (hb_m.inner aestronglyMeasurable_const))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |virialWeight n j x| * |W1p.value (d i) x| * |⟪W1p.gradient (d i) x, b j⟫_ℝ|
        ≤ K * |W1p.value (d i) x| * (‖W1p.gradient (d i) x‖ * ‖b j‖) := by
          gcongr
          · exact hK_val x
          · exact abs_real_inner_le_norm _ _
      _ = K * (|W1p.value (d i) x| * ‖W1p.gradient (d i) x‖) := by
          rw [b.orthonormal.1 j]; ring
  have hterm_j : ∀ j : Fin N, ∫ x : ℝ^[N], virialWeight n j x *
        ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N], lineDeriv ℝ (virialWeight n j) x (b j) *
        ‖W1p.gradient v x‖ ^ 2 := fun j ↦ by
    have hexpand : ∫ x : ℝ^[N], virialWeight n j x *
          ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ =
        ∑ i : Fin N, ∫ x : ℝ^[N], virialWeight n j x * W1p.value (d i) x *
          ⟪W1p.gradient (d i) x, b j⟫_ℝ := by
      rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_ij j i)]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hd_val, ae_all_iff.mpr (fun i ↦ hd_symm i j)]
        with x hdv hds
      have hp := b.sum_inner_mul_inner (W1p.gradient v x) (W1p.gradient (d j) x)
      rw [← hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (W1p.gradient (d j) x) (b i), ← hdv i, hds i]
      ring
    rw [hexpand]
    have hibp_i : ∀ i : Fin N, ∫ x : ℝ^[N], virialWeight n j x * W1p.value (d i) x *
          ⟪W1p.gradient (d i) x, b j⟫_ℝ =
        -(1 / 2 : ℝ) * ∫ x : ℝ^[N], lineDeriv ℝ (virialWeight n j) x (b j) *
          (W1p.value (d i) x) ^ 2 := fun i ↦
      integral_mul_value_mul_inner_gradient_eq
        (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j) (b j) (d i)
    rw [Finset.sum_congr rfl fun i _ ↦ hibp_i i, ← Finset.mul_sum]
    congr 1
    have hdi_sq : ∀ i : Fin N, Integrable
        (fun x : ℝ^[N] ↦ lineDeriv ℝ (virialWeight n j) x (b j) * (W1p.value (d i) x) ^ 2)
        volume := fun i ↦ integrable_lineDeriv_virialWeight_mul n j (by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            (Lp.memLp (W1p.value (d i))).integrable_sq)
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hdi_sq i)]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hd_val] with x hdv
    rw [← Finset.mul_sum]
    congr 1
    have hnorm := b.sum_inner_mul_inner (W1p.gradient v x) (W1p.gradient v x)
    rw [real_inner_self_eq_norm_sq] at hnorm
    rw [← hnorm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdv i, real_inner_comm (b i) (W1p.gradient v x), sq]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j, ← Finset.mul_sum,
    sum_integral_lineDeriv_virialWeight_mul n hgv_sq]
  ring

private lemma virial_grad_term_B {N : ℕ} (n : ℕ) (v : H¹(⊤Ω[N])) :
    (∑ j : Fin N, ∫ x : ℝ^[N],
        ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ *
          ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) =
      (∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient v x‖ ^ 2) +
        ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgv_m : AEStronglyMeasurable (W1p.gradient v : ℝ^[N] → ℝ^[N]) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient v)
  have hgv_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient v x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient v)).norm.integrable_sq
  have hint_B : ∀ j : Fin N, Integrable
      (fun x : ℝ^[N] ↦ ⟪W1p.gradient v x, b j⟫_ℝ *
        ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) volume := fun j ↦ by
    obtain ⟨K, _, _, hK_grad⟩ :=
      exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
    refine (hgv_sq.const_mul K).mono'
      ((hgv_m.inner aestronglyMeasurable_const).mul
        (hgv_m.inner (ContDiff.continuous_gradient (contDiff_virialWeight n j)
          (by simp)).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪W1p.gradient v x, b j⟫_ℝ| * |⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ|
        ≤ (‖W1p.gradient v x‖ * ‖b j‖) * (‖W1p.gradient v x‖ * ‖∇ (virialWeight n j) x‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (‖W1p.gradient v x‖ * 1) * (‖W1p.gradient v x‖ * K) := by
          rw [b.orthonormal.1 j]
          gcongr
          exact hK_grad x
      _ = K * ‖W1p.gradient v x‖ ^ 2 := by ring
  obtain ⟨Cb, hCb, hCb_bound⟩ := exists_norm_fderiv_unitBump_le N
  have hcross_int : Integrable (fun x : ℝ^[N] ↦
      ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ) volume := by
    refine (hgv_sq.const_mul (2 * Cb)).mono'
      (((ContDiff.continuous_gradient (contDiff_radCutoff n)
        (by simp)).aestronglyMeasurable.inner hgv_m).mul
        (hgv_m.inner continuous_id.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ| * |⟪W1p.gradient v x, x⟫_ℝ|
        ≤ (‖∇ (radCutoff n) x‖ * ‖W1p.gradient v x‖) * (‖W1p.gradient v x‖ * ‖x‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖x‖ * ‖∇ (radCutoff n) x‖) * ‖W1p.gradient v x‖ ^ 2 := by ring
      _ ≤ (2 * Cb) * ‖W1p.gradient v x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (norm_mul_gradient_radCutoff_le hCb hCb_bound n x)
            (sq_nonneg _)
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_B j),
    ← integral_add (integrable_radCutoff_mul n hgv_sq) hcross_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hinner_j : ∀ j : Fin N,
      ⟪W1p.gradient v x, b j⟫_ℝ * ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ =
      radCutoff n x * (⟪W1p.gradient v x, b j⟫_ℝ * ⟪b j, W1p.gradient v x⟫_ℝ) +
      ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * (⟪W1p.gradient v x, b j⟫_ℝ * ⟪b j, x⟫_ℝ) :=
    fun j ↦ by
      rw [real_inner_comm (∇ (virialWeight n j) x) (W1p.gradient v x),
        inner_gradient_virialWeight, real_inner_comm (W1p.gradient v x) (b j),
        real_inner_comm x (b j)]
      ring
  dsimp only
  rw [Finset.sum_congr rfl fun j _ ↦ hinner_j j, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, b.sum_inner_mul_inner, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]

private lemma virial_grad_term {N : ℕ} (n : ℕ) (v : H¹(⊤Ω[N])) (d wj : Fin N → H¹(⊤Ω[N]))
    (hd_val : ∀ j : Fin N, (W1p.value (d j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hd_symm : ∀ i j : Fin N,
      (fun x ↦ ⟪W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hwj_grad : ∀ j : Fin N, (W1p.gradient (wj j) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ virialWeight n j x • W1p.gradient (d j) x +
        ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ •
          ∇ (virialWeight n j) x) :
    ⟪W1p.gradient v, W1p.gradient (∑ j : Fin N, wj j)⟫_ℝ =
      ((1 - (N : ℝ) / 2) * ∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient v x‖ ^ 2) +
        (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * ‖W1p.gradient v x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgv_m : AEStronglyMeasurable (W1p.gradient v : ℝ^[N] → ℝ^[N]) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient v)
  have hgv_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient v x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient v)).norm.integrable_sq
  have hgrad_sum : W1p.gradient (∑ j : Fin N, wj j) = ∑ j : Fin N, W1p.gradient (wj j) :=
    map_sum W1p.gradient _ _
  rw [hgrad_sum, inner_sum]
  have hsplit : ∀ j : Fin N, ⟪W1p.gradient v, W1p.gradient (wj j)⟫_ℝ =
      (∫ x : ℝ^[N], virialWeight n j x * ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ) +
      (∫ x : ℝ^[N], ⟪W1p.gradient v x, b j⟫_ℝ *
        ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) := fun j ↦ by
    obtain ⟨K, _, hK_val, hK_grad⟩ :=
      exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
    have hint_A : Integrable
        (fun x : ℝ^[N] ↦ virialWeight n j x * ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ)
        volume := by
      have h1 : Integrable (fun x : ℝ^[N] ↦ ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ)
          volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (W1p.gradient v) (W1p.gradient (d j))
      refine (h1.norm.const_mul K).mono'
        ((contDiff_virialWeight n j).continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK_val x) (abs_nonneg _)
    have hint_B : Integrable
        (fun x : ℝ^[N] ↦ ⟪W1p.gradient v x, b j⟫_ℝ *
          ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) volume := by
      refine (hgv_sq.const_mul K).mono'
        ((hgv_m.inner aestronglyMeasurable_const).mul
          (hgv_m.inner (ContDiff.continuous_gradient (contDiff_virialWeight n j)
            (by simp)).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |⟪W1p.gradient v x, b j⟫_ℝ| * |⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ|
          ≤ (‖W1p.gradient v x‖ * ‖b j‖) * (‖W1p.gradient v x‖ * ‖∇ (virialWeight n j) x‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (‖W1p.gradient v x‖ * 1) * (‖W1p.gradient v x‖ * K) := by
            rw [b.orthonormal.1 j]
            gcongr
            exact hK_grad x
        _ = K * ‖W1p.gradient v x‖ ^ 2 := by ring
    rw [MeasureTheory.L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    rw [← integral_add hint_A hint_B]
    refine integral_congr_ae ?_
    filter_upwards [hwj_grad j] with x hx
    rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib,
    virial_grad_term_A n v d hd_val hd_symm, virial_grad_term_B n v]
  ring

private lemma truncated_virial_core {N : ℕ} {p lam M : ℝ}
    (hp : 2 < p) (hM : 0 ≤ M) {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v)
    (hv_bd : ∀ᵐ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ≤ M)
    (d : Fin N → H¹(⊤Ω[N]))
    (hd_val : ∀ j : Fin N, (W1p.value (d j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hd_symm : ∀ i j : Fin N,
      (fun x ↦ ⟪W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (n : ℕ) (wj : Fin N → H¹(⊤Ω[N]))
    (hwj_val : ∀ j : Fin N, (W1p.value (wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ virialWeight n j x *
        ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hwj_grad : ∀ j : Fin N, (W1p.gradient (wj j) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ virialWeight n j x • W1p.gradient (d j) x +
        ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ •
          ∇ (virialWeight n j) x) :
    ((1 - (N : ℝ) / 2) *
        ∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient (v : H¹(⊤Ω[N])) x‖ ^ 2) +
      (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient (v : H¹(⊤Ω[N])) x⟫_ℝ *
        ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, x⟫_ℝ) -
      (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ *
        ‖W1p.gradient (v : H¹(⊤Ω[N])) x‖ ^ 2) +
      lam * ((-(N : ℝ) / 2) *
          (∫ x : ℝ^[N], radCutoff n x * (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ *
          (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2)) =
    (-(N : ℝ) / p) * (∫ x : ℝ^[N], radCutoff n x * |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) -
      (1 / p) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ *
        |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) := by
  let w : H¹(⊤Ω[N]) := ∑ j : Fin N, wj j
  let w0 : H₀¹(⊤Ω[N]) := ⟨w, W1p.mem_w1p0Submodule_top (by simp) w⟩
  have hmass := virial_mass_term n (v : H¹(⊤Ω[N])) wj hwj_val
  have hpow := virial_pow_term hp hM n (v : H¹(⊤Ω[N])) hv_bd wj hwj_val
  have hgrad := virial_grad_term n (v : H¹(⊤Ω[N])) d wj hd_val hd_symm hwj_grad
  have hweak := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol)) w0
  have h0 := hweak.2.2
  have hzero : (∫ x in (⊤Ω[N] : Set ℝ^[N]),
      (0 : ℝ^[N] → ℝ) x * W1p.value (v : H¹(⊤Ω[N])) x * W1p.value w x) = 0 := by
    simp only [Pi.zero_apply, zero_mul, integral_zero]
  change ⟪W1p.gradient (v : H¹(⊤Ω[N])), W1p.gradient w⟫_ℝ +
      lam * ⟪W1p.value (v : H¹(⊤Ω[N])), W1p.value w⟫_ℝ +
      (∫ x in (⊤Ω[N] : Set ℝ^[N]),
        (0 : ℝ^[N] → ℝ) x * W1p.value (v : H¹(⊤Ω[N])) x * W1p.value w x) =
      ∫ x in (⊤Ω[N] : Set ℝ^[N]),
        |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
          W1p.value w x at h0
  rw [hzero, add_zero] at h0
  simp only [Opens.coe_top, setIntegral_univ] at h0
  rw [hgrad, hmass, hpow] at h0
  exact h0

private lemma truncated_virial_identity {N : ℕ} {p lam M : ℝ}
    (hp : 2 < p) (hM : 0 ≤ M) {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v)
    (hv_bd : ∀ᵐ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ≤ M)
    (d : Fin N → H¹(⊤Ω[N]))
    (hd_val : ∀ j : Fin N, (W1p.value (d j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hd_symm : ∀ i j : Fin N,
      (fun x ↦ ⟪W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (n : ℕ) :
    ((1 - (N : ℝ) / 2) *
        ∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient (v : H¹(⊤Ω[N])) x‖ ^ 2) +
      (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient (v : H¹(⊤Ω[N])) x⟫_ℝ *
        ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, x⟫_ℝ) -
      (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ *
        ‖W1p.gradient (v : H¹(⊤Ω[N])) x‖ ^ 2) +
      lam * ((-(N : ℝ) / 2) *
          (∫ x : ℝ^[N], radCutoff n x * (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ *
          (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2)) =
    (-(N : ℝ) / p) * (∫ x : ℝ^[N], radCutoff n x * |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) -
      (1 / p) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ *
        |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) := by
  have hK_exists : ∀ j : Fin N, ∃ K : ℝ, 0 ≤ K ∧
      (∀ x, |virialWeight n j x| ≤ K) ∧ (∀ x, ‖∇ (virialWeight n j) x‖ ≤ K) :=
    fun j ↦ exists_bound_val_and_grad (contDiff_virialWeight n j)
      (hasCompactSupport_virialWeight n j)
  choose K hK hK_val hK_grad using hK_exists
  let wj : Fin N → H¹(⊤Ω[N]) := fun j ↦
    W1p.contDiffSMul (virialWeight n j) (contDiff_virialWeight n j) (hK j)
      (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (d j)
  refine truncated_virial_core hp hM hsol hv_bd d hd_val hd_symm n wj ?_ ?_
  · intro j
    have h1 := W1p.value_contDiffSMul_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2)
      (contDiff_virialWeight n j) (hK j) (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (d j)
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    filter_upwards [h1, hd_val j] with x hx1 hxd
    exact hx1.trans ((smul_eq_mul _ _).trans (congrArg (virialWeight n j x * ·) hxd))
  · intro j
    have h1 := W1p.gradient_contDiffSMul_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2)
      (contDiff_virialWeight n j) (hK j) (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (d j)
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    filter_upwards [h1, hd_val j] with x hx1 hxd
    exact hx1.trans (congrArg (virialWeight n j x • W1p.gradient (d j) x + ·)
      (congrArg (· • ∇ (virialWeight n j) x) hxd))

/-! ### Main Pohozaev virial identity -/

/-- Complete proof under standard Lean axioms of the whole-space Pohozaev virial identity for any
energy-subcritical
autonomous whole-space weak solution $v \in H^1(\mathbb{R}^N)$ of
$-\Delta v + \lambda v = |v|^{p-2} v$. -/
public theorem pohozaev_wholeSpace_identity_proof {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) {v : H₀¹(⊤Ω[N])}
    (hsol : IsAutonomousLimitSol p lam v) :
    (((N : ℝ) - 2) / 2) * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 +
      ((N : ℝ) / 2) * lam * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 =
    ((N : ℝ) / p) * ∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  obtain ⟨M, hM, hv_bd⟩ := exists_ae_abs_value_le_of_isAutonomousLimitSol hp hsol
  obtain ⟨d, hd_val, hd_symm⟩ := exists_coord_derivs_of_bounded hp2 hM hsol hv_bd
  have hv_sq_int : Integrable (fun x : ℝ^[N] ↦ (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.value (v : H¹(⊤Ω[N])))).integrable_sq
  have hgv_sq_int : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient (v : H¹(⊤Ω[N])) x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient (v : H¹(⊤Ω[N])))).norm.integrable_sq
  have hv_pow_int := integrable_abs_rpow_of_bounded hp2 hv_bd
  have hnorm_v : ∫ x : ℝ^[N], (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2 =
      ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, W1p.inner_value_eq_setIntegral]
    simp only [Opens.coe_top, setIntegral_univ, sq]
  have hnorm_gv : ∫ x : ℝ^[N], ‖W1p.gradient (v : H¹(⊤Ω[N])) x‖ ^ 2 =
      ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ, real_inner_self_eq_norm_sq]
  -- Pass `n → ∞` on both sides of `truncated_virial_identity`.
  let lhsSeq : ℕ → ℝ := fun n ↦
    ((1 - (N : ℝ) / 2) *
        ∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient (v : H¹(⊤Ω[N])) x‖ ^ 2) +
      (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient (v : H¹(⊤Ω[N])) x⟫_ℝ *
        ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, x⟫_ℝ) -
      (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ *
        ‖W1p.gradient (v : H¹(⊤Ω[N])) x‖ ^ 2) +
      lam * ((-(N : ℝ) / 2) *
          (∫ x : ℝ^[N], radCutoff n x * (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ *
          (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2))
  let rhsSeq : ℕ → ℝ := fun n ↦
    (-(N : ℝ) / p) * (∫ x : ℝ^[N], radCutoff n x * |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) -
      (1 / p) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ *
        |W1p.value (v : H¹(⊤Ω[N])) x| ^ p)
  have hlhs_lim : Tendsto lhsSeq atTop
      (𝓝 (((1 - (N : ℝ) / 2) * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 + 0 - (1 / 2 : ℝ) * 0) +
        lam * ((-(N : ℝ) / 2) * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 - (1 / 2 : ℝ) * 0))) := by
    have h1 := (tendsto_integral_radCutoff_mul hgv_sq_int).const_mul (1 - (N : ℝ) / 2)
    rw [hnorm_gv] at h1
    have h2 := tendsto_integral_grad_radCutoff_cross (v : H¹(⊤Ω[N]))
    have h3 := (tendsto_integral_inner_grad_radCutoff_mul hgv_sq_int).const_mul (1 / 2 : ℝ)
    have h4 := (tendsto_integral_radCutoff_mul hv_sq_int).const_mul (-(N : ℝ) / 2)
    rw [hnorm_v] at h4
    have h5 := (tendsto_integral_inner_grad_radCutoff_mul hv_sq_int).const_mul (1 / 2 : ℝ)
    exact ((h1.add h2).sub h3).add ((h4.sub h5).const_mul lam)
  have hrhs_lim : Tendsto rhsSeq atTop
      (𝓝 ((-(N : ℝ) / p) * (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) -
        (1 / p) * 0)) :=
    ((tendsto_integral_radCutoff_mul hv_pow_int).const_mul (-(N : ℝ) / p)).sub
      ((tendsto_integral_inner_grad_radCutoff_mul hv_pow_int).const_mul (1 / p))
  have hlhs_eq_rhs : lhsSeq = rhsSeq :=
    funext (truncated_virial_identity hp2 hM hsol hv_bd d hd_val hd_symm)
  rw [hlhs_eq_rhs] at hlhs_lim
  have heq := tendsto_nhds_unique hlhs_lim hrhs_lim
  have h1 : (((N : ℝ) - 2) / 2) * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 +
      ((N : ℝ) / 2) * lam * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 =
      -(((1 - (N : ℝ) / 2) * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 + 0 - (1 / 2 : ℝ) * 0) +
        lam * ((-(N : ℝ) / 2) * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 - (1 / 2 : ℝ) * 0)) := by
    ring
  have h2 : -((-(N : ℝ) / p) * (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) -
      (1 / p) * 0) =
      ((N : ℝ) / p) * ∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p := by
    ring
  exact h1.trans ((congrArg Neg.neg heq).trans h2)

end TauCeti
