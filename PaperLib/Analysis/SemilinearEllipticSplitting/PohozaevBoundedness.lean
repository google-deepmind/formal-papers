module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy

import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Symmetry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Global Boundedness of Autonomous Whole-Space Focusing NLS Solutions

Establishes that every energy-subcritical autonomous whole-space weak solution
$v \in H^1(\mathbb{R}^N)$ of $-\Delta v + \lambda v = |v|^{p-2} v$ is globally essentially
bounded: there exists $M \ge 0$ such that $|v(x)| \le M$ for almost every $x \in \mathbb{R}^N$.

## Proof strategy

* **$N = 1$**: Direct consequence of Morrey's embedding
  $H^1(\mathbb{R}) \hookrightarrow C^{0,1/2}(\mathbb{R})$ (`TauCeti.W1p.morreyEmbedding`).
* **$N = 2$**: Subcritical interior Sobolev embedding
  (`TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain`) on $B(0, 1)$ combined with
  translation invariance (`TauCeti.W1p0.translateUniv`) gives a uniform $L^2(B(x_0, 1))$ bound on
  $f = |v|^{p-2} v - \lambda v$, after which inhomogeneous De Giorgi local boundedness
  (`TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_memLp`) yields a uniform bound on every ball
  $B(x_0, 1/2)$.
* **$N \ge 3$**: Finite-step Brezis--Kato / Moser iteration using $C^1$ integral truncations
  (`TauCeti.W1p.contDiffComp`) and the whole-space Sobolev embedding
  (`TauCeti.W1p.sobolevEmbeddingTopL`) boosts $v \in L^{2^*}(\mathbb{R}^N)$ to $L^s(\mathbb{R}^N)$
  with $s \ge (N + 1)(p - 1)$, giving $f \in L^{N+1}(\mathbb{R}^N)$ globally, followed by
  inhomogeneous De Giorgi local boundedness and a countable cover of $\mathbb{R}^N$ by balls of
  radius $1/2$.

## Main declarations

* `TauCeti.exists_ae_abs_value_le_of_isAutonomousLimitSol`: global $L^\infty$ bound for any
  energy-subcritical autonomous whole-space weak solution.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Measure-theoretic and Lp helper lemmas -/

private lemma ae_of_forall_ae_restrict_ball {N : ℕ} {P : ℝ^[N] → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ x₀ : ℝ^[N], ∀ᵐ x ∂volume.restrict (ball x₀ r), P x) :
    ∀ᵐ x : ℝ^[N], P x := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense ℝ^[N]
  have hall : ∀ᵐ x : ℝ^[N], ∀ y ∈ s, x ∈ ball y r → P x :=
    (ae_ball_iff hs_count).2 fun y _ ↦
      (ae_restrict_iff' isOpen_ball.measurableSet).1 (h y)
  filter_upwards [hall] with x hx
  obtain ⟨y, hy_ball, hy_s⟩ := hs_dense.inter_open_nonempty (ball x r) isOpen_ball
    ⟨x, mem_ball_self hr⟩
  exact hx y hy_s (by simpa only [mem_ball, dist_comm] using hy_ball)

private lemma memLp_of_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {q₁ q q₂ : ℝ} (hq₁ : 0 < q₁) (h1 : q₁ ≤ q) (h2 : q ≤ q₂)
    (hf1 : MemLp f (ENNReal.ofReal q₁) μ) (hf2 : MemLp f (ENNReal.ofReal q₂) μ) :
    MemLp f (ENNReal.ofReal q) μ := by
  have hq : 0 < q := lt_of_lt_of_le hq₁ h1
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq h2
  have hne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hne1 : ENNReal.ofReal q₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hq₁).ne'
  have hne2 : ENNReal.ofReal q₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hq₂).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hne,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top
    hf1.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  have h1_lt : (∫⁻ x, ‖f x‖ₑ ^ q₁ ∂μ) < ∞ := by
    have hlt := hf1.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne1 ENNReal.ofReal_ne_top hf1.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq₁.le] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp hlt
  have h2_lt : (∫⁻ x, ‖f x‖ₑ ^ q₂ ∂μ) < ∞ := by
    have hlt := hf2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne2 ENNReal.ofReal_ne_top hf2.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq₂.le] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp hlt
  have hle : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ≤ (∫⁻ x, ‖f x‖ₑ ^ q₁ ∂μ) + (∫⁻ x, ‖f x‖ₑ ^ q₂ ∂μ) := by
    rw [← lintegral_add_left' (hf1.aestronglyMeasurable.eNorm.pow_const q₁)]
    refine lintegral_mono fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq₁.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq₂.le,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx0 : |f x| = 0
    · simp [hx0, Real.zero_rpow hq.ne', Real.zero_rpow hq₁.ne', Real.zero_rpow hq₂.ne']
    · have hpos : 0 < |f x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx0)
      by_cases hx1 : |f x| ≤ 1
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos hx1 h1).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
      · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) h2).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((hle.trans_lt (ENNReal.add_lt_top.mpr ⟨h1_lt, h2_lt⟩)).ne)

private lemma eLpNorm_abs_rpow_mul_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) {p : ℝ} (hp : 2 < p) {r : ℝ≥0} (hr : 0 < r) :
    eLpNorm (fun x ↦ |u x| ^ (p - 2) * u x) (r : ℝ≥0∞) μ =
      (eLpNorm u (ENNReal.ofReal ((r : ℝ) * (p - 1))) μ) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hrp : 0 < (r : ℝ) * (p - 1) := mul_pos hr_pos hp1
  have hm : AEStronglyMeasurable (fun x ↦ |u x| ^ (p - 2) * u x) μ :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp2.le).mul
      continuous_id).comp_aestronglyMeasurable hu
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr.ne') ENNReal.coe_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hrp).ne'
      ENNReal.ofReal_ne_top hu,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal hrp.le,
    ← ENNReal.rpow_mul,
    show 1 / ((r : ℝ) * (p - 1)) * (p - 1) = 1 / (r : ℝ) by field_simp]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  have habs : |(|u x| ^ (p - 2) * u x)| = |u x| ^ (p - 1) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hx : u x = 0
    · simp [hx, Real.zero_rpow hp2.ne', Real.zero_rpow hp1.ne']
    · have hpos : 0 < |u x| := abs_pos.mpr hx
      calc |u x| ^ (p - 2) * |u x|
          = |u x| ^ (p - 2) * |u x| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = |u x| ^ ((p - 2) + 1) := (Real.rpow_add hpos _ _).symm
        _ = |u x| ^ (p - 1) := by ring_nf
  have henorm : ‖|u x| ^ (p - 2) * u x‖ₑ = ‖u x‖ₑ ^ (p - 1) := by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, habs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp1.le]
  rw [henorm, ← ENNReal.rpow_mul, mul_comm (p - 1) (r : ℝ)]

private lemma aestronglyMeasurable_rhs {N : ℕ} {p lam : ℝ} (hp : 2 < p)
    (v : H₀¹(⊤Ω[N])) :
    AEStronglyMeasurable
      (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x -
        lam * W1p.value (v : H¹(⊤Ω[N])) x) volume := by
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 2) * t - lam * t) :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id).sub
      (continuous_const.mul continuous_id)
  have hv : AEStronglyMeasurable (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (W1p.value (v : H¹(⊤Ω[N])))
  exact hcont.comp_aestronglyMeasurable hv

private lemma energyFormH1_eq_setIntegral_rhs {N : ℕ} {p lam : ℝ} {v : H₀¹(⊤Ω[N])}
    (hsol : IsAutonomousLimitSol p lam v) (w : H₀¹(⊤Ω[N])) :
    PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (v : H¹(⊤Ω[N])) (w : H¹(⊤Ω[N])) =
      ∫ x in (⊤Ω[N] : Set ℝ^[N]),
        (|W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x -
          lam * W1p.value (v : H¹(⊤Ω[N])) x) * W1p.value (w : H¹(⊤Ω[N])) x ∂volume := by
  have h := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol)) w
  have hint1 : Integrable
      (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
        W1p.value (w : H¹(⊤Ω[N])) x) (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := h.2.1
  have hint2 : Integrable
      (fun x ↦ lam * (W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x))
      (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    ((Lp.memLp (W1p.value (v : H¹(⊤Ω[N])))).integrable_mul
      (Lp.memLp (W1p.value (w : H¹(⊤Ω[N]))))).const_mul lam
  have hzero : (∫ x in (⊤Ω[N] : Set ℝ^[N]),
      (0 : ℝ^[N] → ℝ) x * W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x) = 0 := by
    simp only [Pi.zero_apply, zero_mul, integral_zero]
  have heq : ⟪W1p.gradient (v : H¹(⊤Ω[N])), W1p.gradient (w : H¹(⊤Ω[N]))⟫_ℝ +
      lam * ⟪W1p.value (v : H¹(⊤Ω[N])), W1p.value (w : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x in (⊤Ω[N] : Set ℝ^[N]),
        |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
          W1p.value (w : H¹(⊤Ω[N])) x := by
    have h0 := h.2.2
    rw [hzero, add_zero] at h0
    exact h0
  have hinner : ⟪W1p.value (v : H¹(⊤Ω[N])), W1p.value (w : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x in (⊤Ω[N] : Set ℝ^[N]),
        W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x :=
    W1p.inner_value_eq_setIntegral (v : H¹(⊤Ω[N])) (w : H¹(⊤Ω[N]))
  let u : ℝ^[N] → ℝ := W1p.value (v : H¹(⊤Ω[N]))
  let q : ℝ^[N] → ℝ := W1p.value (w : H¹(⊤Ω[N]))
  have hsub : (∫ x in (⊤Ω[N] : Set ℝ^[N]), (|u x| ^ (p - 2) * u x - lam * u x) * q x ∂volume) =
      (∫ x in (⊤Ω[N] : Set ℝ^[N]), |u x| ^ (p - 2) * u x * q x ∂volume) -
      lam * (∫ x in (⊤Ω[N] : Set ℝ^[N]), u x * q x ∂volume) := by
    calc (∫ x in (⊤Ω[N] : Set ℝ^[N]), (|u x| ^ (p - 2) * u x - lam * u x) * q x ∂volume)
        = ∫ x in (⊤Ω[N] : Set ℝ^[N]),
            (|u x| ^ (p - 2) * u x * q x - lam * (u x * q x)) ∂volume :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      _ = (∫ x in (⊤Ω[N] : Set ℝ^[N]), |u x| ^ (p - 2) * u x * q x ∂volume) -
          (∫ x in (⊤Ω[N] : Set ℝ^[N]), lam * (u x * q x) ∂volume) := integral_sub hint1 hint2
      _ = _ := by rw [integral_const_mul]
  rw [PDE.energyFormH1_one_zero_zero_eq_inner (mu := volume) (Omega := ⊤Ω[N])
      (v : H¹(⊤Ω[N])) (w : H¹(⊤Ω[N])), hsub, ← hinner]
  exact eq_sub_of_add_eq heq

private lemma exists_ae_abs_value_le_of_uniform_ball_bound {N : ℕ} [Nonempty (Fin N)]
    {p lam : ℝ} {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v)
    {r : ℝ≥0} (hr : 1 < r) (hrn : (N : ℝ) < 2 * r) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hbound : ∀ x₀ : ℝ^[N],
      eLpNorm (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x -
          lam * W1p.value (v : H¹(⊤Ω[N])) x) r (volume.restrict (ball x₀ 1)) ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ≤ M := by
  let f : ℝ^[N] → ℝ := fun x ↦
    |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x -
      lam * W1p.value (v : H¹(⊤Ω[N])) x
  obtain ⟨D, hD, hloc⟩ := PDE.exists_ae_abs_value_le_mul_add_of_memLp
    (ι := Fin N) (mu := volume) (lam := 1) (Lam := 1) hr (by simpa [Fintype.card_fin] using hrn)
  refine ⟨D * (‖W1p.value (v : H¹(⊤Ω[N]))‖ + B.toReal), by positivity, ?_⟩
  refine ae_of_forall_ae_restrict_ball (r := (1 : ℝ) / 2) (by positivity) fun x₀ ↦ ?_
  have hf_mem : MemLp f r (volume.restrict (ball x₀ 1)) :=
    (memLp_iff_eLpNorm_of_pos (by exact_mod_cast zero_lt_one.trans hr)).2
      ((hbound x₀).trans_lt hB.lt_top)
  have hball := hloc (Omega := ⊤Ω[N]) (a := fun _ ↦ 1) (f := f) (u := (v : H¹(⊤Ω[N])))
    (x₀ := x₀) (R := 1) (PDE.uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const hf_mem (energyFormH1_eq_setIntegral_rhs hsol)
    one_pos (subset_univ _)
  have hsq_le : √(∫ x in ball x₀ 1, W1p.value (v : H¹(⊤Ω[N])) x ^ 2 ∂volume) ≤
      ‖W1p.value (v : H¹(⊤Ω[N]))‖ := by
    have hnorm_sq : ∫ x, W1p.value (v : H¹(⊤Ω[N])) x ^ 2 ∂volume =
        ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      simp only [Opens.coe_top, setIntegral_univ, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        sq_abs]
    have hint_sq : Integrable (fun x ↦ W1p.value (v : H¹(⊤Ω[N])) x ^ 2) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (W1p.value (v : H¹(⊤Ω[N])))).integrable_sq
    calc √(∫ x in ball x₀ 1, W1p.value (v : H¹(⊤Ω[N])) x ^ 2 ∂volume)
        ≤ √(∫ x, W1p.value (v : H¹(⊤Ω[N])) x ^ 2 ∂volume) :=
          Real.sqrt_le_sqrt
            (setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _))
      _ = √(‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2) := by rw [hnorm_sq]
      _ = ‖W1p.value (v : H¹(⊤Ω[N]))‖ := Real.sqrt_sq (norm_nonneg _)
  have hf_le : (eLpNorm f r (volume.restrict (ball x₀ 1))).toReal ≤ B.toReal :=
    ENNReal.toReal_mono hB (hbound x₀)
  filter_upwards [hball] with x hx
  simp only [Real.one_rpow, one_mul, div_one] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add hsq_le hf_le) hD.le)

/-! ### Dimension 1: Morrey embedding -/

private lemma exists_ae_abs_value_le_dim1 {v : H₀¹(⊤Ω[1])} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[1], |W1p.value (v : H¹(⊤Ω[1])) x| ≤ M := by
  have hlt : (Module.finrank ℝ ℝ^[1] : ℝ≥0) < (2 : ℝ≥0) := by simp
  let h := W1p.morreyEmbedding (mu := volume) (p := (2 : ℝ≥0)) hlt (v : H¹(⊤Ω[1]))
  refine ⟨‖h.toBoundedContinuousFunction‖, norm_nonneg _, ?_⟩
  filter_upwards [W1p.value_ae_eq_morreyEmbedding (mu := volume) (p := (2 : ℝ≥0)) hlt
    (v : H¹(⊤Ω[1]))] with x hx
  have hx' : W1p.value (v : H¹(⊤Ω[1])) x = h x := hx
  rw [hx', ← HolderSpace.toBoundedContinuousFunction_apply h x]
  simpa only [Real.norm_eq_abs] using h.toBoundedContinuousFunction.norm_coe_le_norm x

/-! ### Dimension 2: Subcritical interior Sobolev embedding + translation invariance -/

private lemma exists_ae_abs_value_le_dim2 {p lam : ℝ} (hp : 2 < p) {v : H₀¹(⊤Ω[2])}
    (hsol : IsAutonomousLimitSol p lam v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[2], |W1p.value (v : H¹(⊤Ω[2])) x| ≤ M := by
  have hp1 : 0 < p - 1 := by linarith
  let s : ℝ≥0 := ⟨2 * (p - 1), by positivity⟩
  have h2s : (2 : ℝ≥0) ≤ s := by
    change (2 : ℝ) ≤ 2 * (p - 1)
    linarith
  have hgap : ((2 : ℝ≥0) : ℝ)⁻¹ - (s : ℝ)⁻¹ < (Module.finrank ℝ ℝ^[2] : ℝ)⁻¹ := by
    simp only [finrank_euclideanSpace_fin, NNReal.coe_ofNat, Nat.cast_ofNat]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by change 0 < 2 * (p - 1); positivity
    have hinv_pos : (0 : ℝ) < (s : ℝ)⁻¹ := inv_pos.mpr hs_pos
    linarith
  have hcompact : IsCompact (closure (ball (0 : ℝ^[2]) 1)) := by
    rw [closure_ball (0 : ℝ^[2]) one_ne_zero]
    exact isCompact_closedBall 0 1
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := volume) (Ω := ⊤Ω[2])
    (q := 2) (s := s) h2s hgap hcompact (subset_univ _)
  let B : ℝ≥0∞ := (C * ‖(v : H¹(⊤Ω[2]))‖ₑ) ^ (p - 1) +
    ENNReal.ofReal |lam| * ‖W1p.value (v : H¹(⊤Ω[2]))‖ₑ
  have hB : B ≠ ∞ := by
    refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top⟩
    exact ENNReal.rpow_ne_top_of_nonneg hp1.le
      (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)
  refine exists_ae_abs_value_le_of_uniform_ball_bound hsol (r := 2) (by norm_num)
    (by norm_num) hB fun x₀ ↦ ?_
  have hv_m : AEStronglyMeasurable (W1p.value (v : H¹(⊤Ω[2])) : ℝ^[2] → ℝ)
      (volume.restrict (ball x₀ 1)) := by
    have hv0 : AEStronglyMeasurable (W1p.value (v : H¹(⊤Ω[2])) : ℝ^[2] → ℝ) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (W1p.value (v : H¹(⊤Ω[2])))
    exact hv0.restrict
  have hsub_le : eLpNorm
      (fun x ↦ |W1p.value (v : H¹(⊤Ω[2])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[2])) x -
        lam * W1p.value (v : H¹(⊤Ω[2])) x) (2 : ℝ≥0∞) (volume.restrict (ball x₀ 1)) ≤
      eLpNorm (fun x ↦ |W1p.value (v : H¹(⊤Ω[2])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[2])) x)
        (2 : ℝ≥0∞) (volume.restrict (ball x₀ 1)) +
      eLpNorm (fun x ↦ lam * W1p.value (v : H¹(⊤Ω[2])) x)
        (2 : ℝ≥0∞) (volume.restrict (ball x₀ 1)) :=
    eLpNorm_sub_le (by norm_num)
  refine hsub_le.trans (add_le_add ?_ ?_)
  · have hpow_eq : eLpNorm
        (fun x ↦ |W1p.value (v : H¹(⊤Ω[2])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[2])) x)
        (2 : ℝ≥0∞) (volume.restrict (ball x₀ 1)) =
        (eLpNorm (W1p.value (v : H¹(⊤Ω[2])))
          (ENNReal.ofReal (((2 : ℝ≥0) : ℝ) * (p - 1))) (volume.restrict (ball x₀ 1))) ^ (p - 1) :=
      eLpNorm_abs_rpow_mul_eq hv_m hp (r := 2) (by norm_num)
    rw [hpow_eq]
    have hs_eq : ENNReal.ofReal (((2 : ℝ≥0) : ℝ) * (p - 1)) = (s : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [hs_eq]
    refine ENNReal.rpow_le_rpow ?_ hp1.le
    have hmp : MeasurePreserving (fun x : ℝ^[2] ↦ x + x₀)
        (volume.restrict (ball 0 1)) (volume.restrict (ball x₀ 1)) := by
      have hpre : (fun x : ℝ^[2] ↦ x + x₀) ⁻¹' ball x₀ 1 = ball 0 1 := by
        ext x; simp [Metric.mem_ball, dist_eq_norm]
      have h1 := (measurePreserving_add_right (volume : Measure ℝ^[2]) x₀).restrict_preimage
        (s := ball x₀ 1) isOpen_ball.measurableSet
      rwa [hpre] at h1
    let vt : H₀¹(⊤Ω[2]) := W1p0.translateUniv (-x₀) v
    have htr : eLpNorm (W1p.value (v : H¹(⊤Ω[2]))) s (volume.restrict (ball x₀ 1)) =
        eLpNorm (W1p.value (vt : H¹(⊤Ω[2]))) s (volume.restrict (ball 0 1)) := by
      calc eLpNorm (W1p.value (v : H¹(⊤Ω[2]))) s (volume.restrict (ball x₀ 1))
          = eLpNorm (fun x ↦ W1p.value (v : H¹(⊤Ω[2])) (x + x₀)) s
              (volume.restrict (ball 0 1)) := (eLpNorm_comp_measurePreserving hv_m hmp).symm
        _ = eLpNorm (W1p.value (vt : H¹(⊤Ω[2]))) s (volume.restrict (ball 0 1)) := by
            refine eLpNorm_congr_ae ?_
            filter_upwards [ae_restrict_of_ae (W1p0.value_translateUniv_ae (-x₀) v)] with x hx
            simpa only [vt, sub_neg_eq_add] using hx.symm
    have hnorm_eq : ‖(vt : H¹(⊤Ω[2]))‖ₑ = ‖(v : H¹(⊤Ω[2]))‖ₑ :=
      eNorm_eq_iff_norm_eq.mpr (LinearIsometryEquiv.norm_map (W1p0.translateUniv (-x₀)) v)
    exact htr.le.trans ((hC (vt : H¹(⊤Ω[2]))).trans_eq (congrArg ((C : ℝ≥0∞) * ·) hnorm_eq))
  · calc eLpNorm (fun x ↦ lam * W1p.value (v : H¹(⊤Ω[2])) x) (2 : ℝ≥0∞)
          (volume.restrict (ball x₀ 1))
        = ‖lam‖ₑ * eLpNorm (W1p.value (v : H¹(⊤Ω[2]))) 2 (volume.restrict (ball x₀ 1)) :=
          eLpNorm_const_smul lam _ _ _
      _ ≤ ‖lam‖ₑ * eLpNorm (W1p.value (v : H¹(⊤Ω[2]))) 2 volume :=
          mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
      _ = ENNReal.ofReal |lam| * ‖W1p.value (v : H¹(⊤Ω[2]))‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs, Lp.eNorm_def]
          simp only [Opens.coe_top, Measure.restrict_univ]

/-! ### Dimensions ≥ 3: Brezis--Kato / Moser iteration -/

private def truncDeriv (β L t : ℝ) : ℝ := (min |t| L) ^ (β - 1)

private def truncPsi (β L t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, truncDeriv β L r

private def truncPhi (β L t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, (truncDeriv β L r) ^ 2

private lemma continuous_truncDeriv {β L : ℝ} (hβ : 1 < β) :
    Continuous (truncDeriv β L) :=
  (continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)

private lemma truncDeriv_nonneg {β L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    0 ≤ truncDeriv β L t :=
  Real.rpow_nonneg (le_min (abs_nonneg t) hL) _

private lemma truncDeriv_le_pow {β L : ℝ} (hβ : 1 < β) (hL : 0 ≤ L) (t : ℝ) :
    truncDeriv β L t ≤ L ^ (β - 1) :=
  Real.rpow_le_rpow (le_min (abs_nonneg t) hL) (min_le_right _ _) (by linarith)

private lemma truncDeriv_le_abs {β L : ℝ} (hβ : 1 < β) (hL : 0 ≤ L) (t : ℝ) :
    truncDeriv β L t ≤ |t| ^ (β - 1) :=
  Real.rpow_le_rpow (le_min (abs_nonneg t) hL) (min_le_left _ _) (by linarith)

private lemma hasDerivAt_truncPsi {β L : ℝ} (hβ : 1 < β) (t : ℝ) :
    HasDerivAt (truncPsi β L) (truncDeriv β L t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_truncDeriv hβ).intervalIntegrable 0 t)
    ((continuous_truncDeriv hβ).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_truncDeriv hβ).continuousAt

private lemma hasDerivAt_truncPhi {β L : ℝ} (hβ : 1 < β) (t : ℝ) :
    HasDerivAt (truncPhi β L) ((truncDeriv β L t) ^ 2) t :=
  intervalIntegral.integral_hasDerivAt_right
    (((continuous_truncDeriv hβ).pow 2).intervalIntegrable 0 t)
    (((continuous_truncDeriv hβ).pow 2).stronglyMeasurableAtFilter volume (𝓝 t))
    ((continuous_truncDeriv hβ).pow 2).continuousAt

private lemma contDiff_truncPsi {β L : ℝ} (hβ : 1 < β) : ContDiff ℝ 1 (truncPsi β L) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_truncPsi hβ t).differentiableAt, ?_⟩
  have h : deriv (truncPsi β L) = truncDeriv β L := funext fun t ↦ (hasDerivAt_truncPsi hβ t).deriv
  rw [h]
  exact continuous_truncDeriv hβ

private lemma contDiff_truncPhi {β L : ℝ} (hβ : 1 < β) : ContDiff ℝ 1 (truncPhi β L) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_truncPhi hβ t).differentiableAt, ?_⟩
  have h : deriv (truncPhi β L) = fun t ↦ (truncDeriv β L t) ^ 2 :=
    funext fun t ↦ (hasDerivAt_truncPhi hβ t).deriv
  rw [h]
  exact (continuous_truncDeriv hβ).pow 2

private lemma nnnorm_deriv_truncPsi_le {β L : ℝ} (hβ : 1 < β) (hL : 0 ≤ L) (t : ℝ) :
    ‖deriv (truncPsi β L) t‖₊ ≤ (L ^ (β - 1)).toNNReal := by
  rw [(hasDerivAt_truncPsi hβ t).deriv]
  change |truncDeriv β L t| ≤ ((L ^ (β - 1)).toNNReal : ℝ)
  rw [abs_of_nonneg (truncDeriv_nonneg hL t), Real.coe_toNNReal _ (Real.rpow_nonneg hL _)]
  exact truncDeriv_le_pow hβ hL t

private lemma nnnorm_deriv_truncPhi_le {β L : ℝ} (hβ : 1 < β) (hL : 0 ≤ L) (t : ℝ) :
    ‖deriv (truncPhi β L) t‖₊ ≤ ((L ^ (β - 1)) ^ 2).toNNReal := by
  rw [(hasDerivAt_truncPhi hβ t).deriv]
  change |(truncDeriv β L t) ^ 2| ≤ (((L ^ (β - 1)) ^ 2).toNNReal : ℝ)
  rw [abs_of_nonneg (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _)]
  exact pow_le_pow_left₀ (truncDeriv_nonneg hL t) (truncDeriv_le_pow hβ hL t) 2

private lemma abs_truncPhi_le {β L : ℝ} (hβ : 1 < β) (hL : 0 ≤ L) (t : ℝ) :
    |truncPhi β L t| ≤ |t| ^ (2 * β - 1) := by
  have hbound : ∀ r ∈ Set.uIoc (0 : ℝ) t, ‖(truncDeriv β L r) ^ 2‖ ≤ |t| ^ (2 * β - 2) := by
    intro r hr
    have hr_le : |r| ≤ |t| := by
      rcases le_or_gt 0 t with ht | ht
      · rw [Set.uIoc_of_le ht] at hr
        rw [abs_of_pos hr.1, abs_of_nonneg ht]
        exact hr.2
      · rw [Set.uIoc_of_ge ht.le] at hr
        rw [abs_of_nonpos hr.2, abs_of_neg ht]
        linarith [hr.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (truncDeriv β L r) ^ 2
        ≤ (|r| ^ (β - 1)) ^ 2 :=
          pow_le_pow_left₀ (truncDeriv_nonneg hL r) (truncDeriv_le_abs hβ hL r) 2
      _ = |r| ^ (2 * β - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg r)]
          congr 1; push_cast; ring
      _ ≤ |t| ^ (2 * β - 2) := Real.rpow_le_rpow (abs_nonneg r) hr_le (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero] at hint
  refine hint.trans_eq ?_
  by_cases ht : t = 0
  · simp [ht, Real.zero_rpow (by linarith : 2 * β - 1 ≠ 0)]
  · calc |t| ^ (2 * β - 2) * |t|
        = |t| ^ (2 * β - 2) * |t| ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = |t| ^ ((2 * β - 2) + 1) := (Real.rpow_add (abs_pos.mpr ht) _ _).symm
      _ = |t| ^ (2 * β - 1) := by ring_nf

private lemma abs_truncPsi_of_le {β L t : ℝ} (hβ : 1 < β) (hLt : |t| ≤ L) :
    |truncPsi β L t| = |t| ^ β / β := by
  have hβ_pos : 0 < β := by linarith
  have hpos_nonneg : ∀ u : ℝ, 0 ≤ u → u ≤ L → truncPsi β L u = u ^ β / β := by
    intro u hu huL
    have hcongr : Set.EqOn (truncDeriv β L) (fun r ↦ r ^ (β - 1)) (Set.uIcc 0 u) := by
      intro r hr
      rw [Set.uIcc_of_le hu] at hr
      simp only [truncDeriv, abs_of_nonneg hr.1, min_eq_left (hr.2.trans huL)]
    rw [truncPsi, intervalIntegral.integral_congr hcongr,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β - 1))]
    rw [show β - 1 + 1 = β by ring, Real.zero_rpow hβ_pos.ne', sub_zero]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hLt ⊢
    rw [hpos_nonneg t ht hLt, abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht _) hβ_pos.le)]
  · have hneg : truncPsi β L t = -truncPsi β L (-t) := by
      rw [truncPsi, truncPsi]
      have heven : ∀ r, truncDeriv β L (-r) = truncDeriv β L r := fun r ↦ by
        simp [truncDeriv]
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -t) (truncDeriv β L)
      simp only [neg_zero, neg_neg, heven] at h1
      rw [intervalIntegral.integral_symm (a := t) (b := 0), ← h1]
    have hnt : 0 ≤ -t := by linarith
    rw [hneg, abs_neg, hpos_nonneg (-t) hnt (by rwa [abs_of_neg ht] at hLt),
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg hnt _) hβ_pos.le), abs_of_neg ht]

private lemma sobolev_top_bound {N : ℕ} (hN : 3 ≤ N) :
    let pstar : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : H¹(⊤Ω[N]),
      MemLp (W1p.value z) (ENNReal.ofReal pstar) volume ∧
      eLpNorm (W1p.value z) (ENNReal.ofReal pstar) volume ≤
        ENNReal.ofReal C * ‖W1p.gradient z‖ₑ := by
  let pstar : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hpstar_pos : 0 < pstar := by positivity
  have hexp : (ENNReal.ofReal pstar)⁻¹ + (Module.finrank ℝ ℝ^[N] : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_inv_of_pos hpstar_pos,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [pstar]
    field_simp
    ring
  refine ⟨max 0 (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℝ^[N])
    (2 : ℝ≥0∞).toReal), le_max_left _ _, fun z ↦ ?_⟩
  let S := W1p.sobolevEmbeddingTopL (mu := volume) (p := (2 : ℝ≥0∞))
    (pstar := ENNReal.ofReal pstar) ENNReal.ofReal_ne_top hexp
  have hae : (S z : ℝ^[N] → ℝ) =ᵐ[volume] W1p.value z := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      W1p.coeFn_sobolevEmbeddingTopL ENNReal.ofReal_ne_top hexp z
  have hmem : MemLp (W1p.value z) (ENNReal.ofReal pstar) volume := by
    have hSz : MemLp (S z : ℝ^[N] → ℝ) (ENNReal.ofReal pstar) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (S z)
    exact hSz.ae_eq hae
  refine ⟨hmem, ?_⟩
  have hnorm := W1p.norm_sobolevEmbeddingTopL_le (mu := volume) (p := (2 : ℝ≥0∞))
    (pstar := ENNReal.ofReal pstar) ENNReal.ofReal_ne_top hexp z
  have hnorm_eq : eLpNorm (W1p.value z) (ENNReal.ofReal pstar) volume =
      ENNReal.ofReal ‖S z‖ := by
    rw [← eLpNorm_congr_ae hae, Lp.norm_def, ENNReal.ofReal_toReal]
    · simp only [Opens.coe_top, Measure.restrict_univ]
    · exact (Lp.eLpNorm_lt_top (S z)).ne
  rw [hnorm_eq, ← ofReal_norm, ← ENNReal.ofReal_mul (le_max_left _ _)]
  exact ENNReal.ofReal_le_ofReal (hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (norm_nonneg _)))

private lemma truncPhi_pow_bound {p s β L : ℝ} (hp2 : 2 < p) (hβ : 1 < β) (hL : 0 ≤ L)
    (hs_eq : s = (p - 2) + 2 * β) (t : ℝ) :
    |t| ^ (p - 2) * t * truncPhi β L t ≤ |t| ^ s := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_left (abs_truncPhi_le hβ hL t) (by positivity)).trans_eq ?_
  by_cases hx : t = 0
  · simp [hx, Real.zero_rpow (by linarith : p - 2 ≠ 0), Real.zero_rpow (by linarith : s ≠ 0)]
  · have hpos : 0 < |t| := abs_pos.mpr hx
    calc |t| ^ (p - 2) * |t| * |t| ^ (2 * β - 1)
        = |t| ^ (p - 2) * |t| ^ (1 : ℝ) * |t| ^ (2 * β - 1) := by rw [Real.rpow_one]
      _ = |t| ^ ((p - 2) + 1 + (2 * β - 1)) := by
          rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
      _ = |t| ^ s := by congr 1; linarith

private lemma truncPhi_mass_bound {lam β L : ℝ} (hβ : 1 < β) (hL : 0 ≤ L) (t : ℝ) :
    -(lam * (t * truncPhi β L t)) ≤ |lam| * |t| ^ (2 * β) := by
  refine (le_abs_self _).trans ?_
  rw [abs_neg, abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_truncPhi_le hβ hL t) (abs_nonneg _))
    (abs_nonneg _)).trans_eq ?_
  by_cases hx : t = 0
  · simp [hx, Real.zero_rpow (by linarith : 2 * β ≠ 0)]
  · have hpos : 0 < |t| := abs_pos.mpr hx
    congr 1
    calc |t| * |t| ^ (2 * β - 1)
        = |t| ^ (1 : ℝ) * |t| ^ (2 * β - 1) := by rw [Real.rpow_one]
      _ = |t| ^ (1 + (2 * β - 1)) := (Real.rpow_add hpos _ _).symm
      _ = |t| ^ (2 * β) := by ring_nf

private lemma norm_gradient_trunc_core {N : ℕ} {p lam s β L : ℝ}
    (hp2 : 2 < p) (hβ : 1 < β) (hL : 0 ≤ L) (hs_eq : s = (p - 2) + 2 * β)
    {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v)
    (hint_s : Integrable (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ s) volume)
    (hint_2β : Integrable (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β)) volume)
    (zL wL : H¹(⊤Ω[N]))
    (hz_grad : (W1p.gradient zL : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ truncDeriv β L (W1p.value (v : H¹(⊤Ω[N])) x) •
        W1p.gradient (v : H¹(⊤Ω[N])) x)
    (hw_val : (W1p.value wL : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ truncPhi β L (W1p.value (v : H¹(⊤Ω[N])) x))
    (hw_grad : (W1p.gradient wL : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (truncDeriv β L (W1p.value (v : H¹(⊤Ω[N])) x)) ^ 2 •
        W1p.gradient (v : H¹(⊤Ω[N])) x) :
    ‖W1p.gradient zL‖ ^ 2 ≤
      (∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ s) +
      |lam| * ∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β) := by
  let wL0 : H₀¹(⊤Ω[N]) := ⟨wL, W1p.mem_w1p0Submodule_top (by simp) wL⟩
  have hgrad_eq : ‖W1p.gradient zL‖ ^ 2 =
      ⟪W1p.gradient (v : H¹(⊤Ω[N])), W1p.gradient wL⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [hz_grad, hw_grad] with x hzx hwx
    let c : ℝ := truncDeriv β L (W1p.value (v : H¹(⊤Ω[N])) x)
    let g : ℝ^[N] := W1p.gradient (v : H¹(⊤Ω[N])) x
    have h1 : W1p.gradient zL x = c • g := hzx
    have h2 : W1p.gradient wL x = c ^ 2 • g := hwx
    calc ⟪W1p.gradient zL x, W1p.gradient zL x⟫_ℝ
        = ⟪c • g, c • g⟫_ℝ := by rw [h1]
      _ = c * (c * ⟪g, g⟫_ℝ) := by rw [real_inner_smul_left, real_inner_smul_right]
      _ = c ^ 2 * ⟪g, g⟫_ℝ := by ring
      _ = ⟪g, c ^ 2 • g⟫_ℝ := (real_inner_smul_right g g (c ^ 2)).symm
      _ = ⟪W1p.gradient (v : H¹(⊤Ω[N])) x, W1p.gradient wL x⟫_ℝ := by rw [h2]
  have hweak := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol)) wL0
  have hzero : (∫ x in (⊤Ω[N] : Set ℝ^[N]),
      (0 : ℝ^[N] → ℝ) x * W1p.value (v : H¹(⊤Ω[N])) x * W1p.value wL x) = 0 := by
    simp only [Pi.zero_apply, zero_mul, integral_zero]
  have hweak_eq : ⟪W1p.gradient (v : H¹(⊤Ω[N])), W1p.gradient wL⟫_ℝ +
      lam * ⟪W1p.value (v : H¹(⊤Ω[N])), W1p.value wL⟫_ℝ =
      ∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
        W1p.value wL x := by
    have h0 := hweak.2.2
    change ⟪W1p.gradient (v : H¹(⊤Ω[N])), W1p.gradient wL⟫_ℝ +
        lam * ⟪W1p.value (v : H¹(⊤Ω[N])), W1p.value wL⟫_ℝ +
        (∫ x in (⊤Ω[N] : Set ℝ^[N]),
          (0 : ℝ^[N] → ℝ) x * W1p.value (v : H¹(⊤Ω[N])) x * W1p.value wL x) =
        ∫ x in (⊤Ω[N] : Set ℝ^[N]),
          |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
            W1p.value wL x at h0
    rw [hzero, add_zero] at h0
    simpa only [Opens.coe_top, setIntegral_univ] using h0
  have hint_pow : Integrable
      (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
        W1p.value wL x) volume := by
    simpa only [wL0, Opens.coe_top, Measure.restrict_univ] using hweak.2.1
  have hint_mass : Integrable
      (fun x ↦ lam * (W1p.value (v : H¹(⊤Ω[N])) x * W1p.value wL x)) volume := by
    have h := (Lp.memLp (W1p.value (v : H¹(⊤Ω[N])))).integrable_mul (Lp.memLp (W1p.value wL))
    simpa only [Opens.coe_top, Measure.restrict_univ, Pi.mul_apply] using h.const_mul lam
  have hpow_le : ∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
        W1p.value wL x ≤ ∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ s := by
    refine integral_mono_ae hint_pow hint_s ?_
    filter_upwards [hw_val] with x hwx
    exact (congrArg (fun a ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (v : H¹(⊤Ω[N])) x * a) hwx).trans_le
      (truncPhi_pow_bound hp2 hβ hL hs_eq (W1p.value (v : H¹(⊤Ω[N])) x))
  have hinner_val : ⟪W1p.value (v : H¹(⊤Ω[N])), W1p.value wL⟫_ℝ =
      ∫ x, W1p.value (v : H¹(⊤Ω[N])) x * W1p.value wL x := by
    simpa only [Opens.coe_top, setIntegral_univ] using
      W1p.inner_value_eq_setIntegral (v : H¹(⊤Ω[N])) wL
  have hmass_le : -(lam * ⟪W1p.value (v : H¹(⊤Ω[N])), W1p.value wL⟫_ℝ) ≤
      |lam| * ∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β) := by
    have hL_eq : (∫ x, -(lam * (W1p.value (v : H¹(⊤Ω[N])) x * W1p.value wL x))) =
        -(lam * ⟪W1p.value (v : H¹(⊤Ω[N])), W1p.value wL⟫_ℝ) := by
      rw [integral_neg, integral_const_mul, ← hinner_val]
    have hR_eq : (∫ x, |lam| * |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β)) =
        |lam| * ∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β) :=
      integral_const_mul |lam| _
    have hmono : (∫ x, -(lam * (W1p.value (v : H¹(⊤Ω[N])) x * W1p.value wL x))) ≤
        ∫ x, |lam| * |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β) := by
      refine integral_mono_ae hint_mass.neg (hint_2β.const_mul |lam|) ?_
      filter_upwards [hw_val] with x hwx
      exact (congrArg (fun a ↦ -(lam * (W1p.value (v : H¹(⊤Ω[N])) x * a))) hwx).trans_le
        (truncPhi_mass_bound hβ hL (W1p.value (v : H¹(⊤Ω[N])) x))
    linarith only [hL_eq, hR_eq, hmono]
  rw [hgrad_eq]
  linarith only [hweak_eq, hpow_le, hmass_le]

private lemma norm_gradient_truncPsi_le {N : ℕ} {p lam s β L : ℝ}
    (hp2 : 2 < p) (hβ : 1 < β) (hL : 0 ≤ L) (hs_eq : s = (p - 2) + 2 * β)
    {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v)
    (hint_s : Integrable (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ s) volume)
    (hint_2β : Integrable (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β)) volume) :
    let zL : H¹(⊤Ω[N]) := W1p.contDiffComp (by simp : (2 : ℝ≥0∞) ≠ ∞)
      (contDiff_truncPsi hβ) (nnnorm_deriv_truncPsi_le hβ hL)
      intervalIntegral.integral_same (v : H¹(⊤Ω[N]))
    ‖W1p.gradient zL‖ ^ 2 ≤
      (∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ s) +
      |lam| * ∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β) := by
  intro zL
  let wL : H¹(⊤Ω[N]) := W1p.contDiffComp (by simp : (2 : ℝ≥0∞) ≠ ∞)
    (contDiff_truncPhi hβ) (nnnorm_deriv_truncPhi_le hβ hL)
    intervalIntegral.integral_same (v : H¹(⊤Ω[N]))
  refine norm_gradient_trunc_core hp2 hβ hL hs_eq hsol hint_s hint_2β zL wL ?_ ?_ ?_
  · have h := W1p.gradient_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ∞)
      (contDiff_truncPsi hβ) (nnnorm_deriv_truncPsi_le hβ hL)
      intervalIntegral.integral_same (v : H¹(⊤Ω[N]))
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    exact hx.trans (congrArg (· • W1p.gradient (v : H¹(⊤Ω[N])) x) (hasDerivAt_truncPsi hβ _).deriv)
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      W1p.value_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ∞)
        (contDiff_truncPhi hβ) (nnnorm_deriv_truncPhi_le hβ hL)
        intervalIntegral.integral_same (v : H¹(⊤Ω[N]))
  · have h := W1p.gradient_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ∞)
      (contDiff_truncPhi hβ) (nnnorm_deriv_truncPhi_le hβ hL)
      intervalIntegral.integral_same (v : H¹(⊤Ω[N]))
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    exact hx.trans (congrArg (· • W1p.gradient (v : H¹(⊤Ω[N])) x) (hasDerivAt_truncPhi hβ _).deriv)

private lemma boost_memLp_step {N : ℕ} (hN : 3 ≤ N) {p lam : ℝ}
    (hp : IsEnergySubcritical N p) {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v)
    {s : ℝ} (hs : 2 * (N : ℝ) / ((N : ℝ) - 2) ≤ s)
    (hvs : MemLp (W1p.value (v : H¹(⊤Ω[N]))) (ENNReal.ofReal s) volume) :
    MemLp (W1p.value (v : H¹(⊤Ω[N])))
      (ENNReal.ofReal (((s - (p - 2)) / 2) * (2 * (N : ℝ) / ((N : ℝ) - 2)))) volume := by
  let pstar : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  have hsub := isEnergySubcritical_iff.mp hp
  have hp2 : 2 < p := hsub.2.1
  have hp_lt : p < pstar := by
    have hlt := hsub.2.2 hN
    rwa [sobolevCriticalExp_def] at hlt
  have hpstar_pos : 0 < pstar := by linarith
  let β : ℝ := (s - (p - 2)) / 2
  have hβ : 1 < β := by dsimp only [β]; linarith
  have hβ_pos : 0 < β := by linarith
  have hs_eq : s = (p - 2) + 2 * β := by dsimp only [β]; ring
  have h2β_lt_s : 2 * β < s := by dsimp only [β]; linarith
  have h2_lt_2β : 2 < 2 * β := by linarith
  have hv2 : MemLp (W1p.value (v : H¹(⊤Ω[N]))) (ENNReal.ofReal 2) volume := by
    have h := Lp.memLp (W1p.value (v : H¹(⊤Ω[N])))
    simpa only [Opens.coe_top, Measure.restrict_univ,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] using h
  have hv2β : MemLp (W1p.value (v : H¹(⊤Ω[N]))) (ENNReal.ofReal (2 * β)) volume :=
    memLp_of_le_of_le (by norm_num) h2_lt_2β.le h2β_lt_s.le hv2 hvs
  have hint_s : Integrable (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ s) volume := by
    have h := hvs.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ s)] using h
  have hint_2β : Integrable (fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β)) volume := by
    have h := hv2β.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * β)] using h
  obtain ⟨C, hC, hsob⟩ := sobolev_top_bound hN
  let M₀ : ℝ := (∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ s) +
    |lam| * ∫ x, |W1p.value (v : H¹(⊤Ω[N])) x| ^ (2 * β)
  have hL_bound : ∀ L : ℝ, 0 ≤ L →
      ∫⁻ x, ‖truncPsi β L (W1p.value (v : H¹(⊤Ω[N])) x)‖ₑ ^ pstar ∂volume ≤
        (ENNReal.ofReal (C * √M₀)) ^ pstar := by
    intro L hL
    let zL : H¹(⊤Ω[N]) := W1p.contDiffComp (by simp : (2 : ℝ≥0∞) ≠ ∞)
      (contDiff_truncPsi hβ) (nnnorm_deriv_truncPsi_le hβ hL)
      intervalIntegral.integral_same (v : H¹(⊤Ω[N]))
    have hz_val : (W1p.value zL : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ truncPsi β L (W1p.value (v : H¹(⊤Ω[N])) x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.value_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ∞)
          (contDiff_truncPsi hβ) (nnnorm_deriv_truncPsi_le hβ hL)
          intervalIntegral.integral_same (v : H¹(⊤Ω[N]))
    have hgrad_le : ‖W1p.gradient zL‖ ≤ √M₀ :=
      Real.le_sqrt_of_sq_le (norm_gradient_truncPsi_le hp2 hβ hL hs_eq hsol hint_s hint_2β)
    have hsob_z := (hsob zL).2
    rw [eLpNorm_congr_ae hz_val] at hsob_z
    have hsob_le : eLpNorm (fun x ↦ truncPsi β L (W1p.value (v : H¹(⊤Ω[N])) x))
        (ENNReal.ofReal pstar) volume ≤ ENNReal.ofReal (C * √M₀) := by
      refine hsob_z.trans ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgrad_le hC)
    have hm_psi : AEStronglyMeasurable
        (fun x ↦ truncPsi β L (W1p.value (v : H¹(⊤Ω[N])) x)) volume :=
      (contDiff_truncPsi hβ).continuous.comp_aestronglyMeasurable hv2.aestronglyMeasurable
    have hpow := ENNReal.rpow_le_rpow hsob_le hpstar_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
      ENNReal.ofReal_ne_top hm_psi, ENNReal.toReal_ofReal hpstar_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hpstar_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hlim : ∀ x : ℝ^[N],
      ‖|W1p.value (v : H¹(⊤Ω[N])) x| ^ β / β‖ₑ ^ pstar =
        Filter.liminf (fun n : ℕ ↦
          ‖truncPsi β ((n : ℝ) + 1) (W1p.value (v : H¹(⊤Ω[N])) x)‖ₑ ^ pstar) atTop := by
    intro x
    have hev : ∀ᶠ n : ℕ in atTop,
        ‖truncPsi β ((n : ℝ) + 1) (W1p.value (v : H¹(⊤Ω[N])) x)‖ₑ ^ pstar =
          ‖|W1p.value (v : H¹(⊤Ω[N])) x| ^ β / β‖ₑ ^ pstar := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |W1p.value (v : H¹(⊤Ω[N])) x|)] with n hn
      have hle : |W1p.value (v : H¹(⊤Ω[N])) x| ≤ (n : ℝ) + 1 := by
        have h1 : |W1p.value (v : H¹(⊤Ω[N])) x| ≤
            (Nat.ceil |W1p.value (v : H¹(⊤Ω[N])) x| : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil |W1p.value (v : H¹(⊤Ω[N])) x| : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_truncPsi_of_le hβ hle,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hβ_pos.le)]
    exact (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).symm
  have hmeas_n : ∀ n : ℕ, AEMeasurable
      (fun x ↦ ‖truncPsi β ((n : ℝ) + 1) (W1p.value (v : H¹(⊤Ω[N])) x)‖ₑ ^ pstar) volume := by
    intro n
    exact ((contDiff_truncPsi hβ).continuous.comp_aestronglyMeasurable
      hv2.aestronglyMeasurable).eNorm.pow_const pstar
  have hfatou : (∫⁻ x, ‖|W1p.value (v : H¹(⊤Ω[N])) x| ^ β / β‖ₑ ^ pstar ∂volume) ≤
      (ENNReal.ofReal (C * √M₀)) ^ pstar := by
    calc ∫⁻ x, ‖|W1p.value (v : H¹(⊤Ω[N])) x| ^ β / β‖ₑ ^ pstar ∂volume
        = ∫⁻ x, Filter.liminf (fun n : ℕ ↦
            ‖truncPsi β ((n : ℝ) + 1) (W1p.value (v : H¹(⊤Ω[N])) x)‖ₑ ^ pstar) atTop ∂volume :=
          lintegral_congr hlim
      _ ≤ Filter.liminf (fun n : ℕ ↦
            ∫⁻ x, ‖truncPsi β ((n : ℝ) + 1) (W1p.value (v : H¹(⊤Ω[N])) x)‖ₑ ^ pstar ∂volume)
            atTop := lintegral_liminf_le' hmeas_n
      _ ≤ (ENNReal.ofReal (C * √M₀)) ^ pstar :=
          Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun n : ℕ ↦
            hL_bound ((n : ℝ) + 1) (by positivity)).frequently
  have hscale : ∀ x : ℝ^[N],
      ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ ^ (β * pstar) =
        (ENNReal.ofReal β) ^ pstar * ‖|W1p.value (v : H¹(⊤Ω[N])) x| ^ β / β‖ₑ ^ pstar := by
    intro x
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hβ_pos.le),
      ← ENNReal.mul_rpow_of_nonneg _ _ hpstar_pos.le,
      ← ENNReal.ofReal_mul hβ_pos.le, mul_div_cancel₀ _ hβ_pos.ne',
      ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ_pos.le]
  have hlt_top : (∫⁻ x, ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ ^ (β * pstar) ∂volume) < ∞ := by
    calc ∫⁻ x, ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ ^ (β * pstar) ∂volume
        = (ENNReal.ofReal β) ^ pstar *
            ∫⁻ x, ‖|W1p.value (v : H¹(⊤Ω[N])) x| ^ β / β‖ₑ ^ pstar ∂volume := by
          rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpstar_pos.le
            ENNReal.ofReal_ne_top)]
          exact lintegral_congr hscale
      _ ≤ (ENNReal.ofReal β) ^ pstar * (ENNReal.ofReal (C * √M₀)) ^ pstar := by
          gcongr
      _ < ∞ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hpstar_pos.le ENNReal.ofReal_ne_top)
          (ENNReal.rpow_lt_top_of_nonneg hpstar_pos.le ENNReal.ofReal_ne_top)
  have hβp_pos : 0 < β * pstar := mul_pos hβ_pos hpstar_pos
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hβp_pos),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hβp_pos).ne'
    ENNReal.ofReal_ne_top hv2.aestronglyMeasurable, ENNReal.toReal_ofReal hβp_pos.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt_top.ne

private lemma exists_memLp_large_dimGe3 {N : ℕ} (hN : 3 ≤ N) {p lam : ℝ}
    (hp : IsEnergySubcritical N p) {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v)
    (T : ℝ) :
    ∃ s : ℝ, T ≤ s ∧ 2 ≤ s ∧
      MemLp (W1p.value (v : H¹(⊤Ω[N]))) (ENNReal.ofReal s) volume := by
  let pstar : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  have hsub := isEnergySubcritical_iff.mp hp
  have hp2 : 2 < p := hsub.2.1
  have hp_lt : p < pstar := by
    have hlt := hsub.2.2 hN
    rwa [sobolevCriticalExp_def] at hlt
  have hpstar_gt2 : 2 < pstar := lt_trans hp2 hp_lt
  let δ : ℝ := (pstar / 2) * (pstar - p)
  have hδ : 0 < δ := by positivity
  let seq : ℕ → ℝ := Nat.rec pstar (fun _ s ↦ ((s - (p - 2)) / 2) * pstar)
  obtain ⟨_, _, hsob⟩ := sobolev_top_bound hN
  have hstep : ∀ k : ℕ, pstar + (k : ℝ) * δ ≤ seq k ∧
      MemLp (W1p.value (v : H¹(⊤Ω[N]))) (ENNReal.ofReal (seq k)) volume := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [seq], (hsob (v : H¹(⊤Ω[N]))).1⟩
    | succ k ih =>
      have hs_ge : pstar ≤ seq k := le_trans (by nlinarith) ih.1
      refine ⟨?_, boost_memLp_step hN hp hsol hs_ge ih.2⟩
      have hseq_succ : seq (k + 1) = ((seq k - (p - 2)) / 2) * pstar := rfl
      rw [hseq_succ]
      push_cast
      have hdiff : δ ≤ ((seq k - (p - 2)) / 2) * pstar - seq k := by
        have h1 : (pstar / 2 - 1) * pstar ≤ (pstar / 2 - 1) * seq k :=
          mul_le_mul_of_nonneg_left hs_ge (by linarith)
        dsimp only [δ]
        linarith
      linarith [ih.1]
  obtain ⟨k, hk⟩ := exists_nat_gt ((T - pstar) / δ)
  refine ⟨seq k, ?_, ?_, (hstep k).2⟩
  · have h1 : T - pstar < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
    linarith [(hstep k).1]
  · have h1 : pstar ≤ seq k := le_trans (by nlinarith) (hstep k).1
    linarith

private lemma exists_ae_abs_value_le_dimGe3 {m : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical (m + 3) p) {v : H₀¹(⊤Ω[m + 3])}
    (hsol : IsAutonomousLimitSol p lam v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[m + 3], |W1p.value (v : H¹(⊤Ω[m + 3])) x| ≤ M := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  let r : ℝ≥0 := ((m + 3 : ℕ) + 1 : ℝ≥0)
  have hr_gt1 : (1 : ℝ≥0) < r := by
    dsimp only [r]; exact_mod_cast (by omega : 1 < m + 3 + 1)
  have hrn : ((m + 3 : ℕ) : ℝ) < 2 * (r : ℝ) := by
    dsimp only [r]; push_cast; linarith
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by
    dsimp only [r]; push_cast; linarith
  have hrp_ge : (r : ℝ) ≤ (r : ℝ) * (p - 1) := by nlinarith
  obtain ⟨s, hs_ge, _, hvs⟩ := exists_memLp_large_dimGe3 (by omega : 3 ≤ m + 3) hp hsol
    ((r : ℝ) * (p - 1))
  have hv2 : MemLp (W1p.value (v : H¹(⊤Ω[m + 3]))) (ENNReal.ofReal 2) volume := by
    have h := Lp.memLp (W1p.value (v : H¹(⊤Ω[m + 3])))
    simpa only [Opens.coe_top, Measure.restrict_univ,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] using h
  have hvr : MemLp (W1p.value (v : H¹(⊤Ω[m + 3]))) (r : ℝ≥0∞) volume := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact memLp_of_le_of_le (by norm_num) hr_ge2 (hrp_ge.trans hs_ge) hv2 hvs
  have hvrp : MemLp (W1p.value (v : H¹(⊤Ω[m + 3]))) (ENNReal.ofReal ((r : ℝ) * (p - 1))) volume :=
    memLp_of_le_of_le (by norm_num) (hr_ge2.trans hrp_ge) hs_ge hv2 hvs
  let f : ℝ^[m + 3] → ℝ := fun x ↦
    |W1p.value (v : H¹(⊤Ω[m + 3])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[m + 3])) x -
      lam * W1p.value (v : H¹(⊤Ω[m + 3])) x
  have hf_mem : MemLp f (r : ℝ≥0∞) volume := by
    have hpow_mem : MemLp
        (fun x ↦ |W1p.value (v : H¹(⊤Ω[m + 3])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[m + 3])) x)
        (r : ℝ≥0∞) volume := by
      rw [memLp_iff_eLpNorm_of_pos (by exact_mod_cast zero_lt_one.trans hr_gt1),
        eLpNorm_abs_rpow_mul_eq hv2.aestronglyMeasurable hp2
        (lt_trans zero_lt_one hr_gt1)]
      exact ENNReal.rpow_lt_top_of_nonneg (by linarith) hvrp.eLpNorm_lt_top.ne
    exact hpow_mem.sub (hvr.const_mul lam)
  refine exists_ae_abs_value_le_of_uniform_ball_bound hsol hr_gt1 hrn
    hf_mem.eLpNorm_lt_top.ne fun x₀ ↦ ?_
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-! ### Global boundedness theorem -/

/-- Every energy-subcritical autonomous whole-space weak solution $v \in H^1(\mathbb{R}^N)$ of
$-\Delta v + \lambda v = |v|^{p-2} v$ is globally essentially bounded. -/
public theorem exists_ae_abs_value_le_of_isAutonomousLimitSol {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) {v : H₀¹(⊤Ω[N])}
    (hsol : IsAutonomousLimitSol p lam v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ≤ M := by
  have hsub := isEnergySubcritical_iff.mp hp
  match N with
  | 0 => exact absurd hsub.1 (by omega)
  | 1 => exact exists_ae_abs_value_le_dim1 (v := v)
  | 2 => exact exists_ae_abs_value_le_dim2 hsub.2.1 hsol
  | m + 3 => exact exists_ae_abs_value_le_dimGe3 hp hsol

end TauCeti
