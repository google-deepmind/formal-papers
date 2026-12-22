module

public import PaperLib.Analysis.PDE.NemytskiiPotential
public import PaperLib.Analysis.Variational.BanachMountainPass

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ambrosetti--Rabinowitz Mountain Pass Theorem for Superlinear Nemytskii Potentials

This module establishes Palais--Smale compactness, Mountain Pass critical-point existence, and a
concrete superlinear subcritical witness for Nemytskii potentials on Hilbert spaces under standard
Lean axioms:

- **Ambrosetti--Rabinowitz mountain pass existence
  (`MeasureTheory.PDE.exists_nontrivial_critical_of_ambrosettiRabinowitz`)**: on any real Hilbert
  space $H$ with compact $\iota : H \to_L L^q(\Omega)$ ($q > 2$), superlinearity at zero and the
  Ambrosetti--Rabinowitz superquadraticity condition yield a nonzero critical point of
  $\Phi(u) = \tfrac{1}{2}\|u\|^2 - \Psi(u)$ via
  `TauCeti.ambrosetti_rabinowitz_mountain_pass_banach`.
- **Concrete superlinear cubic witness (`MeasureTheory.PDE.cubicAbsNonlinear`,
  `MeasureTheory.PDE.exists_nontrivial_critical_cubicAbsNonlinear`)**: explicit verification on
  $H = \mathbb{R}$ and $\Omega = (0, 1)$ with $g(x, t) = |t|t$ ($q = 3$, $\mu = 5/2$).

## Main declarations

* `MeasureTheory.PDE.exists_nontrivial_critical_of_ambrosettiRabinowitz`
* `MeasureTheory.PDE.cubicAbsNonlinear`,
  `MeasureTheory.PDE.exists_nontrivial_critical_cubicAbsNonlinear`

## References

* Joshua M. Siktar, *Existence of Solutions for Fractional Optimal Control Problems with
  Superlinear-subcritical Controls*, arXiv:2408.09586 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval RealInnerProductSpace

namespace MeasureTheory.PDE

/-! ### Ambrosetti--Rabinowitz mountain pass existence on Hilbert spaces -/

section MountainPass

variable {E H : Type*} [MeasureSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

private lemma eLpNorm_ofReal_toReal_eq {p : ℝ} (hp : 0 < p) {μ : Measure E} {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable]
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private lemma holder_integral_mul {q : ℝ} (hq : 1 < q) {μ : Measure E} {f₁ f₂ : E → ℝ}
    (hm1 : MemLp f₁ (ENNReal.ofReal (q / (q - 1))) μ) (hm2 : MemLp f₂ (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ f₁ x * f₂ x) μ ∧
    |∫ x, f₁ x * f₂ x ∂μ| ≤
      ENNReal.toReal (eLpNorm f₁ (ENNReal.ofReal (q / (q - 1))) μ) *
        ENNReal.toReal (eLpNorm f₂ (ENNReal.ofReal q) μ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q / (q - 1) := div_pos hq0 (sub_pos.mpr hq)
  have hpq : (q / (q - 1)).HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div (sub_pos.mpr hq)).mpr (by linarith), by field_simp [(sub_pos.mpr hq).ne']; ring⟩
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (q / (q - 1))) (ENNReal.ofReal q) 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hq'0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), hpq.inv_add_inv_eq_one,
      ENNReal.ofReal_one]; simp⟩
  refine ⟨hm1.integrable_mul hm2, ?_⟩
  calc |∫ x, f₁ x * f₂ x ∂μ| ≤ ∫ x, |f₁ x * f₂ x| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, ‖f₁ x‖ * ‖f₂ x‖ ∂μ := by simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ (∫ x, ‖f₁ x‖ ^ (q / (q - 1)) ∂μ) ^ (1 / (q / (q - 1))) *
        (∫ x, ‖f₂ x‖ ^ q ∂μ) ^ (1 / q) := integral_mul_norm_le_Lp_mul_Lq hpq hm1 hm2
    _ = ENNReal.toReal (eLpNorm f₁ (ENNReal.ofReal (q / (q - 1))) μ) *
        ENNReal.toReal (eLpNorm f₂ (ENNReal.ofReal q) μ) := by
      rw [eLpNorm_ofReal_toReal_eq hq'0 hm1, eLpNorm_ofReal_toReal_eq hq0 hm2]

private lemma holder_integral_nemytskii_mul {g : E → ℝ → ℝ} {Ω : Set E} {q a₁ a₂ : ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (f₁ f₂ : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) :
    Integrable (fun x ↦ g x (f₁ x) * f₂ x) (volume.restrict Ω) ∧
    |∫ x in Ω, g x (f₁ x) * f₂ x| ≤
      ENNReal.toReal (eLpNorm (fun x ↦ g x (f₁ x)) (ENNReal.ofReal (q / (q - 1)))
        (volume.restrict Ω)) * ‖f₂‖ := by
  simpa only [Lp.norm_def] using
    holder_integral_mul hg.one_lt_q (memLp_nemytskii_conj hg hΩ f₁) (Lp.memLp f₂)

private lemma ar_primitive_pos_ray {g : E → ℝ → ℝ} {Ω : Set E} {q a₁ a₂ μ_ar r₀ : ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hμ : 0 < μ_ar) (hr₀ : 0 < r₀)
    (har : ∀ x ∈ Ω, ∀ t : ℝ, r₀ ≤ |t| →
      0 < μ_ar * nemytskiiPrimitive g x t ∧ μ_ar * nemytskiiPrimitive g x t ≤ t * g x t)
    {x : E} (hx : x ∈ Ω) {t : ℝ} (ht : r₀ ≤ t) :
    (nemytskiiPrimitive g x r₀ * r₀ ^ (-μ_ar)) * t ^ μ_ar ≤ nemytskiiPrimitive g x t := by
  let h_f : ℝ → ℝ := fun s ↦ nemytskiiPrimitive g x s * s ^ (-μ_ar)
  have h_deriv : ∀ s : ℝ, 0 < s → HasDerivAt h_f
      ((g x s * s - μ_ar * nemytskiiPrimitive g x s) * s ^ (-μ_ar - 1)) s := fun s hs ↦ by
    convert (hasDerivAt_nemytskiiPrimitive hg hx s).mul
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne')) using 1
    have hspow : s ^ (-μ_ar) = s * s ^ (-μ_ar - 1) := by
      rw [← Real.rpow_one_add' hs.le (by linarith : (1 : ℝ) + (-μ_ar - 1) ≠ 0)]; ring_nf
    rw [hspow]; ring
  have hmono : MonotoneOn h_f (Icc r₀ t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r₀ t)
      (fun s hs ↦ (h_deriv s (hr₀.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (h_deriv s (lt_trans hr₀
        (by rw [interior_Icc] at hs; exact hs.1))).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc] at hs; have hs0 : 0 < s := hr₀.trans hs.1
    rw [(h_deriv s hs0).deriv]
    have har_s := (har x hx s (by rw [abs_of_pos hs0]; exact hs.1.le)).2
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hs0.le _)
  have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht; dsimp only [h_f] at hle
  have ht0 : 0 < t := hr₀.trans_le ht
  calc (nemytskiiPrimitive g x r₀ * r₀ ^ (-μ_ar)) * t ^ μ_ar ≤
        (nemytskiiPrimitive g x t * t ^ (-μ_ar)) * t ^ μ_ar :=
      mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
    _ = nemytskiiPrimitive g x t := by
      rw [mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma ar_primitive_lower_bound {g : E → ℝ → ℝ} {Ω : Set E} {q a₁ a₂ μ_ar r₀ : ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hμ : 0 < μ_ar) (hr₀ : 0 < r₀)
    (har : ∀ x ∈ Ω, ∀ t : ℝ, r₀ ≤ |t| →
      0 < μ_ar * nemytskiiPrimitive g x t ∧ μ_ar * nemytskiiPrimitive g x t ≤ t * g x t)
    {x : E} (hx : x ∈ Ω) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t : ℝ,
      c₀ * |t| ^ μ_ar - 2 * (a₁ * r₀ + (a₂ / q) * r₀ ^ q) ≤ nemytskiiPrimitive g x t := by
  have hq0 : 0 < q := zero_lt_one.trans hg.one_lt_q
  let M_r := a₁ * r₀ + (a₂ / q) * r₀ ^ q
  have hMr_nn : 0 ≤ M_r := add_nonneg (mul_nonneg hg.nonneg_a₁ hr₀.le)
    (mul_nonneg (div_nonneg hg.nonneg_a₂ hq0.le) (Real.rpow_nonneg hr₀.le q))
  let g_neg : E → ℝ → ℝ := fun y s ↦ -g y (-s)
  have hg_neg : IsCaratheodoryNemytskii g_neg Ω q a₁ a₂ :=
    ⟨hg.measurableSet, hg.one_lt_q, hg.nonneg_a₁, hg.nonneg_a₂,
      fun t ↦ (hg.measurable_left (-t)).neg,
      fun y hy ↦ ((hg.continuous_right y hy).comp continuous_neg).neg,
      fun y hy t ↦ by
        dsimp only [g_neg]; rw [abs_neg, ← abs_neg t]; exact hg.growth y hy (-t)⟩
  have hG_neg : ∀ (y : E) (t : ℝ),
      nemytskiiPrimitive g_neg y t = nemytskiiPrimitive g y (-t) := fun y t ↦ by
    rw [nemytskiiPrimitive_def, nemytskiiPrimitive_def]; dsimp only [g_neg]
    have hcomp := intervalIntegral.integral_comp_neg (fun s ↦ g y s) (a := 0) (b := t)
    simp only [neg_zero] at hcomp
    rw [intervalIntegral.integral_neg, hcomp, ← intervalIntegral.integral_symm]
  have har_neg : ∀ y ∈ Ω, ∀ t : ℝ, r₀ ≤ |t| →
      0 < μ_ar * nemytskiiPrimitive g_neg y t ∧
        μ_ar * nemytskiiPrimitive g_neg y t ≤ t * g_neg y t := by
    intro y hy t hwt; rw [hG_neg]; dsimp only [g_neg]
    convert har y hy (-t) (by rwa [abs_neg]) using 2; ring
  have hGp_pos : 0 < nemytskiiPrimitive g x r₀ :=
    pos_of_mul_pos_right (har x hx r₀ (by rw [abs_of_pos hr₀])).1 hμ.le
  have hGm_pos : 0 < nemytskiiPrimitive g x (-r₀) :=
    pos_of_mul_pos_right (har x hx (-r₀) (by rw [abs_neg, abs_of_pos hr₀])).1 hμ.le
  let c₀ := min (nemytskiiPrimitive g x r₀) (nemytskiiPrimitive g x (-r₀)) * r₀ ^ (-μ_ar)
  have hc₀_pos : 0 < c₀ := mul_pos (lt_min hGp_pos hGm_pos) (Real.rpow_pos_of_pos hr₀ _)
  have hc₀ω_le : c₀ * r₀ ^ μ_ar ≤ M_r := by
    have h1 : c₀ * r₀ ^ μ_ar = min (nemytskiiPrimitive g x r₀) (nemytskiiPrimitive g x (-r₀)) := by
      dsimp only [c₀]; rw [mul_assoc, ← Real.rpow_add hr₀, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [h1]; exact (min_le_left _ _).trans ((le_abs_self _).trans
      (by simpa [abs_of_pos hr₀, M_r] using abs_nemytskiiPrimitive_le hg hx r₀))
  refine ⟨c₀, hc₀_pos, fun t ↦ ?_⟩
  by_cases hwt : r₀ ≤ |t|
  · rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hwt ⊢
      have h1 : c₀ * t ^ μ_ar ≤ (nemytskiiPrimitive g x r₀ * r₀ ^ (-μ_ar)) * t ^ μ_ar :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Real.rpow_nonneg hr₀.le _)) (Real.rpow_nonneg ht0 _)
      linarith [ar_primitive_pos_ray hg hμ hr₀ har hx hwt]
    · rw [abs_of_nonpos ht0] at hwt ⊢
      have hneg_ray := ar_primitive_pos_ray hg_neg hμ hr₀ har_neg hx (show r₀ ≤ -t by linarith)
      rw [hG_neg x r₀, hG_neg x (-t), neg_neg] at hneg_ray
      have h1 : c₀ * (-t) ^ μ_ar ≤ (nemytskiiPrimitive g x (-r₀) * r₀ ^ (-μ_ar)) * (-t) ^ μ_ar :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.rpow_nonneg hr₀.le _)) (Real.rpow_nonneg (by linarith) _)
      linarith
  · push Not at hwt
    have hGt : -M_r ≤ nemytskiiPrimitive g x t :=
      (abs_le.mp ((abs_nemytskiiPrimitive_le hg hx t).trans (by
        dsimp only [M_r]; gcongr
        · exact hg.nonneg_a₁
        · exact div_nonneg hg.nonneg_a₂ hq0.le))).1
    have hc₀t : c₀ * |t| ^ μ_ar ≤ c₀ * r₀ ^ μ_ar := by gcongr
    linarith

private lemma exists_weak_subseq_hilbert {u : ℕ → H} {R : ℝ} (hR : 0 ≤ R) (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ u_star : H, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ v : H, Tendsto (fun k ↦ inner ℝ (u (σ k)) v) atTop (𝓝 (inner ℝ u_star v)) := by
  have hdiag : ∀ m : ℕ, ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : ℝ,
        Tendsto (fun k ↦ inner ℝ (u (φ (ψ k))) (u m)) atTop (𝓝 L) := fun m φ _ ↦ by
    obtain ⟨L, _, ψ, hψ, hlim⟩ :=
      (isCompact_Icc (a := -(R * ‖u m‖)) (b := R * ‖u m‖)).tendsto_subseq
        fun k ↦ abs_le.mp ((abs_real_inner_le_norm (u (φ k)) (u m)).trans
          (mul_le_mul_of_nonneg_right (hu (φ k)) (norm_nonneg _)))
    exact ⟨ψ, hψ, L, hlim⟩
  choose step hstep_mono hstep_lim using hdiag
  let chain : ℕ → { f : ℕ → ℕ // StrictMono f } :=
    Nat.rec ⟨id, strictMono_id⟩ fun m ih ↦
      ⟨ih.val ∘ step m ih.val ih.property, ih.property.comp (hstep_mono m ih.val ih.property)⟩
  have hchain_le : ∀ {m b : ℕ}, m ≤ b → ∀ x : ℕ, (chain m).val x ≤ (chain b).val x :=
    fun hmb x ↦ by
      induction hmb with
      | refl => exact le_rfl
      | @step b _ ih =>
        exact ih.trans ((chain b).property.monotone
          ((hstep_mono b (chain b).val (chain b).property).id_le x))
  have hchain_sub : ∀ {m b : ℕ}, m ≤ b → ∀ a : ℕ,
      ∃ j : ℕ, a ≤ j ∧ (chain b).val a = (chain m).val j := fun hmb ↦ by
    induction hmb with
    | refl => intro a; exact ⟨a, le_rfl, rfl⟩
    | @step b _ ih =>
      intro a
      obtain ⟨j, hj, heq⟩ := ih (step b (chain b).val (chain b).property a)
      exact ⟨j, ((hstep_mono b (chain b).val (chain b).property).id_le a).trans hj, heq⟩
  let σ : ℕ → ℕ := fun k ↦ (chain k).val k
  have hσ_mono : StrictMono σ := fun a b hab ↦
    (hchain_le hab.le a).trans_lt ((chain b).property hab)
  have hlim_gen : ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k ↦ inner ℝ (u (σ k)) (u m)) atTop (𝓝 L) := by
    intro m; obtain ⟨L, hL⟩ := hstep_lim m (chain m).val (chain m).property; refine ⟨L, ?_⟩
    rw [tendsto_atTop'] at hL ⊢; intro s hs; obtain ⟨N, hN⟩ := hL s hs
    refine ⟨max (m + 1) N, fun k hk ↦ ?_⟩
    obtain ⟨j, hkj, heq⟩ := hchain_sub ((le_max_left (m + 1) N).trans hk) k
    have heq' : σ k = (chain m).val (step m (chain m).val (chain m).property j) := heq
    rw [heq']; exact hN j (((le_max_right (m + 1) N).trans hk).trans hkj)
  let K₀ : Submodule ℝ H := Submodule.span ℝ (Set.range u)
  let K : Submodule ℝ H := K₀.topologicalClosure
  have hK_complete : CompleteSpace K := (Submodule.isClosed_topologicalClosure K₀).completeSpace_coe
  have hcauchy_K₀ : ∀ w ∈ K₀, CauchySeq (fun k ↦ inner ℝ (u (σ k)) w) := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨m, rfl⟩ := hx; obtain ⟨L, hL⟩ := hlim_gen m; exact hL.cauchySeq
    | zero => simp only [inner_zero_right]; exact cauchySeq_const 0
    | add _ _ _ _ ihx ihy => simp only [inner_add_right]; exact ihx.add ihy
    | smul _ _ _ ihx =>
      simp only [inner_smul_right]; exact (tendsto_const_nhds.mul ihx.tendsto_limUnder).cauchySeq
  have hcauchy_K : ∀ w ∈ K, CauchySeq (fun k ↦ inner ℝ (u (σ k)) w) := fun w hw ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨w₀, hw₀, hdist⟩ := Metric.mem_closure_iff.mp (hw : w ∈ closure (K₀ : Set H))
      (ε / (3 * (R + 1))) (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcauchy_K₀ w₀ hw₀) (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl ↦ ?_⟩; simp only [Real.dist_eq] at hN ⊢
    have hdiff : ∀ j : ℕ, |inner ℝ (u (σ j)) w - inner ℝ (u (σ j)) w₀| < ε / 3 := fun j ↦ by
      rw [← inner_sub_right]
      calc |inner ℝ (u (σ j)) (w - w₀)| ≤ ‖u (σ j)‖ * ‖w - w₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (R + 1) * dist w w₀ := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by linarith [hu (σ j)]) (norm_nonneg (w - w₀))
        _ < (R + 1) * (ε / (3 * (R + 1))) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε / 3 := by field_simp [(by positivity : R + 1 ≠ 0)]
    have hdiff_l : |inner ℝ (u (σ l)) w₀ - inner ℝ (u (σ l)) w| < ε / 3 := by
      rw [abs_sub_comm]; exact hdiff l
    have htri : |inner ℝ (u (σ k)) w - inner ℝ (u (σ l)) w| ≤
        |inner ℝ (u (σ k)) w - inner ℝ (u (σ k)) w₀| +
          |inner ℝ (u (σ k)) w₀ - inner ℝ (u (σ l)) w₀| +
          |inner ℝ (u (σ l)) w₀ - inner ℝ (u (σ l)) w| := by
      calc |inner ℝ (u (σ k)) w - inner ℝ (u (σ l)) w| =
            |(inner ℝ (u (σ k)) w - inner ℝ (u (σ k)) w₀) +
              ((inner ℝ (u (σ k)) w₀ - inner ℝ (u (σ l)) w₀) +
                (inner ℝ (u (σ l)) w₀ - inner ℝ (u (σ l)) w))| := by ring_nf
        _ ≤ |inner ℝ (u (σ k)) w - inner ℝ (u (σ k)) w₀| +
              |(inner ℝ (u (σ k)) w₀ - inner ℝ (u (σ l)) w₀) +
                (inner ℝ (u (σ l)) w₀ - inner ℝ (u (σ l)) w)| := abs_add_le _ _
        _ ≤ |inner ℝ (u (σ k)) w - inner ℝ (u (σ k)) w₀| +
              (|inner ℝ (u (σ k)) w₀ - inner ℝ (u (σ l)) w₀| +
                |inner ℝ (u (σ l)) w₀ - inner ℝ (u (σ l)) w|) := by gcongr; exact abs_add_le _ _
        _ = _ := by ring
    linarith [htri, hdiff k, hN k hk l hl, hdiff_l]
  let Λ : H →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun v ↦ limUnder atTop (fun k ↦ inner ℝ (u (σ k)) (K.starProjection v))
      map_add' := fun v₁ v₂ ↦ by
        have h3 := (hcauchy_K _ (K.starProjection_apply_mem (v₁ + v₂))).tendsto_limUnder
        have heq : ∀ k : ℕ, inner ℝ (u (σ k)) (K.starProjection (v₁ + v₂)) =
            inner ℝ (u (σ k)) (K.starProjection v₁) +
              inner ℝ (u (σ k)) (K.starProjection v₂) := fun k ↦ by
          rw [map_add, inner_add_right]
        have h3' := h3.congr' (Eventually.of_forall heq)
        exact tendsto_nhds_unique h3'
          (((hcauchy_K _ (K.starProjection_apply_mem v₁)).tendsto_limUnder).add
            ((hcauchy_K _ (K.starProjection_apply_mem v₂)).tendsto_limUnder))
      map_smul' := fun c v ↦ by
        have h2 := (hcauchy_K _ (K.starProjection_apply_mem (c • v))).tendsto_limUnder
        have heq : ∀ k : ℕ, inner ℝ (u (σ k)) (K.starProjection (c • v)) =
            c * inner ℝ (u (σ k)) (K.starProjection v) := fun k ↦ by
          rw [map_smul, inner_smul_right]
        have h2' := h2.congr' (Eventually.of_forall heq)
        simpa [RingHom.id_apply, smul_eq_mul] using tendsto_nhds_unique h2'
          (tendsto_const_nhds.mul ((hcauchy_K _ (K.starProjection_apply_mem v)).tendsto_limUnder)) }
    R fun v ↦ by
      rw [Real.norm_eq_abs]
      refine le_of_tendsto (continuous_abs.tendsto _ |>.comp
        (hcauchy_K _ (K.starProjection_apply_mem v)).tendsto_limUnder)
        (Eventually.of_forall fun k ↦ (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hu _) (K.norm_starProjection_apply_le v) (norm_nonneg _) hR))
  let u_star : H := (InnerProductSpace.toDual ℝ H).symm Λ
  refine ⟨u_star, σ, hσ_mono, fun v ↦ ?_⟩
  have hinner_eq : ∀ k : ℕ, inner ℝ (u (σ k)) v =
      inner ℝ (u (σ k)) (K.starProjection v) := fun k ↦ by
    have horth := K.starProjection_inner_eq_zero v (u (σ k))
      (subset_closure (Submodule.subset_span (mem_range_self (σ k))))
    rw [inner_sub_left, sub_eq_zero] at horth
    exact (real_inner_comm v _).trans
      (horth.trans (real_inner_comm (K.starProjection v) (u (σ k))).symm)
  simp_rw [hinner_eq]
  have hriesz : inner ℝ u_star v = Λ v := by
    dsimp only [u_star]; simp
  rw [hriesz]; exact (hcauchy_K _ (K.starProjection_apply_mem v)).tendsto_limUnder

/-- **Ambrosetti--Rabinowitz mountain pass theorem for Nemytskii potentials.**
On any real Hilbert space `H` equipped with a compact bounded linear map
`ι : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)` (`2 < q`, `volume Ω < ⊤`,
`∃ φ₀, 0 < eLpNorm (ι φ₀) (ENNReal.ofReal q) (volume.restrict Ω)`), if `g` is a Carathéodory
Nemytskii nonlinearity that is superlinear at zero (`|g(x, t)| = o(|t|)` as `t → 0`) and
satisfies the Ambrosetti--Rabinowitz condition (`0 < μ G(x, t) ≤ t g(x, t)` for `|t| ≥ r₀` with
`μ > 2`), then the energy functional
`Φ(u) = (1 / 2) ‖u‖^2 - ∫ x in Ω, nemytskiiPrimitive g x ((ι u) x)` admits a nontrivial critical
point `u_* ≠ 0` satisfying `⟪u_*, v⟫_ℝ = ∫ x in Ω, g x ((ι u_*) x) * (ι v) x` for all `v : H`. -/
theorem exists_nontrivial_critical_of_ambrosettiRabinowitz
    {Ω : Set E} {q a₁ a₂ : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)]
    (hq2 : 2 < q) (hΩ_fin : volume Ω < ⊤)
    (ι : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (hι : IsCompactOperator ι)
    (hι_nontriv : ∃ φ₀ : H, 0 < eLpNorm (ι φ₀) (ENNReal.ofReal q) (volume.restrict Ω))
    {g : E → ℝ → ℝ} (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂)
    (hzero : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t : ℝ, |t| ≤ δ → |g x t| ≤ ε * |t|)
    (har : ∃ μ > 2, ∃ r₀ > 0, ∀ x ∈ Ω, ∀ t : ℝ, r₀ ≤ |t| →
      0 < μ * nemytskiiPrimitive g x t ∧ μ * nemytskiiPrimitive g x t ≤ t * g x t) :
    ∃ u_star : H, u_star ≠ 0 ∧
      ∀ v : H, inner ℝ u_star v = ∫ x in Ω, g x ((ι u_star) x) * (ι v) x := by
  let μ := volume.restrict Ω
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ_fin⟩
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  let q' := q / (q - 1); have hq'0 : 0 < q' := div_pos hq0 hq1
  let Φ : H → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2 - nemytskiiPotential g ι u
  have hΦ_contDiff : ContDiff ℝ 1 Φ :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).sub (contDiff_nemytskiiPotential hg hΩ_fin ι)
  have hfderiv_Φ : ∀ u v : H, fderiv ℝ Φ u v =
      inner ℝ u v - ∫ x in Ω, g x ((ι u) x) * (ι v) x := fun u v ↦ by
    have hquad : HasFDerivAt (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
        ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (u, u) ∘SL
          (ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H))) u := by
      simpa only [id_eq, real_inner_self_eq_norm_sq] using
        ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).const_mul (1 / 2)
    have hd_all : HasFDerivAt Φ
        (((1 / 2 : ℝ) • (fderivInnerCLM ℝ (u, u) ∘SL
            (ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H))) -
          nemytskiiPotentialDeriv g hg hΩ_fin ι u) u :=
      hquad.sub (hasFDerivAt_nemytskiiPotential hg hΩ_fin ι u)
    rw [hd_all.fderiv, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      real_inner_comm v u, nemytskiiPotentialDeriv_apply]; ring
  have hΦ_zero : Φ 0 = 0 := by
    dsimp only [Φ]
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, neg_eq_zero,
      nemytskiiPotential_def, map_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal q) μ] with x hx
    rw [hx, Pi.zero_apply, nemytskiiPrimitive_zero]
  -- Step 1: Sphere barrier around 0
  let C_emb := (volume.real Ω) ^ (1 - 2 / q) * ‖ι‖ ^ 2
  have hC_emb_nn : 0 ≤ C_emb := mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (sq_nonneg _)
  let ε₀ := 1 / (2 * (C_emb + 1))
  have hε₀_pos : 0 < ε₀ := div_pos zero_lt_one (by positivity)
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hzero ε₀ hε₀_pos
  let C_δ := a₁ / δ ^ (q - 1) + a₂ / q
  have hCδ_nn : 0 ≤ C_δ := add_nonneg (div_nonneg hg.nonneg_a₁ (Real.rpow_nonneg hδ_pos.le _))
    (div_nonneg hg.nonneg_a₂ hq0.le)
  have hG_small_large : ∀ x ∈ Ω, ∀ t : ℝ,
      |nemytskiiPrimitive g x t| ≤ (ε₀ / 2) * |t| ^ 2 + C_δ * |t| ^ q := fun x hx t ↦ by
    by_cases htd : |t| ≤ δ
    · have hquad : |nemytskiiPrimitive g x t| ≤ (ε₀ / 2) * |t| ^ 2 := by
        rw [nemytskiiPrimitive_def]
        rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0] at htd ⊢
          have hid : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
              (fun r _ ↦ by
                convert ((hasDerivAt_id r).pow 2).const_mul (1 / 2 : ℝ) using 1; norm_num; ring)
              (continuous_id.intervalIntegrable 0 t)).trans (by simp; ring)
          calc |∫ s in (0 : ℝ)..t, g x s| ≤ ∫ s in (0 : ℝ)..t, |g x s| :=
                intervalIntegral.abs_integral_le_integral_abs ht0
            _ ≤ ∫ s in (0 : ℝ)..t, ε₀ * s :=
                intervalIntegral.integral_mono_on ht0
                  ((hg.continuous_right x hx).abs.intervalIntegrable _ _)
                  ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun s hs ↦ by
                    simpa [abs_of_nonneg hs.1] using hδ_bound x hx s
                      (by rw [abs_of_nonneg hs.1]; exact hs.2.trans htd)
            _ = (ε₀ / 2) * t ^ 2 := by
                rw [intervalIntegral.integral_const_mul, hid]; ring
        · rw [abs_of_nonpos ht0] at htd ⊢
          rw [intervalIntegral.integral_symm, abs_neg]
          have hid : ∫ s in t..0, s = -(t ^ 2 / 2) :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := 0)
              (fun r _ ↦ by
                convert ((hasDerivAt_id r).pow 2).const_mul (1 / 2 : ℝ) using 1; norm_num; ring)
              (continuous_id.intervalIntegrable t 0)).trans (by simp; ring)
          calc |∫ s in t..0, g x s| ≤ ∫ s in t..0, |g x s| :=
                intervalIntegral.abs_integral_le_integral_abs ht0
            _ ≤ ∫ s in t..0, ε₀ * (-s) :=
                intervalIntegral.integral_mono_on ht0
                  ((hg.continuous_right x hx).abs.intervalIntegrable _ _)
                  ((continuous_const.mul continuous_neg).intervalIntegrable _ _) fun s hs ↦ by
                    simpa [abs_of_nonpos hs.2] using hδ_bound x hx s
                      (by rw [abs_of_nonpos hs.2]; linarith [hs.1])
            _ = (ε₀ / 2) * (-t) ^ 2 := by
                rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hid]; ring
      linarith [mul_nonneg hCδ_nn (Real.rpow_nonneg (abs_nonneg t) q)]
    · push Not at htd
      have hpow_ge : 1 ≤ (|t| / δ) ^ (q - 1) :=
        Real.one_le_rpow ((one_le_div hδ_pos).mpr htd.le) hq1.le
      have hlin_q : a₁ * |t| ≤ (a₁ / δ ^ (q - 1)) * |t| ^ q := by
        calc a₁ * |t| = (a₁ * |t|) * 1 := (mul_one _).symm
          _ ≤ (a₁ * |t|) * (|t| / δ) ^ (q - 1) :=
            mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg hg.nonneg_a₁ (abs_nonneg t))
          _ = (a₁ / δ ^ (q - 1)) * (|t| ^ (1 : ℝ) * |t| ^ (q - 1)) := by
            rw [Real.div_rpow (abs_nonneg t) hδ_pos.le, Real.rpow_one]; ring
          _ = (a₁ / δ ^ (q - 1)) * |t| ^ q := by
            rw [← Real.rpow_add (hδ_pos.trans htd), add_sub_cancel]
      have hbig : |nemytskiiPrimitive g x t| ≤ C_δ * |t| ^ q :=
        (abs_nemytskiiPrimitive_le hg hx t).trans (by dsimp only [C_δ]; linarith)
      have hsq_nn : 0 ≤ (ε₀ / 2) * |t| ^ 2 := mul_nonneg (half_pos hε₀_pos).le (sq_nonneg _)
      linarith
  have hΨ_barrier : ∀ u : H,
      nemytskiiPotential g ι u ≤ (1 / 4) * ‖u‖ ^ 2 + C_δ * ‖ι‖ ^ q * ‖u‖ ^ q := fun u ↦ by
    have hint2 : Integrable (fun x ↦ |(ι u) x| ^ 2) μ := by
      simpa only [ENNReal.toReal_ofReal zero_le_two, Real.norm_eq_abs, Real.rpow_two] using
        ((Lp.memLp (ι u)).mono_exponent (ENNReal.ofReal_le_ofReal hq2.le)).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr zero_lt_two).ne' ENNReal.ofReal_ne_top
    have hintq : Integrable (fun x ↦ |(ι u) x| ^ q) μ := by
      simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using
        (Lp.memLp (ι u)).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    have hpot_le : nemytskiiPotential g ι u ≤
        (ε₀ / 2) * (∫ x, |(ι u) x| ^ 2 ∂μ) + C_δ * (∫ x, |(ι u) x| ^ q ∂μ) := by
      rw [nemytskiiPotential_def, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint2.const_mul _) (hintq.const_mul _)]
      refine integral_mono_ae (integrable_nemytskiiPrimitive hg hΩ_fin (ι u))
        ((hint2.const_mul _).add (hintq.const_mul _)) ?_
      filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
      exact (le_abs_self _).trans (hG_small_large x hx ((ι u) x))
    have hL2_le : ∫ x, |(ι u) x| ^ 2 ∂μ ≤ C_emb * ‖u‖ ^ 2 := by
      have hexp_nn : 0 ≤ 1 / 2 - 1 / q :=
        sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two hq2.le)
      have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hq2.le)
        (Lp.aestronglyMeasurable (ι u))
      simp only [ENNReal.toReal_ofReal zero_le_two, ENNReal.toReal_ofReal hq0.le,
        Measure.restrict_apply_univ] at hh
      have hh_tr := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top (ι u))
        (ENNReal.rpow_ne_top_of_nonneg hexp_nn hΩ_fin.ne)) hh
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_def] at hh_tr
      have hsq : ∫ x, |(ι u) x| ^ 2 ∂μ =
          (ENNReal.toReal (eLpNorm (ι u) (ENNReal.ofReal 2) μ)) ^ (2 : ℝ) := by
        rw [eLpNorm_ofReal_toReal_eq (μ := μ) zero_lt_two
            ((Lp.memLp (ι u)).mono_exponent (ENNReal.ofReal_le_ofReal hq2.le)),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          one_div_mul_cancel two_ne_zero, Real.rpow_one]
        simp only [Real.norm_eq_abs, Real.rpow_two]
      rw [hsq, Real.rpow_two]
      calc (ENNReal.toReal (eLpNorm (ι u) (ENNReal.ofReal 2) μ)) ^ 2 ≤
            (‖ι u‖ * (volume.real Ω) ^ (1 / 2 - 1 / q)) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hh_tr 2
        _ = (volume.real Ω) ^ (1 - 2 / q) * ‖ι u‖ ^ 2 := by
          rw [mul_pow, mul_comm (‖ι u‖ ^ 2), ← Real.rpow_natCast ((volume.real Ω) ^ _)]
          push_cast; rw [← Real.rpow_mul (by positivity : 0 ≤ volume.real Ω)]; congr 2; ring
        _ ≤ C_emb * ‖u‖ ^ 2 := by
          dsimp only [C_emb]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (norm_nonneg _) (ι.le_opNorm u) 2).trans_eq (mul_pow ‖ι‖ ‖u‖ 2))
            (Real.rpow_nonneg (by positivity : 0 ≤ volume.real Ω) _)
    have hLq_le : ∫ x, |(ι u) x| ^ q ∂μ ≤ ‖ι‖ ^ q * ‖u‖ ^ q := by
      have h1 : ∫ x, |(ι u) x| ^ q ∂μ = ‖ι u‖ ^ q := by
        rw [Lp.norm_def, eLpNorm_ofReal_toReal_eq (μ := μ) hq0 (Lp.memLp (ι u)),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_cancel hq0.ne',
          Real.rpow_one]; simp only [Real.norm_eq_abs]
      rw [h1, ← Real.mul_rpow (norm_nonneg ι) (norm_nonneg u)]
      exact Real.rpow_le_rpow (norm_nonneg _) (ι.le_opNorm u) hq0.le
    have hε₀_le : (ε₀ / 2) * C_emb ≤ 1 / 4 := by
      dsimp only [ε₀]
      rw [div_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc nemytskiiPotential g ι u ≤
          (ε₀ / 2) * (∫ x, |(ι u) x| ^ 2 ∂μ) + C_δ * (∫ x, |(ι u) x| ^ q ∂μ) := hpot_le
      _ ≤ (ε₀ / 2) * (C_emb * ‖u‖ ^ 2) + C_δ * (‖ι‖ ^ q * ‖u‖ ^ q) :=
          add_le_add (mul_le_mul_of_nonneg_left hL2_le (half_pos hε₀_pos).le)
            (mul_le_mul_of_nonneg_left hLq_le hCδ_nn)
      _ = ((ε₀ / 2) * C_emb) * ‖u‖ ^ 2 + C_δ * (‖ι‖ ^ q * ‖u‖ ^ q) := by ring
      _ ≤ (1 / 4) * ‖u‖ ^ 2 + C_δ * ‖ι‖ ^ q * ‖u‖ ^ q := by
          rw [mul_assoc C_δ]
          exact add_le_add (mul_le_mul_of_nonneg_right hε₀_le (sq_nonneg ‖u‖)) le_rfl
  let K_r := C_δ * ‖ι‖ ^ q + 1
  have hKr_pos : 0 < K_r := by
    have : 0 ≤ C_δ * ‖ι‖ ^ q := mul_nonneg hCδ_nn (Real.rpow_nonneg (norm_nonneg _) q); linarith
  let r := min 1 ((1 / (8 * K_r)) ^ (1 / (q - 2)))
  have hr_pos : 0 < r :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos zero_lt_one (by positivity)) _)
  let α := (1 / 8) * r ^ 2
  have hα_pos : 0 < α := by positivity
  have hsphere : ∀ u : H, ‖u‖ = r → α ≤ Φ u := fun u hur ↦ by
    have hpow_q : r ^ q = r ^ 2 * r ^ (q - 2) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; congr 1; push_cast; ring
    have hr_q2 : r ^ (q - 2) ≤ 1 / (8 * K_r) :=
      (Real.rpow_le_rpow hr_pos.le (min_le_right _ _) (by linarith)).trans_eq
        (by rw [← Real.rpow_mul (by positivity),
              one_div_mul_cancel (by linarith : q - 2 ≠ 0), Real.rpow_one])
    have hterm_q : C_δ * ‖ι‖ ^ q * r ^ q ≤ (1 / 8) * r ^ 2 := by
      rw [hpow_q]
      have h1 : C_δ * ‖ι‖ ^ q * (r ^ 2 * r ^ (q - 2)) ≤ K_r * (r ^ 2 * (1 / (8 * K_r))) :=
        mul_le_mul (by dsimp only [K_r]; linarith)
          (mul_le_mul_of_nonneg_left hr_q2 (sq_nonneg r)) (by positivity) hKr_pos.le
      calc C_δ * ‖ι‖ ^ q * (r ^ 2 * r ^ (q - 2)) ≤ K_r * (r ^ 2 * (1 / (8 * K_r))) := h1
        _ = (1 / 8) * r ^ 2 := by field_simp [hKr_pos.ne']
    have hb := hΨ_barrier u
    dsimp only [Φ, α]; rw [hur] at hb ⊢; linarith
  -- Step 2: Negative energy along ray `t • φ₀`
  obtain ⟨μ_ar, hμ2, r₀, hr₀, har_spec⟩ := har
  obtain ⟨φ₀, hφ₀_pos⟩ := hι_nontriv
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℝ (ENNReal.ofReal q) μ), eLpNorm_zero]
      at hφ₀_pos
    exact lt_irrefl 0 hφ₀_pos
  have hφ₀_norm_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ₀_ne
  let M_r := a₁ * r₀ + (a₂ / q) * r₀ ^ q
  have hMr_nn : 0 ≤ M_r := add_nonneg (mul_nonneg hg.nonneg_a₁ hr₀.le)
    (mul_nonneg (div_nonneg hg.nonneg_a₂ hq0.le) (Real.rpow_nonneg hr₀.le q))
  let S : Set E := {x | (ι φ₀) x ≠ 0}
  have hS_pos : 0 < μ S := by
    by_contra! hS0
    have hae0 : (ι φ₀) =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]; exact nonpos_iff_eq_zero.mp hS0
    rw [eLpNorm_congr_ae hae0, eLpNorm_zero] at hφ₀_pos; exact lt_irrefl 0 hφ₀_pos
  let f_n : ℕ → E → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal ((nemytskiiPrimitive g x (((n + 1 : ℕ) : ℝ) * (ι φ₀) x) + 2 * M_r) /
      ((n + 1 : ℕ) : ℝ) ^ 2)
  have hf_meas : ∀ n : ℕ, AEMeasurable (f_n n) μ := fun n ↦ by
    dsimp only [f_n]; simp_rw [div_eq_mul_inv]
    exact (((aestronglyMeasurable_nemytskiiPrimitive hg
      ((Lp.aestronglyMeasurable (ι φ₀)).const_mul ((n + 1 : ℕ) : ℝ))).add
      aestronglyMeasurable_const).mul_const _).aemeasurable.ennreal_ofReal
  have hliminf_top : ∀ᵐ x ∂(μ.restrict S), liminf (fun n ↦ f_n n x) atTop = ⊤ := by
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem hg.measurableSet),
      ae_restrict_mem₀ (Lp.aestronglyMeasurable (ι φ₀)).nullMeasurableSet_support] with x hx hxS
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := ar_primitive_lower_bound hg (by linarith) hr₀ har_spec hx
    have htend_top : Tendsto (fun n : ℕ ↦
        (nemytskiiPrimitive g x (((n + 1 : ℕ) : ℝ) * (ι φ₀) x) + 2 * M_r) /
          ((n + 1 : ℕ) : ℝ) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono (fun n : ℕ ↦ ?_)
        (Tendsto.const_mul_atTop (mul_pos hc₀_pos (Real.rpow_pos_of_pos (abs_pos.mpr hxS) μ_ar))
          ((tendsto_rpow_atTop (by linarith : 0 < μ_ar - 2)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : c₀ * (((n + 1 : ℕ) : ℝ) * |(ι φ₀) x|) ^ μ_ar ≤
          nemytskiiPrimitive g x (((n + 1 : ℕ) : ℝ) * (ι φ₀) x) + 2 * M_r := by
        have := hc₀ (((n + 1 : ℕ) : ℝ) * (ι φ₀) x)
        rw [abs_mul, abs_of_pos hn_pos] at this; linarith
      have h2 : (c₀ * |(ι φ₀) x| ^ μ_ar) * ((n + 1 : ℕ) : ℝ) ^ (μ_ar - 2) =
          (c₀ * (((n + 1 : ℕ) : ℝ) * |(ι φ₀) x|) ^ μ_ar) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Real.mul_rpow hn_pos.le (abs_nonneg _), Real.rpow_sub hn_pos, Real.rpow_two]
        ring
      exact h2.trans_le (div_le_div_of_nonneg_right h1 (by positivity))
    refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (htend_top.eventually_gt_atTop (c.toReal + 1))
    have hc_lt : c < ENNReal.ofReal (c.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hc.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (lt_add_one _)
    have hle_lim : ENNReal.ofReal (c.toReal + 1) ≤ liminf (fun n ↦ f_n n x) atTop :=
      le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨n₀, fun n hn ↦
        ENNReal.ofReal_le_ofReal (hn₀ n hn).le⟩)
    exact lt_of_lt_of_le hc_lt hle_lim
  have hfatou := lintegral_liminf_le' (μ := μ.restrict S) (u := (atTop : Filter ℕ)) (f := f_n)
    (fun n ↦ (hf_meas n).restrict)
  rw [lintegral_congr_ae hliminf_top, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.top_mul hS_pos.ne'] at hfatou
  have hliminf_int_top : liminf (fun n ↦ ∫⁻ x, f_n n x ∂μ) atTop = ⊤ :=
    top_unique (hfatou.trans (liminf_le_liminf (Eventually.of_forall fun n ↦
      lintegral_mono' Measure.restrict_le_self le_rfl)))
  have hpot_div_top : Tendsto (fun n : ℕ ↦
      (nemytskiiPotential g ι (((n + 1 : ℕ) : ℝ) • φ₀) + 2 * M_r * volume.real Ω) /
        ((n + 1 : ℕ) : ℝ) ^ 2) atTop atTop := by
    have heq_lint : ∀ n : ℕ, ∫⁻ x, f_n n x ∂μ =
        ENNReal.ofReal ((nemytskiiPotential g ι (((n + 1 : ℕ) : ℝ) • φ₀) +
          2 * M_r * volume.real Ω) / ((n + 1 : ℕ) : ℝ) ^ 2) := fun n ↦ by
      have hae_smul : (fun x ↦ nemytskiiPrimitive g x (((n + 1 : ℕ) : ℝ) * (ι φ₀) x)) =ᵐ[μ]
          fun x ↦ nemytskiiPrimitive g x ((ι (((n + 1 : ℕ) : ℝ) • φ₀)) x) := by
        rw [map_smul]; filter_upwards [Lp.coeFn_smul ((n + 1 : ℕ) : ℝ) (ι φ₀)] with x hx
        dsimp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]
      have hae_nonneg : ∀ᵐ x ∂μ,
          0 ≤ (nemytskiiPrimitive g x ((ι (((n + 1 : ℕ) : ℝ) • φ₀)) x) + 2 * M_r) /
            ((n + 1 : ℕ) : ℝ) ^ 2 := by
        filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
        obtain ⟨c₀, hc₀_pos, hc₀⟩ := ar_primitive_lower_bound hg (by linarith) hr₀ har_spec hx
        have := hc₀ ((ι (((n + 1 : ℕ) : ℝ) • φ₀)) x)
        have h2 : 0 ≤ c₀ * |(ι (((n + 1 : ℕ) : ℝ) • φ₀)) x| ^ μ_ar := by positivity
        exact div_nonneg (by linarith) (by positivity)
      have hint_fn : Integrable (fun x ↦
          (nemytskiiPrimitive g x ((ι (((n + 1 : ℕ) : ℝ) • φ₀)) x) + 2 * M_r) /
            ((n + 1 : ℕ) : ℝ) ^ 2) μ :=
        ((integrable_nemytskiiPrimitive hg hΩ_fin (ι (((n + 1 : ℕ) : ℝ) • φ₀))).add
          (integrable_const _)).div_const _
      have hrew : ∫⁻ x, f_n n x ∂μ = ∫⁻ x, ENNReal.ofReal
          ((nemytskiiPrimitive g x ((ι (((n + 1 : ℕ) : ℝ) • φ₀)) x) + 2 * M_r) /
            ((n + 1 : ℕ) : ℝ) ^ 2) ∂μ :=
        lintegral_congr_ae (hae_smul.mono fun x hx ↦ by dsimp only at hx; dsimp only [f_n]; rw [hx])
      rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hint_fn hae_nonneg]
      congr 1
      rw [integral_div, integral_add
        (integrable_nemytskiiPrimitive hg hΩ_fin (ι (((n + 1 : ℕ) : ℝ) • φ₀)))
        (integrable_const _), integral_const]
      simp only [Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul,
        nemytskiiPotential_def]; ring
    simp_rw [heq_lint] at hliminf_int_top
    rw [tendsto_atTop]; intro B
    have hB_lt : ENNReal.ofReal (max B 0) < liminf (fun n ↦
        ENNReal.ofReal ((nemytskiiPotential g ι (((n + 1 : ℕ) : ℝ) • φ₀) +
          2 * M_r * volume.real Ω) / ((n + 1 : ℕ) : ℝ) ^ 2)) atTop := by
      rw [hliminf_int_top]; exact ENNReal.ofReal_lt_top
    filter_upwards [eventually_lt_of_lt_liminf hB_lt] with n hn
    by_contra! hle
    have hle_max : (nemytskiiPotential g ι (((n + 1 : ℕ) : ℝ) • φ₀) +
        2 * M_r * volume.real Ω) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ max B 0 := by
      linarith [le_max_left B 0]
    exact (not_le_of_gt hn) (ENNReal.ofReal_le_ofReal hle_max)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpot_div_top.eventually_gt_atTop
    ((1 / 2) * ‖φ₀‖ ^ 2 + 2 * M_r * volume.real Ω + 1))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (r / ‖φ₀‖)
  let N := max N₁ N₂; let u₁ : H := ((N + 1 : ℕ) : ℝ) • φ₀
  have hu₁_norm : r < ‖u₁‖ := by
    dsimp only [u₁]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hN2' : r / ‖φ₀‖ < ((N + 1 : ℕ) : ℝ) :=
      hN₂.trans (by exact_mod_cast Nat.lt_succ_of_le (le_max_right N₁ N₂))
    calc r = (r / ‖φ₀‖) * ‖φ₀‖ := by field_simp [hφ₀_norm_pos.ne']
      _ < ((N + 1 : ℕ) : ℝ) * ‖φ₀‖ := mul_lt_mul_of_pos_right hN2' hφ₀_norm_pos
  have hu₁_neg : Φ u₁ < 0 := by
    have hN1' := hN₁ N (le_max_left N₁ N₂)
    have hn1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hn_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hn1
    have hden_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hbound1 : ((1 / 2) * ‖φ₀‖ ^ 2 + 2 * M_r * volume.real Ω + 1) * ((N + 1 : ℕ) : ℝ) ^ 2 <
        nemytskiiPotential g ι u₁ + 2 * M_r * volume.real Ω := (lt_div_iff₀ hden_pos).mp hN1'
    have hbound2 : 2 * M_r * volume.real Ω ≤ (2 * M_r * volume.real Ω) * ((N + 1 : ℕ) : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hn_ge1
    have hcomm : (1 / 2 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2 * ‖φ₀‖ ^ 2) =
        ((1 / 2) * ‖φ₀‖ ^ 2) * ((N + 1 : ℕ) : ℝ) ^ 2 := by ring
    dsimp only [Φ, u₁]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    linarith
  -- Step 3: Global Palais--Smale condition for Φ
  have hPS : TauCeti.IsPalaisSmale Φ := fun c ↦ by
    rw [TauCeti.isPalaisSmaleAt_iff]; intro u hu_ps
    let C_AR := μ_ar * M_r + r₀ * (a₁ + a₂ * r₀ ^ (q - 1))
    have hCAR_nn : 0 ≤ C_AR := add_nonneg (mul_nonneg (by linarith) hMr_nn)
      (mul_nonneg hr₀.le
        (add_nonneg hg.nonneg_a₁ (mul_nonneg hg.nonneg_a₂ (Real.rpow_nonneg hr₀.le _))))
    have har_pt : ∀ x ∈ Ω, ∀ t : ℝ,
        μ_ar * nemytskiiPrimitive g x t - t * g x t ≤ C_AR := fun x hx t ↦ by
      by_cases hwt : r₀ ≤ |t|
      · linarith [(har_spec x hx t hwt).2]
      · push Not at hwt
        have hG : |nemytskiiPrimitive g x t| ≤ M_r :=
          (abs_nemytskiiPrimitive_le hg hx t).trans (by
            change a₁ * |t| + a₂ / q * |t| ^ q ≤ a₁ * r₀ + a₂ / q * r₀ ^ q
            gcongr
            · exact hg.nonneg_a₁
            · exact div_nonneg hg.nonneg_a₂ hq0.le)
        have hg_t : |g x t| ≤ a₁ + a₂ * r₀ ^ (q - 1) :=
          (hg.growth x hx t).trans (by gcongr; exact hg.nonneg_a₂)
        have h1 : μ_ar * nemytskiiPrimitive g x t ≤ μ_ar * M_r :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hG) (by linarith)
        have h2 : |t * g x t| ≤ r₀ * (a₁ + a₂ * r₀ ^ (q - 1)) := by
          rw [abs_mul]; exact mul_le_mul hwt.le hg_t (abs_nonneg _) hr₀.le
        linarith [(abs_le.mp h2).1]
    have hquad_bdd : ∀ n : ℕ, (μ_ar / 2 - 1) * ‖u n‖ ^ 2 ≤
        μ_ar * Φ (u n) + ‖fderiv ℝ Φ (u n)‖ * ‖u n‖ + C_AR * volume.real Ω := fun n ↦ by
      have hpot_ar : μ_ar * nemytskiiPotential g ι (u n) -
          ∫ x in Ω, g x ((ι (u n)) x) * (ι (u n)) x ≤ C_AR * volume.real Ω := by
        rw [nemytskiiPotential_def, ← integral_const_mul,
          ← integral_sub ((integrable_nemytskiiPrimitive hg hΩ_fin (ι (u n))).const_mul μ_ar)
            (holder_integral_nemytskii_mul hg hΩ_fin (ι (u n)) (ι (u n))).1]
        have hint_le : (∫ x in Ω, (μ_ar * nemytskiiPrimitive g x ((ι (u n)) x) -
            g x ((ι (u n)) x) * (ι (u n)) x)) ≤ ∫ _ in Ω, C_AR := by
          refine integral_mono_ae
            (((integrable_nemytskiiPrimitive hg hΩ_fin (ι (u n))).const_mul μ_ar).sub
              (holder_integral_nemytskii_mul hg hΩ_fin (ι (u n)) (ι (u n))).1)
            (integrable_const C_AR) ?_
          filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
          simpa only [mul_comm (g x _)] using har_pt x hx ((ι (u n)) x)
        calc (∫ x in Ω, (μ_ar * nemytskiiPrimitive g x ((ι (u n)) x) -
              g x ((ι (u n)) x) * (ι (u n)) x)) ≤ ∫ _ in Ω, C_AR := hint_le
          _ = C_AR * volume.real Ω := by
            rw [integral_const]
            simp only [Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]; ring
      have hdiff_id : μ_ar * Φ (u n) - fderiv ℝ Φ (u n) (u n) =
          (μ_ar / 2 - 1) * ‖u n‖ ^ 2 -
            (μ_ar * nemytskiiPotential g ι (u n) - ∫ x in Ω, g x ((ι (u n)) x) * (ι (u n)) x) := by
        dsimp only [Φ]; rw [hfderiv_Φ, real_inner_self_eq_norm_sq]; ring
      have hdf_le : -fderiv ℝ Φ (u n) (u n) ≤ ‖fderiv ℝ Φ (u n)‖ * ‖u n‖ :=
        (neg_le_abs _).trans (by rw [← Real.norm_eq_abs]; exact (fderiv ℝ Φ (u n)).le_opNorm (u n))
      linarith
    obtain ⟨N_ps, hN_ps⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hu_ps.tendsto_apply 1 zero_lt_one).and
        (Metric.tendsto_nhds.mp hu_ps.tendsto_norm_fderiv 1 zero_lt_one))
    let coeff := μ_ar / 2 - 1; have hcoeff_pos : 0 < coeff := by dsimp only [coeff]; linarith
    let B_tail := (μ_ar * (|c| + 1) + C_AR * volume.real Ω + 1) / coeff + 1
    have hu_tail_bdd : ∀ n ≥ N_ps, ‖u n‖ ≤ max 1 B_tail := fun n hn ↦ by
      by_cases h1 : ‖u n‖ ≤ 1
      · exact h1.trans (le_max_left 1 B_tail)
      · push Not at h1; obtain ⟨hv, hd⟩ := hN_ps n hn
        simp only [Function.comp_apply, Real.dist_eq, abs_lt] at hv hd
        have hΦ_le : Φ (u n) ≤ |c| + 1 := by linarith [le_abs_self c]
        have hdf_le : ‖fderiv ℝ Φ (u n)‖ ≤ 1 := by linarith [norm_nonneg (fderiv ℝ Φ (u n))]
        have hq := hquad_bdd n
        have hconst_le : μ_ar * Φ (u n) + C_AR * volume.real Ω ≤
            (μ_ar * (|c| + 1) + C_AR * volume.real Ω) * ‖u n‖ := by
          have hc0 : 0 ≤ μ_ar * (|c| + 1) + C_AR * volume.real Ω := by positivity
          have hc1 : μ_ar * Φ (u n) + C_AR * volume.real Ω ≤
              μ_ar * (|c| + 1) + C_AR * volume.real Ω :=
            add_le_add (mul_le_mul_of_nonneg_left hΦ_le (by linarith)) le_rfl
          exact hc1.trans (le_mul_of_one_le_right hc0 h1.le)
        have hder_le : ‖fderiv ℝ Φ (u n)‖ * ‖u n‖ ≤ 1 * ‖u n‖ :=
          mul_le_mul_of_nonneg_right hdf_le (norm_nonneg _)
        have hrhs : μ_ar * Φ (u n) + ‖fderiv ℝ Φ (u n)‖ * ‖u n‖ + C_AR * volume.real Ω ≤
            (μ_ar * (|c| + 1) + C_AR * volume.real Ω + 1) * ‖u n‖ := by
          linarith
        have hsq_le : ((μ_ar / 2 - 1) * ‖u n‖) * ‖u n‖ ≤
            (μ_ar * (|c| + 1) + C_AR * volume.real Ω + 1) * ‖u n‖ := by
          have hpow2 : ((μ_ar / 2 - 1) * ‖u n‖) * ‖u n‖ = (μ_ar / 2 - 1) * ‖u n‖ ^ 2 := by ring
          linarith
        have hdiv : ‖u n‖ ≤ (μ_ar * (|c| + 1) + C_AR * volume.real Ω + 1) / coeff := by
          rw [le_div_iff₀ hcoeff_pos]
          have hlin : (μ_ar / 2 - 1) * ‖u n‖ ≤ μ_ar * (|c| + 1) + C_AR * volume.real Ω + 1 :=
            le_of_mul_le_mul_right hsq_le (by linarith)
          dsimp only [coeff]; linarith
        exact (hdiv.trans (by dsimp only [B_tail]; linarith)).trans (le_max_right 1 B_tail)
    let R := max (max 1 B_tail) ((Finset.range (N_ps + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun n ↦ ‖u n‖)
    have hR_nn : 0 ≤ R := zero_le_one.trans ((le_max_left 1 B_tail).trans (le_max_left _ _))
    have hu_bdd : ∀ n : ℕ, ‖u n‖ ≤ R := fun n ↦ by
      by_cases hn : N_ps ≤ n
      · exact (hu_tail_bdd n hn).trans (le_max_left _ _)
      · push Not at hn
        exact (Finset.le_sup' (fun m ↦ ‖u m‖)
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    obtain ⟨u_star, σ, hσ_mono, hσ_weak⟩ := exists_weak_subseq_hilbert hR_nn hu_bdd
    have hK_ι : IsCompact (closure (ι '' Metric.closedBall (0 : H) R)) :=
      hι.isCompact_closure_image_closedBall R
    obtain ⟨y, _, τ, hτ_mono, hy_lim⟩ := hK_ι.tendsto_subseq fun k ↦
      subset_closure (mem_image_of_mem ι (Metric.mem_closedBall.mpr (by
        simpa [dist_zero_right] using hu_bdd (σ k))))
    let ρ : ℕ → ℕ := σ ∘ τ; have hρ_mono : StrictMono ρ := hσ_mono.comp hτ_mono
    have hy_eq : y = ι u_star := by
      by_contra hne
      obtain ⟨ℓ, _, hℓ_x⟩ :=
        exists_dual_vector ℝ (y - ι u_star) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have h2 : Tendsto (fun j ↦ ℓ (ι (u (ρ j)))) atTop (𝓝 (ℓ (ι u_star))) := by
        let w : H := (InnerProductSpace.toDual ℝ H).symm (ℓ ∘L ι)
        have hw_eq : ∀ z : H, ℓ (ι z) = inner ℝ z w := fun z ↦ by
          rw [real_inner_comm]; dsimp only [w]; simp
        simp_rw [hw_eq]; exact (hσ_weak w).comp hτ_mono.tendsto_atTop
      have h_eq : ℓ y = ℓ (ι u_star) :=
        tendsto_nhds_unique ((ℓ.continuous.tendsto y).comp hy_lim) h2
      have h0 : ℓ (y - ι u_star) = 0 := by rw [map_sub, h_eq, sub_self]
      simp only [hℓ_x, RCLike.ofReal_real_eq_id, id_eq, norm_eq_zero, sub_eq_zero] at h0
      exact hne h0
    have hι_ρ : Tendsto (fun j ↦ ι (u (ρ j))) atTop (𝓝 (ι u_star)) := hy_eq ▸ hy_lim
    have hvit_ρ := (tendsto_nemytskii_Lp_of_tendsto_Lp (g_k := fun _ ↦ g) hΩ_fin (fun _ ↦ hg) hg
      (fun M _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by
        simpa using hε) hι_ρ).1
    have hstrong : Tendsto (fun j ↦ u (ρ j)) atTop (𝓝 u_star) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_lim : Tendsto (fun j ↦ ‖u (ρ j) - u_star‖ ^ 2) atTop (𝓝 0) := by
        have hdecomp : ∀ j : ℕ, ‖u (ρ j) - u_star‖ ^ 2 =
            fderiv ℝ Φ (u (ρ j)) (u (ρ j) - u_star) +
              (∫ x in Ω, g x ((ι (u (ρ j))) x) * (ι (u (ρ j) - u_star)) x) -
              inner ℝ u_star (u (ρ j) - u_star) := fun j ↦ by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, hfderiv_Φ]; ring
        simp_rw [hdecomp]
        have ht1 : Tendsto (fun j ↦ fderiv ℝ Φ (u (ρ j)) (u (ρ j) - u_star)) atTop (𝓝 0) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using ((hu_ps.tendsto_norm_fderiv.comp hρ_mono.tendsto_atTop).mul_const
              (R + ‖u_star‖))) (fun _ ↦ norm_nonneg _) fun j ↦ ?_
          rw [sub_zero]; exact ((fderiv ℝ Φ (u (ρ j))).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hu_bdd _) le_rfl))
              (norm_nonneg _))
        have ht2 : Tendsto (fun j ↦ ∫ x in Ω, g x ((ι (u (ρ j))) x) * (ι (u (ρ j) - u_star)) x)
            atTop (𝓝 0) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          let C_u := ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι u_star) x)) (ENNReal.ofReal q') μ)
          have hbound_lp : ∀ j : ℕ, ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι (u (ρ j))) x))
              (ENNReal.ofReal q') μ) ≤
              ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι (u (ρ j))) x) - g x ((ι u_star) x))
                (ENNReal.ofReal q') μ) + C_u := fun j ↦ by
            have hpq'1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q' :=
              ENNReal.one_le_ofReal.mpr ((one_le_div hq1).mpr (by linarith))
            have htri : eLpNorm (fun x ↦ g x ((ι (u (ρ j))) x)) (ENNReal.ofReal q') μ ≤
                eLpNorm (fun x ↦ g x ((ι (u (ρ j))) x) - g x ((ι u_star) x)) (ENNReal.ofReal q') μ +
                eLpNorm (fun x ↦ g x ((ι u_star) x)) (ENNReal.ofReal q') μ := by
              have hfun : (fun x ↦ g x ((ι (u (ρ j))) x)) =
                  (fun x ↦ g x ((ι (u (ρ j))) x) - g x ((ι u_star) x)) +
                    (fun x ↦ g x ((ι u_star) x)) := by
                ext x; simp
              rw [hfun]; exact eLpNorm_add_le hpq'1
            have hne1 : eLpNorm (fun x ↦ g x ((ι (u (ρ j))) x) - g x ((ι u_star) x))
                (ENNReal.ofReal q') μ ≠ ⊤ :=
              ((memLp_nemytskii_conj hg hΩ_fin (ι (u (ρ j)))).sub
                (memLp_nemytskii_conj hg hΩ_fin (ι u_star))).eLpNorm_ne_top
            have hne2 : eLpNorm (fun x ↦ g x ((ι u_star) x)) (ENNReal.ofReal q') μ ≠ ⊤ :=
              (memLp_nemytskii_conj hg hΩ_fin (ι u_star)).eLpNorm_ne_top
            exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) htri).trans_eq
              (ENNReal.toReal_add hne1 hne2)
          have hι_diff : Tendsto (fun j ↦ ‖ι (u (ρ j) - u_star)‖) atTop (𝓝 0) := by
            simp_rw [map_sub]
            exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hι_ρ)
          have hrhs_lim : Tendsto (fun j ↦ (ENNReal.toReal (eLpNorm
              (fun x ↦ g x ((ι (u (ρ j))) x) - g x ((ι u_star) x)) (ENNReal.ofReal q') μ) + C_u) *
              ‖ι (u (ρ j) - u_star)‖) atTop (𝓝 0) := by
            have hlim1 : Tendsto (fun j ↦ ENNReal.toReal (eLpNorm
                (fun x ↦ g x ((ι (u (ρ j))) x) - g x ((ι u_star) x)) (ENNReal.ofReal q') μ) + C_u)
                atTop (𝓝 (0 + C_u)) := by
              rw [← ENNReal.toReal_zero]
              exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvit_ρ).add
                tendsto_const_nhds
            simpa using hlim1.mul hι_diff
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
            (fun _ ↦ norm_nonneg _) fun j ↦ ?_
          rw [sub_zero, Real.norm_eq_abs]
          exact (holder_integral_nemytskii_mul hg hΩ_fin (ι (u (ρ j)))
            (ι (u (ρ j) - u_star))).2.trans
            (mul_le_mul_of_nonneg_right (hbound_lp j) (norm_nonneg _))
        have ht3 : Tendsto (fun j ↦ inner ℝ u_star (u (ρ j) - u_star)) atTop (𝓝 0) := by
          simp_rw [inner_sub_right, real_inner_comm _ u_star]
          dsimp only [ρ, Function.comp_apply]
          simpa [real_inner_self_eq_norm_sq] using
            ((hσ_weak u_star).comp hτ_mono.tendsto_atTop).sub
              (tendsto_const_nhds (x := inner ℝ u_star u_star))
        simpa using (ht1.add ht2).sub ht3
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    exact ⟨u_star, ρ, hρ_mono, hstrong⟩
  -- Step 4: Apply Banach-space Ambrosetti--Rabinowitz mountain pass theorem
  obtain ⟨_, u_star, _, hdf_zero, hu_star_ne, _⟩ :=
    TauCeti.ambrosetti_rabinowitz_mountain_pass_banach hΦ_contDiff hr_pos
      (by rwa [sub_zero]) (by rw [hΦ_zero, max_eq_left hu₁_neg.le]; exact hα_pos)
      (fun x hx ↦ hsphere x (by rwa [sub_zero] at hx)) (hPS _)
  refine ⟨u_star, hu_star_ne, fun v ↦ ?_⟩
  have hv0 : fderiv ℝ Φ u_star v = 0 := by rw [hdf_zero]; rfl
  rw [hfderiv_Φ] at hv0; linarith

end MountainPass

/-! ### Concrete superlinear subcritical witness -/

section Witness

local instance instFactOneLeThree : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 3) := ⟨by norm_num⟩

/-- The superlinear subcritical cubic nonlinearity `g(x, t) = |t| * t` on `ℝ × ℝ`. -/
def cubicAbsNonlinear (_ : ℝ) (t : ℝ) : ℝ := |t| * t

/-- `MeasureTheory.PDE.cubicAbsNonlinear` is a Carathéodory Nemytskii nonlinearity on `(0, 1)` with
exponent `q = 3` and growth constants `a₁ = 0`, `a₂ = 1`. -/
theorem isCaratheodoryNemytskii_cubicAbsNonlinear :
    IsCaratheodoryNemytskii cubicAbsNonlinear (Ioo (0 : ℝ) 1) 3 0 1 where
  measurableSet := measurableSet_Ioo
  one_lt_q := by norm_num
  nonneg_a₁ := le_rfl
  nonneg_a₂ := zero_le_one
  measurable_left _ := measurable_const
  continuous_right _ _ := continuous_abs.mul continuous_id
  growth _ _ t := by
    dsimp only [cubicAbsNonlinear]
    rw [abs_mul, abs_abs, zero_add, one_mul, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
    ring_nf; exact le_rfl

/-- Exact Nemytskii primitive `nemytskiiPrimitive cubicAbsNonlinear x t = (1 / 3) * |t| ^ 3`. -/
theorem nemytskiiPrimitive_cubicAbsNonlinear (x t : ℝ) :
    nemytskiiPrimitive cubicAbsNonlinear x t = (1 / 3 : ℝ) * |t| ^ 3 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (1 / 3 : ℝ) * |r| ^ 3) (|s| * s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hev : (fun r : ℝ ↦ (1 / 3 : ℝ) * |r| ^ 3) =ᶠ[𝓝 s]
          fun r : ℝ ↦ (1 / 3 : ℝ) * (-r) ^ 3 := by
        filter_upwards [Iio_mem_nhds hs] with r hr; rw [abs_of_neg hr]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      convert (((hasDerivAt_neg s).pow 3).const_mul (1 / 3 : ℝ)) using 1; rw [abs_of_neg hs]; ring
    · rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
      rw [Metric.nhds_basis_ball.eventually_iff]
      refine ⟨min 1 (3 * ε), lt_min zero_lt_one (by positivity), fun r hr ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
      simp only [sub_zero, abs_zero, zero_mul, smul_zero, Real.norm_eq_abs]
      have hr1 : |r| ≤ 1 := hr.le.trans (min_le_left _ _)
      have hr3 : |r| < 3 * ε := hr.trans_le (min_le_right _ _)
      by_cases hr0 : |r| = 0
      · simp [hr0, hε]
      · have hsimp : |r|⁻¹ * |(1 / 3 : ℝ) * |r| ^ 3 - (1 / 3 : ℝ) * 0 ^ 3| =
            (1 / 3 : ℝ) * |r| ^ 2 := by
          have hpos : 0 ≤ (1 / 3 : ℝ) * |r| ^ 3 := by positivity
          rw [zero_pow (by norm_num), mul_zero, sub_zero, abs_of_nonneg hpos]
          have h3 : |r| ^ 3 = |r| * |r| ^ 2 := by ring
          rw [h3]; field_simp [hr0]
        rw [hsimp, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        have hsq : |r| ^ 2 ≤ |r| := by rw [sq]; exact mul_le_of_le_one_left (abs_nonneg r) hr1
        linarith
    · have hev : (fun r : ℝ ↦ (1 / 3 : ℝ) * |r| ^ 3) =ᶠ[𝓝 s] fun r : ℝ ↦ (1 / 3 : ℝ) * r ^ 3 := by
        filter_upwards [Ioi_mem_nhds hs] with r hr; rw [abs_of_pos hr]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      convert (((hasDerivAt_id s).pow 3).const_mul (1 / 3 : ℝ)) using 1
      · ext r; dsimp only [Pi.pow_apply, id_eq]
      · dsimp only [id_eq]; rw [abs_of_pos hs]; norm_num; ring
  rw [nemytskiiPrimitive_def]
  simpa [cubicAbsNonlinear] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ hderiv s) ((continuous_abs.mul continuous_id).intervalIntegrable 0 t)

/-- Positive witness instantiating
`MeasureTheory.PDE.exists_nontrivial_critical_of_ambrosettiRabinowitz`
on `H = ℝ`, `Ω = Set.Ioo (0 : ℝ) 1`, and `g(x, t) = |t| * t` (`q = 3`, `μ = 5 / 2`). -/
theorem exists_nontrivial_critical_cubicAbsNonlinear :
    ∃ (ι : ℝ →L[ℝ] Lp ℝ (ENNReal.ofReal 3) (volume.restrict (Ioo (0 : ℝ) 1))),
      IsCompactOperator ι ∧
      ∃ u_star : ℝ, u_star ≠ 0 ∧
        ∀ v : ℝ, inner ℝ u_star v =
          ∫ x in Ioo (0 : ℝ) 1, cubicAbsNonlinear x ((ι u_star) x) * (ι v) x := by
  let Ω := Ioo (0 : ℝ) 1; let μ := volume.restrict Ω
  have hΩ_vol : volume Ω = 1 := by simp [Ω, Real.volume_Ioo]
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, hΩ_vol]⟩
  let e₁ : Lp ℝ (ENNReal.ofReal 3) μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let ι : ℝ →L[ℝ] Lp ℝ (ENNReal.ofReal 3) μ := ContinuousLinearMap.toSpanSingleton ℝ e₁
  have hι_comp : IsCompactOperator ι :=
    (isCompactOperator_iff_exists_mem_nhds_image_subset_compact ι).mpr
      ⟨Icc (-1) 1, Icc_mem_nhds (by norm_num) (by norm_num), ι '' Icc (-1) 1,
        isCompact_Icc.image ι.continuous, Subset.rfl⟩
  have he₁_norm : 0 < eLpNorm (ι 1) (ENNReal.ofReal 3) μ := by
    have h1 : ι 1 = e₁ := one_smul ℝ e₁
    rw [h1, eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_const _ (by norm_num)
      (by intro h0; have := congrArg (fun m ↦ m univ) h0; simp [μ, hΩ_vol] at this)]
    simp [μ, hΩ_vol]
  obtain ⟨u_star, hu_ne, hu_crit⟩ := exists_nontrivial_critical_of_ambrosettiRabinowitz
    (by norm_num : (2 : ℝ) < 3) (by simp [hΩ_vol]) ι hι_comp
    ⟨1, he₁_norm⟩ isCaratheodoryNemytskii_cubicAbsNonlinear
    (fun ε hε ↦ ⟨min 1 ε, lt_min zero_lt_one hε, fun _ _ t ht ↦ by
      dsimp only [cubicAbsNonlinear]; rw [abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_right (ht.trans (min_le_right _ _)) (abs_nonneg t)⟩)
    ⟨5 / 2, by norm_num, 1, zero_lt_one, fun x _ t ht ↦ by
      rw [nemytskiiPrimitive_cubicAbsNonlinear]; dsimp only [cubicAbsNonlinear]
      have ht_pos : 0 < |t| := zero_lt_one.trans_le ht
      have hcube : t * (|t| * t) = |t| ^ 3 := by
        rcases le_total 0 t with h0 | h0
        · rw [abs_of_nonneg h0]; ring
        · rw [abs_of_nonpos h0]; ring
      rw [hcube]; exact ⟨by positivity, by linarith [pow_pos ht_pos 3]⟩⟩
  exact ⟨ι, hι_comp, u_star, hu_ne, hu_crit⟩

end Witness

end MeasureTheory.PDE
