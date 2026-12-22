/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Coercivity, Supercoercivity, and Legendre Functions

Coercive and supercoercive extended-real functionals, weak-compactness attainment of minimizers,
Baire-category local boundedness and subdifferentiability on the interior of the effective domain
of $\Gamma_0(H)$ functions, finite-dimensional characterizations of supercoercivity via the Fenchel
conjugate and surjectivity of $\partial f$, and the Hilbert-space and finite-dimensional theory of
essentially smooth, essentially strictly convex, and Legendre functions.

## Main declarations

- Coercivity & supercoercivity: `IsCoercive`, `isCoercive_iff_forall_exists`,
  `InGamma0.exists_isMinOn_of_isCoercive`, `IsSupercoercive`, `isSupercoercive_iff_tendsto_div`,
  `IsSupercoercive.isCoercive`, `InGamma0.fenchelConjugate_ne_top_of_isSupercoercive`,
  `InGamma0.fenchelConjugate_ne_top_iff_operatorRange_subdifferential_eq_univ`,
  `InGamma0.isSupercoercive_iff_fenchelConjugate_ne_top`, `InGamma0.isSupercoercive_tfae`.
- Interior subdifferentiability & Legendre functions:
  `InGamma0.interior_effDom_subset_effectiveDomain_subdifferential`,
  `IsEssentiallySmooth`, `IsEssentiallyStrictlyConvex`, `IsLegendre`,
  `isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate`,
  `InGamma0.isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate`,
  `InGamma0.isLegendre_fenchelConjugate_iff`,
  `isSetStrictlyMonotone_subdifferential_iff_isDisjointlyInjective`,
  `InGamma0.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn`,
  `InGamma0.isEssentiallySmooth_iff_isAtMostSingleValued_subdifferential`,
  `InGamma0.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential`,
  `InGamma0.isEssentiallyStrictlyConvex_tfae`.
- Nontrivial separation witnesses: `isSupercoercive_halfNormSq`, `isCoercive_halfNormSq`,
  `isEssentiallySmooth_halfNormSq`, `isEssentiallyStrictlyConvex_halfNormSq`,
  `isLegendre_halfNormSq`, `inGamma0_const_zero`, `fenchelConjugate_const_zero`,
  `subdifferential_const_zero`, `isEssentiallySmooth_const_zero`, `not_isCoercive_const_zero`,
  `not_isSupercoercive_const_zero`, `not_isEssentiallyStrictlyConvex_const_zero`,
  `not_isLegendre_const_zero`, `inGamma0_charIndicator_singleton_zero`,
  `fenchelConjugate_charIndicator_singleton_zero`, `isSupercoercive_charIndicator_singleton_zero`,
  `isCoercive_charIndicator_singleton_zero`,
  `isEssentiallyStrictlyConvex_charIndicator_singleton_zero`,
  `not_isEssentiallySmooth_charIndicator_singleton_zero`,
  `not_isLegendre_charIndicator_singleton_zero`.
-/

@[expose] public section

open Filter Metric Set Topology
open MonotoneOperator (IsAtMostSingleValued IsDisjointlyInjective IsSetStrictlyMonotone
  effectiveDomain operatorRange)
open TauCeti (fenchelConjugate subdifferential)
open scoped InnerProductSpace NNReal

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma coe_le_div_coe_iff {M r : ℝ} (hr : 0 < r) {a : EReal} :
    (M : EReal) ≤ a / (r : EReal) ↔ ((M * r : ℝ) : EReal) ≤ a := by
  induction a with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hr) (EReal.coe_ne_top r)]
    exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _)),
      fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _))⟩
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hr) (EReal.coe_ne_top r)]
    exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩
  | coe _ => rw [← EReal.coe_div, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_div_iff₀ hr]

private lemma interior_singleton_zero_eq_empty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] : interior ({0} : Set E) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hx0 : x = 0 := mem_singleton_iff.mp (interior_subset hx); subst hx0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hx
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : E := (r / (2 * ‖v‖)) • v
  have hwn : ‖w‖ = r / 2 := by
    simp only [w, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / (2 * ‖v‖))]
    field_simp [hvn.ne']
  have hw0 : w = 0 := mem_singleton_iff.mp <| interior_subset <|
    hball (by rw [mem_ball_zero_iff, hwn]; linarith)
  rw [hw0, norm_zero] at hwn; linarith

private lemma mem_subdifferential_of_toReal_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {z u w : H} (hw : w ∈ subdifferential (innerₗ H) f z)
    (hu_top : f u ≠ ⊤) (heq : (f z).toReal + ⟪u - z, w⟫_ℝ = (f u).toReal) :
    w ∈ subdifferential (innerₗ H) f u :=
  (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
    (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hw) hu_top).mpr fun x' hx' ↦ by
    have h' := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw hx'
    simp only [innerₗ_apply_apply] at h' ⊢
    have hadd : ⟪u - z, w⟫_ℝ + ⟪x' - u, w⟫_ℝ = ⟪x' - z, w⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    linarith

/-! ### Coercivity and Supercoercivity -/

section CoercivityDefs

/-- A functional $f : E \to \overline{\mathbb{R}}$ on a normed type is *coercive* if
$f(x) \to +\infty$ as $\|x\| \to \infty$. -/
def IsCoercive {E : Type*} [Norm E] (f : E → EReal) : Prop :=
  Tendsto f (comap norm atTop) (𝓝 ⊤)

theorem isCoercive_def {E : Type*} [Norm E] (f : E → EReal) :
    IsCoercive f = Tendsto f (comap norm atTop) (𝓝 ⊤) := rfl

@[grind =] theorem isCoercive_iff {E : Type*} [Norm E] {f : E → EReal} :
    IsCoercive f ↔ Tendsto f (comap norm atTop) (𝓝 ⊤) := Iff.rfl

/-- Concrete threshold characterization of coercivity: $f$ is coercive iff for every
$M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ such that $f(x) \ge M$ whenever $\|x\| \ge R$.
-/
theorem isCoercive_iff_forall_exists {E : Type*} [Norm E] {f : E → EReal} :
    IsCoercive f ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → (M : EReal) ≤ f x := by
  rw [isCoercive_iff, tendsto_order]
  refine ⟨fun ⟨hgt, _⟩ M ↦ ?_, fun h ↦ ⟨fun a ha ↦ ?_, fun _ ha ↦ absurd ha not_top_lt⟩⟩
  · obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp (hgt (M : EReal) (EReal.coe_lt_top M))
    obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hs
    exact ⟨R, fun x hx ↦ le_of_lt (hsub (hR ‖x‖ hx))⟩
  · induction a with
    | top => exact absurd ha (lt_irrefl _)
    | bot =>
      obtain ⟨R, hR⟩ := h 0
      exact Filter.mem_comap.mpr ⟨Ici R, Ici_mem_atTop R, fun x hx ↦
        (EReal.bot_lt_coe 0).trans_le (hR x hx)⟩
    | coe r =>
      obtain ⟨R, hR⟩ := h (r + 1)
      exact Filter.mem_comap.mpr ⟨Ici R, Ici_mem_atTop R, fun x hx ↦
        (EReal.coe_lt_coe_iff.mpr (lt_add_one r)).trans_le (hR x hx)⟩

/-- A functional $f : E \to \overline{\mathbb{R}}$ on a normed type is *supercoercive* if
for every $M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ such that $f(x) \ge M \|x\|$ whenever
$\|x\| \ge R$. -/
def IsSupercoercive {E : Type*} [Norm E] (f : E → EReal) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → ((M * ‖x‖ : ℝ) : EReal) ≤ f x

theorem isSupercoercive_def {E : Type*} [Norm E] (f : E → EReal) :
    IsSupercoercive f = ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → ((M * ‖x‖ : ℝ) : EReal) ≤ f x := rfl

@[grind =] theorem isSupercoercive_iff {E : Type*} [Norm E] {f : E → EReal} :
    IsSupercoercive f ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → ((M * ‖x‖ : ℝ) : EReal) ≤ f x :=
  Iff.rfl

/-- Quotient-limit characterization of supercoercivity: $f$ is supercoercive iff
$f(x) / \|x\| \to +\infty$ as $\|x\| \to \infty$. -/
theorem isSupercoercive_iff_tendsto_div {E : Type*} [Norm E] {f : E → EReal} :
    IsSupercoercive f ↔
      Tendsto (fun x : E ↦ f x / (‖x‖ : EReal)) (comap norm atTop) (𝓝 ⊤) := by
  rw [← isCoercive_iff, isCoercive_iff_forall_exists, isSupercoercive_iff]
  refine ⟨fun h M ↦ let ⟨R, hR⟩ := h M; ⟨max R 1, fun x hx ↦ ?_⟩,
    fun h M ↦ let ⟨R, hR⟩ := h M; ⟨max R 1, fun x hx ↦ ?_⟩⟩
  · exact (coe_le_div_coe_iff (lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hx))).mpr
      (hR x ((le_max_left R 1).trans hx))
  · exact (coe_le_div_coe_iff (lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hx))).mp
      (hR x ((le_max_left R 1).trans hx))

/-- Every supercoercive functional is coercive. -/
theorem IsSupercoercive.isCoercive {E : Type*} [Norm E] {f : E → EReal}
    (hf : IsSupercoercive f) : IsCoercive f := by
  rw [isCoercive_iff_forall_exists]
  intro M; obtain ⟨R, hR⟩ := hf (max M 1)
  refine ⟨max R 1, fun x hx ↦ (EReal.coe_le_coe_iff.mpr ?_).trans
    (hR x ((le_max_left R 1).trans hx))⟩
  have h1 : (1 : ℝ) ≤ ‖x‖ := (le_max_right R 1).trans hx
  nlinarith [le_max_left M 1, le_max_right M 1]

/-- The quadratic potential $q(x) = \frac{1}{2}\|x\|^2$ is supercoercive. -/
theorem isSupercoercive_halfNormSq {E : Type*} [Norm E] :
    IsSupercoercive (halfNormSq : E → EReal) := fun M ↦
  ⟨max (2 * M) 0, fun x hx ↦ by
    rw [halfNormSq_apply, EReal.coe_le_coe_iff]
    nlinarith [(le_max_right (2 * M) 0).trans hx, (le_max_left (2 * M) 0).trans hx]⟩

/-- The quadratic potential $q(x) = \frac{1}{2}\|x\|^2$ is coercive. -/
theorem isCoercive_halfNormSq {E : Type*} [Norm E] : IsCoercive (halfNormSq : E → EReal) :=
  isSupercoercive_halfNormSq.isCoercive

end CoercivityDefs

/-! ### Baire Local Boundedness, Weak Attainment, and Interior Subdifferentiability -/

section HilbertAnalysis

private lemma InGamma0.exists_ball_le_of_mem_interior_effDom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → EReal} (hf : InGamma0 f) {x₀ : E}
    (hx₀ : x₀ ∈ interior {x : E | f x ≠ ⊤}) :
    ∃ r > 0, ∃ M : ℝ, ∀ x ∈ ball x₀ r, f x ≤ (M : EReal) := by
  let U : Set E := interior {x : E | f x ≠ ⊤}
  obtain ⟨δ, hδ, hcl_sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  let F : ℕ → Set E := fun n ↦ {x : E | f x ≤ (n : EReal)}
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
    (lowerSemicontinuous_iff_isClosed_preimage.mp hf.lowerSemicontinuous) (n : EReal)
  have hcover : U ⊆ ⋃ n : ℕ, F n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge (f x).toReal
    refine mem_iUnion.mpr ⟨n, ?_⟩; change f x ≤ (n : EReal)
    rw [← EReal.coe_toReal (interior_subset hx) (hf.ne_bot x)]; exact_mod_cast hn
  have hex_int : ∃ n : ℕ, (interior (F n) ∩ U).Nonempty := by
    by_contra hnone; push Not at hnone
    let O : ℕ → Set E := fun n ↦ (F n)ᶜ ∪ (closedBall x₀ δ)ᶜ
    have hO_dense : ∀ n, Dense (O n) := fun n ↦ dense_iff_inter_open.mpr fun V hV hVne ↦ by
      by_cases hsub : V ⊆ closedBall x₀ δ
      · have hnot : ¬ V ⊆ F n := fun hVF ↦ let ⟨z, hz⟩ := hVne
          (hnone n).subset ⟨mem_interior.mpr ⟨V, hVF, hV, hz⟩, hcl_sub (hsub hz)⟩
        obtain ⟨z, hzV, hzF⟩ := Set.not_subset.mp hnot; exact ⟨z, hzV, Or.inl hzF⟩
      · obtain ⟨z, hzV, hzc⟩ := Set.not_subset.mp hsub; exact ⟨z, hzV, Or.inr hzc⟩
    have hdense := dense_iInter_of_isOpen_nat
      (fun n ↦ (hF_closed n).isOpen_compl.union isClosed_closedBall.isOpen_compl) hO_dense
    obtain ⟨y, hy_ball, hy_inter⟩ := dense_iff_inter_open.mp hdense (ball x₀ δ) isOpen_ball
      ⟨x₀, mem_ball_self hδ⟩
    have hy_cl : y ∈ closedBall x₀ δ := ball_subset_closedBall hy_ball
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover (hcl_sub hy_cl))
    exact (mem_iInter.mp hy_inter n).elim (· hn) (· hy_cl)
  obtain ⟨n, y₁, hy₁_int, _⟩ := hex_int
  obtain ⟨s, hs, hball_s⟩ := Metric.isOpen_iff.mp isOpen_interior y₁ hy₁_int
  have hball_F : ball y₁ s ⊆ F n := hball_s.trans interior_subset
  by_cases heq : y₁ = x₀
  · subst heq; exact ⟨s, hs, (n : ℝ), fun x hx ↦ hball_F hx⟩
  · have hpos_d : 0 < ‖x₀ - y₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
    let t : ℝ := δ / (2 * ‖x₀ - y₁‖); have ht : 0 < t := by positivity
    let z : E := x₀ + t • (x₀ - y₁)
    have hz_top : f z ≠ ⊤ := interior_subset <| hcl_sub <| by
      rw [mem_closedBall, dist_eq_norm, show z - x₀ = t • (x₀ - y₁) by simp [z],
        norm_smul, Real.norm_of_nonneg ht.le]
      have : t * ‖x₀ - y₁‖ = δ / 2 := by dsimp only [t]; field_simp [hpos_d.ne']
      linarith
    let a : ℝ := 1 / (1 + t); let b : ℝ := t / (1 + t)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [(by linarith : (1 : ℝ) + t ≠ 0)]
    refine ⟨b * s, mul_pos hb hs, a * (f z).toReal + b * (n : ℝ), fun x hx ↦ ?_⟩
    let w : E := y₁ + b⁻¹ • (x - x₀)
    have hw_le : f w ≤ (n : EReal) := hball_F <| by
      rw [mem_ball, dist_eq_norm, show w - y₁ = b⁻¹ • (x - x₀) by simp [w],
        norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le]
      have hmul := mul_lt_mul_of_pos_left
        (show ‖x - x₀‖ < b * s by simpa [mem_ball, dist_eq_norm] using hx) (inv_pos.mpr hb)
      rwa [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at hmul
    have hw_top : f w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top n) hw_le
    have hcomb : a • z + b • w = x := by
      have h1 : a • z + b • y₁ = x₀ := by
        simp only [z, smul_add, smul_smul, smul_sub, show a * t = b by dsimp only [a, b]; ring]
        rw [show a • x₀ + (b • x₀ - b • y₁) + b • y₁ = (a + b) • x₀ by rw [add_smul]; abel,
          hab, one_smul]
      simp only [w, smul_add, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
      rw [← add_assoc, h1, add_sub_cancel]
    have hconv := TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hz_top hw_top ha.le hb.le hab
    rw [hcomb] at hconv
    refine hconv.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hw_tr : (f w).toReal ≤ (n : ℝ) := by
      rw [← EReal.coe_toReal hw_top (hf.ne_bot w)] at hw_le; exact_mod_cast hw_le
    nlinarith

/-- On a complete real Hilbert space, every proper, lower-semicontinuous, convex, coercive
functional attains its global minimum. -/
theorem InGamma0.exists_isMinOn_of_isCoercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : InGamma0 f)
    (hcoer : IsCoercive f) : ∃ x₀ : H, IsMinOn f univ x₀ := by
  obtain ⟨x₁, hx₁⟩ := hf.exists_ne_top; set m : ℝ := (f x₁).toReal
  have hfx₁ : f x₁ = (m : EReal) := (EReal.coe_toReal hx₁ (hf.ne_bot x₁)).symm
  obtain ⟨R, hR⟩ := isCoercive_iff_forall_exists.mp hcoer (m + 1)
  set R' : ℝ := max R ‖x₁‖
  have hx₁_ball : x₁ ∈ closedBall (0 : H) R' := by
    rw [mem_closedBall_zero_iff]; exact le_max_right R ‖x₁‖
  let e := toWeakSpace ℝ H; let g : WeakSpace ℝ H → EReal := fun u ↦ f (e.symm u)
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ by
    have hpre : g ⁻¹' Iic a = e '' {x : H | f x ≤ a} := by
      ext u; simp only [mem_preimage, mem_Iic, mem_image, mem_ofPred_eq, g]
      exact ⟨fun h ↦ ⟨e.symm u, h, e.apply_symm_apply u⟩,
        fun ⟨x, hx, hxu⟩ ↦ by rwa [← hxu, e.symm_apply_apply]⟩
    have hcl : IsClosed {x : H | f x ≤ a} :=
      (lowerSemicontinuous_iff_isClosed_preimage.mp hf.lowerSemicontinuous) a
    have hconv : Convex ℝ {x : H | f x ≤ a} := by
      induction a with
      | top => convert convex_univ using 1; ext x; simp
      | bot =>
        convert convex_empty using 1; ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact not_le_of_gt (bot_lt_iff_ne_bot.mpr (hf.ne_bot x))
      | coe r =>
        intro x hx y hy a b ha hb hab
        have h := hf.convex_epigraph (x := (x, r)) (y := (y, r)) hx hy ha hb hab
        simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h ⊢
        rwa [show a * r + b * r = r by linear_combination r * hab] at h
    rw [hpre]; dsimp only [e]
    rw [← closure_eq_iff_isClosed, ← hconv.toWeakSpace_closure ℝ, hcl.closure_eq]
  have hK : IsCompact (e '' closedBall (0 : H) R') := TauCeti.isCompact_toWeakSpace_closedBall
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R'
  obtain ⟨u₀, _, hu₀_min⟩ := (hg_lsc.lowerSemicontinuousOn _).exists_isMinOn
    ⟨e x₁, mem_image_of_mem e hx₁_ball⟩ hK
  refine ⟨e.symm u₀, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ closedBall (0 : H) R'
  · simpa [g, e.symm_apply_apply] using hu₀_min (mem_image_of_mem e hx)
  · have hnorm_gt : R' < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hx)
    have hle_x₁ : f (e.symm u₀) ≤ f x₁ := by
      simpa [g, e.symm_apply_apply] using hu₀_min (mem_image_of_mem e hx₁_ball)
    exact hle_x₁.trans (hfx₁ ▸ (EReal.coe_le_coe_iff.mpr (by linarith)).trans
      (hR x ((le_max_left R ‖x₁‖).trans hnorm_gt.le)))

/-- On any real inner product space, the Fenchel conjugate of a supercoercive $\Gamma_0(H)$
functional is finite everywhere. -/
theorem InGamma0.fenchelConjugate_ne_top_of_isSupercoercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hf : InGamma0 f) (hsc : IsSupercoercive f) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  obtain ⟨ℓ, c, haff, -⟩ := TauCeti.exists_affine_le_of_lt hf.convex_epigraph
    hf.lowerSemicontinuous hf.ne_bot (x₀ := x₀) (t := (f x₀).toReal - 1)
    ((EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hf.ne_bot x₀)))
  obtain ⟨R, hR⟩ := hsc (‖y‖ + 1); set R' : ℝ := max R 0
  set C : ℝ := max 0 (R' * ‖y‖ + ‖ℓ‖ * R' - c)
  refine ne_top_of_le_ne_top (EReal.coe_ne_top C)
    (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_)
  rw [innerₗ_apply_apply]
  rcases eq_or_ne (f x) ⊤ with htop | hfin
  · rw [htop, EReal.sub_top]; exact bot_le
  · rw [← EReal.coe_toReal hfin (hf.ne_bot x), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm x y)
    by_cases hx : R' ≤ ‖x‖
    · have hfx := hR x ((le_max_left R 0).trans hx)
      rw [← EReal.coe_toReal hfin (hf.ne_bot x), EReal.coe_le_coe_iff] at hfx
      nlinarith [le_max_left (0 : ℝ) (R' * ‖y‖ + ‖ℓ‖ * R' - c), norm_nonneg x]
    · have hlt : ‖x‖ < R' := not_le.mp hx
      have hfx := haff x
      rw [← EReal.coe_toReal hfin (hf.ne_bot x), EReal.coe_le_coe_iff] at hfx
      have hℓ : -‖ℓ‖ * ‖x‖ ≤ ℓ x := by linarith [(abs_le.mp (ℓ.le_opNorm x)).1]
      nlinarith [le_max_right (0 : ℝ) (R' * ‖y‖ + ‖ℓ‖ * R' - c),
        norm_nonneg x, norm_nonneg y, norm_nonneg ℓ]

/-- On a complete real Hilbert space, every interior point of the effective domain of
$f \in \Gamma_0(H)$ has a nonempty subdifferential:
$\mathrm{int}(\mathrm{dom}\,f) \subseteq \mathrm{dom}(\partial f)$. -/
theorem InGamma0.interior_effDom_subset_effectiveDomain_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf : InGamma0 f) :
    interior {x : H | f x ≠ ⊤} ⊆ effectiveDomain (subdifferential (innerₗ H) f) := by
  intro x₀ hx₀; have hx₀_top : f x₀ ≠ ⊤ := interior_subset hx₀
  set r₀ : ℝ := (f x₀).toReal
  have hfx₀ : f x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀_top (hf.ne_bot x₀)).symm
  obtain ⟨r, hr, M, hM⟩ := hf.exists_ball_le_of_mem_interior_effDom hx₀
  let Epi : Set (H × ℝ) := {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}
  have hW_int : ball x₀ r ×ˢ Ioi M ⊆ interior Epi := interior_maximal
    (fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ (hM x hx).trans (EReal.coe_le_coe_iff.mpr ht.le))
    (isOpen_ball.prod isOpen_Ioi)
  have hnot_int : (x₀, r₀) ∉ interior Epi := fun hmem ↦ by
    obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_interior.mp hmem
    obtain ⟨ε, hε, hball_ε⟩ := Metric.mem_nhds_iff.mp <|
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hU_open.mem_nhds hU_mem)
    have hmem_ε : r₀ - ε / 2 ∈ ball r₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hle : f x₀ ≤ ((r₀ - ε / 2 : ℝ) : EReal) := hU_sub (hball_ε hmem_ε)
    rw [hfx₀, EReal.coe_le_coe_iff] at hle; linarith
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hf.convex_epigraph.interior isOpen_interior
    hnot_int
  let ℓ : H →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ H ℝ); set a : ℝ := φ (0, 1)
  have hφ_eq (x : H) (t : ℝ) : φ (x, t) = ℓ x + a * t := by
    have hxt : ((x, t) : H × ℝ) = (x, 0) + t • ((0 : H), (1 : ℝ)) := by simp
    rw [hxt, map_add, map_smul, smul_eq_mul, mul_comm]; rfl
  have hM_ge : r₀ ≤ M := by
    have h := hM x₀ (mem_ball_self hr); rwa [hfx₀, EReal.coe_le_coe_iff] at h
  have hq : ((x₀, M + 1) : H × ℝ) ∈ interior Epi := hW_int ⟨mem_ball_self hr, by simp⟩
  have ha_pos : 0 < a := by
    have hlt := hφ (x₀, M + 1) hq; rw [hφ_eq, hφ_eq] at hlt; nlinarith
  have hφ_le_epi : ∀ p ∈ Epi, φ (x₀, r₀) ≤ φ p := fun p hp ↦ by
    let q : H × ℝ := (x₀, M + 1)
    have hlim : Tendsto (fun n : ℕ ↦ p + ((n : ℝ) + 1)⁻¹ • (q - p)) atTop (𝓝 p) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (tendsto_const_nhds (x := p)).add (h0.smul_const (q - p))
    exact ge_of_tendsto (φ.continuous.continuousAt.tendsto.comp hlim) <|
      Eventually.of_forall fun n ↦ (hφ _ (hf.convex_epigraph.add_smul_sub_mem_interior hp hq
        ⟨inv_pos.mpr (Nat.cast_add_one_pos n),
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩)).le
  let y : H := (InnerProductSpace.toDual ℝ H).symm ((-a⁻¹) • ℓ)
  refine ⟨y, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf.ne_bot hx₀_top).mpr
    fun x hx ↦ ?_⟩
  have hle := hφ_le_epi (x, (f x).toReal) (EReal.le_coe_toReal hx); rw [hφ_eq, hφ_eq] at hle
  have hy_eq : innerₗ H (x - x₀) y = -a⁻¹ * (ℓ x - ℓ x₀) := by
    rw [innerₗ_apply_apply, real_inner_comm]
    change (InnerProductSpace.toDual ℝ H y) (x - x₀) = _
    rw [LinearIsometryEquiv.apply_symm_apply, smul_apply, smul_eq_mul, map_sub]
  rw [hy_eq]
  have h2 := mul_le_mul_of_nonneg_left (show a * (r₀ - (f x).toReal) ≤ ℓ x - ℓ x₀ by linarith)
    (inv_pos.mpr ha_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul] at h2; linarith

/-- On a complete real Hilbert space, a $\Gamma_0(H)$ functional has everywhere finite Fenchel
conjugate iff its subdifferential $\partial f$ is surjective. -/
theorem InGamma0.fenchelConjugate_ne_top_iff_operatorRange_subdifferential_eq_univ {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf : InGamma0 f) :
    (∀ y : H, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊤) ↔
      operatorRange (subdifferential (innerₗ H) f) = univ := by
  refine ⟨fun hall ↦ eq_univ_of_forall fun y ↦ ?_, fun hsurj y ↦ ?_⟩
  · have hy_int : y ∈ interior {z : H | TauCeti.fenchelConjugate (innerₗ H) f z ≠ ⊤} := by
      rw [eq_univ_of_forall (s := {z : H | TauCeti.fenchelConjugate (innerₗ H) f z ≠ ⊤}) hall,
        interior_univ]; exact mem_univ y
    obtain ⟨x, hx⟩ := hf.fenchelConjugate.interior_effDom_subset_effectiveDomain_subdifferential
      hy_int
    exact ⟨x, hf.mem_subdifferential_fenchelConjugate_iff.mp hx⟩
  · obtain ⟨x, hx⟩ : y ∈ operatorRange (subdifferential (innerₗ H) f) := by
      rw [hsurj]; exact mem_univ y
    exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hx

end HilbertAnalysis

/-! ### Finite-Dimensional Characterization of Supercoercivity -/

section FiniteDimensionalSupercoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- In a finite-dimensional real inner product space, a $\Gamma_0(H)$ functional is supercoercive
iff its Fenchel conjugate is finite everywhere. -/
theorem InGamma0.isSupercoercive_iff_fenchelConjugate_ne_top {f : H → EReal} (hf : InGamma0 f) :
    IsSupercoercive f ↔ ∀ y : H, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊤ := by
  refine ⟨hf.fenchelConjugate_ne_top_of_isSupercoercive, fun hall M ↦ ?_⟩
  set M' : ℝ := max M 0 + 1; have hM'_pos : 0 < M' := by positivity
  have hcont : Continuous (fun y : H ↦ (TauCeti.fenchelConjugate (innerₗ H) f y).toReal) := by
    have hci := (TauCeti.convexOn_toReal hf.fenchelConjugate.convex_epigraph
      hf.fenchelConjugate.ne_bot).continuousOn_interior
    rwa [eq_univ_of_forall (s := {z : H | TauCeti.fenchelConjugate (innerₗ H) f z ≠ ⊤}) hall,
      interior_univ, continuousOn_univ] at hci
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : H) M').exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (max C 0) 1, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hx)
  have hx_ge_C : C ≤ ‖x‖ := (le_max_left C 0).trans ((le_max_left _ 1).trans hx)
  let y : H := (M' / ‖x‖) • x
  have hy_mem : y ∈ closedBall (0 : H) M' := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ M' / ‖x‖),
      div_mul_cancel₀ _ hx_pos.ne']
  have hfy_le : TauCeti.fenchelConjugate (innerₗ H) f y ≤ (C : EReal) := by
    rw [← EReal.coe_toReal (hall y) (hf.fenchelConjugate.ne_bot y), EReal.coe_le_coe_iff]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y hy_mem)
  have hsub := (TauCeti.sub_le_fenchelConjugate (innerₗ H) f x y).trans hfy_le
  have hxy : innerₗ H x y = M' * ‖x‖ := by
    rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hx_pos.ne']
  rw [hxy] at hsub
  rcases eq_or_ne (f x) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  · rw [← EReal.coe_toReal hfin (hf.ne_bot x), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
    rw [← EReal.coe_toReal hfin (hf.ne_bot x), EReal.coe_le_coe_iff]
    nlinarith [le_max_left M 0]

/-- Three-way finite-dimensional equivalence for supercoercivity of $f \in \Gamma_0(H)$:
supercoercivity, full domain of $f^\star$, and surjectivity of $\partial f$. -/
theorem InGamma0.isSupercoercive_tfae {f : H → EReal} (hf : InGamma0 f) :
    List.TFAE [IsSupercoercive f, ∀ y : H, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊤,
      operatorRange (subdifferential (innerₗ H) f) = univ] := by
  refine List.tfae_of_forall (b := ∀ y : H, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊤)
    fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hf.isSupercoercive_iff_fenchelConjugate_ne_top
  · exact Iff.rfl
  · exact hf.fenchelConjugate_ne_top_iff_operatorRange_subdifferential_eq_univ.symm

end FiniteDimensionalSupercoercivity

/-! ### Essential Smoothness, Essential Strict Convexity, and Legendre Functions -/

section LegendreDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A functional $f : H \to \overline{\mathbb{R}}$ on a real inner product space is *essentially
smooth* if $\mathrm{int}(\mathrm{dom}\,f) \ne \varnothing$ and $\partial f$ is at most
single-valued. -/
def IsEssentiallySmooth (f : H → EReal) : Prop :=
  (interior {x : H | f x ≠ ⊤}).Nonempty ∧ IsAtMostSingleValued (subdifferential (innerₗ H) f)

theorem isEssentiallySmooth_def (f : H → EReal) :
    IsEssentiallySmooth f =
      ((interior {x : H | f x ≠ ⊤}).Nonempty ∧
        IsAtMostSingleValued (subdifferential (innerₗ H) f)) := rfl

@[grind =] theorem isEssentiallySmooth_iff {f : H → EReal} :
    IsEssentiallySmooth f ↔
      (interior {x : H | f x ≠ ⊤}).Nonempty ∧
        IsAtMostSingleValued (subdifferential (innerₗ H) f) := Iff.rfl

theorem IsEssentiallySmooth.nonempty_interior_effDom {f : H → EReal}
    (hf : IsEssentiallySmooth f) : (interior {x : H | f x ≠ ⊤}).Nonempty := hf.1

theorem IsEssentiallySmooth.isAtMostSingleValued_subdifferential {f : H → EReal}
    (hf : IsEssentiallySmooth f) : IsAtMostSingleValued (subdifferential (innerₗ H) f) := hf.2

/-- A functional $f : H \to \overline{\mathbb{R}}$ is *essentially strictly convex* if its Fenchel
conjugate $f^\star$ is essentially smooth. -/
def IsEssentiallyStrictlyConvex (f : H → EReal) : Prop :=
  IsEssentiallySmooth (fenchelConjugate (innerₗ H) f)

theorem isEssentiallyStrictlyConvex_def (f : H → EReal) :
    IsEssentiallyStrictlyConvex f = IsEssentiallySmooth (fenchelConjugate (innerₗ H) f) := rfl

@[grind =] theorem isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate
    {f : H → EReal} :
    IsEssentiallyStrictlyConvex f ↔ IsEssentiallySmooth (fenchelConjugate (innerₗ H) f) := Iff.rfl

/-- A functional $f : H \to \overline{\mathbb{R}}$ is *Legendre* if it is both essentially smooth
and essentially strictly convex. -/
def IsLegendre (f : H → EReal) : Prop :=
  IsEssentiallySmooth f ∧ IsEssentiallyStrictlyConvex f

theorem isLegendre_def (f : H → EReal) :
    IsLegendre f = (IsEssentiallySmooth f ∧ IsEssentiallyStrictlyConvex f) := rfl

@[grind =] theorem isLegendre_iff {f : H → EReal} :
    IsLegendre f ↔ IsEssentiallySmooth f ∧ IsEssentiallyStrictlyConvex f := Iff.rfl

theorem IsLegendre.isEssentiallySmooth {f : H → EReal} (hf : IsLegendre f) :
    IsEssentiallySmooth f := hf.1

theorem IsLegendre.isEssentiallyStrictlyConvex {f : H → EReal} (hf : IsLegendre f) :
    IsEssentiallyStrictlyConvex f := hf.2

/-- Adding a real constant preserves essential smoothness. -/
theorem isEssentiallySmooth_add_const_iff {f : H → EReal} (r : ℝ) :
    IsEssentiallySmooth (fun x ↦ f x + (r : EReal)) ↔ IsEssentiallySmooth f := by
  have hdom : {x : H | f x + (r : EReal) ≠ ⊤} = {x : H | f x ≠ ⊤} := by
    ext x; simp [EReal.add_eq_top_iff, EReal.coe_ne_top]
  have hsub : subdifferential (innerₗ H) (fun x ↦ f x + (r : EReal)) =
      subdifferential (innerₗ H) f := by
    funext x; ext y
    simpa [add_zero] using TauCeti.mem_subdifferential_add_affine_iff (innerₗ H) (f := f)
      (x := x) (q := 0) (c := r) (y := y)
  simp only [isEssentiallySmooth_iff, hdom, hsub]

/-- Adding a real constant preserves essential strict convexity. -/
theorem isEssentiallyStrictlyConvex_add_const_iff {f : H → EReal} (r : ℝ) :
    IsEssentiallyStrictlyConvex (fun x ↦ f x + (r : EReal)) ↔ IsEssentiallyStrictlyConvex f := by
  rw [isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
    isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate]
  have hconj : fenchelConjugate (innerₗ H) (fun x ↦ f x + (r : EReal)) =
      fun y ↦ fenchelConjugate (innerₗ H) f y + ((-r : ℝ) : EReal) := by
    funext y; rw [TauCeti.fenchelConjugate_add_const, EReal.coe_neg, sub_eq_add_neg]
  rw [hconj, isEssentiallySmooth_add_const_iff]

/-- Adding a real constant preserves the Legendre property. -/
theorem isLegendre_add_const_iff {f : H → EReal} (r : ℝ) :
    IsLegendre (fun x ↦ f x + (r : EReal)) ↔ IsLegendre f := by
  rw [isLegendre_iff, isLegendre_iff, isEssentiallySmooth_add_const_iff,
    isEssentiallyStrictlyConvex_add_const_iff]

/-- **Paramonotonicity of convex subdifferentials**: on any real inner product space, $\partial f$
is strictly monotone iff $\partial f$ is disjointly injective. -/
theorem isSetStrictlyMonotone_subdifferential_iff_isDisjointlyInjective (f : H → EReal) :
    IsSetStrictlyMonotone (subdifferential (innerₗ H) f) ↔
      IsDisjointlyInjective (subdifferential (innerₗ H) f) := by
  refine ⟨IsSetStrictlyMonotone.isDisjointlyInjective, fun hdisj x₁ x₂ y₁ y₂ h₁ h₂ hne ↦ ?_⟩
  have hmono : 0 ≤ ⟪x₁ - x₂, y₁ - y₂⟫_ℝ := by
    have h := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) h₂ h₁
    simp only [innerₗ_apply_apply] at h; rw [inner_sub_right]; linarith
  refine lt_of_le_of_ne hmono fun heq ↦ hne ?_
  have htop₂ : f x₂ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) h₂
  have hle₁ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) h₁ htop₂
  have hle₂ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) h₂
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) h₁)
  simp only [innerₗ_apply_apply] at hle₁ hle₂
  have hin : ⟪x₂ - x₁, y₁⟫_ℝ + ⟪x₁ - x₂, y₂⟫_ℝ = 0 := by
    rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_left]; rw [inner_sub_right] at heq; linarith
  exact MonotoneOperator.isDisjointlyInjective_iff.mp hdisj h₁
    (mem_subdifferential_of_toReal_eq h₁ htop₂ (by linarith))

/-- **Rockafellar–Wets strict monotonicity / strict convexity equivalence**: for $f \in \Gamma_0(H)$
on any real inner product space, $\partial f$ is strictly monotone iff the real representative
$x \mapsto (f(x))_{\mathbb{R}}$ is strictly convex on every convex subset of
$\mathrm{dom}(\partial f)$. -/
theorem InGamma0.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn {f : H → EReal}
    (hf : InGamma0 f) :
    IsSetStrictlyMonotone (subdifferential (innerₗ H) f) ↔
      ∀ s : Set H, Convex ℝ s → s ⊆ effectiveDomain (subdifferential (innerₗ H) f) →
        StrictConvexOn ℝ s (fun x ↦ (f x).toReal) := by
  rw [isSetStrictlyMonotone_subdifferential_iff_isDisjointlyInjective]
  constructor
  · intro hdisj s hs hsub
    refine ⟨hs, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
    set z : H := a • x + b • y; obtain ⟨w, hw⟩ := hsub (hs hx hy ha.le hb.le hab)
    obtain ⟨_, hx_sub⟩ := hsub hx; obtain ⟨_, hy_sub⟩ := hsub hy
    have hx_top : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hx_sub
    have hy_top : f y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy_sub
    have hconv := (TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot).2 hx_top hy_top
      ha.le hb.le hab
    simp only [smul_eq_mul] at hconv ⊢
    refine lt_of_le_of_ne hconv fun heq ↦ hne ?_
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw hx_top
    have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw hy_top
    simp only [innerₗ_apply_apply] at h1 h2
    have hlin : a * ⟪x - z, w⟫_ℝ + b * ⟪y - z, w⟫_ℝ = 0 := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left,
        show a • (x - z) + b • (y - z) = 0 by
          simp only [z, smul_sub]
          rw [show a • x - a • (a • x + b • y) + (b • y - b • (a • x + b • y)) =
            (a • x + b • y) - (a + b) • (a • x + b • y) by rw [add_smul]; abel,
            hab, one_smul, sub_self],
        inner_zero_left]
    have hfz_ab : a * (f z).toReal + b * (f z).toReal = (f z).toReal := by
      rw [← add_mul, hab, one_mul]
    have h1_eq : (f z).toReal + ⟪x - z, w⟫_ℝ = (f x).toReal :=
      le_antisymm h1 (le_of_not_gt fun hlt ↦ by
        nlinarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left h2 hb.le])
    have h2_eq : (f z).toReal + ⟪y - z, w⟫_ℝ = (f y).toReal :=
      le_antisymm h2 (le_of_not_gt fun hlt ↦ by
        nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_lt_mul_of_pos_left hlt hb])
    exact MonotoneOperator.isDisjointlyInjective_iff.mp hdisj
      (mem_subdifferential_of_toReal_eq hw hx_top h1_eq)
      (mem_subdifferential_of_toReal_eq hw hy_top h2_eq)
  · intro hstrict
    rw [MonotoneOperator.isDisjointlyInjective_iff]; intro x y w hx hy; by_contra hne
    have hx_top : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hx
    have hy_top : f y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy
    have hxy_eq : (f y).toReal = (f x).toReal + ⟪y - x, w⟫_ℝ := by
      have hxy1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hx hy_top
      have hxy2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy hx_top
      simp only [innerₗ_apply_apply] at hxy1 hxy2
      rw [show x - y = -(y - x) by abel, inner_neg_left] at hxy2; linarith
    have hseg_lin : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (f (a • x + b • y)).toReal = a * (f x).toReal + b * (f y).toReal ∧
          w ∈ subdifferential (innerₗ H) f (a • x + b • y) := fun a b ha hb hab ↦ by
      set z : H := a • x + b • y
      have hz_top : f z ≠ ⊤ :=
        (TauCeti.convex_setOf_ne_top hf.convex_epigraph) hx_top hy_top ha hb hab
      have hconv := (TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot).2 hx_top hy_top
        ha hb hab
      simp only [smul_eq_mul] at hconv
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hx hz_top
      have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy hz_top
      simp only [innerₗ_apply_apply] at h1 h2
      have hlin : a * ⟪z - x, w⟫_ℝ + b * ⟪z - y, w⟫_ℝ = 0 := by
        rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left,
          show a • (z - x) + b • (z - y) = 0 by
            simp only [z, smul_sub]
            rw [show a • (a • x + b • y) - a • x + (b • (a • x + b • y) - b • y) =
              (a + b) • (a • x + b • y) - (a • x + b • y) by rw [add_smul]; abel,
              hab, one_smul, sub_self],
          inner_zero_left]
      have hzeq : (f z).toReal = a * (f x).toReal + b * (f y).toReal := le_antisymm hconv <| by
        have : a * (f z).toReal + b * (f z).toReal = (f z).toReal := by rw [← add_mul, hab, one_mul]
        nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
      have hzx : (f x).toReal + ⟪z - x, w⟫_ℝ = (f z).toReal := by
        have hdiff : z - x = b • (y - x) := by
          simp only [z, smul_sub]
          rw [show a • x + b • y - x = b • y - (1 - a) • x by rw [sub_smul, one_smul]; abel,
            show (1 - a : ℝ) = b by linarith]
        rw [hdiff, real_inner_smul_left, hzeq, hxy_eq]
        have : a * (f x).toReal + b * (f x).toReal = (f x).toReal := by rw [← add_mul, hab, one_mul]
        linarith
      exact ⟨hzeq, mem_subdifferential_of_toReal_eq hx hz_top hzx⟩
    have hsc := hstrict (segment ℝ x y) (convex_segment x y)
      (fun _ ⟨a, b, ha, hb, hab, hz⟩ ↦ hz ▸ ⟨w, (hseg_lin a b ha hb hab).2⟩)
    have hlt := hsc.2 (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) hne
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    simp only [smul_eq_mul] at hlt
    exact lt_irrefl _ (hlt.trans_eq
      (hseg_lin 2⁻¹ 2⁻¹ (by norm_num) (by norm_num) (by norm_num)).1.symm)

section CompleteLegendre

variable [CompleteSpace H]

/-- Duality between essential smoothness and essential strict convexity on $\Gamma_0(H)$:
$f$ is essentially smooth iff $f^\star$ is essentially strictly convex. -/
theorem InGamma0.isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate
    {f : H → EReal} (hf : InGamma0 f) :
    IsEssentiallySmooth f ↔
      IsEssentiallyStrictlyConvex (TauCeti.fenchelConjugate (innerₗ H) f) := by
  rw [isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate, hf.biconjugate_eq]

/-- Self-duality of Legendre functions on $\Gamma_0(H)$: $f^\star$ is Legendre iff $f$ is Legendre.
-/
theorem InGamma0.isLegendre_fenchelConjugate_iff {f : H → EReal} (hf : InGamma0 f) :
    IsLegendre (TauCeti.fenchelConjugate (innerₗ H) f) ↔ IsLegendre f := by
  rw [isLegendre_iff, isLegendre_iff,
    ← hf.isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate,
    ← isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate, and_comm]

/-- For $f \in \Gamma_0(H)$ on a complete Hilbert space, $\partial f$ is disjointly injective iff
$\partial f^\star$ is at most single-valued. -/
theorem InGamma0.isDisjointlyInjective_subdifferential_iff_isAtMostSingleValued_fenchelConjugate
    {f : H → EReal} (hf : InGamma0 f) :
    IsDisjointlyInjective (subdifferential (innerₗ H) f) ↔
      IsAtMostSingleValued
        (subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f)) := by
  have hop : MonotoneOperator.opInv (subdifferential (innerₗ H) f) =
      subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) := by
    funext y; ext x; exact (hf.mem_subdifferential_fenchelConjugate_iff).symm
  rw [MonotoneOperator.isDisjointlyInjective_def, hop]

/-- On a complete real Hilbert space, every essentially strictly convex $\Gamma_0(H)$ functional has
a strictly monotone subdifferential. -/
theorem InGamma0.isSetStrictlyMonotone_subdifferential_of_isEssentiallyStrictlyConvex
    {f : H → EReal} (hf : InGamma0 f) (h : IsEssentiallyStrictlyConvex f) :
    IsSetStrictlyMonotone (subdifferential (innerₗ H) f) :=
  (isSetStrictlyMonotone_subdifferential_iff_isDisjointlyInjective f).mpr <|
    hf.isDisjointlyInjective_subdifferential_iff_isAtMostSingleValued_fenchelConjugate.mpr h.2

end CompleteLegendre

section FiniteDimensionalLegendre

variable [FiniteDimensional ℝ H]

/-- In finite dimensions, if $f \in \Gamma_0(H)$ has at-most-single-valued subdifferential, then
the interior of its effective domain is nonempty. -/
theorem InGamma0.nonempty_interior_effDom_of_isAtMostSingleValued_subdifferential {f : H → EReal}
    (hf : InGamma0 f) (hsv : IsAtMostSingleValued (subdifferential (innerₗ H) f)) :
    (interior {x : H | f x ≠ ⊤}).Nonempty := by
  let D : Set H := {x : H | f x ≠ ⊤}
  rw [(TauCeti.convex_setOf_ne_top hf.convex_epigraph).interior_nonempty_iff_affineSpan_eq_top]
  by_contra hne_top
  have hdir_ne : (affineSpan ℝ D).direction ≠ ⊤ := fun hdir ↦ hne_top <| by
    obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : z -ᵥ x₀ ∈ (affineSpan ℝ D).direction := by rw [hdir]; trivial
    simpa only [vsub_vadd] using
      AffineSubspace.vadd_mem_of_mem_direction hz (subset_affineSpan ℝ D hx₀)
  obtain ⟨v, hv_orth, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦
    hdir_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  let x : H := proximalOp f 1 0; let y : H := ((1 : ℝ≥0) : ℝ)⁻¹ • (0 - x)
  have hy : y ∈ subdifferential (innerₗ H) f x :=
    smul_sub_proximalOp_mem_subdifferential hf.isProperPotential hf.convex_epigraph
      hf.lowerSemicontinuous zero_lt_one 0
  have hx_D : x ∈ D := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy
  have hyv : y + v ∈ subdifferential (innerₗ H) f x :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf.ne_bot hx_D).mpr
      fun x' hx' ↦ by
        have hdiff_mem : x' - x ∈ (affineSpan ℝ D).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hx')
            (subset_affineSpan ℝ D hx_D)
        have horth : ⟪x' - x, v⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hdiff_mem hv_orth
        have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy hx'
        simp only [innerₗ_apply_apply] at hle ⊢
        rwa [inner_add_right, horth, add_zero]
  exact hv_ne (add_left_cancel ((hsv x hyv hy).trans (add_zero y).symm))

/-- In finite dimensions, $f \in \Gamma_0(H)$ is essentially smooth iff $\partial f$ is at most
single-valued. -/
theorem InGamma0.isEssentiallySmooth_iff_isAtMostSingleValued_subdifferential {f : H → EReal}
    (hf : InGamma0 f) :
    IsEssentiallySmooth f ↔ IsAtMostSingleValued (subdifferential (innerₗ H) f) :=
  ⟨fun h ↦ h.2, fun hsv ↦ ⟨hf.nonempty_interior_effDom_of_isAtMostSingleValued_subdifferential hsv,
    hsv⟩⟩

/-- In finite dimensions, $f \in \Gamma_0(H)$ is essentially strictly convex iff $\partial f$ is
strictly monotone. -/
theorem InGamma0.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential
    {f : H → EReal} (hf : InGamma0 f) :
    IsEssentiallyStrictlyConvex f ↔ IsSetStrictlyMonotone (subdifferential (innerₗ H) f) := by
  rw [isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
    hf.fenchelConjugate.isEssentiallySmooth_iff_isAtMostSingleValued_subdifferential,
    ← hf.isDisjointlyInjective_subdifferential_iff_isAtMostSingleValued_fenchelConjugate,
    isSetStrictlyMonotone_subdifferential_iff_isDisjointlyInjective]

/-- Four-way finite-dimensional equivalence for essential strict convexity of $f \in \Gamma_0(H)$:
essential strict convexity, strict monotonicity of $\partial f$, disjoint injectivity of
$\partial f$, and at-most-single-valuedness of $\partial f^\star$. -/
theorem InGamma0.isEssentiallyStrictlyConvex_tfae {f : H → EReal} (hf : InGamma0 f) :
    List.TFAE [IsEssentiallyStrictlyConvex f,
      IsSetStrictlyMonotone (subdifferential (innerₗ H) f),
      IsDisjointlyInjective (subdifferential (innerₗ H) f),
      IsAtMostSingleValued
        (subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f))] := by
  refine List.tfae_of_forall (b := IsDisjointlyInjective (subdifferential (innerₗ H) f))
    fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hf.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential.trans
      (isSetStrictlyMonotone_subdifferential_iff_isDisjointlyInjective f)
  · exact isSetStrictlyMonotone_subdifferential_iff_isDisjointlyInjective f
  · exact Iff.rfl
  · exact hf.isDisjointlyInjective_subdifferential_iff_isAtMostSingleValued_fenchelConjugate.symm

end FiniteDimensionalLegendre

end LegendreDefs

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- The quadratic potential $q(x) = \frac{1}{2}\|x\|^2$ is essentially smooth. -/
theorem isEssentiallySmooth_halfNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsEssentiallySmooth (halfNormSq : H → EReal) :=
  ⟨by rw [eq_univ_of_forall (s := {x : H | (halfNormSq : H → EReal) x ≠ ⊤}) halfNormSq_ne_top,
      interior_univ]; exact ⟨0, mem_univ 0⟩,
    fun x ↦ by rw [subdifferential_halfNormSq]; exact Set.subsingleton_singleton⟩

/-- The quadratic potential $q(x) = \frac{1}{2}\|x\|^2$ is essentially strictly convex. -/
theorem isEssentiallyStrictlyConvex_halfNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsEssentiallyStrictlyConvex (halfNormSq : H → EReal) := by
  rw [isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
    fenchelConjugate_halfNormSq]
  exact isEssentiallySmooth_halfNormSq

/-- The quadratic potential $q(x) = \frac{1}{2}\|x\|^2$ is Legendre. -/
theorem isLegendre_halfNormSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsLegendre (halfNormSq : H → EReal) :=
  ⟨isEssentiallySmooth_halfNormSq, isEssentiallyStrictlyConvex_halfNormSq⟩

/-- The zero functional $x \mapsto 0$ belongs to $\Gamma_0(E)$. -/
theorem inGamma0_const_zero {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] :
    InGamma0 (fun _ : E ↦ (0 : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩,
    continuous_const.lowerSemicontinuous, fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ _ _ ha hb _ ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at h₁ h₂ ⊢
  nlinarith

/-- On any real inner product space, the Fenchel conjugate of the zero functional is the indicator
$\delta_{\{0\}}$. -/
@[simp] theorem fenchelConjugate_const_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    fenchelConjugate (innerₗ H) (fun _ : H ↦ (0 : EReal)) = charIndicator ({0} : Set H) := by
  funext y; rw [TauCeti.fenchelConjugate_apply]
  by_cases hy : y = 0
  · subst hy; simp
  · rw [charIndicator_of_notMem (S := ({0} : Set H)) (by simpa using hy)]
    refine eq_top_iff.mpr (EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_)
    have hyn : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    refine le_trans ?_ (le_iSup (fun x : H ↦ ((innerₗ H x y : ℝ) : EReal) - 0)
      (((r + 1) / ‖y‖ ^ 2) • y))
    rw [sub_zero, innerₗ_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hyn.ne', EReal.coe_le_coe_iff]; linarith

/-- On any real inner product space, the subdifferential of the zero functional is identically
$\{0\}$. -/
@[simp] theorem subdifferential_const_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) :
    subdifferential (innerₗ H) (fun _ : H ↦ (0 : EReal)) x = {0} := by
  ext y
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, fenchelConjugate_const_zero,
    zero_add, mem_singleton_iff]
  by_cases hy : y = 0
  · subst hy; simp
  · simp [hy]

/-- The zero functional $x \mapsto 0$ is essentially smooth on any real inner product space. -/
theorem isEssentiallySmooth_const_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsEssentiallySmooth (fun _ : H ↦ (0 : EReal)) :=
  ⟨by rw [eq_univ_of_forall (s := {x : H | (0 : EReal) ≠ ⊤}) (fun _ ↦ EReal.coe_ne_top 0),
      interior_univ]; exact ⟨0, mem_univ 0⟩,
    fun x ↦ by rw [subdifferential_const_zero]; exact Set.subsingleton_singleton⟩

/-- On any nontrivial normed real vector space, the zero functional is not coercive. -/
theorem not_isCoercive_const_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsCoercive (fun _ : E ↦ (0 : EReal)) := by
  rw [isCoercive_iff_forall_exists]; intro h; obtain ⟨R, hR⟩ := h 1
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h10 := hR ((max R 0 / ‖v‖) • v) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ max R 0 / ‖v‖),
      div_mul_cancel₀ _ hvn.ne']; exact le_max_left R 0)
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h10; linarith

/-- On any nontrivial normed real vector space, the zero functional is not supercoercive. -/
theorem not_isSupercoercive_const_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsSupercoercive (fun _ : E ↦ (0 : EReal)) :=
  fun h ↦ not_isCoercive_const_zero h.isCoercive

/-- On any nontrivial real inner product space, the zero functional is not essentially strictly
convex. -/
theorem not_isEssentiallyStrictlyConvex_const_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ¬ IsEssentiallyStrictlyConvex (fun _ : H ↦ (0 : EReal)) := by
  rw [isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
    fenchelConjugate_const_zero, isEssentiallySmooth_iff]
  rintro ⟨⟨x, hx⟩, -⟩
  rw [setOf_charIndicator_ne_top, interior_singleton_zero_eq_empty] at hx; exact hx

/-- On any nontrivial real inner product space, the zero functional is not Legendre. -/
theorem not_isLegendre_const_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] : ¬ IsLegendre (fun _ : H ↦ (0 : EReal)) :=
  fun h ↦ not_isEssentiallyStrictlyConvex_const_zero h.isEssentiallyStrictlyConvex

/-- The characteristic indicator $\delta_{\{0\}}$ belongs to $\Gamma_0(E)$ on any normed space. -/
theorem inGamma0_charIndicator_singleton_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : InGamma0 (charIndicator ({0} : Set E)) :=
  inGamma0_charIndicator_iff.mpr ⟨singleton_nonempty 0, isClosed_singleton, convex_singleton 0⟩

/-- On any real inner product space, the Fenchel conjugate of $\delta_{\{0\}}$ is the zero
functional. -/
theorem fenchelConjugate_charIndicator_singleton_zero {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    fenchelConjugate (innerₗ H) (charIndicator ({0} : Set H)) = fun _ : H ↦ (0 : EReal) := by
  funext y
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_) ?_
  · by_cases hx : x = 0
    · subst hx; simp
    · rw [charIndicator_of_notMem (S := ({0} : Set H)) (by simpa using hx), EReal.sub_top]
      exact bot_le
  · simpa using TauCeti.sub_le_fenchelConjugate (innerₗ H) (charIndicator ({0} : Set H)) 0 y

/-- The indicator $\delta_{\{0\}}$ is supercoercive on any seminormed additive group. -/
theorem isSupercoercive_charIndicator_singleton_zero {E : Type*} [SeminormedAddCommGroup E] :
    IsSupercoercive (charIndicator ({0} : Set E)) := fun _ ↦
  ⟨1, fun x hx ↦ by
    have hne : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx; linarith
    rw [charIndicator_of_notMem (S := ({0} : Set E)) (by simpa using hne)]; exact le_top⟩

/-- The indicator $\delta_{\{0\}}$ is coercive on any seminormed additive group. -/
theorem isCoercive_charIndicator_singleton_zero {E : Type*} [SeminormedAddCommGroup E] :
    IsCoercive (charIndicator ({0} : Set E)) :=
  isSupercoercive_charIndicator_singleton_zero.isCoercive

/-- The indicator $\delta_{\{0\}}$ is essentially strictly convex on any real inner product space.
-/
theorem isEssentiallyStrictlyConvex_charIndicator_singleton_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsEssentiallyStrictlyConvex (charIndicator ({0} : Set H)) := by
  rw [isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
    fenchelConjugate_charIndicator_singleton_zero]
  exact isEssentiallySmooth_const_zero

/-- On any nontrivial real inner product space, $\delta_{\{0\}}$ is not essentially smooth. -/
theorem not_isEssentiallySmooth_charIndicator_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ¬ IsEssentiallySmooth (charIndicator ({0} : Set H)) := by
  rw [isEssentiallySmooth_iff]; rintro ⟨⟨x, hx⟩, -⟩
  rw [setOf_charIndicator_ne_top, interior_singleton_zero_eq_empty] at hx; exact hx

/-- On any nontrivial real inner product space, $\delta_{\{0\}}$ is not Legendre. -/
theorem not_isLegendre_charIndicator_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ¬ IsLegendre (charIndicator ({0} : Set H)) :=
  fun h ↦ not_isEssentiallySmooth_charIndicator_singleton_zero h.isEssentiallySmooth

end Witnesses

end VariationalAnalysis
