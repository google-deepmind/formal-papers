/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.RadialPoisson.HalfPlane
public import PaperLib.Analysis.Complex.RadialPoisson.HalfPlaneBoundary
public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicAlgebra

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Osgood's Theorem and Two-Variable Upper Half-Plane Radial-Limit Algebras

Proves Osgood's joint holomorphicity theorem on open product domains $G \times V \subseteq
\mathbb{C}^2$ and develops the two-variable upper half-plane Banach algebras
$H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$, $C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)$, and
$C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)$ with 2D Poisson shift convolution and witnesses.

## Main declarations
* `Complex.continuousOn_prod_of_bdd_separately_differentiableOn`,
  `Complex.differentiableOn_prod_of_bdd_separately_differentiableOn`,
  `Complex.differentiableOn_of_tendsto_of_norm_le`.
* `Complex.HalfPlaneRadialTwoAlg`, `Complex.HalfPlaneContBoundaryTwoAlg`,
  `Complex.HalfPlaneVanishingTwoAlg`, `Complex.uhpShiftTwo_ofReal_eq_poissonConv`.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Bornology BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Complex

open PaperLib.Analysis.Complex

/-! ### Osgood's Theorem for Bounded Separately Holomorphic Functions -/

section Osgood
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {G V : Set ℂ} {f : ℂ × ℂ → E}

private lemma norm_sub_le_of_bdd_differentiableOn_two_ball {g : ℂ → E} {z₀ : ℂ} {r C : ℝ}
    (hr : 0 < r) (hd : DifferentiableOn ℂ g (ball z₀ (2 * r)))
    (hC : ∀ ζ ∈ ball z₀ (2 * r), ‖g ζ‖ ≤ C) {u v : ℂ}
    (hu : u ∈ closedBall z₀ r) (hv : v ∈ closedBall z₀ r) :
    ‖g u - g v‖ ≤ (2 * C / r) * ‖u - v‖ := by
  have hsub : ∀ w ∈ closedBall z₀ r, closedBall w (r / 2) ⊆ ball z₀ (2 * r) := fun w hw ζ hζ ↦
    mem_ball.mpr ((dist_triangle ζ w z₀).trans_lt
      ((add_le_add (mem_closedBall.mp hζ) (mem_closedBall.mp hw)).trans_lt (by linarith)))
  have hderiv : ∀ w ∈ closedBall z₀ r, ‖deriv g w‖ ≤ 2 * C / r := fun w hw ↦ by
    have hw_sub := hsub w hw
    have hd_cl : DiffContOnCl ℂ g (ball w (r / 2)) :=
      ⟨hd.mono (ball_subset_closedBall.trans hw_sub), hd.continuousOn.mono
        ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans hw_sub)⟩
    exact (norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) hd_cl
      fun ζ hζ ↦ hC ζ (hw_sub (sphere_subset_closedBall hζ))).trans_eq (by ring)
  exact (convex_closedBall z₀ r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ hd.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by linarith : r < 2 * r))))) hderiv hv hu

/-- **Osgood's joint continuity lemma (locally bounded version)** on $G \times V$. -/
theorem continuousOn_prod_of_locally_bdd_separately_differentiableOn
    (hG : IsOpen G) (hV : IsOpen V)
    (hbdd : ∀ p ∈ G ×ˢ V, ∃ U ∈ 𝓝 p, ∃ M : ℝ, ∀ q ∈ U ∩ (G ×ˢ V), ‖f q‖ ≤ M)
    (hf₁ : ∀ w ∈ V, DifferentiableOn ℂ (fun z ↦ f (z, w)) G)
    (hf₂ : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) : ContinuousOn f (G ×ˢ V) := by
  intro p₀ hp₀; refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨U, hU_nhds, M₀, hM₀⟩ := hbdd p₀ hp₀
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU_nhds ((hG.prod hV).mem_nhds hp₀))
  have hr : 0 < δ / 3 := by positivity
  have h2r : 0 < 2 * (δ / 3) := by positivity
  let C : ℝ := max M₀ 0
  have hball_sub : ball p₀.1 (2 * (δ / 3)) ×ˢ ball p₀.2 (2 * (δ / 3)) ⊆ U ∩ (G ×ˢ V) :=
    fun ⟨z, w⟩ ⟨hz, hw⟩ ↦ hδ_sub (mem_ball.mpr (by
      rw [Prod.dist_eq]
      exact max_lt ((mem_ball.mp hz).trans (by linarith)) ((mem_ball.mp hw).trans (by linarith))))
  have hG_sub : ball p₀.1 (2 * (δ / 3)) ⊆ G := fun z hz ↦
    (hball_sub (mk_mem_prod hz (mem_ball_self h2r))).2.1
  have hV_sub : ball p₀.2 (2 * (δ / 3)) ⊆ V := fun w hw ↦
    (hball_sub (mk_mem_prod (mem_ball_self h2r) hw)).2.2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (show Tendsto (fun p : ℂ × ℂ ↦ (2 * C / (δ / 3)) * dist p.1 p₀.1 +
        (2 * C / (δ / 3)) * dist p.2 p₀.2) (𝓝 p₀) (𝓝 0) by
      simpa using (((continuous_fst.tendsto p₀).dist (tendsto_const_nhds (x := p₀.1))).const_mul
        (2 * C / (δ / 3))).add (((continuous_snd.tendsto p₀).dist
          (tendsto_const_nhds (x := p₀.2))).const_mul (2 * C / (δ / 3))))
  filter_upwards [ball_mem_nhds p₀ hr] with p hp
  have hp1 : p.1 ∈ closedBall p₀.1 (δ / 3) :=
    mem_closedBall.mpr ((le_max_left _ _).trans_lt (mem_ball.mp hp)).le
  have hp2 : p.2 ∈ closedBall p₀.2 (δ / 3) :=
    mem_closedBall.mpr ((le_max_right _ _).trans_lt (mem_ball.mp hp)).le
  have hp2_2r : p.2 ∈ ball p₀.2 (2 * (δ / 3)) :=
    mem_ball.mpr ((mem_closedBall.mp hp2).trans_lt (by linarith))
  have hstep1 : ‖f (p.1, p.2) - f (p₀.1, p.2)‖ ≤ (2 * C / (δ / 3)) * dist p.1 p₀.1 := by
    simpa only [dist_eq_norm] using norm_sub_le_of_bdd_differentiableOn_two_ball hr
      ((hf₁ p.2 (hV_sub hp2_2r)).mono hG_sub)
      (fun ζ hζ ↦ (hM₀ (ζ, p.2) (hball_sub (mk_mem_prod hζ hp2_2r))).trans (le_max_left M₀ 0))
      hp1 (mem_closedBall_self hr.le)
  have hstep2 : ‖f (p₀.1, p.2) - f (p₀.1, p₀.2)‖ ≤ (2 * C / (δ / 3)) * dist p.2 p₀.2 := by
    simpa only [dist_eq_norm] using norm_sub_le_of_bdd_differentiableOn_two_ball hr
      ((hf₂ p₀.1 hp₀.1).mono hV_sub)
      (fun ζ hζ ↦ (hM₀ (p₀.1, ζ) (hball_sub (mk_mem_prod (mem_ball_self h2r) hζ))).trans
        (le_max_left M₀ 0)) hp2 (mem_closedBall_self hr.le)
  calc ‖f p - f p₀‖ = ‖(f (p.1, p.2) - f (p₀.1, p.2)) + (f (p₀.1, p.2) - f (p₀.1, p₀.2))‖ := by
        simp
    _ ≤ (2 * C / (δ / 3)) * dist p.1 p₀.1 + (2 * C / (δ / 3)) * dist p.2 p₀.2 :=
        (norm_add_le _ _).trans (add_le_add hstep1 hstep2)

/-- **Osgood's joint continuity lemma (uniformly bounded version)** on $G \times V$. -/
theorem continuousOn_prod_of_bdd_separately_differentiableOn {M : ℝ}
    (hG : IsOpen G) (hV : IsOpen V) (hbdd : ∀ z ∈ G, ∀ w ∈ V, ‖f (z, w)‖ ≤ M)
    (hf₁ : ∀ w ∈ V, DifferentiableOn ℂ (fun z ↦ f (z, w)) G)
    (hf₂ : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) : ContinuousOn f (G ×ˢ V) :=
  continuousOn_prod_of_locally_bdd_separately_differentiableOn hG hV
    (fun _ _ ↦ ⟨univ, univ_mem, M, fun q ⟨_, hq⟩ ↦ hbdd q.1 hq.1 q.2 hq.2⟩) hf₁ hf₂

/-- **Osgood's analyticity theorem (locally bounded version)** into a complete space $E$. -/
theorem analyticOnNhd_prod_of_locally_bdd_separately_differentiableOn [CompleteSpace E]
    (hG : IsOpen G) (hV : IsOpen V)
    (hbdd : ∀ p ∈ G ×ˢ V, ∃ U ∈ 𝓝 p, ∃ M : ℝ, ∀ q ∈ U ∩ (G ×ˢ V), ‖f q‖ ≤ M)
    (hf₁ : ∀ w ∈ V, DifferentiableOn ℂ (fun z ↦ f (z, w)) G)
    (hf₂ : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) : AnalyticOnNhd ℂ f (G ×ˢ V) := by
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  have hc_e : ContinuousOn (f ∘ e) (e ⁻¹' (G ×ˢ V)) :=
    (continuousOn_prod_of_locally_bdd_separately_differentiableOn hG hV hbdd hf₁ hf₂).comp
      e.continuous.continuousOn (mapsTo_preimage _ _)
  have hana_e : AnalyticOnNhd ℂ (f ∘ e) (e ⁻¹' (G ×ˢ V)) := by
    refine hc_e.analyticOnNhd_of_differentiableAt_update ((hG.prod hV).preimage e.continuous)
      fun y hy ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (show (fun x ↦ (f ∘ e) (Function.update y 0 x)) = fun x ↦ f (x, y 1) by
        funext x; simp [e]) ▸ (hf₁ (y 1) hy.2).differentiableAt (hG.mem_nhds hy.1)
    · exact (show (fun x ↦ (f ∘ e) (Function.update y 1 x)) = fun x ↦ f (y 0, x) by
        funext x; simp [e]) ▸ (hf₂ (y 0) hy.1).differentiableAt (hV.mem_nhds hy.2)
  intro p hp
  have hcomp : ((f ∘ e) ∘ e.symm) = f := funext fun q ↦ congrArg f (e.apply_symm_apply q)
  exact hcomp ▸ (hana_e (e.symm p) (by simpa only [mem_preimage, e.apply_symm_apply])).comp
    (e.symm.analyticAt p)

/-- **Osgood's joint holomorphicity theorem (locally bounded version)** on $G \times V$. -/
theorem differentiableOn_prod_of_locally_bdd_separately_differentiableOn [CompleteSpace E]
    (hG : IsOpen G) (hV : IsOpen V)
    (hbdd : ∀ p ∈ G ×ˢ V, ∃ U ∈ 𝓝 p, ∃ M : ℝ, ∀ q ∈ U ∩ (G ×ˢ V), ‖f q‖ ≤ M)
    (hf₁ : ∀ w ∈ V, DifferentiableOn ℂ (fun z ↦ f (z, w)) G)
    (hf₂ : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) : DifferentiableOn ℂ f (G ×ˢ V) :=
  (analyticOnNhd_prod_of_locally_bdd_separately_differentiableOn hG hV
    hbdd hf₁ hf₂).differentiableOn

/-- **Osgood's analyticity theorem (uniformly bounded version)** on $G \times V$. -/
theorem analyticOnNhd_prod_of_bdd_separately_differentiableOn [CompleteSpace E] {M : ℝ}
    (hG : IsOpen G) (hV : IsOpen V) (hbdd : ∀ z ∈ G, ∀ w ∈ V, ‖f (z, w)‖ ≤ M)
    (hf₁ : ∀ w ∈ V, DifferentiableOn ℂ (fun z ↦ f (z, w)) G)
    (hf₂ : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) : AnalyticOnNhd ℂ f (G ×ˢ V) :=
  analyticOnNhd_prod_of_locally_bdd_separately_differentiableOn hG hV
    (fun _ _ ↦ ⟨univ, univ_mem, M, fun q ⟨_, hq⟩ ↦ hbdd q.1 hq.1 q.2 hq.2⟩) hf₁ hf₂

/-- **Osgood's joint holomorphicity theorem (uniformly bounded version)** on $G \times V$. -/
theorem differentiableOn_prod_of_bdd_separately_differentiableOn [CompleteSpace E] {M : ℝ}
    (hG : IsOpen G) (hV : IsOpen V) (hbdd : ∀ z ∈ G, ∀ w ∈ V, ‖f (z, w)‖ ≤ M)
    (hf₁ : ∀ w ∈ V, DifferentiableOn ℂ (fun z ↦ f (z, w)) G)
    (hf₂ : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) : DifferentiableOn ℂ f (G ×ˢ V) :=
  (analyticOnNhd_prod_of_bdd_separately_differentiableOn hG hV hbdd hf₁ hf₂).differentiableOn

/-- **Bounded pointwise limit of holomorphic functions** on open $G \subseteq \mathbb{C}$. -/
theorem differentiableOn_of_tendsto_of_norm_le (hG : IsOpen G) {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    {B : ℝ} (hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) G)
    (hF_bdd : ∀ n : ℕ, ∀ z ∈ G, ‖F n z‖ ≤ B)
    (hlim : ∀ z ∈ G, Tendsto (fun n ↦ F n z) atTop (𝓝 (g z))) : DifferentiableOn ℂ g G := by
  intro z₀ hz₀; obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hG z₀ hz₀
  have hr : 0 < R / 3 := by positivity
  have h2r_sub : ball z₀ (2 * (R / 3)) ⊆ G := fun ζ hζ ↦
    hR_sub ((mem_ball.mp hζ).trans (by linarith))
  have hcl_sub : closedBall z₀ (R / 3) ⊆ G := fun u hu ↦
    h2r_sub (mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (by linarith)))
  let L : ℝ := 2 * max B 0 / (R / 3) + 1
  have hL_pos : 0 < L := by positivity
  have hLip_F : ∀ n : ℕ, ∀ u ∈ closedBall z₀ (R / 3), ∀ v ∈ closedBall z₀ (R / 3),
      ‖F n u - F n v‖ ≤ L * dist u v := fun n u hu v hv ↦ by
    rw [dist_eq_norm]
    exact (norm_sub_le_of_bdd_differentiableOn_two_ball hr ((hF_diff n).mono h2r_sub)
      (fun ζ hζ ↦ (hF_bdd n ζ (h2r_sub hζ)).trans (le_max_left B 0)) hu hv).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hLip_g : ∀ u ∈ closedBall z₀ (R / 3), ∀ v ∈ closedBall z₀ (R / 3),
      ‖g u - g v‖ ≤ L * dist u v := fun u hu v hv ↦
    le_of_tendsto ((hlim u (hcl_sub hu)).sub (hlim v (hcl_sub hv))).norm
      (Eventually.of_forall fun n ↦ hLip_F n u hu v hv)
  have hunif : TendstoUniformlyOn F g atTop (ball z₀ (R / 3)) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨s, hs⟩ := (isCompact_closedBall z₀ (R / 3)).elim_finite_subcover
      (fun c : closedBall z₀ (R / 3) ↦ ball c.val (ε / (3 * L))) (fun _ ↦ isOpen_ball)
      (fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (by positivity)⟩)
    have hfin : ∀ᶠ n in atTop, ∀ c ∈ s, dist (F n c.val) (g c.val) < ε / 3 := by
      rw [Filter.eventually_all_finset]
      exact fun c _ ↦ Metric.tendsto_nhds.mp (hlim c.val (hcl_sub c.property)) (ε / 3)
          (by positivity)
    filter_upwards [hfin] with n hn u hu
    have hu_cl : u ∈ closedBall z₀ (R / 3) := ball_subset_closedBall hu
    obtain ⟨c, hcs, huc⟩ := mem_iUnion₂.mp (hs hu_cl)
    have hLd : L * dist u c.val < ε / 3 :=
      (mul_lt_mul_of_pos_left (mem_ball.mp huc) hL_pos).trans_eq (by field_simp)
    exact (dist_triangle4 (g u) (g c.val) (F n c.val) (F n u)).trans_lt
      ((add_lt_add (add_lt_add (by rw [dist_eq_norm]; exact
          (hLip_g u hu_cl c.val c.property).trans_lt hLd)
        (by rw [dist_comm]; exact hn c hcs))
        (by rw [dist_comm, dist_eq_norm]; exact
            (hLip_F n u hu_cl c.val c.property).trans_lt hLd)).trans_eq
        (by ring))
  have hd_ball := hunif.differentiableOn
    (Eventually.of_forall fun n ↦ (hF_diff n).mono (ball_subset_closedBall.trans hcl_sub))
    isOpen_ball
  exact (hd_ball.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt

end Osgood

/-! ### Two-Variable Upper Half-Plane Domains and Zero Extension -/

local notation "UHP2Lp" => lp (fun _ : closedUpperHalfPlane × closedUpperHalfPlane ↦ ℂ) ∞

/-- The open upper half-plane bidomain $\mathbb{C}_+^2 = \mathbb{C}_+ \times \mathbb{C}_+$. -/
def openUpperHalfPlaneSq : Set (ℂ × ℂ) :=
  UpperHalfPlane.upperHalfPlaneSet ×ˢ UpperHalfPlane.upperHalfPlaneSet

lemma openUpperHalfPlaneSq_def : openUpperHalfPlaneSq =
    UpperHalfPlane.upperHalfPlaneSet ×ˢ UpperHalfPlane.upperHalfPlaneSet := by rfl

@[simp, grind =] lemma mem_openUpperHalfPlaneSq_iff {p : ℂ × ℂ} :
    p ∈ openUpperHalfPlaneSq ↔
      p.1 ∈ UpperHalfPlane.upperHalfPlaneSet ∧ p.2 ∈ UpperHalfPlane.upperHalfPlaneSet := by rfl

/-- `Complex.openUpperHalfPlaneSq` is an open subset of `ℂ × ℂ`. -/
theorem isOpen_openUpperHalfPlaneSq : IsOpen openUpperHalfPlaneSq :=
  UpperHalfPlane.isOpen_upperHalfPlaneSet.prod UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- The closed upper half-plane bidomain $\overline{\mathbb{C}_+}^2$. -/
def closedUpperHalfPlaneSq : Set (ℂ × ℂ) := closedUpperHalfPlane ×ˢ closedUpperHalfPlane

lemma closedUpperHalfPlaneSq_def :
    closedUpperHalfPlaneSq = closedUpperHalfPlane ×ˢ closedUpperHalfPlane := by rfl

@[simp, grind =] lemma mem_closedUpperHalfPlaneSq_iff {p : ℂ × ℂ} :
    p ∈ closedUpperHalfPlaneSq ↔ p.1 ∈ closedUpperHalfPlane ∧ p.2 ∈ closedUpperHalfPlane := by rfl

/-- `Complex.closedUpperHalfPlaneSq` is a closed subset of `ℂ × ℂ`. -/
theorem isClosed_closedUpperHalfPlaneSq : IsClosed closedUpperHalfPlaneSq :=
  isClosed_closedUpperHalfPlane.prod isClosed_closedUpperHalfPlane

/-- The closure of `Complex.openUpperHalfPlaneSq` equals `Complex.closedUpperHalfPlaneSq`. -/
theorem closure_openUpperHalfPlaneSq : closure openUpperHalfPlaneSq = closedUpperHalfPlaneSq := by
  rw [openUpperHalfPlaneSq_def, closedUpperHalfPlaneSq_def, closure_prod_eq,
    closedUpperHalfPlane_def]

lemma openUpperHalfPlaneSq_subset_closedUpperHalfPlaneSq :
    openUpperHalfPlaneSq ⊆ closedUpperHalfPlaneSq := closure_openUpperHalfPlaneSq ▸ subset_closure

/-- Extension by zero to `ℂ × ℂ` of `Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ`. -/
noncomputable def uhpTwoZeroExtend
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) (p : ℂ × ℂ) : ℂ := by
  classical
  exact if hp : p ∈ closedUpperHalfPlaneSq then
    Φ (⟨p.1, (mem_closedUpperHalfPlaneSq_iff.mp hp).1⟩,
      ⟨p.2, (mem_closedUpperHalfPlaneSq_iff.mp hp).2⟩) else 0

lemma uhpTwoZeroExtend_def (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) (p : ℂ × ℂ) :
    uhpTwoZeroExtend Φ p = by
      classical
      exact if hp : p ∈ closedUpperHalfPlaneSq then
        Φ (⟨p.1, (mem_closedUpperHalfPlaneSq_iff.mp hp).1⟩,
          ⟨p.2, (mem_closedUpperHalfPlaneSq_iff.mp hp).2⟩) else 0 := by rfl

@[grind =] lemma uhpTwoZeroExtend_of_mem (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ)
    {p : ℂ × ℂ} (hp : p ∈ closedUpperHalfPlaneSq) :
    uhpTwoZeroExtend Φ p = Φ (⟨p.1, (mem_closedUpperHalfPlaneSq_iff.mp hp).1⟩,
      ⟨p.2, (mem_closedUpperHalfPlaneSq_iff.mp hp).2⟩) := by
  classical rw [uhpTwoZeroExtend_def, dite_eq_left hp]

@[grind =] lemma uhpTwoZeroExtend_of_notMem (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ)
    {p : ℂ × ℂ} (hp : p ∉ closedUpperHalfPlaneSq) : uhpTwoZeroExtend Φ p = 0 := by
  classical rw [uhpTwoZeroExtend_def, dite_eq_right hp]

@[simp, grind =] lemma uhpTwoZeroExtend_coe (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ)
    (z w : closedUpperHalfPlane) : uhpTwoZeroExtend Φ (z.val, w.val) = Φ (z, w) :=
  uhpTwoZeroExtend_of_mem Φ (mem_closedUpperHalfPlaneSq_iff.mpr ⟨z.property, w.property⟩)

lemma uhpTwoZeroExtend_coe_right (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ)
    (z : ℂ) (w : closedUpperHalfPlane) :
    uhpTwoZeroExtend Φ (z, w.val) = uhpZeroExtend (fun u ↦ Φ (u, w)) z := by
  by_cases hz : z ∈ closedUpperHalfPlane
  · rw [uhpTwoZeroExtend_of_mem Φ (mem_closedUpperHalfPlaneSq_iff.mpr ⟨hz, w.property⟩),
      uhpZeroExtend_of_mem _ hz]
  · rw [uhpTwoZeroExtend_of_notMem Φ fun h ↦ hz (mem_closedUpperHalfPlaneSq_iff.mp h).1,
      uhpZeroExtend_of_notMem _ hz]

lemma uhpTwoZeroExtend_coe_left (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ)
    (z : closedUpperHalfPlane) (w : ℂ) :
    uhpTwoZeroExtend Φ (z.val, w) = uhpZeroExtend (fun v ↦ Φ (z, v)) w := by
  by_cases hw : w ∈ closedUpperHalfPlane
  · rw [uhpTwoZeroExtend_of_mem Φ (mem_closedUpperHalfPlaneSq_iff.mpr ⟨z.property, hw⟩),
      uhpZeroExtend_of_mem _ hw]
  · rw [uhpTwoZeroExtend_of_notMem Φ fun h ↦ hw (mem_closedUpperHalfPlaneSq_iff.mp h).2,
      uhpZeroExtend_of_notMem _ hw]

/-! ### The Two-Variable Radial-Limit Algebra $H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$ -/
private def invAddOne (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma invAddOne_pos (n : ℕ) : 0 < invAddOne n := by dsimp [invAddOne]; positivity

private lemma tendsto_invAddOne_nhdsGT : Tendsto invAddOne atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall invAddOne_pos)

private def uhpSliceLp (ι : closedUpperHalfPlane → closedUpperHalfPlane × closedUpperHalfPlane)
    (Φ : UHP2Lp) : lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞ :=
  ⟨fun u ↦ Φ (ι u), memℓp_infty ⟨‖Φ‖, by
    rintro _ ⟨u, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero Φ (ι u)⟩⟩

private lemma continuous_uhpSliceLp
    (ι : closedUpperHalfPlane → closedUpperHalfPlane × closedUpperHalfPlane) :
    Continuous (uhpSliceLp ι) :=
  (LipschitzWith.of_dist_le_mul fun Φ Ψ ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      lp.norm_le_of_forall_le (norm_nonneg (Φ - Ψ)) fun u ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero (Φ - Ψ) (ι u) :
    LipschitzWith 1 (uhpSliceLp ι)).continuous

/-- Membership predicate for $H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$ on `closedUpperHalfPlane`. -/
def MemHalfPlaneRadialTwo (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) : Prop :=
  Memℓp Φ ∞ ∧ DifferentiableOn ℂ (uhpTwoZeroExtend Φ) openUpperHalfPlaneSq ∧
    (∀ z w, Tendsto (fun t : ℝ ↦ if ht : 0 < t then Φ (shiftClosedUHP z ht.le, w) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Φ (z, w)))) ∧
    (∀ z w, Tendsto (fun t : ℝ ↦ if ht : 0 < t then Φ (z, shiftClosedUHP w ht.le) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Φ (z, w))))

lemma memHalfPlaneRadialTwo_iff (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    MemHalfPlaneRadialTwo Φ ↔
      Memℓp Φ ∞ ∧ DifferentiableOn ℂ (uhpTwoZeroExtend Φ) openUpperHalfPlaneSq ∧
        (∀ z w, Tendsto (fun t : ℝ ↦ if ht : 0 < t then Φ (shiftClosedUHP z ht.le, w) else 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (Φ (z, w)))) ∧
        (∀ z w, Tendsto (fun t : ℝ ↦ if ht : 0 < t then Φ (z, shiftClosedUHP w ht.le) else 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (Φ (z, w)))) := by rfl

section Projections
variable {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
lemma MemHalfPlaneRadialTwo.memℓp (hΦ : MemHalfPlaneRadialTwo Φ) : Memℓp Φ ∞ := hΦ.1

lemma MemHalfPlaneRadialTwo.differentiableOn (hΦ : MemHalfPlaneRadialTwo Φ) :
    DifferentiableOn ℂ (uhpTwoZeroExtend Φ) openUpperHalfPlaneSq := hΦ.2.1

lemma MemHalfPlaneRadialTwo.tendsto_vertical_left (hΦ : MemHalfPlaneRadialTwo Φ)
    (z w : closedUpperHalfPlane) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then Φ (shiftClosedUHP z ht.le, w) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Φ (z, w))) := hΦ.2.2.1 z w

lemma MemHalfPlaneRadialTwo.tendsto_vertical_right (hΦ : MemHalfPlaneRadialTwo Φ)
    (z w : closedUpperHalfPlane) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then Φ (z, shiftClosedUHP w ht.le) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Φ (z, w))) := hΦ.2.2.2 z w

lemma MemHalfPlaneRadialTwo.exists_norm_le (hΦ : MemHalfPlaneRadialTwo Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : closedUpperHalfPlane × closedUpperHalfPlane, ‖Φ p‖ ≤ B := by
  obtain ⟨B, hB⟩ := hΦ.memℓp.bddAbove
  exact ⟨max B 0, le_max_right B 0, fun p ↦ (hB ⟨p, rfl⟩).trans (le_max_left B 0)⟩

private lemma MemHalfPlaneRadialTwo.comp_swap (hΦ : MemHalfPlaneRadialTwo Φ) :
    MemHalfPlaneRadialTwo (Φ ∘ Prod.swap) := by
  obtain ⟨B, _, hB⟩ := hΦ.exists_norm_le
  refine ⟨memℓp_infty ⟨B, by rintro _ ⟨p, rfl⟩; exact hB p.swap⟩, ?_,
    fun z w ↦ hΦ.tendsto_vertical_right w z, fun z w ↦ hΦ.tendsto_vertical_left w z⟩
  let sw : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.prodComm ℂ ℂ ℂ
  have hmaps : MapsTo sw openUpperHalfPlaneSq openUpperHalfPlaneSq := fun p hp ↦ by
    rw [mem_openUpperHalfPlaneSq_iff] at hp ⊢; exact ⟨hp.2, hp.1⟩
  refine (hΦ.differentiableOn.comp sw.differentiableOn hmaps).congr fun p hp ↦ ?_
  dsimp only [Function.comp_apply]
  rw [uhpTwoZeroExtend_of_mem _ (openUpperHalfPlaneSq_subset_closedUpperHalfPlaneSq hp),
    uhpTwoZeroExtend_of_mem Φ (openUpperHalfPlaneSq_subset_closedUpperHalfPlaneSq (hmaps hp))]
  rfl

/-- The first-variable slice `z ↦ Φ (z, w)` of `MemHalfPlaneRadialTwo Φ` is in
`MemHalfPlaneRadial`. -/
theorem MemHalfPlaneRadialTwo.memHalfPlaneRadial_left (hΦ : MemHalfPlaneRadialTwo Φ)
    (w : closedUpperHalfPlane) : MemHalfPlaneRadial (fun z ↦ Φ (z, w)) := by
  obtain ⟨B, _, hB⟩ := hΦ.exists_norm_le
  refine ⟨memℓp_infty ⟨B, by rintro _ ⟨z, rfl⟩; exact hB (z, w)⟩, ?_,
    fun x ↦ hΦ.tendsto_vertical_left (ofRealClosedUHP x) w⟩
  refine differentiableOn_of_tendsto_of_norm_le UpperHalfPlane.isOpen_upperHalfPlaneSet
    (F := fun n z ↦ uhpTwoZeroExtend Φ (z, (shiftClosedUHP w (invAddOne_pos n).le).val))
    (B := B) (fun n ↦ ?_) (fun n z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hw_pos :
        (shiftClosedUHP w (invAddOne_pos n).le).val ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (w.val + (invAddOne n : ℂ) * I).im
      simpa [Complex.add_im, Complex.mul_im] using
        add_pos_of_nonneg_of_pos (mem_closedUpperHalfPlane_iff.mp w.property) (invAddOne_pos n)
    exact hΦ.differentiableOn.comp (differentiableOn_id.prodMk (differentiableOn_const _))
      fun z hz ↦ mem_openUpperHalfPlaneSq_iff.mpr ⟨hz, hw_pos⟩
  · rw [uhpTwoZeroExtend_of_mem Φ (mem_closedUpperHalfPlaneSq_iff.mpr
      ⟨upperHalfPlaneSet_subset_closedUpperHalfPlane hz,
        (shiftClosedUHP w (invAddOne_pos n).le).property⟩)]; exact hB _
  · have hzc := upperHalfPlaneSet_subset_closedUpperHalfPlane hz
    rw [uhpZeroExtend_of_mem _ hzc]
    refine ((hΦ.tendsto_vertical_right ⟨z, hzc⟩ w).comp tendsto_invAddOne_nhdsGT).congr fun n ↦ ?_
    simp only [Function.comp_apply, invAddOne_pos n, ↓reduceDIte]
    exact (uhpTwoZeroExtend_coe Φ ⟨z, hzc⟩ (shiftClosedUHP w (invAddOne_pos n).le)).symm

/-- The second-variable slice `w ↦ Φ (z, w)` of `MemHalfPlaneRadialTwo Φ` is in
`MemHalfPlaneRadial`. -/
theorem MemHalfPlaneRadialTwo.memHalfPlaneRadial_right (hΦ : MemHalfPlaneRadialTwo Φ)
    (z : closedUpperHalfPlane) : MemHalfPlaneRadial (fun w ↦ Φ (z, w)) :=
  hΦ.comp_swap.memHalfPlaneRadial_left z

/-- **Osgood slice criterion** for $H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$. -/
theorem memHalfPlaneRadialTwo_iff_separately
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    MemHalfPlaneRadialTwo Φ ↔
      Memℓp Φ ∞ ∧ (∀ w, MemHalfPlaneRadial (fun z ↦ Φ (z, w))) ∧
        (∀ z, MemHalfPlaneRadial (fun w ↦ Φ (z, w))) := by
  refine ⟨fun hΦ ↦ ⟨hΦ.memℓp, hΦ.memHalfPlaneRadial_left, hΦ.memHalfPlaneRadial_right⟩, ?_⟩
  rintro ⟨hℓp, h₁, h₂⟩; obtain ⟨B, hB⟩ := hℓp.bddAbove
  refine ⟨hℓp, ?_, fun z w ↦ (h₁ w).tendsto_vertical_closedUpperHalfPlane z,
    fun z w ↦ (h₂ z).tendsto_vertical_closedUpperHalfPlane w⟩
  rw [openUpperHalfPlaneSq_def]
  refine differentiableOn_prod_of_bdd_separately_differentiableOn
    UpperHalfPlane.isOpen_upperHalfPlaneSet UpperHalfPlane.isOpen_upperHalfPlaneSet
    (M := max B 0) (fun z hz w hw ↦ ?_) (fun w hw ↦ ?_) (fun z hz ↦ ?_)
  · rw [uhpTwoZeroExtend_of_mem Φ (mem_closedUpperHalfPlaneSq_iff.mpr
      ⟨upperHalfPlaneSet_subset_closedUpperHalfPlane hz,
        upperHalfPlaneSet_subset_closedUpperHalfPlane hw⟩)]
    exact (hB ⟨_, rfl⟩).trans (le_max_left B 0)
  · have hwc := upperHalfPlaneSet_subset_closedUpperHalfPlane hw
    exact (h₁ ⟨w, hwc⟩).differentiableOn.congr fun z _ ↦ uhpTwoZeroExtend_coe_right Φ z ⟨w, hwc⟩
  · have hzc := upperHalfPlaneSet_subset_closedUpperHalfPlane hz
    exact (h₂ ⟨z, hzc⟩).differentiableOn.congr fun w _ ↦ uhpTwoZeroExtend_coe_left Φ ⟨z, hzc⟩ w

private lemma memHalfPlaneRadialTwo_const (c : ℂ) :
    MemHalfPlaneRadialTwo (fun _ : closedUpperHalfPlane × closedUpperHalfPlane ↦ c) :=
  (memHalfPlaneRadialTwo_iff_separately _).mpr
    ⟨memℓp_infty ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩,
      fun _ ↦ memHalfPlaneRadial_const c, fun _ ↦ memHalfPlaneRadial_const c⟩
end Projections

/-- The Banach subalgebra $H^\infty_{\mathrm{r}}(\mathbb{C}_+^2) \subseteq
\ell^\infty(\overline{\mathbb{C}_+}^2)$. -/
noncomputable def HalfPlaneRadialTwoAlg : Subalgebra ℂ UHP2Lp where
  carrier := {Φ : UHP2Lp | MemHalfPlaneRadialTwo Φ}
  mul_mem' {Φ Ψ} hΦ hΨ := (memHalfPlaneRadialTwo_iff_separately _).mpr ⟨lp.memℓp _,
    fun w ↦ (hΦ.memHalfPlaneRadial_left w).mul (hΨ.memHalfPlaneRadial_left w),
    fun z ↦ (hΦ.memHalfPlaneRadial_right z).mul (hΨ.memHalfPlaneRadial_right z)⟩
  one_mem' := by
    change MemHalfPlaneRadialTwo ⇑(1 : UHP2Lp); rw [FunLike.coe_one]
    exact memHalfPlaneRadialTwo_const 1
  add_mem' {Φ Ψ} hΦ hΨ := (memHalfPlaneRadialTwo_iff_separately _).mpr ⟨lp.memℓp _,
    fun w ↦ (hΦ.memHalfPlaneRadial_left w).add (hΨ.memHalfPlaneRadial_left w),
    fun z ↦ (hΦ.memHalfPlaneRadial_right z).add (hΨ.memHalfPlaneRadial_right z)⟩
  zero_mem' := by
    change MemHalfPlaneRadialTwo ⇑(0 : UHP2Lp); rw [FunLike.coe_zero]
    exact memHalfPlaneRadialTwo_const 0
  algebraMap_mem' c := by
    have hconst : ⇑(algebraMap ℂ UHP2Lp c) = fun _ ↦ c := by
      ext p; simp [Algebra.algebraMap_eq_smul_one]
    simpa only [Set.mem_ofPred_eq, hconst] using memHalfPlaneRadialTwo_const c

lemma halfPlaneRadialTwoAlg_def :
    (HalfPlaneRadialTwoAlg : Set UHP2Lp) = {Φ : UHP2Lp | MemHalfPlaneRadialTwo Φ} := by rfl

@[simp, grind =] lemma mem_halfPlaneRadialTwoAlg_iff {Φ : UHP2Lp} :
    Φ ∈ HalfPlaneRadialTwoAlg ↔ MemHalfPlaneRadialTwo Φ := by rfl

/-- `Complex.HalfPlaneRadialTwoAlg` is norm-closed in $\ell^\infty(\overline{\mathbb{C}_+}^2)$. -/
theorem isClosed_halfPlaneRadialTwoAlg : IsClosed (HalfPlaneRadialTwoAlg : Set UHP2Lp) := by
  have heq : (HalfPlaneRadialTwoAlg : Set UHP2Lp) =
      (⋂ w, uhpSliceLp (·, w) ⁻¹' (HalfPlaneRadialAlg : Set _)) ∩
        ⋂ z, uhpSliceLp (z, ·) ⁻¹' (HalfPlaneRadialAlg : Set _) := by
    ext Φ; simp [memHalfPlaneRadialTwo_iff_separately, lp.memℓp Φ, uhpSliceLp]
  rw [heq]
  exact (isClosed_iInter fun w ↦ isClosed_halfPlaneRadialAlg.preimage
      (continuous_uhpSliceLp (·, w))).inter
    (isClosed_iInter fun z ↦ isClosed_halfPlaneRadialAlg.preimage (continuous_uhpSliceLp (z, ·)))

/-- Complete Banach-algebra instance on $H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$. -/
instance instCompleteSpaceHalfPlaneRadialTwoAlg : CompleteSpace HalfPlaneRadialTwoAlg :=
  isClosed_halfPlaneRadialTwoAlg.completeSpace_coe

/-- Construct an element of `HalfPlaneRadialTwoAlg` from `MemHalfPlaneRadialTwo`. -/
noncomputable def HalfPlaneRadialTwoAlg.of {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : MemHalfPlaneRadialTwo Φ) : HalfPlaneRadialTwoAlg := ⟨⟨Φ, hΦ.memℓp⟩, hΦ⟩

@[simp, grind =] lemma HalfPlaneRadialTwoAlg.of_apply
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ} (hΦ : MemHalfPlaneRadialTwo Φ)
    (p : closedUpperHalfPlane × closedUpperHalfPlane) :
    (HalfPlaneRadialTwoAlg.of hΦ).val p = Φ p := by rfl

lemma norm_halfPlaneRadialTwoAlg_apply_le (Φ : HalfPlaneRadialTwoAlg)
    (p : closedUpperHalfPlane × closedUpperHalfPlane) : ‖Φ.val p‖ ≤ ‖Φ‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero Φ.val p

/-- **Interior uniqueness** on $H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$ from $\mathbb{C}_+^2$. -/
theorem eq_of_eqOn_uhp_halfPlaneRadialTwo {Φ Ψ : HalfPlaneRadialTwoAlg}
    (h : ∀ z w : UpperHalfPlane.upperHalfPlaneSet,
      Φ.val (ofOpenUHPClosed z, ofOpenUHPClosed w) =
        Ψ.val (ofOpenUHPClosed z, ofOpenUHPClosed w)) : Φ = Ψ := by
  have h1 : ∀ (z : UpperHalfPlane.upperHalfPlaneSet) (w : closedUpperHalfPlane),
      Φ.val (ofOpenUHPClosed z, w) = Ψ.val (ofOpenUHPClosed z, w) := fun z w ↦
    tendsto_nhds_unique (Φ.property.tendsto_vertical_right (ofOpenUHPClosed z) w)
      ((Ψ.property.tendsto_vertical_right (ofOpenUHPClosed z) w).congr fun t ↦ by
        by_cases ht : 0 < t
        · simp only [ht, ↓reduceDIte, ← ofOpenUHPClosed_shiftOpenUHP]; exact (h z _).symm
        · simp [ht])
  apply Subtype.ext; apply lp.ext; funext p
  exact tendsto_nhds_unique (Φ.property.tendsto_vertical_left p.1 p.2)
    ((Ψ.property.tendsto_vertical_left p.1 p.2).congr fun t ↦ by
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceDIte, ← ofOpenUHPClosed_shiftOpenUHP]; exact (h1 _ p.2).symm
      · simp [ht])

/-- **Slice-wise radial uniqueness** from $\mathbb{R} \times \mathbb{R}$. -/
theorem eq_of_eqOn_ofReal_of_separately_memHalfPlaneRadial
    {Φ Ψ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ₁ : ∀ w, MemHalfPlaneRadial (fun z ↦ Φ (z, w)))
    (hΦ₂ : ∀ z, MemHalfPlaneRadial (fun w ↦ Φ (z, w)))
    (hΨ₁ : ∀ w, MemHalfPlaneRadial (fun z ↦ Ψ (z, w)))
    (hΨ₂ : ∀ z, MemHalfPlaneRadial (fun w ↦ Ψ (z, w)))
    (heq : ∀ x y : ℝ,
      Φ (ofRealClosedUHP x, ofRealClosedUHP y) = Ψ (ofRealClosedUHP x, ofRealClosedUHP y)) :
    Φ = Ψ := by
  have hstep1 : ∀ (x : ℝ) (w : closedUpperHalfPlane),
      Φ (ofRealClosedUHP x, w) = Ψ (ofRealClosedUHP x, w) := fun x w ↦
    congrArg (fun u : HalfPlaneRadialAlg ↦ u.val w) (eq_of_ae_eq_ofReal_halfPlaneRadialAlg
      (f := HalfPlaneRadialAlg.of (hΦ₂ (ofRealClosedUHP x)))
      (g := HalfPlaneRadialAlg.of (hΨ₂ (ofRealClosedUHP x)))
      (Eventually.of_forall fun y ↦ heq x y))
  funext ⟨z, w⟩
  exact congrArg (fun u : HalfPlaneRadialAlg ↦ u.val z)
    (eq_of_ae_eq_ofReal_halfPlaneRadialAlg (f := HalfPlaneRadialAlg.of (hΦ₁ w))
      (g := HalfPlaneRadialAlg.of (hΨ₁ w)) (Eventually.of_forall fun x ↦ hstep1 x w))

/-- **Distinguished-boundary uniqueness** on $H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$. -/
theorem eq_of_eqOn_ofReal_halfPlaneRadialTwo {Φ Ψ : HalfPlaneRadialTwoAlg}
    (h : ∀ x y : ℝ, Φ.val (ofRealClosedUHP x, ofRealClosedUHP y) =
      Ψ.val (ofRealClosedUHP x, ofRealClosedUHP y)) : Φ = Ψ := by
  apply Subtype.ext; apply lp.ext
  exact eq_of_eqOn_ofReal_of_separately_memHalfPlaneRadial Φ.property.memHalfPlaneRadial_left
    Φ.property.memHalfPlaneRadial_right Ψ.property.memHalfPlaneRadial_left
        Ψ.property.memHalfPlaneRadial_right h

/-- **Boundary supremum principle** for `Complex.MemHalfPlaneRadialTwo`. -/
theorem norm_le_of_forall_ofReal_norm_le_halfPlaneRadialTwo
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ} (hΦ : MemHalfPlaneRadialTwo Φ) {M : ℝ}
    (hM : ∀ x y : ℝ, ‖Φ (ofRealClosedUHP x, ofRealClosedUHP y)‖ ≤ M)
    (z w : closedUpperHalfPlane) : ‖Φ (z, w)‖ ≤ M :=
  norm_le_of_forall_ofReal_norm_le_halfPlaneRadial (hΦ.memHalfPlaneRadial_left w)
    (fun x ↦ norm_le_of_forall_ofReal_norm_le_halfPlaneRadial
      (hΦ.memHalfPlaneRadial_right (ofRealClosedUHP x)) (fun y ↦ hM x y) w) z

/-- **Boundary supremum norm identity** on $H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$. -/
theorem norm_halfPlaneRadialTwo_eq_iSup_ofReal (Φ : HalfPlaneRadialTwoAlg) :
    ‖Φ‖ = ⨆ p : ℝ × ℝ, ‖Φ.val (ofRealClosedUHP p.1, ofRealClosedUHP p.2)‖ := by
  have hbdd : BddAbove (Set.range fun p : ℝ × ℝ ↦
      ‖Φ.val (ofRealClosedUHP p.1, ofRealClosedUHP p.2)‖) :=
    ⟨‖Φ‖, by rintro _ ⟨p, rfl⟩; exact norm_halfPlaneRadialTwoAlg_apply_le Φ _⟩
  refine le_antisymm ?_ (ciSup_le fun p ↦ norm_halfPlaneRadialTwoAlg_apply_le Φ _)
  exact lp.norm_le_of_forall_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun q ↦
    norm_le_of_forall_ofReal_norm_le_halfPlaneRadialTwo Φ.property
      (fun x y ↦ le_ciSup hbdd (x, y)) q.1 q.2

/-- **Joint Borel measurability** of boundary traces on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_restrict_of_memHalfPlaneRadialTwo
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ} (hΦ : MemHalfPlaneRadialTwo Φ) :
    Measurable (fun p : ℝ × ℝ ↦ Φ (ofRealClosedUHP p.1, ofRealClosedUHP p.2)) := by
  refine measurable_of_tendsto_metrizable (f := fun m (p : ℝ × ℝ) ↦
      Φ (shiftClosedUHP (ofRealClosedUHP p.1) (invAddOne_pos m).le, ofRealClosedUHP p.2))
    (fun m ↦ measurable_of_tendsto_metrizable (f := fun n (p : ℝ × ℝ) ↦
      Φ (shiftClosedUHP (ofRealClosedUHP p.1) (invAddOne_pos m).le,
        shiftClosedUHP (ofRealClosedUHP p.2) (invAddOne_pos n).le)) (fun n ↦ ?_) ?_) ?_
  · have heq : (fun p : ℝ × ℝ ↦ Φ (shiftClosedUHP (ofRealClosedUHP p.1) (invAddOne_pos m).le,
          shiftClosedUHP (ofRealClosedUHP p.2) (invAddOne_pos n).le)) =
        fun p : ℝ × ℝ ↦ uhpTwoZeroExtend Φ ((p.1 : ℂ) + (invAddOne m : ℂ) * I,
          (p.2 : ℂ) + (invAddOne n : ℂ) * I) := funext fun p ↦ by
      rw [← coe_ofRealClosedUHP p.1, ← coe_ofRealClosedUHP p.2,
        ← coe_shiftClosedUHP (ofRealClosedUHP p.1) (invAddOne_pos m).le,
        ← coe_shiftClosedUHP (ofRealClosedUHP p.2) (invAddOne_pos n).le, uhpTwoZeroExtend_coe]
    rw [heq]; refine Continuous.measurable (hΦ.differentiableOn.continuousOn.comp_continuous
      (((Complex.continuous_ofReal.comp continuous_fst).add continuous_const).prodMk
        ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const))
      fun p ↦ mem_openUpperHalfPlaneSq_iff.mpr ⟨?_, ?_⟩)
    · change 0 < ((p.1 : ℂ) + (invAddOne m : ℂ) * I).im; simpa using invAddOne_pos m
    · change 0 < ((p.2 : ℂ) + (invAddOne n : ℂ) * I).im; simpa using invAddOne_pos n
  · rw [tendsto_pi_nhds]; intro p
    exact ((hΦ.tendsto_vertical_right
      (shiftClosedUHP (ofRealClosedUHP p.1) (invAddOne_pos m).le) (ofRealClosedUHP p.2)).comp
      tendsto_invAddOne_nhdsGT).congr fun n ↦ by simp [invAddOne_pos n]
  · rw [tendsto_pi_nhds]; intro p
    exact ((hΦ.tendsto_vertical_left (ofRealClosedUHP p.1) (ofRealClosedUHP p.2)).comp
      tendsto_invAddOne_nhdsGT).congr fun m ↦ by simp [invAddOne_pos m]

/-! ### Separately Boundary-Continuous and Vanishing Subalgebras -/
/-- Predicate characterizing $C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)$ via slice
membership in `Complex.HalfPlaneContBoundaryAlg`. -/
def MemHalfPlaneContBoundaryTwo (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) : Prop :=
  Memℓp Φ ∞ ∧ (∀ w, ∃ f : HalfPlaneContBoundaryAlg, ∀ z, f.val z = Φ (z, w)) ∧
    (∀ z, ∃ g : HalfPlaneContBoundaryAlg, ∀ w, g.val w = Φ (z, w))

lemma memHalfPlaneContBoundaryTwo_iff (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    MemHalfPlaneContBoundaryTwo Φ ↔ Memℓp Φ ∞ ∧
      (∀ w, ∃ f : HalfPlaneContBoundaryAlg, ∀ z, f.val z = Φ (z, w)) ∧
      (∀ z, ∃ g : HalfPlaneContBoundaryAlg, ∀ w, g.val w = Φ (z, w)) := by rfl

/-- By Osgood's theorem, `MemHalfPlaneContBoundaryTwo` implies `MemHalfPlaneRadialTwo`. -/
theorem MemHalfPlaneContBoundaryTwo.memHalfPlaneRadialTwo
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : MemHalfPlaneContBoundaryTwo Φ) : MemHalfPlaneRadialTwo Φ := by
  rw [memHalfPlaneRadialTwo_iff_separately]; refine ⟨hΦ.1, fun w ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hΦ.2.1 w
    exact (funext fun z ↦ ((HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg_apply f z).trans
      (hf z)).symm) ▸ (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg f).property
  · obtain ⟨g, hg⟩ := hΦ.2.2 z
    exact (funext fun w ↦ ((HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg_apply g w).trans
      (hg w)).symm) ▸ (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg g).property

private lemma exists_contBoundary_of_radial_of_continuous {g : closedUpperHalfPlane → ℂ} {B : ℝ}
    (hg_rad : MemHalfPlaneRadial g) (hg_cont : Continuous g)
    (hg_bdd : ∀ u : closedUpperHalfPlane, ‖g u‖ ≤ B) :
    ∃ f : HalfPlaneContBoundaryAlg, ∀ u : closedUpperHalfPlane, f.val u = g u := by
  refine ⟨⟨ofNormedAddCommGroup g hg_cont B hg_bdd, ?_⟩, fun _ ↦ rfl⟩
  rw [mem_domainAlg_iff]; refine hg_rad.differentiableOn.congr fun u hu ↦ ?_
  have huc := upperHalfPlaneSet_subset_closedUpperHalfPlane hu
  rw [bcfZeroExtendOn_of_mem _ _ huc, uhpZeroExtend_of_mem _ huc]; rfl

/-- Slice-continuity criterion for `MemHalfPlaneContBoundaryTwo` in `MemHalfPlaneRadialTwo`. -/
theorem memHalfPlaneContBoundaryTwo_iff_continuous_slices
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    MemHalfPlaneContBoundaryTwo Φ ↔ MemHalfPlaneRadialTwo Φ ∧
      (∀ w, Continuous (fun z : closedUpperHalfPlane ↦ Φ (z, w))) ∧
      (∀ z, Continuous (fun w : closedUpperHalfPlane ↦ Φ (z, w))) := by
  refine ⟨fun hΦ ↦ ⟨hΦ.memHalfPlaneRadialTwo,
    fun w ↦ let ⟨f, hf⟩ := hΦ.2.1 w; f.val.continuous.congr hf,
    fun z ↦ let ⟨g, hg⟩ := hΦ.2.2 z; g.val.continuous.congr hg⟩, ?_⟩
  rintro ⟨hΦ, hc₁, hc₂⟩; obtain ⟨B, _, hB⟩ := hΦ.exists_norm_le
  exact ⟨hΦ.memℓp,
    fun w ↦ exists_contBoundary_of_radial_of_continuous (hΦ.memHalfPlaneRadial_left w) (hc₁ w)
      fun z ↦ hB (z, w),
    fun z ↦ exists_contBoundary_of_radial_of_continuous (hΦ.memHalfPlaneRadial_right z) (hc₂ z)
      fun w ↦ hB (z, w)⟩

/-- The Banach subalgebra $C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2) \subseteq
\ell^\infty(\overline{\mathbb{C}_+}^2)$. -/
noncomputable def HalfPlaneContBoundaryTwoAlg : Subalgebra ℂ UHP2Lp where
  carrier := {Φ : UHP2Lp | MemHalfPlaneContBoundaryTwo Φ}
  mul_mem' {Φ Ψ} hΦ hΨ := ⟨lp.memℓp _,
    fun w ↦ let ⟨f₁, hf₁⟩ := hΦ.2.1 w; let ⟨f₂, hf₂⟩ := hΨ.2.1 w
      ⟨f₁ * f₂, fun z ↦ by simp [hf₁ z, hf₂ z]⟩,
    fun z ↦ let ⟨g₁, hg₁⟩ := hΦ.2.2 z; let ⟨g₂, hg₂⟩ := hΨ.2.2 z
      ⟨g₁ * g₂, fun w ↦ by simp [hg₁ w, hg₂ w]⟩⟩
  one_mem' := ⟨lp.memℓp 1, fun _ ↦ ⟨1, fun _ ↦ rfl⟩, fun _ ↦ ⟨1, fun _ ↦ rfl⟩⟩
  add_mem' {Φ Ψ} hΦ hΨ := ⟨lp.memℓp _,
    fun w ↦ let ⟨f₁, hf₁⟩ := hΦ.2.1 w; let ⟨f₂, hf₂⟩ := hΨ.2.1 w
      ⟨f₁ + f₂, fun z ↦ by simp [hf₁ z, hf₂ z]⟩,
    fun z ↦ let ⟨g₁, hg₁⟩ := hΦ.2.2 z; let ⟨g₂, hg₂⟩ := hΨ.2.2 z
      ⟨g₁ + g₂, fun w ↦ by simp [hg₁ w, hg₂ w]⟩⟩
  zero_mem' := ⟨lp.memℓp 0, fun _ ↦ ⟨0, fun _ ↦ rfl⟩, fun _ ↦ ⟨0, fun _ ↦ rfl⟩⟩
  algebraMap_mem' c := ⟨lp.memℓp _,
    fun _ ↦ ⟨algebraMap ℂ HalfPlaneContBoundaryAlg c, fun _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one]⟩,
    fun _ ↦ ⟨algebraMap ℂ HalfPlaneContBoundaryAlg c, fun _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one]⟩⟩

lemma halfPlaneContBoundaryTwoAlg_def :
    (HalfPlaneContBoundaryTwoAlg : Set UHP2Lp) =
      {Φ : UHP2Lp | MemHalfPlaneContBoundaryTwo Φ} := by rfl

@[simp, grind =] lemma mem_halfPlaneContBoundaryTwoAlg_iff {Φ : UHP2Lp} :
    Φ ∈ HalfPlaneContBoundaryTwoAlg ↔ MemHalfPlaneContBoundaryTwo Φ := by rfl

/-- Inclusion $C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2) \le
H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$. -/
theorem halfPlaneContBoundaryTwoAlg_le_halfPlaneRadialTwoAlg :
    HalfPlaneContBoundaryTwoAlg ≤ HalfPlaneRadialTwoAlg := fun _ hΦ ↦ hΦ.memHalfPlaneRadialTwo

private def contBoundaryToLp (f : HalfPlaneContBoundaryAlg) :
    lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞ := (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg f).val

private lemma isometry_contBoundaryToLp : Isometry contBoundaryToLp :=
  (Isometry.of_dist_eq fun _ _ ↦ rfl).comp isometry_halfPlaneContBoundaryAlg_toHalfPlaneRadialAlg

/-- `HalfPlaneContBoundaryTwoAlg` is norm-closed in $\ell^\infty(\overline{\mathbb{C}_+}^2)$. -/
theorem isClosed_halfPlaneContBoundaryTwoAlg :
    IsClosed (HalfPlaneContBoundaryTwoAlg : Set UHP2Lp) := by
  have hcl : IsClosed (Set.range contBoundaryToLp) :=
    isometry_contBoundaryToLp.isClosedEmbedding.isClosed_range
  have heq : (HalfPlaneContBoundaryTwoAlg : Set UHP2Lp) =
      (⋂ w, uhpSliceLp (·, w) ⁻¹' Set.range contBoundaryToLp) ∩
        ⋂ z, uhpSliceLp (z, ·) ⁻¹' Set.range contBoundaryToLp := by
    ext Φ; simp [mem_halfPlaneContBoundaryTwoAlg_iff, memHalfPlaneContBoundaryTwo_iff,
      lp.memℓp Φ, Set.mem_range, lp.ext_iff, funext_iff, uhpSliceLp, contBoundaryToLp]
  rw [heq]
  exact (isClosed_iInter fun w ↦ hcl.preimage (continuous_uhpSliceLp (·, w))).inter
    (isClosed_iInter fun z ↦ hcl.preimage (continuous_uhpSliceLp (z, ·)))

/-- Complete Banach-algebra instance on $C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)$. -/
instance instCompleteSpaceHalfPlaneContBoundaryTwoAlg :
    CompleteSpace HalfPlaneContBoundaryTwoAlg :=
  isClosed_halfPlaneContBoundaryTwoAlg.completeSpace_coe

private lemma tendsto_shiftClosedUHP_nhdsGT_local (z : closedUpperHalfPlane) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then shiftClosedUHP z ht.le else z)
      (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  rw [tendsto_subtype_rng]
  refine (show Tendsto (fun t : ℝ ↦ z.val + (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 z.val) by
    simpa using tendsto_const_nhds.add
      (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const I)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [ht]

/-- Predicate characterizing $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)$ via slice membership in
`Complex.HalfPlaneVanishingAlg`. -/
def MemHalfPlaneVanishingTwo (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) : Prop :=
  Memℓp Φ ∞ ∧ (∀ w, ∃ f : HalfPlaneVanishingAlg, ∀ z, f.val.val z = Φ (z, w)) ∧
    (∀ z, ∃ g : HalfPlaneVanishingAlg, ∀ w, g.val.val w = Φ (z, w))

lemma memHalfPlaneVanishingTwo_iff (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    MemHalfPlaneVanishingTwo Φ ↔ Memℓp Φ ∞ ∧
      (∀ w, ∃ f : HalfPlaneVanishingAlg, ∀ z, f.val.val z = Φ (z, w)) ∧
      (∀ z, ∃ g : HalfPlaneVanishingAlg, ∀ w, g.val.val w = Φ (z, w)) := by rfl

/-- `MemHalfPlaneVanishingTwo` implies `MemHalfPlaneContBoundaryTwo`. -/
theorem MemHalfPlaneVanishingTwo.memHalfPlaneContBoundaryTwo
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : MemHalfPlaneVanishingTwo Φ) : MemHalfPlaneContBoundaryTwo Φ :=
  ⟨hΦ.1, fun w ↦ let ⟨f, hf⟩ := hΦ.2.1 w; ⟨f.val, hf⟩,
    fun z ↦ let ⟨g, hg⟩ := hΦ.2.2 z; ⟨g.val, hg⟩⟩

/-- Real-boundary cobounded-limit characterization of `MemHalfPlaneVanishingTwo`. -/
theorem memHalfPlaneVanishingTwo_iff_tendsto_ofReal
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    MemHalfPlaneVanishingTwo Φ ↔ MemHalfPlaneContBoundaryTwo Φ ∧
      (∀ w, ∃ L : ℂ, Tendsto (fun x : ℝ ↦ Φ (ofRealClosedUHP x, w)) (cobounded ℝ) (𝓝 L)) ∧
      (∀ z, ∃ L : ℂ, Tendsto (fun y : ℝ ↦ Φ (z, ofRealClosedUHP y)) (cobounded ℝ) (𝓝 L)) := by
  refine ⟨fun hΦ ↦ ⟨hΦ.memHalfPlaneContBoundaryTwo,
    fun w ↦ let ⟨f, hf⟩ := hΦ.2.1 w; let ⟨L, hL⟩ :=
      mem_halfPlaneVanishingAlg_iff_tendsto_ofReal.mp f.property
      ⟨L, hL.congr fun x ↦ hf (ofRealClosedUHP x)⟩,
    fun z ↦ let ⟨g, hg⟩ := hΦ.2.2 z; let ⟨L, hL⟩ :=
      mem_halfPlaneVanishingAlg_iff_tendsto_ofReal.mp g.property
      ⟨L, hL.congr fun y ↦ hg (ofRealClosedUHP y)⟩⟩, ?_⟩
  rintro ⟨hΦ, hL₁, hL₂⟩; refine ⟨hΦ.1, fun w ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hΦ.2.1 w; obtain ⟨L, hL⟩ := hL₁ w
    exact ⟨⟨f, mem_halfPlaneVanishingAlg_iff_tendsto_ofReal.mpr
      ⟨L, hL.congr fun x ↦ (hf (ofRealClosedUHP x)).symm⟩⟩, hf⟩
  · obtain ⟨g, hg⟩ := hΦ.2.2 z; obtain ⟨L, hL⟩ := hL₂ z
    exact ⟨⟨g, mem_halfPlaneVanishingAlg_iff_tendsto_ofReal.mpr
      ⟨L, hL.congr fun y ↦ (hg (ofRealClosedUHP y)).symm⟩⟩, hg⟩

/-- The Banach subalgebra $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2) \subseteq
\ell^\infty(\overline{\mathbb{C}_+}^2)$. -/
noncomputable def HalfPlaneVanishingTwoAlg : Subalgebra ℂ UHP2Lp where
  carrier := {Φ : UHP2Lp | MemHalfPlaneVanishingTwo Φ}
  mul_mem' {Φ Ψ} hΦ hΨ := ⟨lp.memℓp _,
    fun w ↦ let ⟨f₁, hf₁⟩ := hΦ.2.1 w; let ⟨f₂, hf₂⟩ := hΨ.2.1 w
      ⟨f₁ * f₂, fun z ↦ by simp [hf₁ z, hf₂ z]⟩,
    fun z ↦ let ⟨g₁, hg₁⟩ := hΦ.2.2 z; let ⟨g₂, hg₂⟩ := hΨ.2.2 z
      ⟨g₁ * g₂, fun w ↦ by simp [hg₁ w, hg₂ w]⟩⟩
  one_mem' := ⟨lp.memℓp 1, fun _ ↦ ⟨1, fun _ ↦ rfl⟩, fun _ ↦ ⟨1, fun _ ↦ rfl⟩⟩
  add_mem' {Φ Ψ} hΦ hΨ := ⟨lp.memℓp _,
    fun w ↦ let ⟨f₁, hf₁⟩ := hΦ.2.1 w; let ⟨f₂, hf₂⟩ := hΨ.2.1 w
      ⟨f₁ + f₂, fun z ↦ by simp [hf₁ z, hf₂ z]⟩,
    fun z ↦ let ⟨g₁, hg₁⟩ := hΦ.2.2 z; let ⟨g₂, hg₂⟩ := hΨ.2.2 z
      ⟨g₁ + g₂, fun w ↦ by simp [hg₁ w, hg₂ w]⟩⟩
  zero_mem' := ⟨lp.memℓp 0, fun _ ↦ ⟨0, fun _ ↦ rfl⟩, fun _ ↦ ⟨0, fun _ ↦ rfl⟩⟩
  algebraMap_mem' c := ⟨lp.memℓp _,
    fun _ ↦ ⟨algebraMap ℂ HalfPlaneVanishingAlg c, fun _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one]⟩,
    fun _ ↦ ⟨algebraMap ℂ HalfPlaneVanishingAlg c, fun _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one]⟩⟩

lemma halfPlaneVanishingTwoAlg_def :
    (HalfPlaneVanishingTwoAlg : Set UHP2Lp) = {Φ : UHP2Lp | MemHalfPlaneVanishingTwo Φ} := by rfl

@[simp, grind =] lemma mem_halfPlaneVanishingTwoAlg_iff {Φ : UHP2Lp} :
    Φ ∈ HalfPlaneVanishingTwoAlg ↔ MemHalfPlaneVanishingTwo Φ := by rfl

/-- Inclusion $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2) \le
C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)$. -/
theorem halfPlaneVanishingTwoAlg_le_halfPlaneContBoundaryTwoAlg :
    HalfPlaneVanishingTwoAlg ≤ HalfPlaneContBoundaryTwoAlg :=
  fun _ hΦ ↦ hΦ.memHalfPlaneContBoundaryTwo

/-- Inclusion $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2) \le
H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$. -/
theorem halfPlaneVanishingTwoAlg_le_halfPlaneRadialTwoAlg :
    HalfPlaneVanishingTwoAlg ≤ HalfPlaneRadialTwoAlg :=
  halfPlaneVanishingTwoAlg_le_halfPlaneContBoundaryTwoAlg.trans
    halfPlaneContBoundaryTwoAlg_le_halfPlaneRadialTwoAlg

private def vanishingToLp (f : HalfPlaneVanishingAlg) :
    lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞ := contBoundaryToLp f.val

private lemma isometry_vanishingToLp : Isometry vanishingToLp :=
  isometry_contBoundaryToLp.comp (Isometry.of_dist_eq fun _ _ ↦ rfl)

/-- `HalfPlaneVanishingTwoAlg` is norm-closed in $\ell^\infty(\overline{\mathbb{C}_+}^2)$. -/
theorem isClosed_halfPlaneVanishingTwoAlg :
    IsClosed (HalfPlaneVanishingTwoAlg : Set UHP2Lp) := by
  have hcl : IsClosed (Set.range vanishingToLp) :=
    isometry_vanishingToLp.isClosedEmbedding.isClosed_range
  have heq : (HalfPlaneVanishingTwoAlg : Set UHP2Lp) =
      (⋂ w, uhpSliceLp (·, w) ⁻¹' Set.range vanishingToLp) ∩
        ⋂ z, uhpSliceLp (z, ·) ⁻¹' Set.range vanishingToLp := by
    ext Φ; simp [mem_halfPlaneVanishingTwoAlg_iff, memHalfPlaneVanishingTwo_iff,
      lp.memℓp Φ, Set.mem_range, lp.ext_iff, funext_iff, uhpSliceLp, vanishingToLp,
      contBoundaryToLp]
  rw [heq]
  exact (isClosed_iInter fun w ↦ hcl.preimage (continuous_uhpSliceLp (·, w))).inter
    (isClosed_iInter fun z ↦ hcl.preimage (continuous_uhpSliceLp (z, ·)))

/-- Complete Banach-algebra instance on $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)$. -/
instance instCompleteSpaceHalfPlaneVanishingTwoAlg : CompleteSpace HalfPlaneVanishingTwoAlg :=
  isClosed_halfPlaneVanishingTwoAlg.completeSpace_coe

section OfHInfty
variable (F : HInftyAlg openUpperHalfPlaneSq)
  {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
  (heq : ∀ z w : UpperHalfPlane.upperHalfPlaneSet,
    Φ (ofOpenUHPClosed z, ofOpenUHPClosed w) =
      F.val ⟨(z.val, w.val), mem_openUpperHalfPlaneSq_iff.mpr ⟨z.property, w.property⟩⟩)
  (hc₁ : ∀ w : closedUpperHalfPlane, Continuous (fun z : closedUpperHalfPlane ↦ Φ (z, w)))
  (hc₂ : ∀ z : closedUpperHalfPlane, Continuous (fun w : closedUpperHalfPlane ↦ Φ (z, w)))

/-- Construct an element of `HalfPlaneContBoundaryTwoAlg` from `F : HInftyAlg
openUpperHalfPlaneSq` and a separately continuous extension `Φ`. -/
noncomputable def HalfPlaneContBoundaryTwoAlg.ofHInfty : HalfPlaneContBoundaryTwoAlg := by
  have hbdd_open_left : ∀ (z : UpperHalfPlane.upperHalfPlaneSet) (w : closedUpperHalfPlane),
      ‖Φ (ofOpenUHPClosed z, w)‖ ≤ ‖F‖ := fun z w ↦ by
    refine le_of_tendsto (((hc₂ (ofOpenUHPClosed z)).tendsto w).comp
      (tendsto_shiftClosedUHP_nhdsGT_local w)).norm ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply, ht, ↓reduceDIte, ← ofOpenUHPClosed_shiftOpenUHP, heq]
    exact norm_coe_le_norm F.val _
  have hℓp : Memℓp Φ ∞ := memℓp_infty ⟨‖F‖, by
    rintro _ ⟨⟨z, w⟩, rfl⟩
    refine le_of_tendsto (((hc₁ w).tendsto z).comp
      (tendsto_shiftClosedUHP_nhdsGT_local z)).norm ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply, ht, ↓reduceDIte, ← ofOpenUHPClosed_shiftOpenUHP]
    exact hbdd_open_left (shiftOpenUHP z ht) w⟩
  have hdiff : DifferentiableOn ℂ (uhpTwoZeroExtend Φ) openUpperHalfPlaneSq :=
    F.property.congr fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := mem_openUpperHalfPlaneSq_iff.mp hp
      rw [uhpTwoZeroExtend_of_mem Φ (openUpperHalfPlaneSq_subset_closedUpperHalfPlaneSq hp),
        bcfZeroExtendOn_of_mem openUpperHalfPlaneSq F.val hp]
      exact heq ⟨p.1, hp1⟩ ⟨p.2, hp2⟩
  refine ⟨⟨Φ, hℓp⟩, (memHalfPlaneContBoundaryTwo_iff_continuous_slices Φ).mpr
    ⟨⟨hℓp, hdiff, fun z w ↦ (((hc₁ w).tendsto z).comp
      (tendsto_shiftClosedUHP_nhdsGT_local z)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [ht]),
      fun z w ↦ (((hc₂ z).tendsto w).comp (tendsto_shiftClosedUHP_nhdsGT_local w)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [ht])⟩, hc₁, hc₂⟩⟩

@[simp, grind =] lemma HalfPlaneContBoundaryTwoAlg.ofHInfty_apply
    (p : closedUpperHalfPlane × closedUpperHalfPlane) :
    (HalfPlaneContBoundaryTwoAlg.ofHInfty F heq hc₁ hc₂).val p = Φ p := by rfl

/-- Construct an element of `HalfPlaneVanishingTwoAlg` from `F : HInftyAlg openUpperHalfPlaneSq`
and a separately continuous extension `Φ` whose slices admit limits along `cobounded ℝ`. -/
noncomputable def HalfPlaneVanishingTwoAlg.ofHInfty
    (hL₁ : ∀ w, ∃ L : ℂ, Tendsto (fun x : ℝ ↦ Φ (ofRealClosedUHP x, w)) (cobounded ℝ) (𝓝 L))
    (hL₂ : ∀ z, ∃ L : ℂ, Tendsto (fun y : ℝ ↦ Φ (z, ofRealClosedUHP y)) (cobounded ℝ) (𝓝 L)) :
    HalfPlaneVanishingTwoAlg :=
  let G := HalfPlaneContBoundaryTwoAlg.ofHInfty F heq hc₁ hc₂
  ⟨G.val, (memHalfPlaneVanishingTwo_iff_tendsto_ofReal Φ).mpr ⟨G.property, hL₁, hL₂⟩⟩

@[simp, grind =] lemma HalfPlaneVanishingTwoAlg.ofHInfty_apply
    (hL₁ : ∀ w, ∃ L : ℂ, Tendsto (fun x : ℝ ↦ Φ (ofRealClosedUHP x, w)) (cobounded ℝ) (𝓝 L))
    (hL₂ : ∀ z, ∃ L : ℂ, Tendsto (fun y : ℝ ↦ Φ (z, ofRealClosedUHP y)) (cobounded ℝ) (𝓝 L))
    (p : closedUpperHalfPlane × closedUpperHalfPlane) :
    (HalfPlaneVanishingTwoAlg.ofHInfty F heq hc₁ hc₂ hL₁ hL₂).val p = Φ p := by rfl
end OfHInfty

/-! ### Diagonal Vertical Shift and Two-Dimensional Poisson Convolution -/
/-- Diagonal vertical translation `(z, w) ↦ Φ (z + it, w + it)` ($t > 0$) on
$\ell^\infty(\overline{\mathbb{C}_+}^2)$. -/
noncomputable def uhpShiftTwo (t : ℝ) (ht : 0 < t) : UHP2Lp →ₐ[ℂ] UHP2Lp where
  toFun Φ := ⟨fun p ↦ Φ (shiftClosedUHP p.1 ht.le, shiftClosedUHP p.2 ht.le),
    memℓp_infty ⟨‖Φ‖, by rintro _ ⟨p, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero Φ _⟩⟩
  map_one' := by apply lp.ext; funext p; rfl
  map_mul' _ _ := by apply lp.ext; funext p; rfl
  map_zero' := by apply lp.ext; funext p; rfl
  map_add' _ _ := by apply lp.ext; funext p; rfl
  commutes' c := by apply lp.ext; funext p; simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =] lemma uhpShiftTwo_apply (t : ℝ) (ht : 0 < t) (Φ : UHP2Lp)
    (p : closedUpperHalfPlane × closedUpperHalfPlane) :
    uhpShiftTwo t ht Φ p = Φ (shiftClosedUHP p.1 ht.le, shiftClosedUHP p.2 ht.le) := by rfl

/-- `Complex.uhpShiftTwo` is norm-contractive: `‖uhpShiftTwo t ht Φ‖ ≤ ‖Φ‖`. -/
theorem norm_uhpShiftTwo_le (t : ℝ) (ht : 0 < t) (Φ : UHP2Lp) : ‖uhpShiftTwo t ht Φ‖ ≤ ‖Φ‖ :=
  lp.norm_le_of_forall_le (norm_nonneg Φ) fun p ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero Φ
      (shiftClosedUHP p.1 ht.le, shiftClosedUHP p.2 ht.le)

/-- For `Φ ∈ HalfPlaneRadialTwoAlg` and `0 < t`, `uhpShiftTwo t ht Φ` is jointly continuous. -/
theorem continuous_uhpShiftTwo {Φ : UHP2Lp} (hΦ : Φ ∈ HalfPlaneRadialTwoAlg) {t : ℝ}
    (ht : 0 < t) : Continuous (uhpShiftTwo t ht Φ) := by
  have heq : ⇑(uhpShiftTwo t ht Φ) = fun p : closedUpperHalfPlane × closedUpperHalfPlane ↦
      uhpTwoZeroExtend Φ (p.1.val + (t : ℂ) * I, p.2.val + (t : ℂ) * I) := funext fun p ↦ by
    rw [uhpShiftTwo_apply, ← coe_shiftClosedUHP p.1 ht.le, ← coe_shiftClosedUHP p.2 ht.le,
      uhpTwoZeroExtend_coe]
  rw [heq]; refine hΦ.differentiableOn.continuousOn.comp_continuous
    (((continuous_subtypeVal.comp continuous_fst).add continuous_const).prodMk
      ((continuous_subtypeVal.comp continuous_snd).add continuous_const))
    fun p ↦ mem_openUpperHalfPlaneSq_iff.mpr ⟨?_, ?_⟩
  · change 0 < (p.1.val + (t : ℂ) * I).im
    simpa [Complex.add_im, Complex.mul_im] using
      add_pos_of_nonneg_of_pos (mem_closedUpperHalfPlane_iff.mp p.1.property) ht
  · change 0 < (p.2.val + (t : ℂ) * I).im
    simpa [Complex.add_im, Complex.mul_im] using
      add_pos_of_nonneg_of_pos (mem_closedUpperHalfPlane_iff.mp p.2.property) ht

/-- **Smoothing into $C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)$** by `uhpShiftTwo`. -/
theorem uhpShiftTwo_mem_halfPlaneContBoundaryTwoAlg {Φ : UHP2Lp} (hΦ : Φ ∈ HalfPlaneRadialTwoAlg)
    {t : ℝ} (ht : 0 < t) : uhpShiftTwo t ht Φ ∈ HalfPlaneContBoundaryTwoAlg := by
  have hc := continuous_uhpShiftTwo hΦ ht
  rw [mem_halfPlaneContBoundaryTwoAlg_iff, memHalfPlaneContBoundaryTwo_iff_continuous_slices]
  refine ⟨⟨lp.memℓp _, ?_, fun z w ↦ ?_, fun z w ↦ ?_⟩,
    fun w ↦ hc.comp (continuous_id.prodMk continuous_const),
    fun z ↦ hc.comp (continuous_const.prodMk continuous_id)⟩
  · have hmaps : MapsTo (fun p : ℂ × ℂ ↦ (p.1 + (t : ℂ) * I, p.2 + (t : ℂ) * I))
        openUpperHalfPlaneSq openUpperHalfPlaneSq := fun p hp ↦ by
      obtain ⟨h1, h2⟩ := mem_openUpperHalfPlaneSq_iff.mp hp
      refine mem_openUpperHalfPlaneSq_iff.mpr ⟨?_, ?_⟩
      · change 0 < (p.1 + (t : ℂ) * I).im
        simpa [Complex.add_im, Complex.mul_im] using add_pos h1 ht
      · change 0 < (p.2 + (t : ℂ) * I).im
        simpa [Complex.add_im, Complex.mul_im] using add_pos h2 ht
    refine (hΦ.differentiableOn.comp
      ((differentiableOn_fst.add (differentiableOn_const _)).prodMk
        (differentiableOn_snd.add (differentiableOn_const _))) hmaps).congr fun p hp ↦ ?_
    have hpc := openUpperHalfPlaneSq_subset_closedUpperHalfPlaneSq hp
    obtain ⟨hz, hw⟩ := mem_closedUpperHalfPlaneSq_iff.mp hpc
    rw [uhpTwoZeroExtend_of_mem _ hpc, Function.comp_apply]
    exact (uhpTwoZeroExtend_coe Φ (shiftClosedUHP ⟨p.1, hz⟩ ht.le)
      (shiftClosedUHP ⟨p.2, hw⟩ ht.le)).symm
  · refine ((hc.tendsto (z, w)).comp
      ((tendsto_shiftClosedUHP_nhdsGT_local z).prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); simp [hs]
  · refine ((hc.tendsto (z, w)).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_shiftClosedUHP_nhdsGT_local w))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); simp [hs]

/-- **Interior convergence** of `uhpShiftTwo` on `openUpperHalfPlaneSq` as $t \to 0^+$. -/
theorem tendsto_uhpShiftTwo_of_mem_openUpperHalfPlaneSq {Φ : UHP2Lp}
    (hΦ : Φ ∈ HalfPlaneRadialTwoAlg) {z w : closedUpperHalfPlane}
    (hzw : (z.val, w.val) ∈ openUpperHalfPlaneSq) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then uhpShiftTwo t ht Φ (z, w) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Φ (z, w))) := by
  have hcont : ContinuousAt (uhpTwoZeroExtend Φ) (z.val, w.val) :=
    hΦ.differentiableOn.continuousOn.continuousAt (isOpen_openUpperHalfPlaneSq.mem_nhds hzw)
  have ht_lim : Tendsto (fun t : ℝ ↦ (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds).mul_const I)
  have hcomp : Tendsto (fun t : ℝ ↦ uhpTwoZeroExtend Φ (z.val + (t : ℂ) * I, w.val + (t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Φ (z, w))) := by
    simpa only [Function.comp_def, uhpTwoZeroExtend_coe] using hcont.tendsto.comp
      (by simpa using (tendsto_const_nhds.add ht_lim).prodMk_nhds (tendsto_const_nhds.add ht_lim))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [ht, ↓reduceDIte, uhpShiftTwo_apply, ← coe_shiftClosedUHP z ht.le,
    ← coe_shiftClosedUHP w ht.le, uhpTwoZeroExtend_coe]

/-- Nonnegativity of the two-dimensional Poisson kernel $P_{w_1}(p_1) P_{w_2}(p_2)$. -/
theorem poissonKernelUHPTwo_nonneg {w₁ w₂ : ℂ} (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im) (p : ℝ × ℝ) :
    0 ≤ poissonKernelUHP w₁ p.1 * poissonKernelUHP w₂ p.2 :=
  mul_nonneg (poissonKernelUHP_nonneg hw₁ p.1) (poissonKernelUHP_nonneg hw₂ p.2)

/-- Integrability of $(p_1, p_2) \mapsto P_{w_1}(p_1) P_{w_2}(p_2)$ on $\mathbb{R}^2$. -/
theorem integrable_poissonKernelUHPTwo {w₁ w₂ : ℂ} (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im) :
    Integrable (fun p : ℝ × ℝ ↦
      poissonKernelUHP w₁ p.1 * poissonKernelUHP w₂ p.2) :=
  Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸
    (integrable_poissonKernelUHP hw₁).mul_prod (integrable_poissonKernelUHP hw₂)

/-- Unit-mass identity $\iint_{\mathbb{R}^2} P_{w_1}(p_1) P_{w_2}(p_2)\,dp_1\,dp_2 = 1$. -/
theorem integral_poissonKernelUHPTwo {w₁ w₂ : ℂ} (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im) :
    (∫ p : ℝ × ℝ, poissonKernelUHP w₁ p.1 * poissonKernelUHP w₂ p.2) = 1 := by
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_poissonKernelUHP hw₁,
    integral_poissonKernelUHP hw₂, mul_one]

private lemma poissonConv_one_dim {f : closedUpperHalfPlane → ℂ} (hf : MemHalfPlaneRadial f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    f (shiftClosedUHP (ofRealClosedUHP x) ht.le) =
      ∫ u : ℝ, (poissonKernelUHP ((t : ℂ) * I) u : ℂ) * f (ofRealClosedUHP (x - u)) := by
  have hw : 0 < (((x : ℂ) + (t : ℂ) * I)).im := by simpa using ht
  have hshift : (⟨(x : ℂ) + (t : ℂ) * I, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ :
      closedUpperHalfPlane) = shiftClosedUHP (ofRealClosedUHP x) ht.le := rfl
  rw [← hshift, poissonIntegral_eq_of_memHalfPlaneRadial hf hw,
    ← integral_sub_left_eq_self (fun u : ℝ ↦
      (poissonKernelUHP ((x : ℂ) + (t : ℂ) * I) u : ℂ) * f (ofRealClosedUHP u)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; congr 2; rw [poissonKernelUHP_def, poissonKernelUHP_def]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]; ring

/-- Joint integrability on $\mathbb{R}^2$ of the 2D Poisson convolution integrand. -/
theorem integrable_poissonKernelUHPTwo_mul_ofReal_sub {Φ : UHP2Lp}
    (hΦ : Φ ∈ HalfPlaneRadialTwoAlg) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      (poissonKernelUHP ((t : ℂ) * I) p.1 *
        poissonKernelUHP ((t : ℂ) * I) p.2 : ℂ) *
        Φ (ofRealClosedUHP (x - p.1), ofRealClosedUHP (y - p.2))) := by
  have ht_im : 0 < (((t : ℂ) * I)).im := by simpa using ht
  have hint_P := integrable_poissonKernelUHPTwo ht_im ht_im
  have hmeas_Φ : Measurable (fun p : ℝ × ℝ ↦
      Φ (ofRealClosedUHP (x - p.1), ofRealClosedUHP (y - p.2))) :=
    (measurable_restrict_of_memHalfPlaneRadialTwo hΦ).comp
      (((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd)).measurable)
  have hmeas_P : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (poissonKernelUHP ((t : ℂ) * I) p.1 *
        poissonKernelUHP ((t : ℂ) * I) p.2 : ℂ)) volume := by
    simpa only [Complex.ofReal_mul] using
      Complex.continuous_ofReal.comp_aestronglyMeasurable hint_P.aestronglyMeasurable
  refine (hint_P.const_mul ‖Φ‖).mono' (hmeas_P.mul hmeas_Φ.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (poissonKernelUHP_nonneg ht_im p.1),
    Real.norm_of_nonneg (poissonKernelUHP_nonneg ht_im p.2), mul_comm]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero Φ _)
    (poissonKernelUHPTwo_nonneg ht_im ht_im p)

/-- **Two-dimensional Poisson convolution identity** for `uhpShiftTwo` on $\mathbb{R}^2$. -/
theorem uhpShiftTwo_ofReal_eq_poissonConv {Φ : UHP2Lp} (hΦ : Φ ∈ HalfPlaneRadialTwoAlg)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    uhpShiftTwo t ht Φ (ofRealClosedUHP x, ofRealClosedUHP y) =
      ∫ p : ℝ × ℝ, (poissonKernelUHP ((t : ℂ) * I) p.1 *
        poissonKernelUHP ((t : ℂ) * I) p.2 : ℂ) *
        Φ (ofRealClosedUHP (x - p.1), ofRealClosedUHP (y - p.2)) := by
  rw [uhpShiftTwo_apply,
    poissonConv_one_dim (hΦ.memHalfPlaneRadial_left (shiftClosedUHP (ofRealClosedUHP y) ht.le))
      ht x, Measure.volume_eq_prod,
    integral_prod _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸
      integrable_poissonKernelUHPTwo_mul_ofReal_sub hΦ ht x y)]
  refine integral_congr_ae (Eventually.of_forall fun p₁ ↦ ?_)
  dsimp only
  rw [poissonConv_one_dim (hΦ.memHalfPlaneRadial_right (ofRealClosedUHP (x - p₁))) ht y,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p₂ ↦ by dsimp only; ring)

/-! ### Tensor-Product Constructors and Strict-Inclusion Witnesses -/
/-- Pointwise tensor product `(z, w) ↦ f.1 z * g.1 w` on `closedUpperHalfPlane`. -/
noncomputable def halfPlaneRadialTwoProd (f g : HalfPlaneRadialAlg) : UHP2Lp :=
  ⟨fun p ↦ f.val p.1 * g.val p.2, memℓp_infty ⟨‖f‖ * ‖g‖, by
    rintro _ ⟨p, rfl⟩; dsimp only; rw [norm_mul]
    exact mul_le_mul (norm_halfPlaneRadialAlg_apply_le f p.1)
      (norm_halfPlaneRadialAlg_apply_le g p.2) (norm_nonneg _) (norm_nonneg _)⟩⟩

lemma halfPlaneRadialTwoProd_def (f g : HalfPlaneRadialAlg) :
    ⇑(halfPlaneRadialTwoProd f g) = fun p ↦ f.val p.1 * g.val p.2 := by rfl

@[simp, grind =] lemma halfPlaneRadialTwoProd_apply (f g : HalfPlaneRadialAlg)
    (p : closedUpperHalfPlane × closedUpperHalfPlane) :
    halfPlaneRadialTwoProd f g p = f.val p.1 * g.val p.2 := by rfl

/-- Tensor product of $f, g \in H^\infty_{\mathrm{r}}(\mathbb{C}_+)$ lies in
$H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$. -/
theorem halfPlaneRadialTwoProd_mem_halfPlaneRadialTwoAlg (f g : HalfPlaneRadialAlg) :
    halfPlaneRadialTwoProd f g ∈ HalfPlaneRadialTwoAlg := by
  rw [mem_halfPlaneRadialTwoAlg_iff, memHalfPlaneRadialTwo_iff_separately]
  refine ⟨lp.memℓp _, fun w ↦ ?_, fun z ↦ ?_⟩
  · exact (show (fun z ↦ halfPlaneRadialTwoProd f g (z, w)) = (g.val w) • f.val by
      funext z; simp [smul_eq_mul, mul_comm]) ▸ f.property.smul (g.val w)
  · exact (show (fun w ↦ halfPlaneRadialTwoProd f g (z, w)) = (f.val z) • g.val by
      funext w; simp [smul_eq_mul]) ▸ g.property.smul (f.val z)

/-- Tensor product of $f, g \in \mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$ lies in
$C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)$. -/
theorem halfPlaneContBoundaryTwoProd_mem (f g : HalfPlaneContBoundaryAlg) :
    halfPlaneRadialTwoProd (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg f)
        (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg g) ∈ HalfPlaneContBoundaryTwoAlg :=
  ⟨lp.memℓp _, fun w ↦ ⟨(g.val w) • f, fun z ↦ by simp [smul_eq_mul, mul_comm]⟩,
    fun z ↦ ⟨(f.val z) • g, fun w ↦ by simp [smul_eq_mul]⟩⟩

/-- Tensor product of $f, g \in \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$ lies in
$C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)$. -/
theorem halfPlaneVanishingTwoProd_mem (f g : HalfPlaneVanishingAlg) :
    halfPlaneRadialTwoProd (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg f.val)
        (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg g.val) ∈ HalfPlaneVanishingTwoAlg :=
  ⟨lp.memℓp _, fun w ↦ ⟨(g.val.val w) • f, fun z ↦ by simp [smul_eq_mul, mul_comm]⟩,
    fun z ↦ ⟨(f.val.val z) • g, fun w ↦ by simp [smul_eq_mul]⟩⟩

/-- Non-constant positive witness $(z + i)^{-1} (w + i)^{-1}$ in
$C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)$. -/
noncomputable def invAddITwoProd : UHP2Lp :=
  halfPlaneRadialTwoProd (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg invAddIContBoundary)
    (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg invAddIContBoundary)

@[simp, grind =] lemma invAddITwoProd_apply (z w : closedUpperHalfPlane) :
    invAddITwoProd (z, w) = (1 / (z.val + I)) * (1 / (w.val + I)) := by simp [invAddITwoProd]

/-- `Complex.invAddITwoProd` belongs to $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)$. -/
theorem invAddITwoProd_mem_halfPlaneVanishingTwoAlg :
    invAddITwoProd ∈ HalfPlaneVanishingTwoAlg :=
  halfPlaneVanishingTwoProd_mem ⟨invAddIContBoundary, invAddI_mem_halfPlaneVanishingAlg⟩
    ⟨invAddIContBoundary, invAddI_mem_halfPlaneVanishingAlg⟩

/-- Separating witness $(z, w) \mapsto \exp(i z)$ in
$C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2) \setminus
C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)$. -/
noncomputable def expIMulLeftTwo : UHP2Lp :=
  halfPlaneRadialTwoProd (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg expIMulContBoundary) 1

@[simp, grind =] lemma expIMulLeftTwo_apply (z w : closedUpperHalfPlane) :
    expIMulLeftTwo (z, w) = Complex.exp (I * z.val) := by simp [expIMulLeftTwo]

/-- `Complex.expIMulLeftTwo` belongs to $C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)$. -/
theorem expIMulLeftTwo_mem_halfPlaneContBoundaryTwoAlg :
    expIMulLeftTwo ∈ HalfPlaneContBoundaryTwoAlg := by
  have h1 : (1 : HalfPlaneRadialAlg) = HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg 1 :=
    (map_one HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg).symm
  simpa only [expIMulLeftTwo, h1] using halfPlaneContBoundaryTwoProd_mem expIMulContBoundary 1

/-- Negative witness: `Complex.expIMulLeftTwo` lies outside
$C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)$. -/
theorem expIMulLeftTwo_notMem_halfPlaneVanishingTwoAlg :
    expIMulLeftTwo ∉ HalfPlaneVanishingTwoAlg := by
  intro hmem; obtain ⟨f, hf⟩ := hmem.2.1 (ofRealClosedUHP 0)
  have heq : f.val = expIMulContBoundary := by
    apply Subtype.ext; ext z; simpa [expIMulLeftTwo_apply] using hf z
  exact expIMul_notMem_halfPlaneVanishingAlg (heq ▸ f.property)

/-- Separating witness $(z, w) \mapsto \exp(-i/z) \cdot 1$ (extended by $0$ at $z = 0$) in
$H^\infty_{\mathrm{r}}(\mathbb{C}_+^2) \setminus
C^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)$. -/
noncomputable def expNegIDivLeftTwo : UHP2Lp := halfPlaneRadialTwoProd expNegIDivRadial 1

@[simp, grind =] lemma expNegIDivLeftTwo_apply (z w : closedUpperHalfPlane) :
    expNegIDivLeftTwo (z, w) = if z.val = 0 then 0 else Complex.exp (-I / z.val) := by
  simp [expNegIDivLeftTwo]

/-- `Complex.expNegIDivLeftTwo` belongs to $H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)$. -/
theorem expNegIDivLeftTwo_mem_halfPlaneRadialTwoAlg :
    expNegIDivLeftTwo ∈ HalfPlaneRadialTwoAlg :=
  halfPlaneRadialTwoProd_mem_halfPlaneRadialTwoAlg expNegIDivRadial 1

/-- Negative separation witness: `Complex.expNegIDivLeftTwo` lies outside
`Complex.HalfPlaneContBoundaryTwoAlg`. -/
theorem expNegIDivLeftTwo_notMem_halfPlaneContBoundaryTwoAlg :
    expNegIDivLeftTwo ∉ HalfPlaneContBoundaryTwoAlg := by
  intro hmem; obtain ⟨f, hf⟩ := hmem.2.1 (ofRealClosedUHP 0)
  apply expNegIDiv_notMem_range_toHalfPlaneRadialAlg
  refine ⟨f, ?_⟩; apply Subtype.ext; apply lp.ext; funext z
  simpa [expNegIDivLeftTwo_apply] using hf z

end Complex
