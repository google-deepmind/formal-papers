module

public import PaperLib.Dynamics.Flow.Fenichel.Defs

import PaperLib.Dynamics.Flow.Fenichel.CenterStableManifold
import PaperLib.Dynamics.Flow.Fenichel.CutoffFlowBuild
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-!
# Proof of Fenichel's Local Critical-Manifold Persistence Theorem

Assembles the center-stable graph `W^{cs}` (`exists_centerStableGraph` for `D`) and the
center-unstable graph `W^{cu}` (`exists_centerStableGraph` for `D.neg`) to construct the
persisting locally flow-invariant $C^r$ slow manifold $M' = W^{cs} \cap W^{cu}$ and proves
`PaperLib.Dynamics.fenichel_criticalManifold_localPersistence_proof` under standard Lean axioms.

## Main declarations

* `PaperLib.Dynamics.fenichel_criticalManifold_localPersistence_proof`: complete standard-Lean-axiom
  proof of Fenichel's local critical-manifold persistence theorem with boundary and uniform
  $C^1$-closeness to the identity.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98, Theorem 9.1.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, 2015, Chapter 3, Theorem 3.1.4.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap
open scoped NNReal

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `‖A‖ < 1` in `E →L[ℝ] E`, then `1 - A` is invertible as a continuous linear map. -/
private lemma isInvertible_one_sub_of_norm_lt_one {A : E →L[ℝ] E} (hA : ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ E - A).IsInvertible := by
  let u : (E →L[ℝ] E)ˣ := Units.oneSub A hA
  have hu : (u : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - A := rfl
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E))
    ?_ ?_
  · rw [← hu]; exact u.mul_inv
  · rw [← hu]; exact u.inv_mul

/-- Local `C^r` smoothness and `C^1` derivative bound for `y ↦ h (T.π y)` near `x₀ ∈ M₀ ∩ U₁`
via the implicit function theorem on `H (x, w) = w - u (x + w) - v (x + w)`. -/
private lemma centerManifold_loc_smooth {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    (hU₁_UM : U₁ ⊆ U_M)
    {u v h : E → E}
    (hu_cd : ContDiffOn ℝ r u (tubeOpen T U_M ρ))
    (hu_C1 : ∀ y ∈ tubeOpen T U_M ρ, ‖fderiv ℝ u y‖ ≤ min (1 / 8) ε_cs)
    (hv_cd : ContDiffOn ℝ r v (tubeOpen T U_M ρ))
    (hv_C1 : ∀ y ∈ tubeOpen T U_M ρ, ‖fderiv ℝ v y‖ ≤ min (1 / 8) ε_cs)
    (huv_lip : ∀ {s : Set E}, Convex ℝ s → s ⊆ tubeOpen T U_M ρ →
      ∀ y₁ ∈ s, ∀ y₂ ∈ s, ‖(u y₁ + v y₁) - (u y₂ + v y₂)‖ ≤ (1 / 4 : ℝ) * ‖y₁ - y₂‖)
    (hh_fix : ∀ x ∈ M₀ ∩ U₁, x + h x ∈ tubeOpen T U_M ρ ∧ h x = u (x + h x) + v (x + h x))
    (hh_cont : ContinuousOn h (M₀ ∩ U₁))
    {x₀ : E} (hx₀ : x₀ ∈ M₀ ∩ U₁) :
    ∃ V₀ : Set E, IsOpen V₀ ∧ x₀ ∈ V₀ ∧ V₀ ⊆ T.V ∧
      ContDiffOn ℝ r (fun y ↦ h (T.π y)) V₀ ∧
      ‖fderiv ℝ (fun y ↦ h (T.π y)) x₀‖ ≤ 3 * min (1 / 8) ε_cs * (M + 2) := by
  let U : Set E := tubeOpen T U_M ρ
  let L₀ : ℝ := min (1 / 8) ε_cs
  have hder := P.derived
  have hU_open : IsOpen U := isOpen_tubeOpen T D.hUM_open ρ
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
  have hr_ne0 : ((r : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    have h1 : 1 ≤ r := D.hr
    have : r ≠ 0 := by omega
    exact_mod_cast this
  let WH : Set (E × E) := {p : E × E | p.1 + p.2 ∈ U}
  let H : E × E → E := fun p ↦ p.2 - u (p.1 + p.2) - v (p.1 + p.2)
  have hWH_open : IsOpen WH := hU_open.preimage (continuous_fst.add continuous_snd)
  have hH_cd : ContDiffOn ℝ r H WH :=
    (contDiff_snd.contDiffOn.sub (hu_cd.comp (contDiff_fst.add contDiff_snd).contDiffOn
      fun _ hp ↦ hp)).sub (hv_cd.comp (contDiff_fst.add contDiff_snd).contDiffOn fun _ hp ↦ hp)
  have h0p := hh_fix x₀ hx₀
  have hp₀_mem : (x₀, h x₀) ∈ WH := h0p.1
  have hH0 : H (x₀, h x₀) = 0 := by
    dsimp only [H]
    nth_rw 1 [h0p.2]
    abel
  have hu_d : DifferentiableAt ℝ u (x₀ + h x₀) :=
    ((hu_cd.of_le hr1).contDiffAt (hU_open.mem_nhds hp₀_mem)).differentiableAt one_ne_zero
  have hv_d : DifferentiableAt ℝ v (x₀ + h x₀) :=
    ((hv_cd.of_le hr1).contDiffAt (hU_open.mem_nhds hp₀_mem)).differentiableAt one_ne_zero
  let A : E →L[ℝ] E := fderiv ℝ u (x₀ + h x₀) + fderiv ℝ v (x₀ + h x₀)
  have hA_bd : ‖A‖ ≤ 2 * L₀ :=
    (norm_add_le _ _).trans (by linarith only [hu_C1 _ hp₀_mem, hv_C1 _ hp₀_mem])
  have hH_d : HasFDerivAt H
      (snd ℝ E E - A.comp (fst ℝ E E + snd ℝ E E)) (x₀, h x₀) := by
    have hadd : HasFDerivAt (fun p : E × E ↦ p.1 + p.2) (fst ℝ E E + snd ℝ E E) (x₀, h x₀) :=
      (hasFDerivAt_fst (p := (x₀, h x₀))).add (hasFDerivAt_snd (p := (x₀, h x₀)))
    have hu_c := hu_d.hasFDerivAt.comp (x₀, h x₀) hadd
    have hv_c := hv_d.hasFDerivAt.comp (x₀, h x₀) hadd
    have hsub := ((hasFDerivAt_snd (p := (x₀, h x₀))).sub hu_c).sub hv_c
    refine hsub.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩
    simp only [A, sub_apply, add_apply, comp_apply, coe_fst', coe_snd']
    abel
  have hD2_eq : fderiv ℝ H (x₀, h x₀) ∘L inr ℝ E E = ContinuousLinearMap.id ℝ E - A := by
    rw [hH_d.fderiv]
    apply ContinuousLinearMap.ext; intro w
    simp [A]
  have hD2_inv : (fderiv ℝ H (x₀, h x₀) ∘L inr ℝ E E).IsInvertible := by
    rw [hD2_eq]
    exact isInvertible_one_sub_of_norm_lt_one (by linarith only [hA_bd, hder.2.1])
  have hH_at : ContDiffAt ℝ r H (x₀, h x₀) := hH_cd.contDiffAt (hWH_open.mem_nhds hp₀_mem)
  obtain ⟨W₀, hW₀_open, hx₀W₀, hg₀_cd_raw⟩ :=
    hH_cd.exists_isOpen_contDiffOn_implicitFunction hWH_open hp₀_mem hr_ne0 hD2_inv
  obtain ⟨g₀, hg₀_cd, hg₀_x₀, hg₀_eq⟩ : ∃ g₀ : E → E,
      ContDiffOn ℝ r g₀ W₀ ∧ g₀ x₀ = h x₀ ∧ (∀ᶠ x in 𝓝 x₀, H (x, g₀ x) = 0) :=
    ⟨hH_at.implicitFunction hr_ne0 hD2_inv, hg₀_cd_raw,
      hH_at.implicitFunction_apply_self hr_ne0 hD2_inv,
      by simpa [hH0] using hH_at.eventually_apply_implicitFunction hr_ne0 hD2_inv⟩
  obtain ⟨s₀, hs₀_pos, hs₀_sub⟩ := Metric.isOpen_iff.mp hU_open (x₀ + h x₀) hp₀_mem
  have hg₀_at : ContinuousAt g₀ x₀ := hg₀_cd.continuousOn.continuousAt (hW₀_open.mem_nhds hx₀W₀)
  have hev_g₀_ball : ∀ᶠ x in 𝓝 x₀, x + g₀ x ∈ ball (x₀ + h x₀) s₀ :=
    (continuousAt_id.fun_add hg₀_at).eventually (isOpen_ball.mem_nhds
      (by dsimp only; rw [hg₀_x₀]; exact mem_ball_self hs₀_pos))
  have hev_h_ball : ∀ᶠ x in 𝓝[M₀ ∩ U₁] x₀, x + h x ∈ ball (x₀ + h x₀) s₀ :=
    (continuousWithinAt_id.add (hh_cont x₀ hx₀)).eventually (isOpen_ball.mem_nhds
      (mem_ball_self hs₀_pos))
  have hev_W₀ : ∀ᶠ x in 𝓝 x₀, x ∈ W₀ := hW₀_open.mem_nhds hx₀W₀
  have hev_left : ∀ᶠ x in 𝓝[M₀ ∩ U₁] x₀,
      x ∈ W₀ ∧ H (x, g₀ x) = 0 ∧ x + g₀ x ∈ ball (x₀ + h x₀) s₀ :=
    nhdsWithin_le_nhds (hev_W₀.and (hg₀_eq.and hev_g₀_ball))
  have hev_all := hev_left.and hev_h_ball
  rw [eventually_nhdsWithin_iff] at hev_all
  obtain ⟨W₁, hW₁_sub, hW₁_open, hx₀W₁⟩ := _root_.mem_nhds_iff.mp hev_all
  have hg₀_eq_h : ∀ x ∈ (M₀ ∩ U₁) ∩ W₁, g₀ x = h x := by
    intro x ⟨hx, hxW₁⟩
    obtain ⟨⟨_, hHx, hbg⟩, hbh⟩ := hW₁_sub hxW₁ hx
    have hgx_fix : g₀ x = u (x + g₀ x) + v (x + g₀ x) := by
      simp only [H] at hHx
      calc g₀ x = (g₀ x - u (x + g₀ x) - v (x + g₀ x)) + (u (x + g₀ x) + v (x + g₀ x)) := by abel
        _ = u (x + g₀ x) + v (x + g₀ x) := by rw [hHx, zero_add]
    have hlip := huv_lip (convex_ball (x₀ + h x₀) s₀) hs₀_sub (x + g₀ x) hbg (x + h x) hbh
    rw [← hgx_fix, ← (hh_fix x hx).2, add_sub_add_left_eq_sub] at hlip
    have h0 : ‖g₀ x - h x‖ = 0 := le_antisymm (by linarith only [hlip, norm_nonneg (g₀ x - h x)])
      (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let V₀ : Set E := T.V ∩ T.π ⁻¹' (U₁ ∩ W₁ ∩ W₀)
  have hV₀_open : IsOpen V₀ :=
    T.contDiff_π.continuousOn.isOpen_inter_preimage T.isOpen_V
      ((D.hU₁_open.inter hW₁_open).inter hW₀_open)
  have hx₀K₀ : x₀ ∈ K₀ := D.hM₀_clUM ⟨hx₀.1, subset_closure (hU₁_UM hx₀.2)⟩
  have hx₀V : x₀ ∈ T.V := T.U₀_subset_V (T.K₀_subset_U₀ hx₀K₀)
  have hπx₀ : T.π x₀ = x₀ := T.idem_on_M₀ x₀ ⟨hx₀.1, hx₀V⟩
  have hx₀V₀ : x₀ ∈ V₀ := ⟨hx₀V, by rw [mem_preimage, hπx₀]; exact ⟨⟨hx₀.2, hx₀W₁⟩, hx₀W₀⟩⟩
  have heq_V₀ : EqOn (fun y ↦ h (T.π y)) (fun y ↦ g₀ (T.π y)) V₀ := fun y hy ↦
    (hg₀_eq_h (T.π y) ⟨⟨(T.mapsTo_M₀ y hy.1).1, hy.2.1.1⟩, hy.2.1.2⟩).symm
  have hcd_V₀ : ContDiffOn ℝ r (fun y ↦ h (T.π y)) V₀ := by
    have hcomp : ContDiffOn ℝ r (fun y ↦ g₀ (T.π y)) V₀ :=
      hg₀_cd.comp (T.contDiff_π.mono inter_subset_left) (fun _ hy ↦ hy.2.2)
    exact hcomp.congr heq_V₀
  have hderiv_bd : ‖fderiv ℝ (fun y ↦ h (T.π y)) x₀‖ ≤ 3 * L₀ * (M + 2) := by
    have hg₀_d : DifferentiableAt ℝ g₀ x₀ :=
      ((hg₀_cd.of_le hr1).contDiffAt (hW₀_open.mem_nhds hx₀W₀)).differentiableAt one_ne_zero
    have hπ_d : DifferentiableAt ℝ T.π x₀ :=
      ((T.contDiff_π.of_le hr1).contDiffAt
        (T.isOpen_V.mem_nhds hx₀V)).differentiableAt one_ne_zero
    have hfg_eq : (fun y ↦ h (T.π y)) =ᶠ[𝓝 x₀] fun y ↦ g₀ (T.π y) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V₀, hV₀_open.mem_nhds hx₀V₀, heq_V₀⟩
    have hfd_comp : fderiv ℝ (fun y ↦ h (T.π y)) x₀ =
        (fderiv ℝ g₀ x₀).comp (fderiv ℝ T.π x₀) := by
      rw [hfg_eq.fderiv_eq]
      have hg_π : HasFDerivAt g₀ (fderiv ℝ g₀ x₀) (T.π x₀) := by
        rw [hπx₀]; exact hg₀_d.hasFDerivAt
      exact (hg_π.comp x₀ hπ_d.hasFDerivAt).fderiv
    have hcomp0 : HasFDerivAt (fun x ↦ H (x, g₀ x))
        (fderiv ℝ g₀ x₀ - A.comp (ContinuousLinearMap.id ℝ E + fderiv ℝ g₀ x₀)) x₀ := by
      have hpair : HasFDerivAt (fun x ↦ (x, g₀ x))
          ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ g₀ x₀)) x₀ :=
        (hasFDerivAt_id x₀).prodMk hg₀_d.hasFDerivAt
      have hHc := (show HasFDerivAt H _ (x₀, g₀ x₀) by rw [hg₀_x₀]; exact hH_d).comp x₀ hpair
      refine hHc.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro w
      simp [A]
    have hzero : fderiv ℝ (fun x ↦ H (x, g₀ x)) x₀ = 0 := by
      have hev0 : (fun x ↦ H (x, g₀ x)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : E) := hg₀_eq
      rw [hev0.fderiv_eq, fderiv_const_apply]
    have hDg_eq : fderiv ℝ g₀ x₀ = A.comp (ContinuousLinearMap.id ℝ E + fderiv ℝ g₀ x₀) := by
      have hsub0 : fderiv ℝ g₀ x₀ - A.comp (ContinuousLinearMap.id ℝ E + fderiv ℝ g₀ x₀) = 0 := by
        rw [← hcomp0.fderiv, hzero]
      exact sub_eq_zero.mp hsub0
    have hDg_bd : ‖fderiv ℝ g₀ x₀‖ ≤ 3 * L₀ := by
      have h1 : ‖fderiv ℝ g₀ x₀‖ ≤ ‖A‖ * (1 + ‖fderiv ℝ g₀ x₀‖) := by
        nth_rw 1 [hDg_eq]
        have h2 := opNorm_comp_le A (ContinuousLinearMap.id ℝ E + fderiv ℝ g₀ x₀)
        have h3 : ‖ContinuousLinearMap.id ℝ E + fderiv ℝ g₀ x₀‖ ≤ 1 + ‖fderiv ℝ g₀ x₀‖ := by
          have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          linarith only [norm_add_le (ContinuousLinearMap.id ℝ E) (fderiv ℝ g₀ x₀), hid]
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg A))
      have h2 : ‖A‖ * (1 + ‖fderiv ℝ g₀ x₀‖) ≤ (2 * L₀) * (1 + ‖fderiv ℝ g₀ x₀‖) :=
        mul_le_mul_of_nonneg_right hA_bd (by positivity)
      have h3 : (2 * L₀) * ‖fderiv ℝ g₀ x₀‖ ≤ (1 / 4 : ℝ) * ‖fderiv ℝ g₀ x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hder.2.1]) (norm_nonneg _)
      linarith only [h1, h2, h3, hder.1]
    have hx₀_cl : x₀ ∈ tubeClosed T U_M ρ := by
      refine ⟨hx₀V, by rw [hπx₀]; exact subset_closure (hU₁_UM hx₀.2), ?_, ?_⟩
      · rw [hπx₀, sub_self, map_zero, norm_zero]; exact D.hρ.le
      · rw [hπx₀, sub_self, map_zero, norm_zero]; exact D.hρ.le
    have hπ_bd : ‖fderiv ℝ T.π x₀‖ ≤ M + 2 := by
      have h1 := D.hπ_fderiv_bd x₀ hx₀_cl
      rw [hπx₀] at h1
      have h2 : ‖S.Pc x₀‖ ≤ M := (D.hK₀_bounds x₀ hx₀K₀).1
      have htri := norm_sub_norm_le (fderiv ℝ T.π x₀) (S.Pc x₀)
      linarith only [htri, h1, h2, hder.2.2.2.2.2.2.2.2.2]
    rw [hfd_comp]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul hDg_bd hπ_bd (norm_nonneg _) (by linarith [hder.1]))
  exact ⟨V₀, hV₀_open, hx₀V₀, inter_subset_left, hcd_V₀, hderiv_bd⟩

/-- Fiber intersection and smooth ambient extension of `W^{cs} ∩ W^{cu}` over `M₀ ∩ U₁`. -/
private lemma exists_centerManifold_graph {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    (hU₁_UM : U₁ ⊆ U_M)
    {u v : E → E}
    (hu_cd : ContDiffOn ℝ r u (tubeOpen T U_M ρ))
    (hu_C0 : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u y‖ ≤ fiberRadius M ρ T_step)
    (hu_C1 : ∀ y ∈ tubeOpen T U_M ρ, ‖fderiv ℝ u y‖ ≤ min (1 / 8) ε_cs)
    (hu_Pu : ∀ y ∈ closure (tubeOpen T U_M ρ), S.Pu (T.π y) (u y) = u y)
    (hv_cd : ContDiffOn ℝ r v (tubeOpen T U_M ρ))
    (hv_C0 : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖v y‖ ≤ fiberRadius M ρ T_step)
    (hv_C1 : ∀ y ∈ tubeOpen T U_M ρ, ‖fderiv ℝ v y‖ ≤ min (1 / 8) ε_cs)
    (hv_Ps : ∀ y ∈ closure (tubeOpen T U_M ρ), S.Ps (T.π y) (v y) = v y) :
    ∃ (h : E → E) (U_amb : Set E),
      IsOpen U_amb ∧ M₀ ∩ U₁ ⊆ U_amb ∧ U_amb ⊆ T.V ∧
      (∀ x ∈ M₀ ∩ U₁,
        S.Pc x (h x) = 0 ∧
        ‖h x‖ ≤ 2 * fiberRadius M ρ T_step ∧
        x + h x ∈ tubeOpen T U₁ (ρ / 2) ∧
        T.π (x + h x) = x ∧
        h x = u (x + h x) + v (x + h x) ∧
        coordU T (x + h x) = u (x + h x) ∧
        coordU T.neg (x + h x) = v (x + h x) ∧
        projCS T (x + h x) + u (x + h x) = x + h x ∧
        projCS T.neg (x + h x) + v (x + h x) = x + h x) ∧
      (∀ w ∈ tubeOpen T U₁ (ρ / 2),
        coordU T w = u w → coordU T.neg w = v w → w = T.π w + h (T.π w)) ∧
      ContDiffOn ℝ r (fun y ↦ h (T.π y)) U_amb ∧
      (∀ x ∈ M₀ ∩ U₁, ‖fderiv ℝ (fun y ↦ h (T.π y)) x‖ ≤ 3 * min (1 / 8) ε_cs * (M + 2)) := by
  classical
  let U : Set E := tubeOpen T U_M ρ
  let K_tube : Set E := closure U
  let r_w : ℝ := fiberRadius M ρ T_step
  let L₀ : ℝ := min (1 / 8) ε_cs
  have hder := P.derived
  have hU_open : IsOpen U := isOpen_tubeOpen T D.hUM_open ρ
  have hrw_pos : 0 < r_w := fiberRadius_pos D.hM D.hρ
  have hfr := mul_fiberRadius_le D.hM D.hρ D.hT_step
  have hrw_le : r_w ≤ ρ / 16 := by nlinarith only [hfr.1, D.hM, hrw_pos]
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
  -- Fiber geometry: for `x ∈ M₀ ∩ U₁` and `w ∈ ker (S.Pc x)` with `‖w‖ ≤ 3 * r_w`, `x + w` lies
  -- in `tubeOpen T U₁ (ρ / 2)` and retracts to `x`.
  have hfiber_mem : ∀ x ∈ M₀ ∩ U₁, ∀ w : E, S.Pc x w = 0 → ‖w‖ ≤ 3 * r_w →
      x + w ∈ tubeOpen T U₁ (ρ / 2) ∧ T.π (x + w) = x := by
    intro x hx w hPcw hw_bd
    have hxK₀ : x ∈ K₀ := D.hM₀_clUM ⟨hx.1, subset_closure (hU₁_UM hx.2)⟩
    have hxU₀ : x ∈ T.U₀ := T.K₀_subset_U₀ hxK₀
    have hw_lt_δ : ‖w‖ < T.δ := by linarith only [hw_bd, hrw_le, D.h2ρ_lt_δ, D.hρ]
    have hret := T.retract_fiber x ⟨hx.1, hxU₀⟩ w hPcw hw_lt_δ
    have hPs_bd : ‖S.Ps x w‖ < ρ / 2 := by
      have h1 : ‖S.Ps x w‖ ≤ M * ‖w‖ :=
        (S.Ps x).le_opNorm w |>.trans
          (mul_le_mul_of_nonneg_right (D.hK₀_bounds x hxK₀).2.1 (norm_nonneg w))
      have h2 : M * ‖w‖ ≤ M * (3 * r_w) := mul_le_mul_of_nonneg_left hw_bd (by linarith [D.hM])
      linarith only [h1, h2, hfr.1, D.hρ]
    have hPu_bd : ‖S.Pu x w‖ < ρ / 2 := by
      have h1 : ‖S.Pu x w‖ ≤ M * ‖w‖ :=
        (S.Pu x).le_opNorm w |>.trans
          (mul_le_mul_of_nonneg_right (D.hK₀_bounds x hxK₀).2.2.1 (norm_nonneg w))
      have h2 : M * ‖w‖ ≤ M * (3 * r_w) := mul_le_mul_of_nonneg_left hw_bd (by linarith [D.hM])
      linarith only [h1, h2, hfr.1, D.hρ]
    refine ⟨⟨hret.1, ?_, ?_, ?_⟩, hret.2⟩
    · rw [hret.2]; exact hx.2
    · rw [hret.2, add_sub_cancel_left]; exact hPs_bd
    · rw [hret.2, add_sub_cancel_left]; exact hPu_bd
  have htube_sub_U : tubeOpen T U₁ (ρ / 2) ⊆ U := fun y hy ↦
    ⟨hy.1, hU₁_UM hy.2.1, by linarith [hy.2.2.1, D.hρ], by linarith [hy.2.2.2, D.hρ]⟩
  -- Lipschitz bound `2 * L₀ ≤ 1 / 4` for `u + v` on any convex subset of `U`
  have huv_lip : ∀ {s : Set E}, Convex ℝ s → s ⊆ U →
      ∀ y₁ ∈ s, ∀ y₂ ∈ s, ‖(u y₁ + v y₁) - (u y₂ + v y₂)‖ ≤ (1 / 4 : ℝ) * ‖y₁ - y₂‖ := by
    intro s hs_conv hsU y₁ hy₁ y₂ hy₂
    have hf_diff : ∀ z ∈ s, DifferentiableAt ℝ (fun z ↦ u z + v z) z := fun z hz ↦
      (((hu_cd.of_le hr1).contDiffAt (hU_open.mem_nhds (hsU hz))).differentiableAt one_ne_zero).add
        (((hv_cd.of_le hr1).contDiffAt (hU_open.mem_nhds (hsU hz))).differentiableAt one_ne_zero)
    have hfd_bd : ∀ z ∈ s, ‖fderiv ℝ (fun z ↦ u z + v z) z‖ ≤ (1 / 4 : ℝ) := fun z hz ↦ by
      have hud := ((hu_cd.of_le hr1).contDiffAt
        (hU_open.mem_nhds (hsU hz))).differentiableAt one_ne_zero
      have hvd := ((hv_cd.of_le hr1).contDiffAt
        (hU_open.mem_nhds (hsU hz))).differentiableAt one_ne_zero
      rw [(hud.hasFDerivAt.fun_add hvd.hasFDerivAt).fderiv]
      exact (norm_add_le _ _).trans
        (by linarith only [hu_C1 z (hsU hz), hv_C1 z (hsU hz), hder.2.1])
    exact hs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hf_diff z hz).hasFDerivAt.hasFDerivWithinAt) hfd_bd hy₂ hy₁
  -- Fiber contraction for each `x ∈ M₀ ∩ U₁` on `C_x = {w | S.Pc x w = 0 ∧ ‖w‖ ≤ 3 * r_w}`
  have hfiber_exist : ∀ x ∈ M₀ ∩ U₁, ∃ w : E,
      S.Pc x w = 0 ∧ ‖w‖ ≤ 2 * r_w ∧ w = u (x + w) + v (x + w) := by
    intro x hx
    have hxK₀ : x ∈ K₀ := D.hM₀_clUM ⟨hx.1, subset_closure (hU₁_UM hx.2)⟩
    have hxW : x ∈ S.W := T.V_subset_W (T.U₀_subset_V (T.K₀_subset_U₀ hxK₀))
    let Cx : Set E := {w : E | S.Pc x w = 0 ∧ ‖w‖ ≤ 2 * r_w}
    let Φx : E → E := fun w ↦ u (x + w) + v (x + w)
    have hCx_closed : IsClosed Cx := by
      have heq : Cx = {w : E | S.Pc x w = 0} ∩ closedBall (0 : E) (2 * r_w) := by
        ext w; simp [Cx]
      rw [heq]
      exact (isClosed_eq (S.Pc x).continuous continuous_const).inter isClosed_closedBall
    have hCx_conv : Convex ℝ Cx := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      refine ⟨by simp [map_add, map_smul, hw₁.1, hw₂.1], ?_⟩
      calc ‖a • w₁ + b • w₂‖ ≤ ‖a • w₁‖ + ‖b • w₂‖ := norm_add_le _ _
        _ = a * ‖w₁‖ + b * ‖w₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (2 * r_w) + b * (2 * r_w) :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁.2 ha) (mul_le_mul_of_nonneg_left hw₂.2 hb)
        _ = 2 * r_w := by rw [← add_mul, hab, one_mul]
    have hCx_maps : MapsTo Φx Cx Cx := by
      intro w hw
      have hm := hfiber_mem x hx w hw.1 (by linarith [hw.2, hrw_pos])
      have hU_mem : x + w ∈ U := htube_sub_U hm.1
      have hPu_eq : S.Pu x (u (x + w)) = u (x + w) := by
        simpa only [hm.2] using hu_Pu (x + w) (subset_closure hU_mem)
      have hPs_eq : S.Ps x (v (x + w)) = v (x + w) := by
        simpa only [hm.2] using hv_Ps (x + w) (subset_closure hU_mem)
      have hPc_u : S.Pc x (u (x + w)) = 0 := by
        rw [← hPu_eq]
        have hm0 := congrFun (congrArg DFunLike.coe (S.mul_Pc_Pu x hxW)) (u (x + w))
        simpa only [mul_def, comp_apply, zero_apply] using hm0
      have hPc_v : S.Pc x (v (x + w)) = 0 := by
        rw [← hPs_eq]
        have hm0 := congrFun (congrArg DFunLike.coe (S.mul_Pc_Ps x hxW)) (v (x + w))
        simpa only [mul_def, comp_apply, zero_apply] using hm0
      refine ⟨by rw [map_add, hPc_u, hPc_v, add_zero], ?_⟩
      exact (norm_add_le _ _).trans
        (by linarith only [hu_C0 (x + w) (subset_closure hU_mem),
          hv_C0 (x + w) (subset_closure hU_mem)])
    have hCx_contr : ContractingWith (1 / 4 : ℝ≥0) (hCx_maps.restrict Φx Cx Cx) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
      have hshift_conv : Convex ℝ ((fun w ↦ x + w) '' Cx) :=
        hCx_conv.translate x
      have hshift_sub : (fun w ↦ x + w) '' Cx ⊆ U := by
        rintro _ ⟨w, hw, rfl⟩
        exact htube_sub_U (hfiber_mem x hx w hw.1 (by linarith [hw.2, hrw_pos])).1
      have hlip := huv_lip hshift_conv hshift_sub (x + w₁.val) ⟨w₁.val, w₁.property, rfl⟩
        (x + w₂.val) ⟨w₂.val, w₂.property, rfl⟩
      simpa only [Subtype.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat, MapsTo.val_restrict_apply] using hlip
    have h0_mem : (0 : E) ∈ Cx := ⟨map_zero _, by rw [norm_zero]; linarith [hrw_pos]⟩
    obtain ⟨w, hw_mem, hfix, _, _⟩ :=
      hCx_contr.exists_fixedPoint' hCx_closed.isComplete hCx_maps h0_mem (edist_ne_top _ _)
    exact ⟨w, hw_mem.1, hw_mem.2, hfix.symm⟩
  -- Choose canonical fiber displacement `h : E → E`
  let h : E → E := fun x ↦ if hx : x ∈ M₀ ∩ U₁ then (hfiber_exist x hx).choose else 0
  have hh_spec : ∀ x ∈ M₀ ∩ U₁,
      S.Pc x (h x) = 0 ∧ ‖h x‖ ≤ 2 * r_w ∧ h x = u (x + h x) + v (x + h x) := fun x hx ↦ by
    simp only [h, hx, ↓reduceDIte]
    exact (hfiber_exist x hx).choose_spec
  -- Collect all algebraic properties of `x + h x` for `x ∈ M₀ ∩ U₁`
  have hh_props : ∀ x ∈ M₀ ∩ U₁,
      S.Pc x (h x) = 0 ∧
      ‖h x‖ ≤ 2 * r_w ∧
      x + h x ∈ tubeOpen T U₁ (ρ / 2) ∧
      T.π (x + h x) = x ∧
      h x = u (x + h x) + v (x + h x) ∧
      coordU T (x + h x) = u (x + h x) ∧
      coordU T.neg (x + h x) = v (x + h x) ∧
      projCS T (x + h x) + u (x + h x) = x + h x ∧
      projCS T.neg (x + h x) + v (x + h x) = x + h x := by
    intro x hx
    obtain ⟨hPc, hbd, hfix⟩ := hh_spec x hx
    have hxK₀ : x ∈ K₀ := D.hM₀_clUM ⟨hx.1, subset_closure (hU₁_UM hx.2)⟩
    have hxW : x ∈ S.W := T.V_subset_W (T.U₀_subset_V (T.K₀_subset_U₀ hxK₀))
    have hm := hfiber_mem x hx (h x) hPc (by linarith [hbd, hrw_pos])
    have hU_mem : x + h x ∈ U := htube_sub_U hm.1
    have hPu_u : S.Pu x (u (x + h x)) = u (x + h x) := by
      simpa only [hm.2] using hu_Pu (x + h x) (subset_closure hU_mem)
    have hPs_v : S.Ps x (v (x + h x)) = v (x + h x) := by
      simpa only [hm.2] using hv_Ps (x + h x) (subset_closure hU_mem)
    have hPu_v : S.Pu x (v (x + h x)) = 0 := by
      rw [← hPs_v]
      have hm0 := congrFun (congrArg DFunLike.coe (S.mul_Pu_Ps x hxW)) (v (x + h x))
      simpa only [mul_def, comp_apply, zero_apply] using hm0
    have hPs_u : S.Ps x (u (x + h x)) = 0 := by
      rw [← hPu_u]
      have hm0 := congrFun (congrArg DFunLike.coe (S.mul_Ps_Pu x hxW)) (u (x + h x))
      simpa only [mul_def, comp_apply, zero_apply] using hm0
    have hcu : coordU T (x + h x) = u (x + h x) := by
      rw [coordU_eq, hm.2, add_sub_cancel_left]
      nth_rw 1 [hfix]
      rw [map_add, hPu_u, hPu_v, add_zero]
    have hcu_neg : coordU T.neg (x + h x) = v (x + h x) := by
      rw [coordU_eq, TubularRetraction.neg_π, SmoothFenichelSplitting.neg_Pu, hm.2,
        add_sub_cancel_left]
      nth_rw 1 [hfix]
      rw [map_add, hPs_u, hPs_v, zero_add]
    have hpcs : projCS T (x + h x) + u (x + h x) = x + h x := by
      rw [projCS_eq, hm.2, add_sub_cancel_left]
      nth_rw 1 [hfix]
      rw [map_add, hPs_u, hPs_v, zero_add]
      calc (x + v (x + h x)) + u (x + h x) = x + (u (x + h x) + v (x + h x)) := by abel
        _ = x + h x := by rw [← hfix]
    have hpcs_neg : projCS T.neg (x + h x) + v (x + h x) = x + h x := by
      rw [projCS_eq, TubularRetraction.neg_π, SmoothFenichelSplitting.neg_Ps, hm.2,
        add_sub_cancel_left]
      nth_rw 1 [hfix]
      rw [map_add, hPu_u, hPu_v, add_zero]
      calc (x + u (x + h x)) + v (x + h x) = x + (u (x + h x) + v (x + h x)) := by abel
        _ = x + h x := by rw [← hfix]
    exact ⟨hPc, hbd, hm.1, hm.2, hfix, hcu, hcu_neg, hpcs, hpcs_neg⟩
  -- Uniqueness on `tubeOpen T U₁ (ρ / 2)`
  have hh_uniq : ∀ w ∈ tubeOpen T U₁ (ρ / 2),
      coordU T w = u w → coordU T.neg w = v w → w = T.π w + h (T.π w) := by
    intro w hw hcu hcu_neg
    set x := T.π w
    have hx : x ∈ M₀ ∩ U₁ := ⟨(T.mapsTo_M₀ w hw.1).1, hw.2.1⟩
    have hxK₀ : x ∈ K₀ := D.hM₀_clUM ⟨hx.1, subset_closure (hU₁_UM hx.2)⟩
    have hxW : x ∈ S.W := T.V_subset_W (T.U₀_subset_V (T.K₀_subset_U₀ hxK₀))
    have hdw_eq : w - x = u w + v w := by
      have hsum := congrFun (congrArg DFunLike.coe (S.sum_projs x hxW)) (w - x)
      have hPc0 : S.Pc x (w - x) = 0 := T.proj_eq_zero w hw.1
      simp only [add_apply, one_apply_eq_self, hPc0, zero_add] at hsum
      have h1 : S.Pu x (w - x) = u w := by rw [← coordU_eq, hcu]
      have h2 : S.Ps x (w - x) = v w := by
        rw [coordU_eq, TubularRetraction.neg_π, SmoothFenichelSplitting.neg_Pu] at hcu_neg
        exact hcu_neg
      rw [← hsum, h1, h2, add_comm]
    have hdw_bd : ‖w - x‖ ≤ 2 * r_w := by
      rw [hdw_eq]
      exact (norm_add_le _ _).trans
        (by linarith only [hu_C0 w (subset_closure (htube_sub_U hw)),
          hv_C0 w (subset_closure (htube_sub_U hw))])
    have hdw_fix : w - x = u (x + (w - x)) + v (x + (w - x)) := by
      rw [add_sub_cancel]; exact hdw_eq
    have hhp := hh_props x hx
    let Cx : Set E := {z : E | S.Pc x z = 0 ∧ ‖z‖ ≤ 2 * r_w}
    have hCx_conv : Convex ℝ Cx := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      refine ⟨by simp [map_add, map_smul, hw₁.1, hw₂.1], ?_⟩
      calc ‖a • w₁ + b • w₂‖ ≤ ‖a • w₁‖ + ‖b • w₂‖ := norm_add_le _ _
        _ = a * ‖w₁‖ + b * ‖w₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (2 * r_w) + b * (2 * r_w) :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁.2 ha) (mul_le_mul_of_nonneg_left hw₂.2 hb)
        _ = 2 * r_w := by rw [← add_mul, hab, one_mul]
    have hshift_sub : (fun z ↦ x + z) '' Cx ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact htube_sub_U (hfiber_mem x hx z hz.1 (by linarith [hz.2, hrw_pos])).1
    have hlip := huv_lip (hCx_conv.translate x) hshift_sub
      (x + (w - x)) ⟨w - x, ⟨T.proj_eq_zero w hw.1, hdw_bd⟩, rfl⟩
      (x + h x) ⟨h x, ⟨hhp.1, hhp.2.1⟩, rfl⟩
    rw [← hdw_fix, ← hhp.2.2.2.2.1, add_sub_add_left_eq_sub] at hlip
    have h0 : ‖(w - x) - h x‖ = 0 := le_antisymm
      (by linarith only [hlip, norm_nonneg ((w - x) - h x)])
      (norm_nonneg _)
    have heq : w - x = h x := sub_eq_zero.mp (norm_eq_zero.mp h0)
    calc w = x + (w - x) := by abel
      _ = x + h x := by rw [heq]
  -- Continuity of `h` along `M₀ ∩ U₁` via projection of `h x₀` into `ker (S.Pc x)`
  have hh_cont : ContinuousOn h (M₀ ∩ U₁) := by
    intro x₀ hx₀
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    have h0p := hh_props x₀ hx₀
    have hx₀K₀ : x₀ ∈ K₀ := D.hM₀_clUM ⟨hx₀.1, subset_closure (hU₁_UM hx₀.2)⟩
    have hx₀W : x₀ ∈ S.W := T.V_subset_W (T.U₀_subset_V (T.K₀_subset_U₀ hx₀K₀))
    let w1 : E → E := fun x ↦ h x₀ - S.Pc x (h x₀)
    have hw1_at : ContinuousAt w1 x₀ :=
      continuousAt_const.sub ((S.contDiff_Pc.continuousOn.continuousAt
        (S.isOpen_W.mem_nhds hx₀W)).clm_apply continuousAt_const)
    have hw1_x₀ : w1 x₀ = h x₀ := by simp [w1, h0p.1]
    have hx_add_w1 : ContinuousAt (fun x ↦ x + w1 x) x₀ := continuousAt_id.add hw1_at
    have hΦ_at : ContinuousAt (fun x ↦ u (x + w1 x) + v (x + w1 x)) x₀ := by
      have hu_at : ContinuousAt u (x₀ + w1 x₀) :=
        hu_cd.continuousOn.continuousAt
          (hU_open.mem_nhds (by rw [hw1_x₀]; exact htube_sub_U h0p.2.2.1))
      have hv_at : ContinuousAt v (x₀ + w1 x₀) :=
        hv_cd.continuousOn.continuousAt
          (hU_open.mem_nhds (by rw [hw1_x₀]; exact htube_sub_U h0p.2.2.1))
      exact (ContinuousAt.comp (f := fun x ↦ x + w1 x) hu_at hx_add_w1).add
        (ContinuousAt.comp (f := fun x ↦ x + w1 x) hv_at hx_add_w1)
    have hres_at : ContinuousAt (fun x ↦ (u (x + w1 x) + v (x + w1 x)) - w1 x) x₀ :=
      hΦ_at.sub hw1_at
    have hres_0 : (u (x₀ + w1 x₀) + v (x₀ + w1 x₀)) - w1 x₀ = 0 := by
      rw [hw1_x₀, ← h0p.2.2.2.2.1, sub_self]
    have hev1 : ∀ᶠ x in 𝓝 x₀, ‖w1 x - h x₀‖ < min r_w (η / 3) := by
      have hsub : ContinuousAt (fun x ↦ w1 x - h x₀) x₀ := hw1_at.sub continuousAt_const
      have h0 : ‖w1 x₀ - h x₀‖ < min r_w (η / 3) := by
        rw [hw1_x₀, sub_self, norm_zero]; exact lt_min hrw_pos (by linarith)
      exact hsub.norm.eventually (isOpen_Iio.mem_nhds h0)
    have hev2 : ∀ᶠ x in 𝓝 x₀, ‖(u (x + w1 x) + v (x + w1 x)) - w1 x‖ < η / 3 := by
      have h0 : ‖(u (x₀ + w1 x₀) + v (x₀ + w1 x₀)) - w1 x₀‖ < η / 3 := by
        rw [hres_0, norm_zero]; linarith
      exact hres_at.norm.eventually (isOpen_Iio.mem_nhds h0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
    refine ⟨δ, hδ_pos, fun x hx hdx ↦ ?_⟩
    obtain ⟨hw1_close, hres_close⟩ := hδ hdx
    have hxK₀ : x ∈ K₀ := D.hM₀_clUM ⟨hx.1, subset_closure (hU₁_UM hx.2)⟩
    have hxW : x ∈ S.W := T.V_subset_W (T.U₀_subset_V (T.K₀_subset_U₀ hxK₀))
    have hPcw1 : S.Pc x (w1 x) = 0 := by
      have hid := congrFun (congrArg DFunLike.coe (S.idem_Pc x hxW)) (h x₀)
      simp only [mul_def, comp_apply] at hid
      simp only [w1, map_sub, hid, sub_self]
    have hw1_bd : ‖w1 x‖ ≤ 3 * r_w := by
      have ht := norm_sub_norm_le (w1 x) (h x₀)
      linarith only [ht, hw1_close, min_le_left r_w (η / 3), h0p.2.1]
    let Cx' : Set E := {w : E | S.Pc x w = 0 ∧ ‖w‖ ≤ 3 * r_w}
    have hCx'_conv : Convex ℝ Cx' := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      refine ⟨by simp [map_add, map_smul, hw₁.1, hw₂.1], ?_⟩
      calc ‖a • w₁ + b • w₂‖ ≤ ‖a • w₁‖ + ‖b • w₂‖ := norm_add_le _ _
        _ = a * ‖w₁‖ + b * ‖w₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (3 * r_w) + b * (3 * r_w) :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁.2 ha) (mul_le_mul_of_nonneg_left hw₂.2 hb)
        _ = 3 * r_w := by rw [← add_mul, hab, one_mul]
    have hshift_sub : (fun w ↦ x + w) '' Cx' ⊆ U := by
      rintro _ ⟨w, hw, rfl⟩
      exact htube_sub_U (hfiber_mem x hx w hw.1 hw.2).1
    have hxp := hh_props x hx
    have hlip := huv_lip (hCx'_conv.translate x) hshift_sub
      (x + h x) ⟨h x, ⟨hxp.1, by linarith [hxp.2.1, hrw_pos]⟩, rfl⟩
      (x + w1 x) ⟨w1 x, ⟨hPcw1, hw1_bd⟩, rfl⟩
    rw [← hxp.2.2.2.2.1, add_sub_add_left_eq_sub] at hlip
    have hstep : ‖h x - w1 x‖ ≤ (4 / 3 : ℝ) * ‖(u (x + w1 x) + v (x + w1 x)) - w1 x‖ := by
      have htri : ‖h x - w1 x‖ ≤
          ‖h x - (u (x + w1 x) + v (x + w1 x))‖ + ‖(u (x + w1 x) + v (x + w1 x)) - w1 x‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (h x - (u (x + w1 x) + v (x + w1 x))) ((u (x + w1 x) + v (x + w1 x)) - w1 x)
      linarith only [htri, hlip]
    rw [dist_eq_norm]
    have htri2 : ‖h x - h x₀‖ ≤ ‖h x - w1 x‖ + ‖w1 x - h x₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (h x - w1 x) (w1 x - h x₀)
    linarith only [htri2, hstep, hw1_close, hres_close, min_le_right r_w (η / 3), hη]
  have hloc_smooth : ∀ x₀ ∈ M₀ ∩ U₁,
      ∃ V₀ : Set E, IsOpen V₀ ∧ x₀ ∈ V₀ ∧ V₀ ⊆ T.V ∧
        ContDiffOn ℝ r (fun y ↦ h (T.π y)) V₀ ∧
        ‖fderiv ℝ (fun y ↦ h (T.π y)) x₀‖ ≤ 3 * L₀ * (M + 2) := fun x₀ hx₀ ↦
    centerManifold_loc_smooth D P hU₁_UM hu_cd hu_C1 hv_cd hv_C1 huv_lip
      (fun x hx ↦ ⟨htube_sub_U (hh_props x hx).2.2.1, (hh_props x hx).2.2.2.2.1⟩) hh_cont hx₀
  -- Assemble open neighborhood `U_amb = ⋃ x₀ ∈ M₀ ∩ U₁, V₀(x₀)`
  let U_amb : Set E := ⋃ x₀, ⋃ hx₀ : x₀ ∈ M₀ ∩ U₁, (hloc_smooth x₀ hx₀).choose
  have hU_amb_open : IsOpen U_amb :=
    isOpen_iUnion fun x₀ ↦ isOpen_iUnion fun hx₀ ↦ (hloc_smooth x₀ hx₀).choose_spec.1
  have hMU₁_amb : M₀ ∩ U₁ ⊆ U_amb := fun x₀ hx₀ ↦
    mem_iUnion.mpr ⟨x₀, mem_iUnion.mpr ⟨hx₀, (hloc_smooth x₀ hx₀).choose_spec.2.1⟩⟩
  have hU_amb_V : U_amb ⊆ T.V := by
    intro y hy
    rcases mem_iUnion.mp hy with ⟨x₀, hy⟩
    rcases mem_iUnion.mp hy with ⟨hx₀, hyV₀⟩
    exact (hloc_smooth x₀ hx₀).choose_spec.2.2.1 hyV₀
  have hh_ext_cd : ContDiffOn ℝ r (fun y ↦ h (T.π y)) U_amb := fun y hy ↦ by
    rcases mem_iUnion.mp hy with ⟨x₀, hy⟩
    rcases mem_iUnion.mp hy with ⟨hx₀, hyV₀⟩
    have hs := (hloc_smooth x₀ hx₀).choose_spec
    exact (hs.2.2.2.1.contDiffAt (hs.1.mem_nhds hyV₀)).contDiffWithinAt
  exact ⟨h, U_amb, hU_amb_open, hMU₁_amb, hU_amb_V, hh_props, hh_uniq, hh_ext_cd,
    fun x₀ hx₀ ↦ (hloc_smooth x₀ hx₀).choose_spec.2.2.2.2⟩

omit [FiniteDimensional ℝ E] in
/-- Pushes forward $C^r$ submanifold charts of $M_0$ along a $C^r$ section $f$ of `T.π`. -/
private lemma isCkSubmanifold_section {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r d : ℕ} {T : TubularRetraction S r}
    {U₁ U_amb : Set E} {f : E → E}
    (hM₀_sub : _root_.Dynamics.IsCkSubmanifold r Set.univ M₀ d)
    (hU₁_open : IsOpen U₁) (hMU₁_amb : M₀ ∩ U₁ ⊆ U_amb)
    (hf_cd : ContDiffOn ℝ r f U_amb)
    (hf_ret : ∀ x ∈ M₀ ∩ U₁, f x ∈ T.V ∧ T.π (f x) = x) :
    _root_.Dynamics.IsCkSubmanifold r Set.univ (f '' (M₀ ∩ U₁)) d := by
  refine ⟨hM₀_sub.1, subset_univ _, fun z₀ hz₀ ↦ ?_⟩
  rcases hz₀ with ⟨x₀, hx₀, rfl⟩
  obtain ⟨c⟩ := hM₀_sub.2.2 x₀ hx₀.1
  let U' : Set (Fin d → ℝ) := c.U ∩ c.φ ⁻¹' (U₁ ∩ c.W)
  let W' : Set E := T.V ∩ T.π ⁻¹' (U₁ ∩ c.W)
  have hU'_open : IsOpen U' :=
    c.contDiffOn_φ.continuousOn.isOpen_inter_preimage c.isOpen_U (hU₁_open.inter c.isOpen_W)
  have h0_U' : (0 : Fin d → ℝ) ∈ U' :=
    ⟨c.zero_mem_U, by rw [mem_preimage, c.φ_zero]; exact ⟨hx₀.2, c.center_mem_W⟩⟩
  have hW'_open : IsOpen W' :=
    T.contDiff_π.continuousOn.isOpen_inter_preimage T.isOpen_V (hU₁_open.inter c.isOpen_W)
  have hz₀_W' : f x₀ ∈ W' :=
    ⟨(hf_ret x₀ hx₀).1, by rw [mem_preimage, (hf_ret x₀ hx₀).2]; exact ⟨hx₀.2, c.center_mem_W⟩⟩
  have hφ_maps : MapsTo c.φ U' (M₀ ∩ U₁) := fun u hu ↦ by
    have hm : c.φ u ∈ M₀ ∩ c.W := c.image_φ ▸ ⟨u, hu.1, rfl⟩
    exact ⟨hm.1, hu.2.1⟩
  have hφ'_cd : ContDiffOn ℝ r (f ∘ c.φ) U' :=
    hf_cd.comp (c.contDiffOn_φ.mono inter_subset_left) (hφ_maps.mono_right hMU₁_amb)
  have hψ'_cd : ContDiffOn ℝ r (c.ψ ∘ T.π) W' :=
    c.contDiffOn_ψ.comp (T.contDiff_π.mono inter_subset_left) fun _ hz ↦ hz.2.2
  have hφ'_0 : (f ∘ c.φ) 0 = f x₀ := by simp [c.φ_zero]
  have hψ'_0 : (c.ψ ∘ T.π) (f x₀) = 0 := by simp [(hf_ret x₀ hx₀).2, c.ψ_center]
  have hleft : ∀ u ∈ U', (c.ψ ∘ T.π) ((f ∘ c.φ) u) = u := fun u hu ↦ by
    simp only [Function.comp_apply, (hf_ret (c.φ u) (hφ_maps hu)).2, c.left_inv u hu.1]
  have hright : ∀ z ∈ f '' (M₀ ∩ U₁) ∩ W', (f ∘ c.φ) ((c.ψ ∘ T.π) z) = z := by
    rintro z ⟨⟨x, hx, rfl⟩, hzW'⟩
    have hxW : x ∈ M₀ ∩ c.W := ⟨hx.1, by simpa [(hf_ret x hx).2] using hzW'.2.2⟩
    simp only [Function.comp_apply, (hf_ret x hx).2, c.right_inv x hxW]
  have himg : (f ∘ c.φ) '' U' = f '' (M₀ ∩ U₁) ∩ W' := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hx := hφ_maps hu
      exact ⟨⟨c.φ u, hx, rfl⟩, (hf_ret (c.φ u) hx).1,
        by
          rw [mem_preimage]; dsimp only [Function.comp_apply]
          rw [(hf_ret (c.φ u) hx).2]; exact hu.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hzW'⟩
      have hxW : x ∈ M₀ ∩ c.W := ⟨hx.1, by simpa [(hf_ret x hx).2] using hzW'.2.2⟩
      obtain ⟨u, huU, hφu⟩ := (c.image_φ ▸ hxW : x ∈ c.φ '' c.U)
      refine ⟨u, ⟨huU, ?_⟩, by simp [hφu]⟩
      rw [mem_preimage, hφu]
      exact ⟨hx.2, hxW.2⟩
  exact ⟨{
    U := U'
    W := W'
    φ := f ∘ c.φ
    ψ := c.ψ ∘ T.π
    isOpen_U := hU'_open
    zero_mem_U := h0_U'
    isOpen_W := hW'_open
    center_mem_W := hz₀_W'
    W_subset := subset_univ _
    contDiffOn_φ := hφ'_cd
    φ_zero := hφ'_0
    contDiffOn_ψ := hψ'_cd
    ψ_center := hψ'_0
    image_φ := himg
    left_inv := hleft
    right_inv := hright
  }⟩

end Helpers

section MainTheorem

/-- Complete standard-Lean-axiom proof of **Fenichel's Local Critical-Manifold Persistence Theorem
(with Boundary)**. -/
theorem fenichel_criticalManifold_localPersistence_proof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {M₀ K Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (_hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF_smooth : ContDiffOn ℝ r F Ω)
    (hM₀_sub : _root_.Dynamics.IsCkSubmanifold r Set.univ M₀ d)
    (hM₀_nh : _root_.Dynamics.IsNormallyHyperbolicEquilSet F M₀ d)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ) :
    ∀ ε > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → _root_.Dynamics.IsC1CloseOn F F' Λ θ →
      ∃ M' K' : Set E, ∃ Φ : _root_.Dynamics.SubspaceCkDiffeomorph r K K',
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        _root_.Dynamics.IsCkSubmanifold r Set.univ M' d ∧
        _root_.Dynamics.IsLocallyFlowInvariantSet F' M' ∧
        (∀ y ∈ M', ∃ x ∈ K, dist y x ≤ ε) ∧
        (∃ U : Set E, IsOpen U ∧ K ⊆ U ∧
          ∃ f : E → E, ContDiffOn ℝ r f U ∧
            (∀ x (hx : x ∈ K), f x = (Φ ⟨x, hx⟩ : E)) ∧
            _root_.Dynamics.IsC1CloseOn id f K ε) := by
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, one_pos, fun F' _ _ ↦ ⟨∅, ∅, _root_.Dynamics.SubspaceCkDiffeomorph.refl r ∅,
      Subset.rfl, empty_subset _, ⟨by exact_mod_cast hr, empty_subset _, fun _ h ↦ h.elim⟩,
      fun _ h ↦ h.elim, fun _ h ↦ h.elim,
      ⟨Set.univ, isOpen_univ, empty_subset _, id, contDiffOn_id, fun _ h ↦ h.elim,
        hε.le, fun _ h ↦ h.elim⟩⟩⟩
  -- 1. Nested compact/open neighborhoods of `K` inside `U_nb := interior Λ ∩ ⋃ x ∈ K, ball x (ε/2)`
  let U_nb : Set E := interior Λ ∩ ⋃ x ∈ K, ball x (ε / 2)
  have hU_nb_open : IsOpen U_nb :=
    isOpen_interior.inter (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hKU_nb : K ⊆ U_nb := fun x hx ↦
    ⟨hK_int hx, mem_biUnion hx (mem_ball_self (by linarith))⟩
  obtain ⟨K₀, U₁, U₂, U_M, hK₀_comp, hK₀_sub, hU₁_open, hKU₁, hU₂_open, hU₁_sub,
      hUM_open, hU₂_sub, hUM_comp, hUM_sub, hM₀_clUM⟩ :=
    exists_compact_nhds_in_submanifold hM₀_sub hK_comp hK_sub hU_nb_open hKU_nb
  have hU₁_UM : U₁ ⊆ U_M :=
    subset_closure.trans (hU₁_sub.trans (subset_closure.trans hU₂_sub))
  have hclU₁_sub_int : closure U₁ ⊆ interior Λ :=
    (hU₁_sub.trans (subset_closure.trans (hU₂_sub.trans subset_closure))).trans
      (hUM_sub.trans inter_subset_left)
  have hclU₁_comp : IsCompact (closure U₁) :=
    hUM_comp.of_isClosed_subset isClosed_closure
      (hU₁_sub.trans (subset_closure.trans (hU₂_sub.trans subset_closure)))
  obtain ⟨r_Λ, hr_Λ_pos, hr_Λ⟩ :=
    exists_lebesgue_closedBall hclU₁_comp isOpen_interior hclU₁_sub_int
  have hK₀_M₀ : K₀ ⊆ M₀ := hK₀_sub.trans inter_subset_left
  have hK₀_Λ : K₀ ⊆ interior Λ := hK₀_sub.trans (inter_subset_right.trans inter_subset_left)
  have hK₀_Ω : K₀ ⊆ Ω := hK₀_Λ.trans (interior_subset.trans hΛ_sub)
  have hF_eq : ∀ x ∈ M₀, F x = 0 := fun x hx ↦ (hM₀_nh.2.1 x hx).1
  -- 2. Uniform splitting bounds `(Kh, α, M)` independent of approximation tolerance `η > 0`
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  obtain ⟨Kh, α, M, hKh, hα, hM, hsplit⟩ :=
    exists_smoothFenichelSplitting hΩ_open (hF_smooth.of_le hr1) hM₀_nh hK₀_comp hK₀_M₀ hK₀_Ω
  -- 3. Non-circular graph-transform parameters `(ε_cs, T_step, δ_flow, ρ_max)`
  let ε_cs : ℝ := min (1 / 16 : ℝ) (ε / (16 * (M + 2)))
  have hε_cs : 0 < ε_cs := lt_min (by norm_num) (div_pos hε (by linarith))
  let C_base : ℝ := 16 * (M + 2) ^ 2 * (Kh + 2)
  have hCb_pos : 0 < C_base := by positivity
  let B_log : ℝ := 64 * Kh * C_base ^ r + 1
  have hB_ge1 : 1 ≤ B_log := by
    have : 0 ≤ 64 * Kh * C_base ^ r := by positivity
    linarith
  have hlog_nn : 0 ≤ Real.log B_log := Real.log_nonneg hB_ge1
  let T_step : ℝ := (Real.log B_log + 1) / α
  have hT_step : 0 < T_step := div_pos (by linarith) hα
  have hlam : Kh * Real.exp (-α * T_step) * C_base ^ r ≤ 1 / 64 := by
    have hαT : -α * T_step = -(Real.log B_log + 1) := by
      dsimp only [T_step]; field_simp [hα.ne']
    have hexp_le : Real.exp (-α * T_step) ≤ B_log⁻¹ := by
      rw [hαT, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by linarith)]
      have h1 : Real.log B_log ≤ Real.log B_log + 1 := by linarith
      calc B_log = Real.exp (Real.log B_log) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (Real.log B_log + 1) := Real.exp_le_exp.mpr h1
    have hmul : Kh * Real.exp (-α * T_step) * C_base ^ r ≤ (Kh * C_base ^ r) / B_log := by
      rw [div_eq_mul_inv]
      have h1 : Kh * Real.exp (-α * T_step) ≤ Kh * B_log⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_le hKh.le
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C_base ^ r)
      linarith only [h2]
    have hquot : (Kh * C_base ^ r) / B_log ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 64)]
      dsimp only [B_log]
      linarith
    exact hmul.trans hquot
  let C_err : ℝ := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
  have hCerr_pos : 0 < C_err := by positivity
  let δ_rhs : ℝ := min (min (1 / 8) ε_cs / 32)
    (1 / (64 * M * Real.exp (T_step * M) * C_base ^ r))
  have hδ_rhs_pos : 0 < δ_rhs :=
    lt_min (div_pos (lt_min (by norm_num) hε_cs) (by norm_num)) (by positivity)
  let δ_flow : ℝ := δ_rhs / C_err
  have hδ_flow : 0 < δ_flow := div_pos hδ_rhs_pos hCerr_pos
  have hδ_eq : C_err * δ_flow = δ_rhs := mul_div_cancel₀ δ_rhs hCerr_pos.ne'
  let ρ_max : ℝ := min (ε / 2) (min r_Λ 1)
  have hρ_max : 0 < ρ_max := lt_min (by linarith) (lt_min hr_Λ_pos one_pos)
  -- 4. Build splitting, tubular retraction, and perturbation threshold `ϑ > 0`
  obtain ⟨S, T, ρ, ϑ, hSKh, hSα, hρ_pos, hρ_le, hϑ_pos, hD_ex⟩ :=
    exists_cutoffFlowData hr hΩ_open hF_smooth hM₀_sub hF_eq hK₀_comp hK₀_M₀ hK₀_Ω hK₀_Λ
      hU₁_open hU₂_open hUM_open hU₁_sub hU₂_sub hUM_comp hM₀_clUM
      hKh hα hM hsplit hT_step hδ_flow hρ_max
  refine ⟨ϑ, hϑ_pos, fun F' hF'_cd hclose ↦ ?_⟩
  have hF'_Λ : ContDiffOn ℝ r F' Λ := hF'_cd.mono hΛ_sub
  have hF'_C0 : ∀ x ∈ Λ, ‖F' x - F x‖ ≤ ϑ := fun x hx ↦ by
    rw [norm_sub_rev]; exact (hclose.2 x hx).1
  have hF'_C1 : ∀ x ∈ Λ, ‖fderiv ℝ F' x - fderiv ℝ F x‖ ≤ ϑ := fun x hx ↦ by
    rw [norm_sub_rev]; exact (hclose.2 x hx).2
  obtain ⟨D⟩ := hD_ex F' hF'_Λ hF'_C0 hF'_C1
  -- 5. Graph-transform parameters for `D` (`W^{cs}`) and `D.neg` (`W^{cu}`)
  have hP : GraphTransformParams D ε_cs :=
    { hε_cs := hε_cs
      hlam := by rw [hSKh, hSα]; exact hlam
      hδ := by rw [hSKh]; exact hδ_eq.le }
  have hP_neg : GraphTransformParams D.neg ε_cs :=
    { hε_cs := hε_cs
      hlam := by
        rw [SmoothFenichelSplitting.neg_Kh, SmoothFenichelSplitting.neg_α, hSKh, hSα]
        exact hlam
      hδ := by rw [SmoothFenichelSplitting.neg_Kh, hSKh]; exact hδ_eq.le }
  -- 6. Center-stable graph `u` and center-unstable graph `v`
  obtain ⟨u, hu_cd, _, hu_C0, hu_C1, hu_Pu, _, hu_inv⟩ := exists_centerStableGraph D hP
  obtain ⟨v, hv_cd, _, hv_C0, hv_C1, hv_Ps, _, hv_inv⟩ := exists_centerStableGraph D.neg hP_neg
  rw [tubeOpen_neg] at hv_cd hv_C0 hv_C1 hv_Ps hv_inv
  simp only [SmoothFenichelSplitting.neg_Pu, TubularRetraction.neg_π] at hv_Ps
  -- 7. Fiber intersection `h` and smooth ambient extension `h_ext = h ∘ T.π`
  obtain ⟨h, U_amb, hU_amb_open, hMU₁_amb, hU_amb_V, hh_props, hh_uniq, hh_ext_cd, hh_ext_d⟩ :=
    exists_centerManifold_graph D hP hU₁_UM hu_cd hu_C0 hu_C1 hu_Pu hv_cd hv_C0 hv_C1 hv_Ps
  let f : E → E := fun y ↦ y + h (T.π y)
  have hf_cd : ContDiffOn ℝ r f U_amb := contDiffOn_id.add hh_ext_cd
  have hf_eq_on : ∀ x ∈ M₀ ∩ U₁, f x = x + h x := fun x hx ↦ by
    have hxK₀ : x ∈ K₀ := D.hM₀_clUM ⟨hx.1, subset_closure (hU₁_UM hx.2)⟩
    simp only [f, T.idem_on_M₀ x ⟨hx.1, T.U₀_subset_V (T.K₀_subset_U₀ hxK₀)⟩]
  have hf_ret : ∀ x ∈ M₀ ∩ U₁, f x ∈ T.V ∧ T.π (f x) = x := fun x hx ↦ by
    rw [hf_eq_on x hx]
    exact ⟨(hh_props x hx).2.2.1.1, (hh_props x hx).2.2.2.1⟩
  let M' : Set E := f '' (M₀ ∩ U₁)
  let K' : Set E := f '' K
  have hKMU₁ : K ⊆ M₀ ∩ U₁ := fun x hx ↦ ⟨hK_sub hx, hKU₁ hx⟩
  have hK'M' : K' ⊆ M' := image_mono hKMU₁
  -- 8. Displacement & containment bounds for `M'`
  have hfr := mul_fiberRadius_le D.hM D.hρ D.hT_step
  have hrw_pos : 0 < fiberRadius M ρ T_step := fiberRadius_pos D.hM D.hρ
  have h2rw_le : 2 * fiberRadius M ρ T_step ≤ ρ / 8 := by nlinarith only [hfr.1, D.hM, hrw_pos]
  have hM'_int : M' ⊆ interior Λ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hf_eq_on x hx]
    have hmem : x + h x ∈ closedBall x r_Λ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hρ_rΛ : ρ ≤ r_Λ := hρ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith only [(hh_props x hx).2.1, h2rw_le, hρ_rΛ, hρ_pos]
    exact hr_Λ x (subset_closure hx.2) hmem
  have hM'_close : ∀ y ∈ M', ∃ x ∈ K, dist y x ≤ ε := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_nb : x ∈ U_nb := hUM_sub (subset_closure (hU₁_UM hx.2))
    rcases mem_iUnion₂.mp hx_nb.2 with ⟨x₀, hx₀K, hx₀_ball⟩
    refine ⟨x₀, hx₀K, ?_⟩
    rw [hf_eq_on x hx]
    have htri := dist_triangle (x + h x) x x₀
    have hd1 : dist (x + h x) x ≤ ρ / 8 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (hh_props x hx).2.1.trans h2rw_le
    have hd2 : dist x x₀ < ε / 2 := mem_ball.mp hx₀_ball
    have hρ_ε : ρ ≤ ε / 2 := hρ_le.trans (min_le_left _ _)
    linarith only [htri, hd1, hd2, hρ_ε, hε]
  -- 9. Submanifold structure of `M'`
  have hM'_sub : _root_.Dynamics.IsCkSubmanifold r Set.univ M' d :=
    isCkSubmanifold_section hM₀_sub hU₁_open hMU₁_amb hf_cd hf_ret
  -- 10. Local flow-invariance of `M'` under `F'`
  have hM'_inv : _root_.Dynamics.IsLocallyFlowInvariantSet F' M' := by
    rintro z₀ ⟨x₀, hx₀, rfl⟩
    rw [hf_eq_on x₀ hx₀]
    set z := x₀ + h x₀
    have h0p := hh_props x₀ hx₀
    have hz_half : z ∈ tubeOpen T U_M (ρ / 2) :=
      ⟨h0p.2.2.1.1, hU₁_UM h0p.2.2.1.2.1, h0p.2.2.1.2.2.1, h0p.2.2.1.2.2.2⟩
    obtain ⟨τ₁, hτ₁_pos, hτ₁⟩ := hu_inv z hz_half
    obtain ⟨τ₂, hτ₂_pos, hτ₂⟩ := hv_inv z hz_half
    have hfl_cont : Continuous (fun s : ℝ ↦ D.flow s z) := by
      have heq : (fun s : ℝ ↦ D.flow s z) = fun s ↦ (TauCeti.flowOfLipschitz D.modVF D.hLip) s z :=
        funext fun s ↦ CutoffFlowSpec.flow_eq D s z
      rw [heq]
      exact (TauCeti.flowOfLipschitz D.modVF D.hLip).continuous continuous_id continuous_const
    have hfl0 : D.flow 0 z = z := by
      rw [CutoffFlowSpec.flow_eq]
      exact congrFun (TauCeti.flowOfLipschitz D.modVF D.hLip).map_zero z
    have hU₁h_open : IsOpen (tubeOpen T U₁ (ρ / 2)) := isOpen_tubeOpen T hU₁_open (ρ / 2)
    have hev_U₁ : ∀ᶠ s in 𝓝 (0 : ℝ), D.flow s z ∈ tubeOpen T U₁ (ρ / 2) :=
      hfl_cont.continuousAt.eventually
        (hU₁h_open.mem_nhds (by dsimp only; rw [hfl0]; exact h0p.2.2.1))
    obtain ⟨τ₃, hτ₃_pos, hτ₃⟩ := Metric.eventually_nhds_iff.mp hev_U₁
    let τ : ℝ := min τ₁ (min τ₂ τ₃)
    have hτ_pos : 0 < τ := lt_min hτ₁_pos (lt_min hτ₂_pos hτ₃_pos)
    refine ⟨τ, hτ_pos, fun s ↦ D.flow s z, hfl0, fun s hs ↦ ?_⟩
    have hs₁ : s ∈ Ioo (-τ₁) τ₁ :=
      ⟨by linarith [hs.1, min_le_left τ₁ (min τ₂ τ₃)],
        by linarith [hs.2, min_le_left τ₁ (min τ₂ τ₃)]⟩
    have hs₂ : -s ∈ Ioo (-τ₂) τ₂ :=
      ⟨by linarith [hs.2, (min_le_right τ₁ (min τ₂ τ₃)).trans (min_le_left τ₂ τ₃)],
        by linarith [hs.1, (min_le_right τ₁ (min τ₂ τ₃)).trans (min_le_left τ₂ τ₃)]⟩
    have hs₃ : dist s 0 < τ₃ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1, (min_le_right τ₁ (min τ₂ τ₃)).trans (min_le_right τ₂ τ₃)],
        by linarith [hs.2, (min_le_right τ₁ (min τ₂ τ₃)).trans (min_le_right τ₂ τ₃)]⟩
    have hmem_U₁ : D.flow s z ∈ tubeOpen T U₁ (ρ / 2) := hτ₃ hs₃
    have hcu_s : coordU T (D.flow s z) = u (D.flow s z) := by
      have h1 := (hτ₁ s hs₁).2
      have hzp : projCS T z + u z = z := h0p.2.2.2.2.2.2.2.1
      simpa only [hzp] using h1
    have hcu_neg_s : coordU T.neg (D.flow s z) = v (D.flow s z) := by
      have h2 := (hτ₂ (-s) hs₂).2
      have hzp : projCS T.neg z + v z = z := h0p.2.2.2.2.2.2.2.2
      simpa only [hzp, CutoffFlowSpec.flow_neg, neg_neg] using h2
    have hmem_M' : D.flow s z ∈ M' := by
      have heq := hh_uniq (D.flow s z) hmem_U₁ hcu_s hcu_neg_s
      have hπ_mem : T.π (D.flow s z) ∈ M₀ ∩ U₁ :=
        ⟨(T.mapsTo_M₀ _ hmem_U₁.1).1, hmem_U₁.2.1⟩
      exact ⟨T.π (D.flow s z), hπ_mem, by rw [hf_eq_on _ hπ_mem, ← heq]⟩
    have hderiv : HasDerivAt (fun t ↦ D.flow t z) (F' (D.flow s z)) s := by
      have hd := TauCeti.hasDerivAt_flowOfLipschitz D.hLip z s
      have heq : (fun t ↦ D.flow t z) = fun t ↦ TauCeti.flowOfLipschitz D.modVF D.hLip t z :=
        funext fun t ↦ CutoffFlowSpec.flow_eq D t z
      rw [heq, ← D.hF_mod_eq_F' (D.flow s z) hmem_U₁, CutoffFlowSpec.flow_eq]
      exact hd
    exact ⟨hderiv, hmem_M'⟩
  -- 11. Subspace `C^r`-diffeomorphism `Φ : K ≃ K'` with `C^1`-closeness to `id`
  have hK_amb : K ⊆ U_amb := hKMU₁.trans hMU₁_amb
  have hK'_V : K' ⊆ T.V := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hf_ret x (hKMU₁ hx)).1
  have hinv_mem : ∀ z : K', T.π z.val ∈ K := fun z ↦ by
    rcases z.property with ⟨x, hx, hfx⟩
    rw [← hfx, (hf_ret x (hKMU₁ hx)).2]
    exact hx
  let e : K ≃ₜ K' :=
    { toFun := fun x ↦ ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun z ↦ ⟨T.π z.val, hinv_mem z⟩
      left_inv := fun x ↦ Subtype.ext ((hf_ret x.val (hKMU₁ x.property)).2)
      right_inv := fun z ↦ Subtype.ext (by
        rcases z.property with ⟨x, hx, hfx⟩
        dsimp only
        rw [← hfx, (hf_ret x (hKMU₁ hx)).2])
      continuous_toFun :=
        (hf_cd.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ hK_amb
            x.property).subtype_mk
          (fun x ↦ ⟨x.val, x.property, rfl⟩)
      continuous_invFun :=
        (T.contDiff_π.continuousOn.comp_continuous continuous_subtypeVal
          fun z ↦ hK'_V z.property).subtype_mk hinv_mem }
  let Φ : _root_.Dynamics.SubspaceCkDiffeomorph r K K' :=
    _root_.Dynamics.SubspaceCkDiffeomorph.ofContDiffOn e hU_amb_open hK_amb T.isOpen_V hK'_V
      hf_cd T.contDiff_π (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  -- 12. Verify `IsC1CloseOn id f K ε`
  have hf_C1 : _root_.Dynamics.IsC1CloseOn id f K ε := by
    refine ⟨hε.le, fun x hx ↦ ?_⟩
    have hxMU₁ : x ∈ M₀ ∩ U₁ := hKMU₁ hx
    have hC0 : ‖id x - f x‖ ≤ ε := by
      rw [id_eq, hf_eq_on x hxMU₁, sub_add_cancel_left, norm_neg]
      have hρ_ε : ρ ≤ ε / 2 := hρ_le.trans (min_le_left _ _)
      linarith only [(hh_props x hxMU₁).2.1, h2rw_le, hρ_ε, hε]
    have hC1 : ‖fderiv ℝ id x - fderiv ℝ f x‖ ≤ ε := by
      have hh_d : DifferentiableAt ℝ (fun y ↦ h (T.π y)) x :=
        ((hh_ext_cd.of_le hr1).contDiffAt
          (hU_amb_open.mem_nhds (hK_amb hx))).differentiableAt one_ne_zero
      have hfd_f : fderiv ℝ f x = ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y ↦ h (T.π y)) x :=
        ((hasFDerivAt_id x).add hh_d.hasFDerivAt).fderiv
      rw [fderiv_id, hfd_f, sub_add_cancel_left, norm_neg]
      have hbd := hh_ext_d x hxMU₁
      have hL₀_le : min (1 / 8) ε_cs ≤ ε / (16 * (M + 2)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hM2_pos : 0 < M + 2 := by linarith
      have hmul : 3 * min (1 / 8) ε_cs * (M + 2) ≤ 3 * (ε / (16 * (M + 2))) * (M + 2) := by
        have h1 : 3 * min (1 / 8) ε_cs ≤ 3 * (ε / (16 * (M + 2))) := by linarith only [hL₀_le]
        exact mul_le_mul_of_nonneg_right h1 hM2_pos.le
      have hsimp : 3 * (ε / (16 * (M + 2))) * (M + 2) = 3 / 16 * ε := by
        field_simp [hM2_pos.ne']
      linarith only [hbd, hmul, hsimp, hε]
    exact ⟨hC0, hC1⟩
  exact ⟨M', K', Φ, hK'M', hM'_int, hM'_sub, hM'_inv, hM'_close,
    ⟨U_amb, hU_amb_open, hK_amb, f, hf_cd, fun _ _ ↦ rfl, hf_C1⟩⟩

end MainTheorem

end PaperLib.Dynamics
