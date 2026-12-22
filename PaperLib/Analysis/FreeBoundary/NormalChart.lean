/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Local `C^{2,α}` Chart Construction and Inverse-Hessian Hölder Bounds

Local Lipschitz and Hölder bounds on balls, bilinear second-derivative Hölder composition bounds,
local `C²` flattening charts from defining functions, and `C^{2,α}` regularity for local inverse
diffeomorphisms.

## Main declarations

* `PaperLib.exists_bound_and_lipschitzOnWith_ball`,
  `PaperLib.holderOnWith_ball_of_lipschitzOnWith`,
  `PaperLib.holderOnWith_comp_of_lipschitzOnWith`: ball-restricted Lipschitz and Hölder bounds.
* `PaperLib.holderOnWith_bilin_sum`: `α`-Hölder bound for bilinear combinations of second-order
  and first-order Fréchet derivatives.
* `PaperLib.exists_c2_chart_of_defining`: constructs a local `C²` flattening diffeomorphism
  around a point from a `C²` defining function whose differential evaluates to `1` along a unit
  vector `u`.
* `PaperLib.holderOnWith_fderiv2_inverse_ball`: propagates `α`-Hölder second-derivative bounds
  to a local `C²` inverse diffeomorphism `Ψ` on any proper real normed space via the second-order
  inverse chain rule.

## References

* Albert Chau, Ben Weinkove, *Instantaneous convexity breaking for the quasi-static droplet
  model*, arXiv:2210.12281 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

open Filter Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Ball Lipschitz and Hölder Composition Bounds -/

section HolderHelpers

/-- A `C¹` map on an open set containing `closedBall x r` is bounded and Lipschitz on `ball x r`. -/
theorem exists_bound_and_lipschitzOnWith_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {s : Set E} {x : E} {r : ℝ}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hsub : closedBall x r ⊆ s) :
    ∃ M L : ℝ≥0, (∀ y ∈ ball x r, ‖g y‖ ≤ M) ∧ LipschitzOnWith L g (ball x r) := by
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (hg.continuousOn.mono hsub).norm
  obtain ⟨Lf, hLf⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    ((hg.fderiv_of_isOpen hs (m := 0) (by norm_num)).continuousOn.mono hsub).norm
  refine ⟨Mg.toNNReal, Lf.toNNReal, fun y hy ↦ ?_,
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hg.contDiffAt (hs.mem_nhds (hsub (ball_subset_closedBall hy)))).differentiableAt
        one_ne_zero)
      (fun y hy ↦ ?_) (convex_ball x r)⟩
  · exact (by simpa [abs_of_nonneg (norm_nonneg _)] using hMg y (ball_subset_closedBall hy) :
      ‖g y‖ ≤ Mg).trans (Real.le_coe_toNNReal Mg)
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (by simpa [abs_of_nonneg (norm_nonneg _)] using hLf y (ball_subset_closedBall hy) :
      ‖fderiv ℝ g y‖ ≤ Lf).trans (Real.le_coe_toNNReal Lf)

/-- Every Lipschitz map on `ball x r` is `α`-Hölder on `ball x r` for `α ≤ 1`. -/
theorem holderOnWith_ball_of_lipschitzOnWith {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} {x : E} {r : ℝ} {L α : ℝ≥0}
    (hL : LipschitzOnWith L g (ball x r)) (hα1 : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α g (ball x r) := by
  refine ⟨L * ((2 * r).toNNReal) ^ ((1 : ℝ≥0) - α : ℝ), ?_⟩
  refine hL.holderOnWith.of_le (D := (2 * r).toNNReal) (fun y hy z hz ↦ ?_) hα1
  rw [edist_dist]
  have hdist : dist y z ≤ 2 * r := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ ≤ r + r := add_le_add (mem_ball.mp hy).le (mem_ball.mp hz).le
      _ = 2 * r := by ring
  calc ENNReal.ofReal (dist y z)
      ≤ ENNReal.ofReal ((2 * r).toNNReal : ℝ) :=
        ENNReal.ofReal_le_ofReal (hdist.trans (Real.le_coe_toNNReal _))
    _ = ((2 * r).toNNReal : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- Composition of an `α`-Hölder map with a Lipschitz map via `dist` bounds. -/
theorem holderOnWith_comp_of_lipschitzOnWith {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {g : Y → Z} {P : X → Y} {s : Set X} {t : Set Y} {K_g L_P α : ℝ≥0}
    (hg : HolderOnWith K_g α g t) (hP : LipschitzOnWith L_P P s) (hmaps : MapsTo P s t) :
    HolderOnWith (K_g * L_P ^ (α : ℝ)) α (fun x ↦ g (P x)) s :=
  hg.comp_lipschitzOnWith hP hmaps

private lemma norm_bilin3_sub_le {X E₁ E₂ E₃ F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} {α : ℝ≥0} {L : X → E₃ →L[ℝ] F} {A : X → E₂ →L[ℝ] E₂ →L[ℝ] E₃}
    {B : X → E₁ →L[ℝ] E₂} {KL ML KA MA KB MB : ℝ≥0}
    (hL : HolderOnWith KL α L s) (hLb : ∀ x ∈ s, ‖L x‖ ≤ ML)
    (hA : HolderOnWith KA α A s) (hAb : ∀ x ∈ s, ‖A x‖ ≤ MA)
    (hB : HolderOnWith KB α B s) (hBb : ∀ x ∈ s, ‖B x‖ ≤ MB)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (v w : E₁) :
    ‖L x (A x (B x v) (B x w)) - L y (A y (B y v) (B y w))‖ ≤
      ((KL * MA * MB ^ 2 + ML * KA * MB ^ 2 + 2 * ML * MA * MB * KB : ℝ≥0) : ℝ) *
        dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by
  have hLxy : ‖L x - L y‖ ≤ (KL : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm] using hL.dist_le hx hy
  have hAxy : ‖A x - A y‖ ≤ (KA : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm] using hA.dist_le hx hy
  have hBxy : ‖B x - B y‖ ≤ (KB : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm] using hB.dist_le hx hy
  have hBbd : ∀ z ∈ s, ∀ u : E₁, ‖B z u‖ ≤ (MB : ℝ) * ‖u‖ := fun z hz u ↦
    ((B z).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hBb z hz) (norm_nonneg u))
  have hBd : ∀ u : E₁, ‖(B x - B y) u‖ ≤ (KB : ℝ) * dist x y ^ (α : ℝ) * ‖u‖ := fun u ↦
    ((B x - B y).le_opNorm u).trans (mul_le_mul_of_nonneg_right hBxy (norm_nonneg u))
  have hsplit : L x (A x (B x v) (B x w)) - L y (A y (B y v) (B y w)) =
      (L x - L y) (A x (B x v) (B x w)) + L y ((A x - A y) (B x v) (B x w)) +
        L y (A y ((B x - B y) v) (B x w)) + L y (A y (B y v) ((B x - B y) w)) := by
    simp only [sub_apply, map_sub]; abel
  have ht1 : ‖(L x - L y) (A x (B x v) (B x w))‖ ≤
      (KL : ℝ) * MA * MB ^ 2 * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by
    have hAx : ‖A x (B x v) (B x w)‖ ≤ (MA : ℝ) * MB ^ 2 * ‖v‖ * ‖w‖ :=
      ((A x).le_opNorm₂ _ _).trans (by
        calc ‖A x‖ * ‖B x v‖ * ‖B x w‖
            ≤ (MA : ℝ) * ((MB : ℝ) * ‖v‖) * ((MB : ℝ) * ‖w‖) := by
              gcongr; exacts [hAb x hx, hBbd x hx v, hBbd x hx w]
          _ = (MA : ℝ) * MB ^ 2 * ‖v‖ * ‖w‖ := by ring)
    exact ((L x - L y).le_opNorm _).trans
      ((mul_le_mul hLxy hAx (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have ht2 : ‖L y ((A x - A y) (B x v) (B x w))‖ ≤
      (ML : ℝ) * KA * MB ^ 2 * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by
    have hAx : ‖(A x - A y) (B x v) (B x w)‖ ≤
        (KA : ℝ) * dist x y ^ (α : ℝ) * MB ^ 2 * ‖v‖ * ‖w‖ :=
      ((A x - A y).le_opNorm₂ _ _).trans (by
        calc ‖A x - A y‖ * ‖B x v‖ * ‖B x w‖
            ≤ ((KA : ℝ) * dist x y ^ (α : ℝ)) * ((MB : ℝ) * ‖v‖) * ((MB : ℝ) * ‖w‖) := by
              gcongr; exacts [hBbd x hx v, hBbd x hx w]
          _ = (KA : ℝ) * dist x y ^ (α : ℝ) * MB ^ 2 * ‖v‖ * ‖w‖ := by ring)
    exact ((L y).le_opNorm _).trans
      ((mul_le_mul (hLb y hy) hAx (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have ht3 : ‖L y (A y ((B x - B y) v) (B x w))‖ ≤
      (ML : ℝ) * MA * MB * KB * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by
    have hAy : ‖A y ((B x - B y) v) (B x w)‖ ≤
        (MA : ℝ) * MB * KB * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ :=
      ((A y).le_opNorm₂ _ _).trans (by
        calc ‖A y‖ * ‖(B x - B y) v‖ * ‖B x w‖
            ≤ (MA : ℝ) * ((KB : ℝ) * dist x y ^ (α : ℝ) * ‖v‖) * ((MB : ℝ) * ‖w‖) := by
              gcongr; exacts [hAb y hy, hBd v, hBbd x hx w]
          _ = (MA : ℝ) * MB * KB * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by ring)
    exact ((L y).le_opNorm _).trans
      ((mul_le_mul (hLb y hy) hAy (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have ht4 : ‖L y (A y (B y v) ((B x - B y) w))‖ ≤
      (ML : ℝ) * MA * MB * KB * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by
    have hAy : ‖A y (B y v) ((B x - B y) w)‖ ≤
        (MA : ℝ) * MB * KB * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ :=
      ((A y).le_opNorm₂ _ _).trans (by
        calc ‖A y‖ * ‖B y v‖ * ‖(B x - B y) w‖
            ≤ (MA : ℝ) * ((MB : ℝ) * ‖v‖) * ((KB : ℝ) * dist x y ^ (α : ℝ) * ‖w‖) := by
              gcongr; exacts [hAb y hy, hBbd y hy v, hBd w]
          _ = (MA : ℝ) * MB * KB * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by ring)
    exact ((L y).le_opNorm _).trans
      ((mul_le_mul (hLb y hy) hAy (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [hsplit]
  have h1234 : ∀ a b c d : F, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦ by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  refine ((h1234 _ _ _ _).trans (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)).trans_eq ?_
  push_cast; ring

private lemma norm_bilin2_sub_le {X E₁ E₂ F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} {α : ℝ≥0} {M : X → E₂ →L[ℝ] F} {Q : X → E₁ →L[ℝ] E₁ →L[ℝ] E₂}
    {KM MM KQ MQ : ℝ≥0} (hM : HolderOnWith KM α M s) (hMb : ∀ x ∈ s, ‖M x‖ ≤ MM)
    (hQ : HolderOnWith KQ α Q s) (hQb : ∀ x ∈ s, ‖Q x‖ ≤ MQ)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (v w : E₁) :
    ‖M x (Q x v w) - M y (Q y v w)‖ ≤
      ((KM * MQ + MM * KQ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by
  have hMxy : ‖M x - M y‖ ≤ (KM : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm] using hM.dist_le hx hy
  have hQxy : ‖Q x - Q y‖ ≤ (KQ : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm] using hQ.dist_le hx hy
  have hsplit : M x (Q x v w) - M y (Q y v w) =
      (M x - M y) (Q x v w) + M y ((Q x - Q y) v w) := by
    simp only [sub_apply, map_sub]; abel
  have hQx : ‖Q x v w‖ ≤ (MQ : ℝ) * ‖v‖ * ‖w‖ :=
    ((Q x).le_opNorm₂ v w).trans (by gcongr; exact hQb x hx)
  have hQd : ‖(Q x - Q y) v w‖ ≤ (KQ : ℝ) * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ :=
    ((Q x - Q y).le_opNorm₂ v w).trans (by gcongr)
  have ht1 : ‖(M x - M y) (Q x v w)‖ ≤ (KM : ℝ) * MQ * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ :=
    ((M x - M y).le_opNorm _).trans
      ((mul_le_mul hMxy hQx (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have ht2 : ‖M y ((Q x - Q y) v w)‖ ≤ (MM : ℝ) * KQ * dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ :=
    ((M y).le_opNorm _).trans
      ((mul_le_mul (hMb y hy) hQd (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq ?_
  push_cast; ring

/-- `α`-Hölder regularity for bilinear sums of the form
`H x v w = L x (A x (B x v) (B x w)) + M x (Q x v w)` on `s`. -/
theorem holderOnWith_bilin_sum {X E₁ E₂ E₃ F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} {α : ℝ≥0} {H : X → E₁ →L[ℝ] E₁ →L[ℝ] F}
    {L : X → E₃ →L[ℝ] F} {A : X → E₂ →L[ℝ] E₂ →L[ℝ] E₃} {B : X → E₁ →L[ℝ] E₂}
    {M : X → E₂ →L[ℝ] F} {Q : X → E₁ →L[ℝ] E₁ →L[ℝ] E₂}
    {KL ML KA MA KB MB KM MM KQ MQ : ℝ≥0}
    (hL : HolderOnWith KL α L s) (hLb : ∀ x ∈ s, ‖L x‖ ≤ ML)
    (hA : HolderOnWith KA α A s) (hAb : ∀ x ∈ s, ‖A x‖ ≤ MA)
    (hB : HolderOnWith KB α B s) (hBb : ∀ x ∈ s, ‖B x‖ ≤ MB)
    (hM : HolderOnWith KM α M s) (hMb : ∀ x ∈ s, ‖M x‖ ≤ MM)
    (hQ : HolderOnWith KQ α Q s) (hQb : ∀ x ∈ s, ‖Q x‖ ≤ MQ)
    (heq : ∀ x ∈ s, ∀ v w : E₁, H x v w = L x (A x (B x v) (B x w)) + M x (Q x v w)) :
    ∃ K : ℝ≥0, HolderOnWith K α H s := by
  let K : ℝ≥0 :=
    KL * MA * MB ^ 2 + ML * KA * MB ^ 2 + 2 * ML * MA * MB * KB + (KM * MQ + MM * KQ)
  refine ⟨K, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hval : ((H x - H y) v) w =
      (L x (A x (B x v) (B x w)) - L y (A y (B y v) (B y w))) +
        (M x (Q x v w) - M y (Q y v w)) := by
    simp only [sub_apply, heq x hx v w, heq y hy v w]; abel
  rw [hval]
  refine ((norm_add_le _ _).trans (add_le_add
    (norm_bilin3_sub_le hL hLb hA hAb hB hBb hx hy v w)
    (norm_bilin2_sub_le hM hMb hQ hQb hx hy v w))).trans_eq ?_
  push_cast [K]; ring

end HolderHelpers

/-! ### Local `C²` Defining-Function Charts and Inverse-Hessian Regularity -/

section Charts

open TauCeti.PDE (euclidSplitEquiv euclidSplitEquiv_fst exists_unitNormal_affineIsometryEquiv)

private def frameTangentialCLM {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  (euclidSplitEquiv hn).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E').symm.toContinuousLinearMap.comp
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
        ((WithLp.sndL 2 ℝ ℝ E').comp
          e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap)))

private lemma frameTangentialCLM_apply {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (x : EuclideanSpace ℝ (Fin n)) :
    frameTangentialCLM hn e x = (euclidSplitEquiv hn).symm
      (WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp (e.linearIsometryEquiv x)).2)) := by
  rfl

private def frameInverseCLM {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let fstPart : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (WithLp.fstL 2 ℝ ℝ E').comp (euclidSplitEquiv hn).toContinuousLinearEquiv.toContinuousLinearMap
  let sndPart : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.linearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E').symm.toContinuousLinearMap.comp
        ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
          ((WithLp.sndL 2 ℝ ℝ E').comp
            (euclidSplitEquiv hn).toContinuousLinearEquiv.toContinuousLinearMap)))
  (fstPart - L₀.comp sndPart).smulRight u + sndPart

private lemma frameInverseCLM_apply {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (u w : EuclideanSpace ℝ (Fin n)) :
    frameInverseCLM hn e L₀ u w =
      ((WithLp.ofLp (euclidSplitEquiv hn w)).1 -
        L₀ (e.linearIsometryEquiv.symm
          (WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp (euclidSplitEquiv hn w)).2)))) • u +
      e.linearIsometryEquiv.symm
        (WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp (euclidSplitEquiv hn w)).2)) := by
  rfl

private def frameDerivEquiv {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hL₀u : L₀ u = 1)
    (heu : e.linearIsometryEquiv u =
      WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1))))) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let E := EuclideanSpace ℝ (Fin n)
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let u₀ : E := (euclidSplitEquiv hn).symm (WithLp.toLp 2 ((1 : ℝ), (0 : E')))
  let D₀ : E →L[ℝ] E := L₀.smulRight u₀ + frameTangentialCLM hn e
  let D_inv : E →L[ℝ] E := frameInverseCLM hn e L₀ u
  have hu₀_sp : euclidSplitEquiv hn u₀ = WithLp.toLp 2 ((1 : ℝ), (0 : E')) :=
    (euclidSplitEquiv hn).apply_symm_apply _
  have hL_e_sp : ∀ x, euclidSplitEquiv hn (frameTangentialCLM hn e x) =
      WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp (e.linearIsometryEquiv x)).2) := fun x ↦ by
    rw [frameTangentialCLM_apply, (euclidSplitEquiv hn).apply_symm_apply]
  have hD_left : ∀ v : E, D_inv (D₀ v) = v := fun v ↦ by
    have hsp : euclidSplitEquiv hn (D₀ v) =
        WithLp.toLp 2 (L₀ v, (WithLp.ofLp (e.linearIsometryEquiv v)).2) := by
      change euclidSplitEquiv hn (L₀ v • u₀ + frameTangentialCLM hn e v) = _
      rw [map_add, map_smul, hu₀_sp, hL_e_sp]
      exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    let τ : E := e.linearIsometryEquiv.symm
      (WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp (e.linearIsometryEquiv v)).2))
    have hτ_eq : v - τ = (WithLp.ofLp (e.linearIsometryEquiv v)).1 • u := by
      apply e.linearIsometryEquiv.injective
      rw [map_sub, map_smul, heu, e.linearIsometryEquiv.apply_symm_apply]
      exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    have hL₀_sub : L₀ v - L₀ τ = (WithLp.ofLp (e.linearIsometryEquiv v)).1 := by
      rw [← map_sub, hτ_eq, map_smul, smul_eq_mul, hL₀u, mul_one]
    change frameInverseCLM hn e L₀ u (D₀ v) = v
    rw [frameInverseCLM_apply, hsp]
    change (L₀ v - L₀ τ) • u + τ = v
    rw [hL₀_sub, ← hτ_eq, sub_add_cancel]
  have hD_right : ∀ w : E, D₀ (D_inv w) = w := fun w ↦ by
    let sw := WithLp.ofLp (euclidSplitEquiv hn w)
    let τ : E := e.linearIsometryEquiv.symm (WithLp.toLp 2 ((0 : ℝ), sw.2))
    rw [show D_inv w = frameInverseCLM hn e L₀ u w from rfl, frameInverseCLM_apply]
    apply (euclidSplitEquiv hn).injective
    change euclidSplitEquiv hn
      (L₀ ((sw.1 - L₀ τ) • u + τ) • u₀ +
        frameTangentialCLM hn e ((sw.1 - L₀ τ) • u + τ)) = euclidSplitEquiv hn w
    rw [map_add, map_smul, hu₀_sp, hL_e_sp]
    have hL_sum : L₀ ((sw.1 - L₀ τ) • u + τ) = sw.1 := by
      rw [map_add, map_smul, smul_eq_mul, hL₀u]; ring
    have he_snd :
        (WithLp.ofLp (e.linearIsometryEquiv ((sw.1 - L₀ τ) • u + τ))).2 = sw.2 := by
      rw [map_add, map_smul, heu, e.linearIsometryEquiv.apply_symm_apply]; simp
    rw [hL_sum, he_snd]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp [sw]) (by simp [sw]))
  ContinuousLinearEquiv.ofContinuousLinearMap D₀ D_inv
    (ContinuousLinearMap.ext hD_right) (ContinuousLinearMap.ext hD_left)

private def c2ChartUnit {n : ℕ} (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  (euclidSplitEquiv hn).symm (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))))

private lemma frameDerivEquiv_toCLM {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hL₀u : L₀ u = 1)
    (heu : e.linearIsometryEquiv u =
      WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1))))) :
    (frameDerivEquiv hn e L₀ u hL₀u heu :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      L₀.smulRight (c2ChartUnit hn) + frameTangentialCLM hn e := rfl

private def c2ChartPhi {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  h x • c2ChartUnit hn + frameTangentialCLM hn e x +
    (euclidSplitEquiv hn).symm (WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp (e 0)).2))

private lemma c2ChartPhi_coord0 {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    c2ChartPhi hn e h x ⟨0, by omega⟩ = h x := by
  rw [← euclidSplitEquiv_fst hn (c2ChartPhi hn e h x), c2ChartPhi]
  have hu₀ : euclidSplitEquiv hn (c2ChartUnit hn) =
      WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))) :=
    (euclidSplitEquiv hn).apply_symm_apply _
  have hL : euclidSplitEquiv hn (frameTangentialCLM hn e x) =
      WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp (e.linearIsometryEquiv x)).2) := by
    rw [frameTangentialCLM_apply, (euclidSplitEquiv hn).apply_symm_apply]
  have hc : euclidSplitEquiv hn ((euclidSplitEquiv hn).symm
      (WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp (e 0)).2))) =
      WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp (e 0)).2) :=
    (euclidSplitEquiv hn).apply_symm_apply _
  rw [map_add, map_add, map_smul, hu₀, hL, hc]
  simp

private lemma c2ChartPhi_contDiffOn {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hh_cd : ContDiffOn ℝ 2 h s) : ContDiffOn ℝ 2 (c2ChartPhi hn e h) s :=
  ((hh_cd.smul contDiffOn_const).add (frameTangentialCLM hn e).contDiff.contDiffOn).add
    contDiffOn_const

private lemma c2ChartPhi_hasFDerivAt {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    (hh_cd : ContDiffOn ℝ 2 h s) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) :
    HasFDerivAt (c2ChartPhi hn e h)
      ((fderiv ℝ h x).smulRight (c2ChartUnit hn) + frameTangentialCLM hn e) x :=
  ((((hh_cd.contDiffAt (hs.mem_nhds hx)).differentiableAt
    (by norm_num)).hasFDerivAt.smul_const (c2ChartUnit hn)).add
    (frameTangentialCLM hn e).hasFDerivAt).add_const _

private lemma c2ChartPhi_fderiv2 {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    (hh_cd : ContDiffOn ℝ 2 h s) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) :
    fderiv ℝ (fderiv ℝ (c2ChartPhi hn e h)) x =
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).flip (c2ChartUnit hn)).comp
        (fderiv ℝ (fderiv ℝ h) x) := by
  let S_lin := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).flip (c2ChartUnit hn)
  have hev : fderiv ℝ (c2ChartPhi hn e h) =ᶠ[𝓝 x]
      fun y ↦ S_lin (fderiv ℝ h y) + frameTangentialCLM hn e :=
    Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ by
      rw [(c2ChartPhi_hasFDerivAt hn e hs hh_cd hy).fderiv]; rfl
  have hh2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) x :=
    ((hh_cd.contDiffAt (hs.mem_nhds hx)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt
  rw [hev.fderiv_eq]
  exact (S_lin.hasFDerivAt.comp x hh2).add_const (frameTangentialCLM hn e) |>.fderiv

/-- Constructs a local `C²` flattening chart `(U, V, Φ, Ψ)` around `y₀` from a `C²` defining
function `h` on `ball y₀ r₀` satisfying `x ∈ Ω ↔ 0 < h x` and `Dh(y₀)(u) = 1` for a unit vector
`u`. -/
theorem exists_c2_chart_of_defining {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {y₀ u : EuclideanSpace ℝ (Fin n)}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hu : ‖u‖ = 1)
    (hh_cd : ContDiffOn ℝ 2 h (ball y₀ r₀))
    (hh_mem : ∀ x ∈ ball y₀ r₀, x ∈ Ω ↔ 0 < h x)
    (hh_deriv : fderiv ℝ h y₀ u = 1) :
    ∃ (U V W : Set (EuclideanSpace ℝ (Fin n)))
      (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (r₁ : ℝ),
      IsOpen U ∧ IsOpen W ∧ y₀ ∈ U ∧ U ⊆ ball y₀ r₀ ∧
      0 < r₁ ∧ V = ball (Φ y₀) r₁ ∧ closedBall (Φ y₀) r₁ ⊆ W ∧
      MapsTo Φ U V ∧ MapsTo Ψ W (ball y₀ r₀) ∧ MapsTo Ψ V U ∧
      LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ W ∧
      ContDiffOn ℝ 2 Φ (ball y₀ r₀) ∧ ContDiffOn ℝ 2 Ψ W ∧
      (∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, by omega⟩) ∧
      (∀ x, Φ x ⟨0, by omega⟩ = h x) ∧
      (∃ u₀ : EuclideanSpace ℝ (Fin n),
        ∀ x ∈ ball y₀ r₀, fderiv ℝ (fderiv ℝ Φ) x =
          ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n))).flip u₀).comp (fderiv ℝ (fderiv ℝ h) x)) := by
  obtain ⟨e, -, heu⟩ := exists_unitNormal_affineIsometryEquiv hn y₀ u hu
  have hΦ_cd := c2ChartPhi_contDiffOn hn e hh_cd
  have hΦ_eqv : HasFDerivAt (c2ChartPhi hn e h)
      ((frameDerivEquiv hn e (fderiv ℝ h y₀) u hh_deriv heu :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) y₀ :=
    (c2ChartPhi_hasFDerivAt hn e isOpen_ball hh_cd (mem_ball_self hr₀)).congr_fderiv
      (frameDerivEquiv_toCLM hn e (fderiv ℝ h y₀) u hh_deriv heu).symm
  obtain ⟨Θ, hΘ_coe, hy₀_src, hΘ_sub, hΨ_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_cd isOpen_ball (mem_ball_self hr₀)
      (by norm_num) hΦ_eqv.fderiv.symm
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.isOpen_iff.mp Θ.open_target (c2ChartPhi hn e h y₀) (hΘ_coe ▸ Θ.map_source hy₀_src)
  let r₂ : ℝ := r₁ / 2
  have hcl_W : closedBall (c2ChartPhi hn e h y₀) r₂ ⊆ Θ.target :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁_sub
  let V := ball (c2ChartPhi hn e h y₀) r₂
  let U := Θ.source ∩ Θ ⁻¹' V
  have hU_open : IsOpen U := Θ.continuousOn.isOpen_inter_preimage Θ.open_source isOpen_ball
  refine ⟨U, V, Θ.target, c2ChartPhi hn e h, Θ.symm, r₂, hU_open, Θ.open_target,
    ⟨hy₀_src, by change Θ y₀ ∈ V; rw [hΘ_coe]; exact mem_ball_self (half_pos hr₁)⟩,
    inter_subset_left.trans hΘ_sub, half_pos hr₁, rfl, hcl_W,
    fun x hx ↦ by rw [← hΘ_coe]; exact hx.2, fun _ hy ↦ hΘ_sub (Θ.map_target hy),
    fun y hy ↦ ⟨Θ.map_target (hcl_W (ball_subset_closedBall hy)), by
      change Θ (Θ.symm y) ∈ V; rw [Θ.right_inv (hcl_W (ball_subset_closedBall hy))]; exact hy⟩,
    fun x hx ↦ by rw [← hΘ_coe]; exact Θ.left_inv hx.1,
    fun y hy ↦ by rw [← hΘ_coe]; exact Θ.right_inv hy,
    hΦ_cd, hΨ_cd, fun x hx ↦ by rw [hh_mem x (hΘ_sub hx.1), c2ChartPhi_coord0],
    c2ChartPhi_coord0 hn e h,
    ⟨c2ChartUnit hn, fun x hx ↦ c2ChartPhi_fderiv2 hn e isOpen_ball hh_cd hx⟩⟩

/-- Propagates an `α`-Hölder second-derivative bound on `Φ` across a local `C²` inverse `Ψ`. -/
theorem holderOnWith_fderiv2_inverse_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {α : ℝ≥0} (hα1 : α ≤ 1) {U W : Set E} {Φ Ψ : E → E}
    {y₀ : E} {r₀ r₁ : ℝ} {K_Φ : ℝ≥0} (hW : IsOpen W)
    (hU : IsOpen U) (hcl_W : closedBall (Φ y₀) r₁ ⊆ W)
    (hΨW : MapsTo Ψ W (ball y₀ r₀)) (hΨVU : MapsTo Ψ (ball (Φ y₀) r₁) U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ W)
    (hΦ_cd : ContDiffOn ℝ 2 Φ (ball y₀ r₀)) (hΨ_cd : ContDiffOn ℝ 2 Ψ W)
    (hD2Φ_hol : HolderOnWith K_Φ α (fderiv ℝ (fderiv ℝ Φ)) (ball y₀ r₀)) :
    ∃ K_Ψ : ℝ≥0, HolderOnWith K_Ψ α (fderiv ℝ (fderiv ℝ Ψ)) (ball (Φ y₀) r₁) := by
  obtain ⟨M_Φ2, hD2Φ_bd⟩ :
      ∃ M_Φ2 : ℝ≥0, ∀ x ∈ ball y₀ r₀, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M_Φ2 := by
    by_cases hr₀ : 0 < r₀
    · let c0 : ℝ := ‖fderiv ℝ (fderiv ℝ Φ) y₀‖
      let c1 : ℝ := (K_Φ : ℝ) * r₀ ^ (α : ℝ)
      refine ⟨(c0 + c1).toNNReal, fun x hx ↦ ?_⟩
      have hdist := hD2Φ_hol.dist_le hx (mem_ball_self hr₀)
      rw [dist_eq_norm] at hdist
      have hpow : dist x y₀ ^ (α : ℝ) ≤ r₀ ^ (α : ℝ) :=
        Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le α.coe_nonneg
      have h1 : ‖fderiv ℝ (fderiv ℝ Φ) x - fderiv ℝ (fderiv ℝ Φ) y₀‖ ≤ c1 :=
        hdist.trans (mul_le_mul_of_nonneg_left hpow (NNReal.coe_nonneg _))
      have h2 : ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ c0 + c1 :=
        (norm_le_norm_add_norm_sub' _ _).trans (by linarith)
      exact h2.trans (Real.le_coe_toNNReal _)
    · exact ⟨0, fun x hx ↦ absurd ((mem_ball.mp hx).trans_le (not_lt.mp hr₀)) dist_nonneg.not_gt⟩
  obtain ⟨_, L_Ψ, -, hΨ_lip⟩ :=
    exists_bound_and_lipschitzOnWith_ball hW (hΨ_cd.of_le (by norm_num)) hcl_W
  obtain ⟨M_DΨ, _, hDΨ_bd, hDΨ_lip⟩ := exists_bound_and_lipschitzOnWith_ball hW
    (hΨ_cd.fderiv_of_isOpen hW (m := 1) (by norm_num)) hcl_W
  obtain ⟨K_DΨ, hDΨ_hol⟩ := holderOnWith_ball_of_lipschitzOnWith hDΨ_lip hα1
  have hD2Φ_comp_hol : HolderOnWith (K_Φ * L_Ψ ^ (α : ℝ)) α
      (fun y ↦ fderiv ℝ (fderiv ℝ Φ) (Ψ y)) (ball (Φ y₀) r₁) :=
    hD2Φ_hol.comp_lipschitzOnWith hΨ_lip
      fun _ hy ↦ hΨW (hcl_W (ball_subset_closedBall hy))
  have hneg_hol : HolderOnWith K_DΨ α (fun y ↦ -(fderiv ℝ Ψ y)) (ball (Φ y₀) r₁) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hd := hDΨ_hol.dist_le hy hx
    rw [dist_comm y x, dist_eq_norm] at hd
    rw [dist_eq_norm, show -(fderiv ℝ Ψ x) - -(fderiv ℝ Ψ y) = fderiv ℝ Ψ y - fderiv ℝ Ψ x by abel]
    exact hd
  refine holderOnWith_bilin_sum
    (L := fun y ↦ -(fderiv ℝ Ψ y)) (A := fun y ↦ fderiv ℝ (fderiv ℝ Φ) (Ψ y))
    (B := fun y ↦ fderiv ℝ Ψ y) (M := fun _ ↦ (0 : E →L[ℝ] E))
    (Q := fun _ ↦ (0 : E →L[ℝ] E →L[ℝ] E))
    (KL := K_DΨ) (ML := M_DΨ) (KA := K_Φ * L_Ψ ^ (α : ℝ)) (MA := M_Φ2)
    (KB := K_DΨ) (MB := M_DΨ) (KM := 0) (MM := 0) (KQ := 0) (MQ := 0)
    hneg_hol (fun y hy ↦ by simpa using hDΨ_bd y hy)
    hD2Φ_comp_hol (fun y hy ↦ hD2Φ_bd (Ψ y) (hΨW (hcl_W (ball_subset_closedBall hy))))
    hDΨ_hol hDΨ_bd (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) fun y hy v₁ v₂ ↦ ?_
  have hyW := hcl_W (ball_subset_closedBall hy)
  have hΨ_at : ContDiffAt ℝ 2 Ψ y := hΨ_cd.contDiffAt (hW.mem_nhds hyW)
  have hΦ_at : ContDiffAt ℝ 2 Φ (Ψ y) := hΦ_cd.contDiffAt (isOpen_ball.mem_nhds (hΨW hyW))
  have hev_id : Φ ∘ Ψ =ᶠ[𝓝 y] id := Filter.eventually_of_mem (hW.mem_nhds hyW) fun _ hz ↦ hR hz
  have h2_id : fderiv ℝ (fderiv ℝ (Φ ∘ Ψ)) y v₁ v₂ = 0 := by
    rw [(hev_id.fderiv).fderiv_eq, show fderiv ℝ (id : E → E) =
      fun _ ↦ ContinuousLinearMap.id ℝ E from funext fun _ ↦ fderiv_id, fderiv_fun_const]; simp
  have hlin_id : (fderiv ℝ Ψ y).comp (fderiv ℝ Φ (Ψ y)) = ContinuousLinearMap.id ℝ E := by
    have hev_left : Ψ ∘ Φ =ᶠ[𝓝 (Ψ y)] id :=
      Filter.eventually_of_mem (hU.mem_nhds (hΨVU hy)) fun _ hx ↦ hL hx
    have hΨ' : ContDiffAt ℝ 2 Ψ (Φ (Ψ y)) := by rwa [hR hyW]
    have hu := (((hΨ'.differentiableAt (by norm_num)).hasFDerivAt.comp (Ψ y)
      (hΦ_at.differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq
      hev_left.symm).unique (hasFDerivAt_id (Ψ y))
    rw [hR hyW] at hu
    exact hu
  have h0 : fderiv ℝ (fderiv ℝ Φ) (Ψ y) (fderiv ℝ Ψ y v₁) (fderiv ℝ Ψ y v₂) +
      fderiv ℝ Φ (Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y v₁ v₂) = 0 := by
    rw [← TauCeti.fderiv_fderiv_comp_apply hΦ_at hΨ_at v₁ v₂, h2_id]
  have h_app := congrArg (fderiv ℝ Ψ y) h0
  rw [map_add, map_zero] at h_app
  have hlin_app : (fderiv ℝ Ψ y) ((fderiv ℝ Φ (Ψ y)) (((fderiv ℝ (fderiv ℝ Ψ) y) v₁) v₂)) =
      (((fderiv ℝ (fderiv ℝ Ψ) y) v₁) v₂) := by
    rw [← ContinuousLinearMap.comp_apply, hlin_id, ContinuousLinearMap.id_apply]
  rw [hlin_app] at h_app
  simp only [neg_apply, zero_apply, add_zero]
  exact eq_neg_of_add_eq_zero_right h_app

end Charts

end PaperLib

end
