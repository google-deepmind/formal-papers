module

public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.MStructureExtreme
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Normed.L1Predual.Lindenstrauss
import PaperLib.Analysis.Normed.DoubleOrthogonalBalls
import PaperLib.Analysis.Normed.MIdealDistance
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# The Ando--Harmand--Werner--Werner Linear Lifting Theorem for $M$-Ideals

Proof of the $(1 + \eta)$ Ando--Harmand--Werner--Werner linear lifting theorem for separable real
normed-space operators into quotients by an $L_1$-predual $M$-ideal, derived from Lindenstrauss's
bidual operator extension property
(`PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension`) and the finite
double-annihilator ball-intersection theorem
(`Submodule.exists_mem_norm_sub_lt_of_doubleOrthogonal`), together with its compact-operator
minimax distance corollary and base-case and sharpness witnesses under standard Lean axioms.

## Main declarations

* `Submodule.IsMIdeal.exists_linearLifting_norm_le`: theorem establishing
  `(1 + η)`-norm bounded linear liftings from separable real normed spaces into quotients by an
  $L_1$-predual $M$-ideal.
* `Submodule.IsMIdeal.infDist_compactOperator_eq_iSup_infDist`: theorem
  computing the operator-norm distance from a compact operator `T : X →L[ℝ] Y` to
  `{A : X →L[ℝ] Y | ∀ x, A x ∈ Z}` as `⨆ x : sphere 0 1, Metric.infDist (T x.val) Z`.
* `Submodule.IsMSummand.exists_linearLifting`,
  `NormedSpace.piLpOne_diag_not_exists_norm_eq_lifting`: base-case and sharpness
  witnesses proved strictly under standard Lean axioms.

## References

* Arpita Mal, *An approximation problem in the space of bounded operators*, arXiv:2203.10266
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Metric Set
open scoped BigOperators ENNReal

universe u v

namespace Submodule

section AndoLifting

private lemma one_step_lifting_extension
    {V : Type v} {Y : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal)
    (hExt : PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension.{u, v} Z)
    {L : V →L[ℝ] Y ⧸ Z} (hL : ‖L‖ ≤ 1)
    (W₀ : Submodule ℝ V) [FiniteDimensional ℝ ↥W₀] (e₀ : V)
    (L₀ : ↥W₀ →L[ℝ] Y) (hL₀_lift : ∀ w : ↥W₀, Z.mkQ (L₀ w) = L w.val)
    {c₀ : ℝ} (hc₀ : 1 ≤ c₀) (hL₀_norm : ‖L₀‖ ≤ c₀)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ L₁ : ↥(W₀ ⊔ ℝ ∙ e₀) →L[ℝ] Y,
      (∀ w : ↥W₀, L₁ ⟨w.val, Submodule.mem_sup_left w.property⟩ = L₀ w) ∧
      (∀ w : ↥(W₀ ⊔ ℝ ∙ e₀), Z.mkQ (L₁ w) = L w.val) ∧
      ‖L₁‖ ≤ (1 + ε₀) * c₀ := by
  classical
  let W₁ : Submodule ℝ V := W₀ ⊔ ℝ ∙ e₀
  have _ : FiniteDimensional ℝ ↥(ℝ ∙ e₀) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e₀)
  have _ : FiniteDimensional ℝ ↥W₁ := Submodule.finiteDimensional_sup W₀ (ℝ ∙ e₀)
  by_cases he₀ : e₀ ∈ W₀
  · have hW_eq : W₁ = W₀ := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem e₀ W₀).mpr he₀)
    let j : ↥W₁ →L[ℝ] ↥W₀ :=
      { toFun := fun w ↦ ⟨w.val, hW_eq ▸ w.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_subtypeVal.subtype_mk _ }
    refine ⟨L₀.comp j, fun _ ↦ rfl, fun w ↦ hL₀_lift (j w), ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    calc ‖L₀ (j w)‖ ≤ ‖L₀‖ * ‖j w‖ := L₀.le_opNorm (j w)
      _ ≤ c₀ * ‖w‖ := mul_le_mul_of_nonneg_right hL₀_norm (norm_nonneg w)
      _ ≤ (1 + ε₀) * c₀ * ‖w‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg w)
  obtain ⟨y₀, hy₀⟩ := Z.mkQ_surjective (L e₀)
  let P₂ : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    ContinuousLinearMap.precomp ℝ hZ.lProjection
  let Q₂ : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) := 1 - P₂
  let J_Y : Y →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) := NormedSpace.inclusionInDoubleDual ℝ Y
  have hQ₂_mem : ∀ u, Q₂ u ∈ Z.doubleOrthogonal := fun u ↦ by
    rw [← hZ.range_one_sub_precomp_lProjection]
    exact ⟨u, rfl⟩
  let Q₂_map : ↥W₀ →L[ℝ] ↥(Z.doubleOrthogonal) :=
    (Q₂.comp (J_Y.comp L₀)).codRestrict Z.doubleOrthogonal fun w ↦ hQ₂_mem (J_Y (L₀ w))
  let T₀ : ↥W₀ →L[ℝ] StrongDual ℝ (StrongDual ℝ ↥Z) :=
    Z.doubleDualEquivDoubleOrthogonal.symm.toLinearIsometry.toContinuousLinearMap.comp Q₂_map
  have hT₀_norm : ‖T₀‖ ≤ c₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w ↦ ?_
    calc ‖T₀ w‖ = ‖Q₂_map w‖ := Z.doubleDualEquivDoubleOrthogonal.symm.norm_map _
      _ = ‖Q₂ (J_Y (L₀ w))‖ := rfl
      _ ≤ ‖J_Y (L₀ w)‖ := hZ.isMProjection_one_sub_precomp_lProjection.norm_smul_le _
      _ = ‖L₀ w‖ := (NormedSpace.inclusionInDoubleDualLi (E := Y) ℝ).norm_map _
      _ ≤ ‖L₀‖ * ‖w‖ := L₀.le_opNorm w
      _ ≤ c₀ * ‖w‖ := mul_le_mul_of_nonneg_right hL₀_norm (norm_nonneg w)
  let ι : ↥W₀ →ₗᵢ[ℝ] ↥W₁ :=
    { toFun := fun w ↦ ⟨w.val, Submodule.mem_sup_left w.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have _ : CompleteSpace ↥W₀ := FiniteDimensional.completeSpace ℝ ↥W₀
  have _ : CompleteSpace ↥W₁ := FiniteDimensional.completeSpace ℝ ↥W₁
  obtain ⟨Φ_hat, hΦ_ext, hΦ_norm⟩ := hExt ↥W₀ ↥W₁ ι T₀
  let H : ↥W₁ →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    Z.doubleOrthogonal.subtypeL.comp
      (Z.doubleDualEquivDoubleOrthogonal.toLinearIsometry.toContinuousLinearMap.comp Φ_hat)
  have hH_mem (w : ↥W₁) : H w ∈ Z.doubleOrthogonal :=
    (Z.doubleDualEquivDoubleOrthogonal (Φ_hat w)).property
  have hH_norm (w : ↥W₁) : ‖H w‖ ≤ c₀ * ‖w‖ := by
    calc ‖H w‖ = ‖Z.doubleDualEquivDoubleOrthogonal (Φ_hat w)‖ := rfl
      _ = ‖Φ_hat w‖ := Z.doubleDualEquivDoubleOrthogonal.norm_map _
      _ ≤ ‖Φ_hat‖ * ‖w‖ := Φ_hat.le_opNorm w
      _ = ‖T₀‖ * ‖w‖ := by rw [hΦ_norm]
      _ ≤ c₀ * ‖w‖ := mul_le_mul_of_nonneg_right hT₀_norm (norm_nonneg w)
  have hH_ι (w : ↥W₀) : H (ι w) = Q₂ (J_Y (L₀ w)) := by
    have h1 : Φ_hat (ι w) = T₀ w :=
      congrArg (fun f : ↥W₀ →L[ℝ] StrongDual ℝ (StrongDual ℝ ↥Z) ↦ f w) hΦ_ext
    change (Z.doubleDualEquivDoubleOrthogonal (Φ_hat (ι w)) :
      StrongDual ℝ (StrongDual ℝ Y)) = _
    rw [h1]
    change (Z.doubleDualEquivDoubleOrthogonal (Z.doubleDualEquivDoubleOrthogonal.symm
      (Q₂_map w)) : StrongDual ℝ (StrongDual ℝ Y)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  let e₁ : ↥W₁ := ⟨e₀, Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₀)⟩
  let b : StrongDual ℝ (StrongDual ℝ Y) := H e₁ - Q₂ (J_Y y₀)
  have hb_mem : b ∈ Z.doubleOrthogonal :=
    Z.doubleOrthogonal.sub_mem (hH_mem e₁) (hQ₂_mem (J_Y y₀))
  have hball_all (v : ↥W₀) : ‖J_Y (L₀ v + y₀) + b‖ ≤ c₀ * ‖v.val + e₀‖ := by
    have hsplit := hZ.norm_eq_max_precomp_lProjection (J_Y (L₀ v + y₀) + b)
    have hP₂_b : P₂ b = 0 := by
      ext f
      exact (Z.mem_doubleOrthogonal_iff b).mp hb_mem (hZ.lProjection f) fun _ hy ↦
        hZ.lProjection_apply_mem f hy
    have hP₂_le : ‖P₂ (J_Y (L₀ v + y₀) + b)‖ ≤ c₀ * ‖v.val + e₀‖ := by
      rw [map_add, hP₂_b, add_zero, hZ.norm_precomp_lProjection_inclusionInDoubleDual,
        ← Z.norm_mkQL_apply]
      have hq_eq : Z.mkQL (L₀ v + y₀) = L (v.val + e₀) := by
        change Z.mkQ (L₀ v + y₀) = L (v.val + e₀)
        rw [map_add, hL₀_lift v, hy₀, map_add]
      rw [hq_eq]
      calc ‖L (v.val + e₀)‖ ≤ ‖L‖ * ‖v.val + e₀‖ := L.le_opNorm (v.val + e₀)
        _ ≤ 1 * ‖v.val + e₀‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ ≤ c₀ * ‖v.val + e₀‖ := mul_le_mul_of_nonneg_right hc₀ (norm_nonneg _)
    have hQ₂_idem : Q₂.comp Q₂ = Q₂ :=
      ContinuousLinearMap.ext fun u ↦ DFunLike.congr_fun
        (hZ.isMProjection_one_sub_precomp_lProjection.proj.eq) u
    have hQ₂_He₁ : Q₂ (H e₁) = H e₁ := by
      have hmem_range : H e₁ ∈ LinearMap.range Q₂.toLinearMap := by
        rw [hZ.range_one_sub_precomp_lProjection]
        exact hH_mem e₁
      obtain ⟨u, hu⟩ := hmem_range
      change Q₂ (H e₁) = H e₁
      rw [← hu]
      exact DFunLike.congr_fun hQ₂_idem u
    have hQ₂_eq : Q₂ (J_Y (L₀ v + y₀) + b) = H (ι v + e₁) := by
      have hQ₂_Q₂ : Q₂ (Q₂ (J_Y y₀)) = Q₂ (J_Y y₀) := DFunLike.congr_fun hQ₂_idem (J_Y y₀)
      calc Q₂ (J_Y (L₀ v + y₀) + b)
          = Q₂ (J_Y (L₀ v)) + Q₂ (J_Y y₀) + Q₂ (H e₁) - Q₂ (Q₂ (J_Y y₀)) := by
            simp only [b, map_add, map_sub]; abel
        _ = Q₂ (J_Y (L₀ v)) + H e₁ := by rw [hQ₂_He₁, hQ₂_Q₂]; abel
        _ = H (ι v) + H e₁ := by rw [hH_ι v]
        _ = H (ι v + e₁) := (map_add H _ _).symm
    have hQ₂_le : ‖(1 - P₂) (J_Y (L₀ v + y₀) + b)‖ ≤ c₀ * ‖v.val + e₀‖ := by
      change ‖Q₂ (J_Y (L₀ v + y₀) + b)‖ ≤ c₀ * ‖v.val + e₀‖
      rw [hQ₂_eq]
      exact (hH_norm (ι v + e₁)).trans_eq rfl
    rw [hsplit]
    exact max_le hP₂_le hQ₂_le
  let d₀ : ℝ := Metric.infDist (-e₀) (W₀ : Set V)
  have hd₀_pos : 0 < d₀ := by
    by_contra hd_le
    push Not at hd_le
    have hd0 : d₀ = 0 := le_antisymm hd_le Metric.infDist_nonneg
    have hW₀_closed : IsClosed (W₀ : Set V) := Submodule.isClosed_of_finiteDimensional W₀
    have hneg_mem : -e₀ ∈ (W₀ : Set V) := by
      rw [← hW₀_closed.closure_eq]
      exact (Metric.mem_closure_iff_infDist_zero ⟨0, W₀.zero_mem⟩).mpr hd0
    exact he₀ (W₀.neg_mem_iff.mp hneg_mem)
  have hd₀_le (v : ↥W₀) : d₀ ≤ ‖v.val + e₀‖ := by
    have hdist : d₀ ≤ dist (-e₀) v.val := Metric.infDist_le_dist_of_mem v.property
    rw [dist_eq_norm] at hdist
    rwa [show -e₀ - v.val = -(v.val + e₀) by abel, norm_neg] at hdist
  let M : ℝ := c₀ * ‖e₀‖ + 1
  have hM_pos : 0 < M := by positivity
  let R₀ : ℝ := (c₀ * ‖e₀‖ + M) / (ε₀ * c₀)
  let δ : ℝ := min 1 ((ε₀ * c₀ * d₀) / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_eps : 4 * δ ≤ ε₀ * c₀ * d₀ := by
    have h := min_le_right 1 ((ε₀ * c₀ * d₀) / 4)
    change δ ≤ (ε₀ * c₀ * d₀) / 4 at h
    linarith
  let η_net : ℝ := δ / (2 * c₀ + 1)
  have hη_pos : 0 < η_net := by positivity
  have _ : ProperSpace ↥W₀ := FiniteDimensional.proper ℝ ↥W₀
  let K : Set ↥W₀ := Metric.closedBall 0 (R₀ + ‖e₀‖)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (R₀ + ‖e₀‖)
  obtain ⟨F₀, hF₀_cov⟩ := hK_compact.elim_finite_subcover
    (fun v : ↥W₀ ↦ Metric.ball v η_net) (fun _ ↦ Metric.isOpen_ball)
    (fun v _ ↦ Set.mem_iUnion.mpr ⟨v, Metric.mem_ball_self hη_pos⟩)
  let F : Finset ↥W₀ := insert 0 F₀
  have h0F : (0 : ↥W₀) ∈ F := Finset.mem_insert_self 0 F₀
  have hF_cov : ∀ v ∈ K, ∃ v_i ∈ F, ‖v - v_i‖ < η_net := by
    intro v hvK
    obtain ⟨v_i, hv_iF₀, hv_ball⟩ := Set.mem_iUnion₂.mp (hF₀_cov hvK)
    refine ⟨v_i, Finset.mem_insert_of_mem hv_iF₀, ?_⟩
    simpa only [Metric.mem_ball, dist_eq_norm] using hv_ball
  let ιF := {v : ↥W₀ // v ∈ F}
  let xF : ιF → Y := fun v ↦ L₀ v.val + y₀
  let rF : ιF → ℝ := fun v ↦ c₀ * ‖v.val.val + e₀‖
  have hrF : ∀ v : ιF, 0 ≤ rF v := fun v ↦ mul_nonneg (by linarith) (norm_nonneg _)
  have hballF : ∀ v : ιF, ‖J_Y (xF v) + b‖ ≤ rF v := fun v ↦ hball_all v.val
  obtain ⟨wZ, hwZ, hz_lt⟩ :=
    Z.exists_mem_norm_sub_lt_of_doubleOrthogonal xF rF hrF b hb_mem hballF hδ_pos
  let z : Y := -wZ
  have hz_mem : z ∈ Z := Z.neg_mem hwZ
  have hz_F : ∀ v ∈ F, ‖L₀ v + (y₀ + z)‖ < c₀ * ‖v.val + e₀‖ + δ := by
    intro v hvF
    have hlt := hz_lt ⟨v, hvF⟩
    simpa only [xF, rF, z, sub_eq_add_neg, add_assoc] using hlt
  have hyz_le_M : ‖y₀ + z‖ ≤ M := by
    have h0 := hz_F 0 h0F
    simp only [map_zero, zero_add, ZeroMemClass.coe_zero] at h0
    linarith [hδ_le_one]
  have h_main_bound : ∀ v : ↥W₀, ‖L₀ v + (y₀ + z)‖ ≤ (1 + ε₀) * c₀ * ‖v.val + e₀‖ := by
    intro v
    by_cases hvK : v ∈ K
    · obtain ⟨v_i, hv_iF, hv_dist⟩ := hF_cov v hvK
      have hvi_lt := hz_F v_i hv_iF
      have hL_diff : ‖L₀ v - L₀ v_i‖ ≤ c₀ * ‖v - v_i‖ := by
        rw [← map_sub]
        exact (L₀.le_opNorm (v - v_i)).trans
          (mul_le_mul_of_nonneg_right hL₀_norm (norm_nonneg _))
      have hv_tri : ‖v_i.val + e₀‖ ≤ ‖v.val + e₀‖ + ‖v - v_i‖ := by
        calc ‖v_i.val + e₀‖ = ‖(v.val + e₀) - (v.val - v_i.val)‖ := by congr 1; abel
          _ ≤ ‖v.val + e₀‖ + ‖v.val - v_i.val‖ := norm_sub_le _ _
          _ = ‖v.val + e₀‖ + ‖v - v_i‖ := rfl
      have h2c : 2 * c₀ * η_net ≤ δ := by
        dsimp only [η_net]
        have hpos : 0 < 2 * c₀ + 1 := by linarith
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
      have h2δ : 2 * δ ≤ ε₀ * c₀ * ‖v.val + e₀‖ := by
        calc 2 * δ ≤ (ε₀ * c₀ * d₀) / 2 := by linarith [hδ_le_eps]
          _ ≤ ε₀ * c₀ * d₀ := by linarith [show 0 ≤ ε₀ * c₀ * d₀ by positivity]
          _ ≤ ε₀ * c₀ * ‖v.val + e₀‖ := mul_le_mul_of_nonneg_left (hd₀_le v) (by positivity)
      calc ‖L₀ v + (y₀ + z)‖ = ‖(L₀ v - L₀ v_i) + (L₀ v_i + (y₀ + z))‖ := by congr 1; abel
        _ ≤ ‖L₀ v - L₀ v_i‖ + ‖L₀ v_i + (y₀ + z)‖ := norm_add_le _ _
        _ ≤ c₀ * ‖v - v_i‖ + (c₀ * ‖v_i.val + e₀‖ + δ) := add_le_add hL_diff hvi_lt.le
        _ ≤ c₀ * ‖v - v_i‖ + (c₀ * (‖v.val + e₀‖ + ‖v - v_i‖) + δ) := by gcongr
        _ = c₀ * ‖v.val + e₀‖ + 2 * c₀ * ‖v - v_i‖ + δ := by ring
        _ ≤ c₀ * ‖v.val + e₀‖ + 2 * c₀ * η_net + δ := by gcongr
        _ ≤ c₀ * ‖v.val + e₀‖ + δ + δ := by linarith
        _ = c₀ * ‖v.val + e₀‖ + 2 * δ := by ring
        _ ≤ c₀ * ‖v.val + e₀‖ + ε₀ * c₀ * ‖v.val + e₀‖ := by linarith
        _ = (1 + ε₀) * c₀ * ‖v.val + e₀‖ := by ring
    · have hv_gt : R₀ + ‖e₀‖ < ‖v‖ := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hvK
      have hv_tri : ‖v‖ ≤ ‖v.val + e₀‖ + ‖e₀‖ := by
        calc ‖v‖ = ‖(v.val + e₀) - e₀‖ := by change ‖v.val‖ = _; congr 1; abel
          _ ≤ ‖v.val + e₀‖ + ‖e₀‖ := norm_sub_le _ _
      have hve_ge : R₀ ≤ ‖v.val + e₀‖ := by linarith
      have hR₀_eq : ε₀ * c₀ * R₀ = c₀ * ‖e₀‖ + M := by
        dsimp only [R₀]
        rw [mul_div_cancel₀ _ (by positivity)]
      have h_eps : c₀ * ‖e₀‖ + M ≤ ε₀ * c₀ * ‖v.val + e₀‖ := by
        rw [← hR₀_eq]
        exact mul_le_mul_of_nonneg_left hve_ge (by positivity)
      calc ‖L₀ v + (y₀ + z)‖ ≤ ‖L₀ v‖ + ‖y₀ + z‖ := norm_add_le _ _
        _ ≤ ‖L₀‖ * ‖v‖ + M := add_le_add (L₀.le_opNorm v) hyz_le_M
        _ ≤ c₀ * ‖v‖ + M := add_le_add (mul_le_mul_of_nonneg_right hL₀_norm (norm_nonneg v)) le_rfl
        _ ≤ c₀ * (‖v.val + e₀‖ + ‖e₀‖) + M := by gcongr
        _ = c₀ * ‖v.val + e₀‖ + (c₀ * ‖e₀‖ + M) := by ring
        _ ≤ c₀ * ‖v.val + e₀‖ + ε₀ * c₀ * ‖v.val + e₀‖ := by linarith
        _ = (1 + ε₀) * c₀ * ‖v.val + e₀‖ := by ring
  have he₁_ne : e₁ ≠ 0 := fun h ↦
    he₀ (by have h0 := congrArg Subtype.val h; change e₀ = 0 at h0; rw [h0]; exact W₀.zero_mem)
  let W₀_sub : Submodule ℝ ↥W₁ := LinearMap.range ι.toLinearMap
  let L_span : Submodule ℝ ↥W₁ := ℝ ∙ e₁
  have hcompl : IsCompl W₀_sub L_span := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro w ⟨v, rfl⟩ hw_span
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hw_span
      by_cases ht0 : t = 0
      · rw [← ht, ht0, zero_smul]
      · exfalso
        have hval : t • e₀ = v.val := congrArg Subtype.val ht
        have hmem : e₀ ∈ W₀ := by
          rw [← inv_smul_smul₀ ht0 e₀, hval]
          exact W₀.smul_mem t⁻¹ v.property
        exact he₀ hmem
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      obtain ⟨a, ha, b₀, hb₀, hab⟩ := Submodule.mem_sup.mp w.property
      have hb₀_span : (⟨b₀, Submodule.mem_sup_right hb₀⟩ : ↥W₁) ∈ L_span := by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb₀
        exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
      exact Submodule.mem_sup.mpr ⟨ι ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩,
        ⟨b₀, Submodule.mem_sup_right hb₀⟩, hb₀_span, Subtype.ext hab⟩
  let eW₀ : ↥W₀ ≃ₗ[ℝ] W₀_sub := LinearEquiv.ofInjective ι.toLinearMap ι.injective
  let coeff : L_span → ℝ := fun x ↦ Classical.choose (Submodule.mem_span_singleton.mp x.property)
  have hcoeff (x : L_span) : coeff x • e₁ = x.val :=
    Classical.choose_spec (Submodule.mem_span_singleton.mp x.property)
  have hcoeff_unique {t : ℝ} {x : L_span} (ht : t • e₁ = x.val) : coeff x = t :=
    smul_left_injective ℝ he₁_ne ((hcoeff x).trans ht.symm)
  let g : L_span →ₗ[ℝ] Y :=
    { toFun := fun x ↦ coeff x • (y₀ + z)
      map_add' := fun x₁ x₂ ↦ by
        have ha : coeff (x₁ + x₂) = coeff x₁ + coeff x₂ := hcoeff_unique <| by
          rw [add_smul, hcoeff x₁, hcoeff x₂]; rfl
        rw [ha, add_smul]
      map_smul' := fun c x ↦ by
        have hs : coeff (c • x) = c * coeff x := hcoeff_unique <| by
          rw [mul_smul, hcoeff x]; rfl
        rw [hs, mul_smul]; rfl }
  let L₁₀ : ↥W₁ →ₗ[ℝ] Y :=
    LinearMap.ofIsCompl hcompl (L₀.toLinearMap.comp eW₀.symm.toLinearMap) g
  let L₁ : ↥W₁ →L[ℝ] Y := L₁₀.toContinuousLinearMap
  have hL₁_ext (v : ↥W₀) : L₁ (ι v) = L₀ v := by
    change L₁₀ (ι v) = L₀ v
    have hmem : ι v ∈ W₀_sub := ⟨v, rfl⟩
    change L₁₀ (⟨ι v, hmem⟩ : W₀_sub).val = L₀ v
    rw [LinearMap.ofIsCompl_apply_left hcompl ⟨ι v, hmem⟩]
    change L₀ (eW₀.symm (eW₀ v)) = L₀ v
    rw [LinearEquiv.symm_apply_apply]
  have hL₁_e₁ : L₁ e₁ = y₀ + z := by
    change L₁₀ e₁ = y₀ + z
    have hmem : e₁ ∈ L_span := Submodule.mem_span_singleton_self e₁
    change L₁₀ (⟨e₁, hmem⟩ : L_span).val = y₀ + z
    rw [LinearMap.ofIsCompl_apply_right hcompl ⟨e₁, hmem⟩]
    change coeff ⟨e₁, hmem⟩ • (y₀ + z) = y₀ + z
    rw [hcoeff_unique (one_smul ℝ e₁), one_smul]
  refine ⟨L₁, hL₁_ext, fun w ↦ ?_, ?_⟩
  · obtain ⟨a, ha, b₀, hb₀, hab⟩ := Submodule.mem_sup.mp w.property
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hb₀
    have hw_eq : w = ι ⟨a, ha⟩ + t • e₁ := Subtype.ext <| by
      change w.val = a + t • e₀; rw [ht, hab]
    rw [hw_eq, map_add, map_smul, hL₁_ext ⟨a, ha⟩, hL₁_e₁]
    have hqz : Z.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hz_mem
    have hq_yz : Z.mkQ (y₀ + z) = L e₀ := by rw [map_add, hqz, add_zero, hy₀]
    rw [map_add, map_smul, hL₀_lift ⟨a, ha⟩, hq_yz, ← map_smul, ← map_add]
    rfl
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    obtain ⟨a, ha, b₀, hb₀, hab⟩ := Submodule.mem_sup.mp w.property
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hb₀
    have hw_eq : w = ι ⟨a, ha⟩ + t • e₁ := Subtype.ext <| by
      change w.val = a + t • e₀; rw [ht, hab]
    rw [hw_eq, map_add, map_smul, hL₁_ext ⟨a, ha⟩, hL₁_e₁]
    by_cases ht0 : t = 0
    · rw [ht0, zero_smul, add_zero, zero_smul, add_zero]
      calc ‖L₀ ⟨a, ha⟩‖ ≤ ‖L₀‖ * ‖(⟨a, ha⟩ : ↥W₀)‖ := L₀.le_opNorm _
        _ ≤ c₀ * ‖ι ⟨a, ha⟩‖ := mul_le_mul_of_nonneg_right hL₀_norm (norm_nonneg _)
        _ ≤ (1 + ε₀) * c₀ * ‖ι ⟨a, ha⟩‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    · let v' : ↥W₀ := t⁻¹ • ⟨a, ha⟩
      have h_id : L₀ ⟨a, ha⟩ + t • (y₀ + z) = t • (L₀ v' + (y₀ + z)) := by
        have hv' : t • L₀ v' = L₀ ⟨a, ha⟩ := by
          rw [← map_smul]; congr 1
          dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
        rw [← hv', ← smul_add]
      have hw_scale : ‖ι ⟨a, ha⟩ + t • e₁‖ = |t| * ‖v'.val + e₀‖ := by
        have heq : (ι ⟨a, ha⟩ + t • e₁).val = t • (v'.val + e₀) := by
          change a + t • e₀ = t • (t⁻¹ • a + e₀)
          rw [smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul]
        change ‖(ι ⟨a, ha⟩ + t • e₁).val‖ = _
        rw [heq, norm_smul, Real.norm_eq_abs]
      rw [h_id, norm_smul, Real.norm_eq_abs, hw_scale]
      calc |t| * ‖L₀ v' + (y₀ + z)‖
          ≤ |t| * ((1 + ε₀) * c₀ * ‖v'.val + e₀‖) :=
            mul_le_mul_of_nonneg_left (h_main_bound v') (abs_nonneg t)
        _ = (1 + ε₀) * c₀ * (|t| * ‖v'.val + e₀‖) := by ring

private lemma exists_linearLifting_norm_le_one_plus
    {V : Type v} {Y : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal)
    (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z)
    (L : V →L[ℝ] Y ⧸ Z) (hL : ‖L‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ L_lift : V →L[ℝ] Y,
      (Submodule.mkQ Z).comp L_lift.toLinearMap = L.toLinearMap ∧
      ‖L_lift‖ ≤ 1 + η := by
  have _ : Nonempty V := ⟨0⟩
  have hZ_closed : IsClosed (Z : Set Y) := (Submodule.isMIdeal_iff.mp hZ).1
  have _ : CompleteSpace ↥Z := IsClosed.completeSpace_coe
  have hExt : PaperLib.Analysis.Normed.L1Predual.HasDoubleDualOperatorExtension.{u, v} Z :=
    hL1.hasDoubleDualOperatorExtension
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq V
  let V_seq : ℕ → Submodule ℝ V := fun n ↦ Submodule.span ℝ (u '' (Finset.range n : Set ℕ))
  have hV_zero : V_seq 0 = ⊥ := by simp [V_seq]
  have hV_succ (n : ℕ) : V_seq (n + 1) = V_seq n ⊔ ℝ ∙ u n := by
    simp only [V_seq, Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq,
      Submodule.span_insert, sup_comm]
  have hV_fd (n : ℕ) : FiniteDimensional ℝ ↥(V_seq n) :=
    Module.Finite.span_of_finite ℝ ((Finset.finite_toSet (Finset.range n)).image u)
  have hV_mono : Monotone V_seq :=
    monotone_nat_of_le_succ fun n ↦ by rw [hV_succ n]; exact le_sup_left
  let s : ℝ := Real.log (1 + η)
  have hs_pos : 0 < s := Real.log_pos (by linarith)
  let ε : ℕ → ℝ := fun k ↦ s / (2 : ℝ) ^ (k + 1)
  have hε_pos (k : ℕ) : 0 < ε k := by positivity
  let c : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, (1 + ε k)
  have hc0 : c 0 = 1 := by simp [c]
  have hc_succ (n : ℕ) : c (n + 1) = (1 + ε n) * c n := by
    simp only [c, Finset.prod_range_succ, mul_comm]
  have hc_ge_one (n : ℕ) : 1 ≤ c n := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [hc_succ]
      exact one_le_mul_of_one_le_of_one_le (by linarith [hε_pos n]) ih
  have hc_exp (n : ℕ) : c n ≤ Real.exp (∑ k ∈ Finset.range n, ε k) := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [hc_succ, Finset.sum_range_succ, Real.exp_add, mul_comm (Real.exp _)]
      exact mul_le_mul (by simpa only [add_comm] using Real.add_one_le_exp (ε n)) ih
        (by linarith [hc_ge_one n]) (by positivity)
  have hc_le (n : ℕ) : c n ≤ 1 + η := by
    have hgeom : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_le : ∑ k ∈ Finset.range n, ε k ≤ s := by
      have hfactor : ∑ k ∈ Finset.range n, ε k =
          (s / 2) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [ε]
        rw [pow_succ', div_eq_mul_inv, one_div, inv_pow]; ring
      rw [hfactor, hgeom]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    calc c n ≤ Real.exp (∑ k ∈ Finset.range n, ε k) := hc_exp n
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hsum_le
      _ = 1 + η := Real.exp_log (by linarith)
  let P (n : ℕ) := Σ' (Ln : ↥(V_seq n) →L[ℝ] Y),
    (∀ w : ↥(V_seq n), Z.mkQ (Ln w) = L w.val) ∧ ‖Ln‖ ≤ c n
  let p0 : P 0 := ⟨0, fun w ↦ by
    have hw0 : w.val = 0 := by simpa [hV_zero] using w.property
    simp [hw0], by simp [hc0]⟩
  let step : ∀ n (pn : P n), { Ln1 : ↥(V_seq (n + 1)) →L[ℝ] Y //
      (∀ w : ↥(V_seq n), Ln1 ⟨w.val, hV_mono (Nat.le_succ n) w.property⟩ = pn.1 w) ∧
      (∀ w : ↥(V_seq (n + 1)), Z.mkQ (Ln1 w) = L w.val) ∧
      ‖Ln1‖ ≤ c (n + 1) } := fun n pn ↦ by
    have _ : FiniteDimensional ℝ ↥(V_seq n) := hV_fd n
    have hex := one_step_lifting_extension hZ hExt hL (V_seq n) (u n) pn.1 pn.2.1
      (hc_ge_one n) pn.2.2 (hε_pos n)
    let L_tmp := Classical.choose hex
    have hL_tmp := Classical.choose_spec hex
    let j : ↥(V_seq (n + 1)) →L[ℝ] ↥(V_seq n ⊔ ℝ ∙ u n) :=
      { toFun := fun w ↦ ⟨w.val, (hV_succ n) ▸ w.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_subtypeVal.subtype_mk _ }
    let Ln1 : ↥(V_seq (n + 1)) →L[ℝ] Y := L_tmp.comp j
    refine ⟨Ln1, fun w ↦ hL_tmp.1 w, fun w ↦ hL_tmp.2.1 (j w), ?_⟩
    rw [hc_succ n]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    exact (L_tmp.le_opNorm (j w)).trans (mul_le_mul_of_nonneg_right hL_tmp.2.2 (norm_nonneg w))
  let L_seq : ∀ n : ℕ, P n :=
    fun n ↦ Nat.rec p0 (fun k pk ↦ ⟨(step k pk).val, (step k pk).property.2⟩) n
  have h_succ (n : ℕ) (w : ↥(V_seq n)) :
      (L_seq (n + 1)).1 ⟨w.val, hV_mono (Nat.le_succ n) w.property⟩ = (L_seq n).1 w :=
    (step n (L_seq n)).property.1 w
  have h_add : ∀ m d (w : ↥(V_seq m)) (hw : w.val ∈ V_seq (m + d)),
      (L_seq (m + d)).1 ⟨w.val, hw⟩ = (L_seq m).1 w := by
    intro m d
    induction d with
    | zero => intro w _; rfl
    | succ d ih =>
      intro w hw
      have hw' : w.val ∈ V_seq (m + d) := hV_mono (Nat.le_add_right m d) w.property
      exact (h_succ (m + d) ⟨w.val, hw'⟩).trans (ih w hw')
  have h_le : ∀ {m n} (hmn : m ≤ n) (x : V) (hxm : x ∈ V_seq m) (hxn : x ∈ V_seq n),
      (L_seq n).1 ⟨x, hxn⟩ = (L_seq m).1 ⟨x, hxm⟩ := by
    intro m n hmn x hxm hxn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact h_add m d ⟨x, hxm⟩ hxn
  have h_coh : ∀ m n (x : V) (hxm : x ∈ V_seq m) (hxn : x ∈ V_seq n),
      (L_seq m).1 ⟨x, hxm⟩ = (L_seq n).1 ⟨x, hxn⟩ := by
    intro m n x hxm hxn
    let k := max m n
    have hxk : x ∈ V_seq k := hV_mono (le_max_left m n) hxm
    have hm_eq := h_le (le_max_left m n) x hxm hxk
    have hn_eq := h_le (le_max_right m n) x hxn hxk
    exact hm_eq.symm.trans hn_eq
  let V_inf : Submodule ℝ V := ⨆ n, V_seq n
  have hV_dir : Directed (· ≤ ·) V_seq := hV_mono.directed_le
  have hmem_inf (x : V) : x ∈ V_inf ↔ ∃ n, x ∈ V_seq n :=
    Submodule.mem_iSup_of_directed V_seq hV_dir
  let idx (w : ↥V_inf) : ℕ := Classical.choose ((hmem_inf w.val).mp w.property)
  have hidx (w : ↥V_inf) : w.val ∈ V_seq (idx w) :=
    Classical.choose_spec ((hmem_inf w.val).mp w.property)
  let L_inf : ↥V_inf →ₗ[ℝ] Y :=
    { toFun := fun w ↦ (L_seq (idx w)).1 ⟨w.val, hidx w⟩
      map_add' := fun w₁ w₂ ↦ by
        let N := max (idx (w₁ + w₂)) (max (idx w₁) (idx w₂))
        have h1 : w₁.val ∈ V_seq N := hV_mono ((le_max_left _ _).trans (le_max_right _ _)) (hidx w₁)
        have h2 : w₂.val ∈ V_seq N :=
          hV_mono ((le_max_right _ _).trans (le_max_right _ _)) (hidx w₂)
        have h12 : (w₁ + w₂).val ∈ V_seq N := hV_mono (le_max_left _ _) (hidx (w₁ + w₂))
        rw [h_coh (idx (w₁ + w₂)) N (w₁ + w₂).val (hidx (w₁ + w₂)) h12,
          h_coh (idx w₁) N w₁.val (hidx w₁) h1, h_coh (idx w₂) N w₂.val (hidx w₂) h2]
        exact ((L_seq N).1).map_add ⟨w₁.val, h1⟩ ⟨w₂.val, h2⟩
      map_smul' := fun a w ↦ by
        let N := max (idx (a • w)) (idx w)
        have hw : w.val ∈ V_seq N := hV_mono (le_max_right _ _) (hidx w)
        have haw : (a • w).val ∈ V_seq N := hV_mono (le_max_left _ _) (hidx (a • w))
        rw [h_coh (idx (a • w)) N (a • w).val (hidx (a • w)) haw,
          h_coh (idx w) N w.val (hidx w) hw]
        exact ((L_seq N).1).map_smul a ⟨w.val, hw⟩ }
  have hL_inf_norm : ∀ w : ↥V_inf, ‖L_inf w‖ ≤ (1 + η) * ‖V_inf.subtypeL.toLinearMap w‖ := by
    intro w
    let n := idx w
    have hbd := (L_seq n).1.le_opNorm ⟨w.val, hidx w⟩
    have hcn : ‖(L_seq n).1‖ ≤ 1 + η := (L_seq n).2.2.trans (hc_le n)
    exact hbd.trans (mul_le_mul_of_nonneg_right hcn (norm_nonneg w))
  have hL_inf_lift : ∀ w : ↥V_inf, Z.mkQL (L_inf w) = L w.val := fun w ↦
    (L_seq (idx w)).2.1 ⟨w.val, hidx w⟩
  have hV_inf_dense : DenseRange V_inf.subtypeL.toLinearMap := by
    rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    have hu_sub : Set.range u ⊆ Set.range V_inf.subtypeL.toLinearMap := by
      rintro _ ⟨n, rfl⟩
      have hn : u n ∈ V_seq (n + 1) := by
        rw [hV_succ n]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (u n))
      have hmem : u n ∈ V_inf := (hmem_inf (u n)).mpr ⟨n + 1, hn⟩
      exact ⟨⟨u n, hmem⟩, rfl⟩
    have hcl : closure (Set.range u) ⊆ closure (Set.range V_inf.subtypeL.toLinearMap) :=
      closure_mono hu_sub
    rw [hu_dense.closure_eq] at hcl
    exact hcl (Set.mem_univ x)
  let L_lift : V →L[ℝ] Y := L_inf.extendOfNorm V_inf.subtypeL.toLinearMap
  refine ⟨L_lift, LinearMap.ext fun x ↦ ?_, ?_⟩
  · refine hV_inf_dense.induction_on x
      (isClosed_eq (Z.mkQL.comp L_lift).continuous L.continuous) fun w ↦ ?_
    change Z.mkQL (L_lift (V_inf.subtypeL.toLinearMap w)) = L w.val
    rw [LinearMap.extendOfNorm_eq hV_inf_dense ⟨1 + η, hL_inf_norm⟩ w]
    exact hL_inf_lift w
  · exact LinearMap.opNorm_extendOfNorm_le hV_inf_dense (by linarith) hL_inf_norm

/-- **Ando--Harmand--Werner--Werner Linear Lifting Theorem (`(1 + η)` form).**

Let `V` be a separable real normed space, `Y` a real Banach space, and `Z` an $M$-ideal of `Y`
which is an $L_1$-predual. Then for every `η > 0`, every bounded linear operator
`L : V →L[ℝ] Y ⧸ Z` admits a bounded linear lifting `L_lift : V →L[ℝ] Y` satisfying
`(Submodule.mkQ Z).comp L_lift.toLinearMap = L.toLinearMap` and `‖L_lift‖ ≤ (1 + η) * ‖L‖`.

Proved from `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.hasDoubleDualOperatorExtension.{u, v}`
and `Submodule.exists_mem_norm_sub_lt_of_doubleOrthogonal`. -/
theorem IsMIdeal.exists_linearLifting_norm_le
    {V : Type v} {Y : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal)
    (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z)
    (L : V →L[ℝ] Y ⧸ Z) {η : ℝ} (hη : 0 < η) :
    ∃ L_lift : V →L[ℝ] Y,
      (Submodule.mkQ Z).comp L_lift.toLinearMap = L.toLinearMap ∧
      ‖L_lift‖ ≤ (1 + η) * ‖L‖ := by
  by_cases hL0 : L = 0
  · refine ⟨0, ?_, ?_⟩
    · ext v; simp [hL0]
    · simp [hL0]
  · have hZ_closed : IsClosed (Z : Set Y) := (Submodule.isMIdeal_iff.mp hZ).1
    have hL_pos : 0 < ‖L‖ := by
      have hex : ∃ v : V, L v ≠ 0 := by
        by_contra h
        push Not at h
        exact hL0 (ContinuousLinearMap.ext h)
      obtain ⟨v, hv⟩ := hex
      obtain ⟨y, hy⟩ := Z.mkQ_surjective (L v)
      have hy_not : y ∉ (Z : Set Y) := fun hyZ ↦
        hv (by rw [← hy]; exact (Submodule.Quotient.mk_eq_zero Z).mpr hyZ)
      have hdist_pos : 0 < Metric.infDist y (Z : Set Y) := by
        by_contra hle
        push Not at hle
        have hd0 : Metric.infDist y (Z : Set Y) = 0 := le_antisymm hle Metric.infDist_nonneg
        have hy_cl : y ∈ closure (Z : Set Y) :=
          (Metric.mem_closure_iff_infDist_zero Z.nonempty).mpr hd0
        rw [hZ_closed.closure_eq] at hy_cl
        exact hy_not hy_cl
      have hnorm_Lv : 0 < ‖L v‖ := by
        rw [← hy]
        change 0 < ‖Z.mkQL y‖
        rwa [Z.norm_mkQL_apply]
      have hv_pos : 0 < ‖v‖ := by
        by_contra hv0
        push Not at hv0
        exact hv (by rw [norm_le_zero_iff.mp hv0, map_zero])
      have hle : ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      nlinarith
    let L₀ : V →L[ℝ] Y ⧸ Z := ‖L‖⁻¹ • L
    have hL₀_norm : ‖L₀‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
    obtain ⟨L₀_lift, hL₀_comp, hL₀_lift_norm⟩ :=
      exists_linearLifting_norm_le_one_plus hZ hL1 L₀ hL₀_norm hη
    let L_lift : V →L[ℝ] Y := ‖L‖ • L₀_lift
    refine ⟨L_lift, ?_, ?_⟩
    · ext v
      have hv := congrArg (fun f : V →ₗ[ℝ] Y ⧸ Z ↦ f v) hL₀_comp
      change Z.mkQ (‖L‖ • L₀_lift v) = L v
      rw [map_smul, show Z.mkQ (L₀_lift v) = L₀ v from hv]
      change ‖L‖ • (‖L‖⁻¹ • L v) = L v
      rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
    · rw [norm_smul, Real.norm_of_nonneg hL_pos.le]
      calc ‖L‖ * ‖L₀_lift‖ ≤ ‖L‖ * (1 + η) := mul_le_mul_of_nonneg_left hL₀_lift_norm hL_pos.le
        _ = (1 + η) * ‖L‖ := mul_comm _ _

private lemma sphere_nonempty_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] : (Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']

private lemma unit_smul_mem_sphere_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
    inv_mul_cancel₀ hxpos.ne']

private lemma bddAbove_sphere_infDist_real {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Z : Submodule ℝ Y) (T : X →L[ℝ] Y) :
    BddAbove (Set.range fun x : Metric.sphere (0 : X) 1 ↦
      Metric.infDist (T x.val) (Z : Set Y)) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc Metric.infDist (T x.val) (Z : Set Y)
      ≤ dist (T x.val) 0 := Metric.infDist_le_dist_of_mem Z.zero_mem
    _ = ‖T x.val‖ := dist_zero_right _
    _ ≤ ‖T‖ * ‖x.val‖ := T.le_opNorm x.val
    _ = ‖T‖ := by rw [mem_sphere_zero_iff_norm.mp x.property, mul_one]

private lemma isCompact_closure_image_closedBall_real {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : E →L[ℝ] F} (hK : IsCompactOperator K) :
    IsCompact (closure (K '' Metric.closedBall 0 1)) := by
  obtain ⟨M, hM_compact, hM_sub⟩ := hK.image_closedBall_subset_compact 1
  exact hM_compact.of_isClosed_subset isClosed_closure (closure_minimal hM_sub hM_compact.isClosed)

/-- **Compact-operator minimax distance formula for $L_1$-predual $M$-ideals.**

Let `X` be a real normed space (without needing completeness), `Y` a real Banach space,
`Z` an $M$-ideal of `Y` that is an $L_1$-predual, and `T : X →L[ℝ] Y` a compact operator. Then
the operator-norm distance from `T` to `{A : X →L[ℝ] Y | ∀ x, A x ∈ Z}` equals
`⨆ x : Metric.sphere (0 : X) 1, Metric.infDist (T x.val) (Z : Set Y)`. -/
theorem IsMIdeal.infDist_compactOperator_eq_iSup_infDist
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal)
    (hL1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z)
    (T : X →L[ℝ] Y) (hT : IsCompactOperator T) :
    Metric.infDist T {A : X →L[ℝ] Y | ∀ x : X, A x ∈ Z} =
      ⨆ x : Metric.sphere (0 : X) 1, Metric.infDist (T x.val) (Z : Set Y) := by
  let S : Set (X →L[ℝ] Y) := {A : X →L[ℝ] Y | ∀ x : X, A x ∈ Z}
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have hT0 : T = 0 := ContinuousLinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, zero_apply]
    have hemp : IsEmpty (Metric.sphere (0 : X) 1) := ⟨fun x ↦ by
      have hs : dist x.val 0 = 1 := x.property
      rw [Subsingleton.elim x.val 0, dist_self] at hs; exact zero_ne_one hs⟩
    rw [hT0, Metric.infDist_zero_of_mem (fun _ ↦ Z.zero_mem), Real.iSup_of_isEmpty]
  · set δ : ℝ := ⨆ x : Metric.sphere (0 : X) 1, Metric.infDist (T x.val) (Z : Set Y)
    have hne : (Metric.sphere (0 : X) 1).Nonempty := sphere_nonempty_real
    have : Nonempty (Metric.sphere (0 : X) 1) := hne.to_subtype
    have hbdd := bddAbove_sphere_infDist_real Z T
    have hδ_nonneg : 0 ≤ δ :=
      le_ciSup_of_le hbdd ⟨hne.some, hne.some_mem⟩ Metric.infDist_nonneg
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let ε' : ℝ := ε / 2
      have hε' : 0 < ε' := half_pos hε
      let K_op1 : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
        (ContinuousLinearMap.precomp ℝ T).comp hZ.lProjection
      let K_op2 : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ T
      let K₁ : Set (StrongDual ℝ X) := closure (K_op1 '' Metric.closedBall 0 1)
      let r : ℝ := ε' / (‖T‖ + 1)
      have hr_pos : 0 < r := div_pos hε' (by linarith [norm_nonneg T])
      let K₂ : Set (StrongDual ℝ X) := (r • ·) '' closure (K_op2 '' Metric.closedBall 0 1)
      let K : Set (StrongDual ℝ X) := K₁ ∪ K₂
      have hK_compact : IsCompact K :=
        (isCompact_closure_image_closedBall_real (hT.precomp.comp_clm hZ.lProjection)).union
          ((isCompact_closure_image_closedBall_real hT.precomp).image (continuous_const_smul r))
      have hK₁_sub : K₁ ⊆ Metric.closedBall 0 δ := by
        refine closure_minimal ?_ Metric.isClosed_closedBall
        rintro _ ⟨f, hf, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
        refine ContinuousLinearMap.opNorm_le_bound _ hδ_nonneg fun x ↦ ?_
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let u : X := ‖x‖⁻¹ • x
          let P₂ : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
            ContinuousLinearMap.precomp ℝ hZ.lProjection
          have hKu : ‖(K_op1 f) u‖ ≤ δ :=
            calc ‖(P₂ (NormedSpace.inclusionInDoubleDual ℝ Y (T u))) f‖
                ≤ ‖P₂ (NormedSpace.inclusionInDoubleDual ℝ Y (T u))‖ * ‖f‖ :=
                  (P₂ _).le_opNorm f
              _ = Metric.infDist (T u) (Z : Set Y) * ‖f‖ := by
                rw [hZ.norm_precomp_lProjection_inclusionInDoubleDual (T u)]
              _ ≤ δ * 1 := mul_le_mul (le_ciSup hbdd ⟨u, unit_smul_mem_sphere_real hx0⟩) hf
                (norm_nonneg f) hδ_nonneg
              _ = δ := mul_one _
          have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
          have hscale : ‖(K_op1 f) x‖ = ‖x‖ * ‖(K_op1 f) u‖ := by
            conv_lhs => rw [hxu, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hxpos.le]
          rw [hscale, mul_comm]; exact mul_le_mul_of_nonneg_right hKu hxpos.le
      have hK₂_sub : K₂ ⊆ Metric.closedBall 0 ε' := by
        have hS₂_sub : closure (K_op2 '' Metric.closedBall 0 1) ⊆
            Metric.closedBall 0 (‖T‖ + 1) := by
          refine closure_minimal ?_ Metric.isClosed_closedBall
          rintro _ ⟨f, hf, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
          calc ‖K_op2 f‖ ≤ ‖K_op2‖ * ‖f‖ := K_op2.le_opNorm f
            _ ≤ ‖K_op2‖ * 1 := mul_le_mul_of_nonneg_left hf (norm_nonneg _)
            _ ≤ ‖T‖ + 1 := by
              rw [mul_one, ContinuousLinearMap.norm_precomp]
              exact le_add_of_nonneg_right zero_le_one
        rintro _ ⟨ψ, hψ, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hψ' : ‖ψ‖ ≤ ‖T‖ + 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hS₂_sub hψ
        calc ‖r • ψ‖ = r * ‖ψ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
          _ ≤ r * (‖T‖ + 1) := mul_le_mul_of_nonneg_left hψ' hr_pos.le
          _ = ε' := div_mul_cancel₀ _ (by linarith [norm_nonneg T])
      have hK_sub : K ⊆ Metric.closedBall 0 (max δ ε') :=
        Set.union_subset (hK₁_sub.trans (Metric.closedBall_subset_closedBall (le_max_left δ ε')))
          (hK₂_sub.trans (Metric.closedBall_subset_closedBall (le_max_right δ ε')))
      have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_compact
      have : TopologicalSpace.SeparableSpace ↥K :=
        hK_compact.totallyBounded.isSeparable.separableSpace
      have : SecondCountableTopology ↥K := UniformSpace.secondCountable_of_separable ↥K
      have : SecondCountableTopology C(↥K, ℝ) := UniformSpace.secondCountable_of_separable C(↥K, ℝ)
      have : CompleteSpace C(↥K, ℝ) :=
        IsometryEquiv.completeSpace (ContinuousMap.isometryEquivBoundedOfCompact (↥K) ℝ)
      let Φ_lin : X →ₗ[ℝ] C(↥K, ℝ) :=
        { toFun := fun x ↦
            { toFun := fun k ↦ k.val x
              continuous_toFun :=
                (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp continuous_subtypeVal }
          map_add' := fun x y ↦ by ext k; exact map_add k.val x y
          map_smul' := fun c x ↦ by ext k; exact map_smul k.val c x }
      let Φ : X →L[ℝ] C(↥K, ℝ) :=
        Φ_lin.mkContinuous (max δ ε') fun x ↦
          (ContinuousMap.norm_le _
            (mul_nonneg (le_max_of_le_right hε'.le) (norm_nonneg x))).mpr fun k ↦ by
            have hk : ‖k.val‖ ≤ max δ ε' := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub k.property
            exact (k.val.le_opNorm x).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg x))
      have hΦ_norm : ‖Φ‖ ≤ max δ ε' :=
        LinearMap.mkContinuous_norm_le _ (le_max_of_le_right hε'.le) _
      let V : Submodule ℝ C(↥K, ℝ) := (LinearMap.range Φ.toLinearMap).topologicalClosure
      have : IsClosed (V : Set C(↥K, ℝ)) := Submodule.isClosed_topologicalClosure _
      have : CompleteSpace ↥V := IsClosed.completeSpace_coe
      have : TopologicalSpace.SeparableSpace ↥V := inferInstance
      let Φ_V : X →L[ℝ] ↥V :=
        Φ.codRestrict V fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩
      have hΦ_V_dense : DenseRange Φ_V.toLinearMap := by
        rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
        rintro ⟨v, hv⟩
        rw [Metric.mem_closure_iff]
        intro η hη
        change v ∈ (LinearMap.range Φ.toLinearMap).topologicalClosure at hv
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv
        obtain ⟨w, ⟨x, rfl⟩, hvw⟩ := Metric.mem_closure_iff.mp hv η hη
        exact ⟨Φ_V x, Set.mem_range_self x, hvw⟩
      have hT_bound : ∀ x : X, ‖T x‖ ≤ ((‖T‖ + 1) / ε') * ‖Φ_V x‖ := fun x ↦ by
        obtain ⟨f, hf_norm, hf_eval⟩ := exists_dual_vector'' ℝ (T x)
        have hfk : r • K_op2 f ∈ K :=
          Or.inr ⟨K_op2 f, subset_closure ⟨f, mem_closedBall_zero_iff.mpr hf_norm, rfl⟩, rfl⟩
        have hval : (Φ x) ⟨r • K_op2 f, hfk⟩ = r * ‖T x‖ := by
          change (r • (f.comp T)) x = r * ‖T x‖; simp [hf_eval]
        have hle : r * ‖T x‖ ≤ ‖Φ_V x‖ := by
          calc r * ‖T x‖ = ‖(Φ x) ⟨r • K_op2 f, hfk⟩‖ := by
                rw [hval, Real.norm_of_nonneg (mul_nonneg hr_pos.le (norm_nonneg _))]
            _ ≤ ‖Φ x‖ := ContinuousMap.norm_coe_le_norm (Φ x) ⟨r • K_op2 f, hfk⟩
            _ = ‖Φ_V x‖ := rfl
        have hr_inv : r⁻¹ = (‖T‖ + 1) / ε' := by simp [r]
        exact ((le_div_iff₀' hr_pos).mpr hle).trans_eq (by rw [div_eq_mul_inv, hr_inv]; ring)
      let T_hat : ↥V →L[ℝ] Y := T.toLinearMap.extendOfNorm Φ_V.toLinearMap
      have hT_hat_eq (x : X) : T_hat (Φ_V x) = T x :=
        LinearMap.extendOfNorm_eq hΦ_V_dense ⟨(‖T‖ + 1) / ε', hT_bound⟩ x
      have hqT_norm : ‖Z.mkQL.comp T_hat‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        refine hΦ_V_dense.induction_on v
          (isClosed_le (Z.mkQL.comp T_hat).continuous.norm
            (continuous_const.mul continuous_norm)) fun x ↦ ?_
        change ‖Z.mkQL (T_hat (Φ_V x))‖ ≤ 1 * ‖Φ_V x‖
        rw [hT_hat_eq x, Z.norm_mkQL_apply, one_mul]
        obtain ⟨f, hfZ, hf1, hfy⟩ := Z.exists_dual_eq_infDist (T x)
        have hPf : hZ.lProjection f = f := hZ.lProjection_eq_self (mem_orthogonalBilin.mpr hfZ)
        have hfk : K_op1 f ∈ K := Or.inl (subset_closure ⟨f, mem_closedBall_zero_iff.mpr hf1, rfl⟩)
        have hval : (Φ x) ⟨K_op1 f, hfk⟩ = Metric.infDist (T x) (Z : Set Y) := by
          change (hZ.lProjection f) (T x) = Metric.infDist (T x) (Z : Set Y); simp [hPf, hfy]
        calc Metric.infDist (T x) (Z : Set Y)
            = ‖(Φ x) ⟨K_op1 f, hfk⟩‖ := by rw [hval, Real.norm_of_nonneg Metric.infDist_nonneg]
          _ ≤ ‖Φ x‖ := ContinuousMap.norm_coe_le_norm (Φ x) ⟨K_op1 f, hfk⟩
          _ = ‖Φ_V x‖ := rfl
      let η : ℝ := ε' / (max δ ε' + 1)
      have hη_pos : 0 < η := div_pos hε' (by positivity)
      obtain ⟨L_lift, hL_lift_comp, hL_lift_norm⟩ :=
        hZ.exists_linearLifting_norm_le hL1 (Z.mkQL.comp T_hat) hη_pos
      let A : X →L[ℝ] Y := (T_hat - L_lift).comp Φ_V
      have hA_mem : A ∈ S := fun x ↦ by
        have hqL : Z.mkQ (L_lift (Φ_V x)) = Z.mkQ (T_hat (Φ_V x)) :=
          congrArg (fun f : ↥V →ₗ[ℝ] Y ⧸ Z ↦ f (Φ_V x)) hL_lift_comp
        have hq0 : Z.mkQ (A x) = 0 := by
          change Z.mkQ (T_hat (Φ_V x) - L_lift (Φ_V x)) = 0; rw [map_sub, hqL, sub_self]
        exact (Submodule.Quotient.mk_eq_zero Z).mp hq0
      have hTA : T - A = L_lift.comp Φ_V := by
        ext x; change T x - (T_hat (Φ_V x) - L_lift (Φ_V x)) = L_lift (Φ_V x)
        rw [hT_hat_eq x, sub_sub_cancel]
      have hΦ_V_norm : ‖Φ_V‖ ≤ max δ ε' :=
        ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_right hε'.le) fun x ↦
          (Φ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hΦ_norm (norm_nonneg x))
      have hL_le : ‖L_lift‖ ≤ 1 + η :=
        hL_lift_norm.trans (mul_le_of_le_one_right (by positivity) hqT_norm)
      have hη_mul : η * max δ ε' ≤ ε' := by
        dsimp only [η]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [le_max_right δ ε']
      calc Metric.infDist T S
          ≤ dist T A := Metric.infDist_le_dist_of_mem hA_mem
        _ = ‖L_lift.comp Φ_V‖ := by rw [dist_eq_norm, hTA]
        _ ≤ ‖L_lift‖ * ‖Φ_V‖ := L_lift.opNorm_comp_le Φ_V
        _ ≤ (1 + η) * max δ ε' :=
          mul_le_mul hL_le hΦ_V_norm (norm_nonneg _) (by positivity)
        _ = max δ ε' + η * max δ ε' := by ring
        _ ≤ max δ ε' + ε' := add_le_add le_rfl hη_mul
        _ ≤ (δ + ε') + ε' := add_le_add (max_le (le_add_of_nonneg_right hε'.le)
            (le_add_of_nonneg_left hδ_nonneg)) le_rfl
        _ = δ + ε := by dsimp only [ε']; ring
    · refine (Metric.le_infDist ⟨0, fun _ ↦ Z.zero_mem⟩).mpr fun A hA ↦ ciSup_le fun x ↦ ?_
      calc Metric.infDist (T x.val) (Z : Set Y)
          ≤ dist (T x.val) (A x.val) := Metric.infDist_le_dist_of_mem (hA x.val)
        _ = ‖(T - A) x.val‖ := dist_eq_norm _ _
        _ ≤ ‖T - A‖ * ‖x.val‖ := (T - A).le_opNorm x.val
        _ = dist T A := by rw [mem_sphere_zero_iff_norm.mp x.property, mul_one, dist_eq_norm]

end AndoLifting

section BaseCaseAndSharpness

/-- **Unconditional base case (under standard Lean axioms)**: if `Z : Submodule 𝕜 Y` is an
$M$-summand of a normed space `Y` over `𝕜` (`RCLike 𝕜`), then for **every** seminormed space
`V` (without separability, completeness, or `IsL1Predual` hypotheses), every bounded linear
operator `L : V →L[𝕜] Y ⧸ Z` admits a norm-preserving linear lifting `L_lift : V →L[𝕜] Y`. -/
theorem IsMSummand.exists_linearLifting {𝕜 : Type*} {V : Type v} {Y : Type u} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {Z : Submodule 𝕜 Y} (hZ : Z.IsMSummand) (L : V →L[𝕜] Y ⧸ Z) :
    ∃ L_lift : V →L[𝕜] Y,
      (Submodule.mkQ Z).comp L_lift.toLinearMap = L.toLinearMap ∧ ‖L_lift‖ = ‖L‖ := by
  obtain ⟨P, hP, hPr⟩ := Submodule.isMSummand_iff.mp hZ
  have hker : Z ≤ (1 - P).ker := fun z hz ↦ by
    obtain ⟨y, rfl⟩ := hPr ▸ hz
    exact DFunLike.congr_fun hP.proj.one_sub_mul_self y
  let S : (Y ⧸ Z) →L[𝕜] Y := Z.liftQL (1 - P) hker
  have hS_norm : ‖S‖ ≤ 1 := by
    rw [Z.norm_liftQL]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]; exact hP.norm_one_sub_smul_le y
  have hmk_S : ∀ q : Y ⧸ Z, Z.mkQL (S q) = q := fun q ↦ by
    obtain ⟨y, rfl⟩ := Z.mkQ_surjective q
    have hPy : P y ∈ Z := hPr ▸ ⟨y, rfl⟩
    change Z.mkQL ((1 - P) y) = Z.mkQL y
    rw [show (1 - P) y = y - P y from rfl, map_sub,
      show Z.mkQL (P y) = 0 from (Submodule.Quotient.mk_eq_zero Z).mpr hPy, sub_zero]
  let L_lift : V →L[𝕜] Y := S.comp L
  refine ⟨L_lift, ?_, le_antisymm ?_ ?_⟩
  · ext v; exact hmk_S (L v)
  · exact (S.opNorm_comp_le L).trans (mul_le_of_le_one_left (norm_nonneg L) hS_norm)
  · have hcomp : Z.mkQL.comp L_lift = L := ContinuousLinearMap.ext fun v ↦ hmk_S (L v)
    simpa only [hcomp] using Z.norm_mkQL_comp_le L_lift

end BaseCaseAndSharpness

end Submodule

namespace NormedSpace

/-- **Sharpness witness (under standard Lean axioms)**: on `Y = PiLp 1 (fun _ : Fin 3 ↦ ℝ)` and
the diagonal line `Z = ℝ ∙ WithLp.toLp 1 ![(1 : ℝ), 1, 1]`, the quotient `Y ⧸ Z` is separable,
`Y` is complete, and `Z` is an $L_1$-predual (`Z ≃ₗᵢ[ℝ] ℝ`), yet `Z` is **not** an $M$-ideal in
`Y` and `ContinuousLinearMap.id ℝ (Y ⧸ Z)` admits no norm-preserving linear lifting into `Y`. -/
theorem piLpOne_diag_not_exists_norm_eq_lifting :
    let Y := PiLp 1 (fun _ : Fin 3 ↦ ℝ)
    let Z : Submodule ℝ Y := ℝ ∙ WithLp.toLp 1 ![(1 : ℝ), 1, 1]
    TopologicalSpace.SeparableSpace (Y ⧸ Z) ∧
      CompleteSpace Y ∧
      PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z ∧
      ¬ Z.IsMIdeal ∧
      ¬ ∃ L_lift : (Y ⧸ Z) →L[ℝ] Y,
        (Submodule.mkQ Z).comp L_lift.toLinearMap = LinearMap.id ∧
          ‖L_lift‖ = ‖ContinuousLinearMap.id ℝ (Y ⧸ Z)‖ := by
  dsimp only
  let d : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![(1 : ℝ), 1, 1]
  let Z : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := ℝ ∙ d
  have hd_coord (i : Fin 3) : d.ofLp i = 1 := by fin_cases i <;> rfl
  have hd_norm : ‖d‖ = 3 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; simp [hd_coord]; norm_num
  have hQ_sep : TopologicalSpace.SeparableSpace (PiLp 1 (fun _ : Fin 3 ↦ ℝ) ⧸ Z) :=
    Z.mkQ_surjective.denseRange.separableSpace Z.mkQL.continuous
  have hZ_L1 : PaperLib.Analysis.Normed.L1Predual.IsL1Predual Z := by
    let e : ℝ ≃ₗᵢ[ℝ] Z :=
      { toFun := fun t ↦ ⟨(t / 3) • d, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
        invFun := fun z ↦ 3 * Classical.choose (Submodule.mem_span_singleton.mp z.property)
        map_add' := fun s t ↦ Subtype.ext <|
          show ((s + t) / 3) • d = (s / 3) • d + (t / 3) • d by rw [add_div, add_smul]
        map_smul' := fun c t ↦ Subtype.ext <|
          show ((c * t) / 3) • d = c • ((t / 3) • d) by rw [mul_div_assoc, mul_smul]
        left_inv := fun t ↦ by
          have hc := Classical.choose_spec (Submodule.mem_span_singleton.mp
            (Submodule.smul_mem Z (t / 3) (Submodule.mem_span_singleton_self d)))
          have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ v.ofLp 0) hc
          simp only [PiLp.smul_apply, smul_eq_mul, hd_coord, mul_one] at h0
          change 3 * _ = t; rw [h0]; ring
        right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
          have hc := Classical.choose_spec (Submodule.mem_span_singleton.mp hz)
          change ((3 * Classical.choose (Submodule.mem_span_singleton.mp hz)) / 3) • d = z
          rw [mul_div_cancel_left₀ _ (by norm_num), hc]
        norm_map' := fun t ↦ by
          change ‖(t / 3) • d‖ = ‖t‖
          rw [norm_smul, hd_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring }
    exact PaperLib.Analysis.Normed.L1Predual.IsL1Predual.of_linearIsometryEquiv e
      PaperLib.Analysis.Normed.L1Predual.real_isL1Predual
  let e : Fin 3 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) := fun i ↦ PiLp.single 1 i (1 : ℝ)
  have hd_sum : d = e 0 + e 1 + e 2 := PiLp.ext fun i ↦ by
    fin_cases i <;> simp [e, hd_coord]
  have hdecomp (y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
      y = y.ofLp 0 • e 0 + y.ofLp 1 • e 1 + y.ofLp 2 • e 2 :=
    PiLp.ext fun i ↦ by fin_cases i <;> simp [e]
  have he_norm (i : Fin 3) : ‖e i‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; fin_cases i <;> simp [e]
  have hnot_MIdeal : ¬ Z.IsMIdeal := by
    intro hMI
    obtain ⟨P, hPL, hPr⟩ := Submodule.isLSummand_iff.mp (Submodule.isMIdeal_iff.mp hMI).2
    let φ : Fin 3 → StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
      fun i ↦ PiLp.proj 1 (fun _ : Fin 3 ↦ ℝ) i
    have hnorm_dual (g : StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
        ‖g‖ = max |g (e 0)| (max |g (e 1)| |g (e 2)|) := by
      have heval (y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
          g y = y.ofLp 0 * g (e 0) + y.ofLp 1 * g (e 1) + y.ofLp 2 * g (e 2) := by
        conv_lhs => rw [hdecomp y]
        simp [smul_eq_mul]
      refine le_antisymm ?_ ?_
      · refine g.opNorm_le_bound (by positivity) fun y ↦ ?_
        rw [heval y, PiLp.norm_eq_of_L1, Fin.sum_univ_three, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        set M := max |g (e 0)| (max |g (e 1)| |g (e 2)|)
        have hM0 : |g (e 0)| ≤ M := le_max_left _ _
        have hM1 : |g (e 1)| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        have hM2 : |g (e 2)| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        calc |y.ofLp 0 * g (e 0) + y.ofLp 1 * g (e 1) + y.ofLp 2 * g (e 2)|
            ≤ |y.ofLp 0 * g (e 0) + y.ofLp 1 * g (e 1)| + |y.ofLp 2 * g (e 2)| := abs_add_le _ _
          _ ≤ |y.ofLp 0 * g (e 0)| + |y.ofLp 1 * g (e 1)| + |y.ofLp 2 * g (e 2)| := by
            linarith [abs_add_le (y.ofLp 0 * g (e 0)) (y.ofLp 1 * g (e 1))]
          _ = |y.ofLp 0| * |g (e 0)| + |y.ofLp 1| * |g (e 1)| + |y.ofLp 2| * |g (e 2)| := by
            simp only [abs_mul]
          _ ≤ |y.ofLp 0| * M + |y.ofLp 1| * M + |y.ofLp 2| * M := by gcongr
          _ = M * (|y.ofLp 0| + |y.ofLp 1| + |y.ofLp 2|) := by ring
      · exact max_le (by simpa [he_norm 0, Real.norm_eq_abs] using g.le_opNorm (e 0))
          (max_le (by simpa [he_norm 1, Real.norm_eq_abs] using g.le_opNorm (e 1))
            (by simpa [he_norm 2, Real.norm_eq_abs] using g.le_opNorm (e 2)))
    have hP_range_mem (f : StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) : P f d = 0 := by
      have hmem : P f ∈ Z.orthogonalBilin (topDualPairing ℝ _).flip := hPr ▸ ⟨f, rfl⟩
      exact (Submodule.mem_orthogonalBilin.mp hmem) d (Submodule.mem_span_singleton_self d)
    have hfix_ann {f : StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} (hf : f d = 0) : P f = f := by
      have hmem : f ∈ Z.orthogonalBilin (topDualPairing ℝ _).flip := by
        rw [Submodule.mem_orthogonalBilin]; rintro _ hz
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        change f (c • d) = 0; rw [map_smul, hf, smul_zero]
      exact (LinearMap.IsIdempotentElem.mem_range_iff
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap hPL.proj)).mp
        (hPr.symm ▸ hmem)
    let g : StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := (1 - P) (φ 0)
    have hg_eq (i : Fin 3) : (1 - P) (φ i) = g := by
      have h0i : (φ 0 - φ i) d = 0 := by
        change (φ 0) d - (φ i) d = 0; simp [φ, PiLp.proj_apply, hd_coord]
      have hP0i := hfix_ann h0i; rw [map_sub] at hP0i
      have heq : (1 - P) (φ 0) - (1 - P) (φ i) = 0 := by
        change (φ 0 - P (φ 0)) - (φ i - P (φ i)) = 0
        calc (φ 0 - P (φ 0)) - (φ i - P (φ i))
            = (φ 0 - φ i) - (P (φ 0) - P (φ i)) := by abel
          _ = (φ 0 - φ i) - (φ 0 - φ i) := by rw [hP0i]
          _ = 0 := sub_self _
      exact (sub_eq_zero.mp heq).symm
    have hg_sum : g (e 0) + g (e 1) + g (e 2) = 1 := by
      have hgd : g d = 1 := by
        change (φ 0) d - P (φ 0) d = 1; rw [hP_range_mem (φ 0), sub_zero]; exact hd_coord 0
      rw [← hgd, hd_sum, map_add, map_add]
    have hg_norm_le : ‖g‖ ≤ 1 / 3 := by
      have hsum_all : ‖φ 0 + φ 1 + φ 2‖ = 1 := by
        rw [hnorm_dual]; simp [φ, e, PiLp.proj_apply]
      have h1P_all : (1 - P) (φ 0 + φ 1 + φ 2) = (3 : ℝ) • g := by
        rw [map_add, map_add, hg_eq 0, hg_eq 1, hg_eq 2]; module
      have hle := hPL.norm_one_sub_smul_le (φ 0 + φ 1 + φ 2)
      change ‖(1 - P) (φ 0 + φ 1 + φ 2)‖ ≤ ‖φ 0 + φ 1 + φ 2‖ at hle
      rw [h1P_all, norm_smul, Real.norm_of_nonneg (by norm_num), hsum_all] at hle; linarith
    have hg_le (i : Fin 3) : |g (e i)| ≤ 1 / 3 := by
      have hi : |g (e i)| ≤ ‖g‖ := by
        rw [hnorm_dual]; fin_cases i
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      exact hi.trans hg_norm_le
    have hg_e2 : g (e 2) = 1 / 3 := by
      linarith [(abs_le.mp (hg_le 0)).2, (abs_le.mp (hg_le 1)).2, (abs_le.mp (hg_le 2)).2]
    have hL01 := hPL.Lnorm (φ 0 + φ 1)
    change ‖φ 0 + φ 1‖ = ‖P (φ 0 + φ 1)‖ + ‖(1 - P) (φ 0 + φ 1)‖ at hL01
    have hnorm01 : ‖φ 0 + φ 1‖ = 1 := by rw [hnorm_dual]; simp [φ, e, PiLp.proj_apply]
    have h1P01 : (1 - P) (φ 0 + φ 1) = (2 : ℝ) • g := by rw [map_add, hg_eq 0, hg_eq 1, two_smul]
    have hP01 : P (φ 0 + φ 1) = (φ 0 + φ 1) - (2 : ℝ) • g := by
      rw [← h1P01]; change P (φ 0 + φ 1) = (φ 0 + φ 1) - ((φ 0 + φ 1) - P (φ 0 + φ 1))
      rw [sub_sub_cancel]
    have hP01_ge : 2 / 3 ≤ ‖P (φ 0 + φ 1)‖ := by
      rw [hP01, hnorm_dual]; refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      simp [φ, e, PiLp.proj_apply, hg_e2]; norm_num
    have h1P01_ge : 2 / 3 ≤ ‖(1 - P) (φ 0 + φ 1)‖ := by
      rw [h1P01, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have : 1 / 3 ≤ ‖g‖ := by
        calc (1 / 3 : ℝ) = |g (e 2)| := by rw [hg_e2, abs_of_pos (by norm_num)]
          _ ≤ ‖g‖ := by rw [hnorm_dual]; exact (le_max_right _ _).trans (le_max_right _ _)
      linarith
    linarith
  have hnot_lift : ¬ ∃ L_lift : (PiLp 1 (fun _ : Fin 3 ↦ ℝ) ⧸ Z) →L[ℝ]
        PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      (Submodule.mkQ Z).comp L_lift.toLinearMap = LinearMap.id ∧
        ‖L_lift‖ = ‖ContinuousLinearMap.id ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ) ⧸ Z)‖ := by
    rintro ⟨L_lift, hL_comp, hL_norm⟩
    have hid_le : ‖ContinuousLinearMap.id ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ) ⧸ Z)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    let R : PiLp 1 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 3 ↦ ℝ) := L_lift.comp Z.mkQL
    have hR_norm : ‖R‖ ≤ 1 := (L_lift.opNorm_comp_le Z.mkQL).trans <| by
      rw [hL_norm]; exact (mul_le_mul hid_le Z.norm_mkQL_le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have hRd : R d = 0 := by
      have hdq : Z.mkQL d = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr
        (Submodule.mem_span_singleton_self d)
      change L_lift (Z.mkQL d) = 0; rw [hdq, map_zero]
    have hR_fix (i : Fin 3) : R (e i) = e i := by
      have hsub : e i - R (e i) ∈ Z := by
        rw [← Submodule.Quotient.mk_eq_zero Z]
        have hq : Z.mkQ (L_lift (Z.mkQ (e i))) = Z.mkQ (e i) :=
          congrArg (fun f : (_ ⧸ Z) →ₗ[ℝ] _ ⧸ Z ↦ f (Z.mkQ (e i))) hL_comp
        change Z.mkQ (e i - R (e i)) = 0; rw [map_sub]; exact sub_eq_zero.mpr hq.symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
      have hRe : R (e i) = e i - c • d := by
        have := congrArg (fun u ↦ e i - u) hc
        simpa [sub_sub_cancel] using this.symm
      have hRe_le : ‖R (e i)‖ ≤ 1 := by
        simpa [he_norm i] using (R.le_opNorm (e i)).trans
          (mul_le_of_le_one_left (norm_nonneg (e i)) hR_norm)
      have hnorm_sum : ‖e i - c • d‖ = |1 - c| + 2 * |c| := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
        fin_cases i <;> simp [e, hd_coord, Real.norm_eq_abs] <;> ring
      rw [hRe, hnorm_sum] at hRe_le
      have h1 : (1 : ℝ) - |c| ≤ |1 - c| := by
        simpa using abs_sub_abs_le_abs_sub (1 : ℝ) c
      have hc0 : c = 0 := abs_eq_zero.mp (by linarith [abs_nonneg c])
      rw [hRe, hc0, zero_smul, sub_zero]
    have hRd_eq : R d = d := by rw [hd_sum, map_add, map_add, hR_fix 0, hR_fix 1, hR_fix 2]
    have hcontra := congrArg (fun v : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ v.ofLp 0) (hRd.symm.trans hRd_eq)
    simp only [PiLp.zero_apply, hd_coord] at hcontra
    norm_num at hcontra
  exact ⟨hQ_sep, inferInstance, hZ_L1, hnot_MIdeal, hnot_lift⟩

end NormedSpace
