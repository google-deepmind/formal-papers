/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.NormalIntersection

/-!
# Partial Limiting and Horizon Subdifferentiation

Partial limiting and horizon subdifferentiation rules on product finite-dimensional real inner
product spaces `WithLp 2 (H₁ × H₂)`, extending
`PaperLib.Optimization.VariationalAnalysis.NormalIntersection`:

1. **Partial subdifferentiation**: for `F : WithLp 2 (H₁ × H₂) → EReal` locally lower
   semicontinuous at `(xBar, yBar)` under the partial horizon qualification
   `WithLp.toLp 2 (0, η) ∈ innerHorizonSubdiff F (WithLp.toLp 2 (xBar, yBar)) → η = 0`, both the
   limiting and horizon subdifferentials of `x ↦ F (WithLp.toLp 2 (x, yBar))` at `xBar` embed
   into the projections of `innerLimitingSubdiff F` and `innerHorizonSubdiff F`.
2. **Non-vacuity witness**: explicit Lipschitz Euclidean norm witness on
   `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)`.

## Main declarations

- `VariationalAnalysis.innerLimitingSubdiff_partial_subset`,
  `VariationalAnalysis.innerHorizonSubdiff_partial_subset`.
- `VariationalAnalysis.exists_nontrivial_innerLimitingSubdiff_partial`.

## References

* Le Ngoc Kien, Nguyen Van Tuyen, Tran Van Nghi, *Directional Subdifferentials at Infinity and
  Its Applications*, arXiv:2510.09179 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Partial Subdifferentials -/

section PartialSubdiff

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

omit [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂] in
private lemma partial_cone_yBar_char {xBar : H₁} {yBar : H₂} {r : ℝ}
    (v : WithLp 2 (WithLp 2 (H₁ × H₂) × ℝ))
    (hv : v ∈ innerLimitingNormalCone
      {p : WithLp 2 (WithLp 2 (H₁ × H₂) × ℝ) | p.ofLp.1.ofLp.2 = yBar}
      (WithLp.toLp 2 (WithLp.toLp 2 (xBar, yBar), r))) :
    v.ofLp.1.ofLp.1 = 0 ∧ v.ofLp.2 = 0 := by
  let Z := WithLp 2 (WithLp 2 (H₁ × H₂) × ℝ)
  let W := WithLp 2 (H₁ × WithLp 2 (H₂ × ℝ))
  let e : Z ≃L[ℝ] W :=
    { toFun := fun p ↦
        WithLp.toLp 2 (p.ofLp.1.ofLp.1, WithLp.toLp 2 (p.ofLp.1.ofLp.2, p.ofLp.2))
      invFun := fun q ↦
        WithLp.toLp 2 (WithLp.toLp 2 (q.ofLp.1, q.ofLp.2.ofLp.1), q.ofLp.2.ofLp.2)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hpre : {p : Z | p.ofLp.1.ofLp.2 = yBar} =
      e ⁻¹' (WithLp.ofLp ⁻¹' ((Set.univ : Set H₁) ×ˢ
        (WithLp.ofLp ⁻¹' (({yBar} : Set H₂) ×ˢ (Set.univ : Set ℝ))))) := by
    ext p; simp [e]
  have hlin : (innerSL ℝ v).comp (e.symm : W →L[ℝ] Z) =
      innerSL ℝ (WithLp.toLp 2 (v.ofLp.1.ofLp.1, WithLp.toLp 2 (v.ofLp.1.ofLp.2, v.ofLp.2))) := by
    ext q
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
    change ⟪v, WithLp.toLp 2 (WithLp.toLp 2 (q.ofLp.1, q.ofLp.2.ofLp.1), q.ofLp.2.ofLp.2)⟫_ℝ =
      ⟪WithLp.toLp 2 (v.ofLp.1.ofLp.1, WithLp.toLp 2 (v.ofLp.1.ofLp.2, v.ofLp.2)), q⟫_ℝ
    simp only [WithLp.prod_inner_apply]
    dsimp
    ring
  rw [hpre, mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_preimage_iff e, hlin,
    ← mem_innerLimitingNormalCone_iff] at hv
  change _ ∈ innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' ((Set.univ : Set H₁) ×ˢ
        (WithLp.ofLp ⁻¹' (({yBar} : Set H₂) ×ˢ (Set.univ : Set ℝ)))))
      (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, r))) at hv
  rw [mem_innerLimitingNormalCone_prodLp_iff, innerLimitingNormalCone_univ,
    mem_innerLimitingNormalCone_prodLp_iff, innerLimitingNormalCone_univ,
    mem_singleton_iff, mem_singleton_iff] at hv
  exact ⟨hv.1, hv.2.2⟩

private lemma partial_epi_inter_subset {F : WithLp 2 (H₁ × H₂) → EReal} {xBar : H₁} {yBar : H₂}
    {r : ℝ} (hF : IsLocallyLowerSemicontinuousAt F (WithLp.toLp 2 (xBar, yBar)))
    (hr : F (WithLp.toLp 2 (xBar, yBar)) = (r : EReal))
    (hqual : ∀ η : H₂,
      WithLp.toLp 2 (0, η) ∈ innerHorizonSubdiff F (WithLp.toLp 2 (xBar, yBar)) → η = 0) :
    innerLimitingNormalCone
        ((WithLp.ofLp ⁻¹' epigraph F : Set (WithLp 2 (WithLp 2 (H₁ × H₂) × ℝ))) ∩
          {p : WithLp 2 (WithLp 2 (H₁ × H₂) × ℝ) | p.ofLp.1.ofLp.2 = yBar})
        (WithLp.toLp 2 (WithLp.toLp 2 (xBar, yBar), r)) ⊆
      innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph F)
        (WithLp.toLp 2 (WithLp.toLp 2 (xBar, yBar), r)) +
      innerLimitingNormalCone
        {p : WithLp 2 (WithLp 2 (H₁ × H₂) × ℝ) | p.ofLp.1.ofLp.2 = yBar}
        (WithLp.toLp 2 (WithLp.toLp 2 (xBar, yBar), r)) := by
  let Z := WithLp 2 (WithLp 2 (H₁ × H₂) × ℝ)
  let pBar : Z := WithLp.toLp 2 (WithLp.toLp 2 (xBar, yBar), r)
  let Ω₁ : Set Z := WithLp.ofLp ⁻¹' epigraph F
  let Ω₂ : Set Z := {p : Z | p.ofLp.1.ofLp.2 = yBar}
  have hcl₁ : ∃ ρ > (0 : ℝ), IsClosed (Ω₁ ∩ Metric.closedBall pBar ρ) := by
    obtain ⟨_, _, ε₀, hε₀, hcl⟩ := isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hF
    have hr' : (F (WithLp.toLp 2 (xBar, yBar))).toReal = r := by rw [hr, EReal.toReal_coe]
    rw [hr'] at hcl
    refine ⟨ε₀, hε₀, ?_⟩
    have hcb : Ω₁ ∩ Metric.closedBall pBar ε₀ =
        (WithLp.ofLp ⁻¹' (epigraph F ∩ (Metric.closedBall (WithLp.toLp 2 (xBar, yBar)) ε₀ ×ˢ
          Metric.closedBall r ε₀))) ∩ Metric.closedBall pBar ε₀ := by
      ext p
      simp only [Ω₁, mem_inter_iff, mem_preimage, mem_epigraph_iff, mem_prod,
        Metric.mem_closedBall, dist_eq_norm]
      refine ⟨fun ⟨hp1, hp2⟩ ↦ ⟨⟨hp1, ?_, ?_⟩, hp2⟩, fun ⟨⟨hp1, _⟩, hp2⟩ ↦ ⟨hp1, hp2⟩⟩
      · have hfst : ‖p.ofLp.1 - WithLp.toLp 2 (xBar, yBar)‖ ≤ ‖p - pBar‖ := by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          conv_rhs => rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖p.ofLp.1 - WithLp.toLp 2 (xBar, yBar)‖ ^ 2 ≤
            ‖p.ofLp.1 - WithLp.toLp 2 (xBar, yBar)‖ ^ 2 + ‖p.ofLp.2 - r‖ ^ 2
          linarith [sq_nonneg ‖p.ofLp.2 - r‖]
        exact hfst.trans hp2
      · have hsnd : ‖p.ofLp.2 - r‖ ≤ ‖p - pBar‖ := by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          conv_rhs => rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖p.ofLp.2 - r‖ ^ 2 ≤
            ‖p.ofLp.1 - WithLp.toLp 2 (xBar, yBar)‖ ^ 2 + ‖p.ofLp.2 - r‖ ^ 2
          linarith [sq_nonneg ‖p.ofLp.1 - WithLp.toLp 2 (xBar, yBar)‖]
        exact hsnd.trans hp2
    rw [hcb]
    exact (hcl.preimage (by fun_prop)).inter Metric.isClosed_closedBall
  have hcl₂ : IsClosed Ω₂ := isClosed_eq (by fun_prop) continuous_const
  refine innerLimitingNormalCone_inter_subset hcl₁
    ⟨1, zero_lt_one, hcl₂.inter Metric.isClosed_closedBall⟩ ?_
  intro w ⟨hw₁, hw₂⟩
  obtain ⟨hw11, hw2⟩ := partial_cone_yBar_char (-w) hw₂
  have h11 : w.ofLp.1.ofLp.1 = 0 := neg_eq_zero.1 hw11
  have h2 : w.ofLp.2 = 0 := neg_eq_zero.1 hw2
  have hw_hor : WithLp.toLp 2 (0, w.ofLp.1.ofLp.2) ∈
      innerHorizonSubdiff F (WithLp.toLp 2 (xBar, yBar)) := by
    rw [mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph hF,
      hr, EReal.toReal_coe]
    convert hw₁ using 1
    apply (WithLp.equiv 2 (WithLp 2 (H₁ × H₂) × ℝ)).injective
    refine Prod.ext ?_ h2.symm
    apply (WithLp.equiv 2 (H₁ × H₂)).injective
    exact Prod.ext h11.symm rfl
  have h12 : w.ofLp.1.ofLp.2 = 0 := hqual w.ofLp.1.ofLp.2 hw_hor
  rw [mem_singleton_iff]
  apply (WithLp.equiv 2 (WithLp 2 (H₁ × H₂) × ℝ)).injective
  refine Prod.ext ?_ h2
  apply (WithLp.equiv 2 (H₁ × H₂)).injective
  exact Prod.ext h11 h12

private lemma partial_epi_decouple_step {F : WithLp 2 (H₁ × H₂) → EReal} {xBar : H₁} {yBar : H₂}
    {ξ : H₁} {r s : ℝ} (hF : IsLocallyLowerSemicontinuousAt F (WithLp.toLp 2 (xBar, yBar)))
    (hr : F (WithLp.toLp 2 (xBar, yBar)) = (r : EReal))
    (hqual : ∀ η : H₂,
      WithLp.toLp 2 (0, η) ∈ innerHorizonSubdiff F (WithLp.toLp 2 (xBar, yBar)) → η = 0)
    (hξ_epi : WithLp.toLp 2 (ξ, s) ∈
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' epigraph (fun x ↦ F (WithLp.toLp 2 (x, yBar))))
        (WithLp.toLp 2 (xBar, r))) :
    ∃ η : H₂, WithLp.toLp 2 (WithLp.toLp 2 (ξ, η), s) ∈
      innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph F)
        (WithLp.toLp 2 (WithLp.toLp 2 (xBar, yBar), r)) := by
  let Z := WithLp 2 (WithLp 2 (H₁ × H₂) × ℝ)
  let W := WithLp 2 (WithLp 2 (H₁ × ℝ) × H₂)
  let e : Z ≃L[ℝ] W :=
    { toFun := fun p ↦
        WithLp.toLp 2 (WithLp.toLp 2 (p.ofLp.1.ofLp.1, p.ofLp.2), p.ofLp.1.ofLp.2)
      invFun := fun q ↦
        WithLp.toLp 2 (WithLp.toLp 2 (q.ofLp.1.ofLp.1, q.ofLp.2), q.ofLp.1.ofLp.2)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hmem_W : WithLp.toLp 2 (WithLp.toLp 2 (ξ, s), (0 : H₂)) ∈
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' ((WithLp.ofLp ⁻¹' epigraph (fun x ↦ F (WithLp.toLp 2 (x, yBar))) :
          Set (WithLp 2 (H₁ × ℝ))) ×ˢ ({yBar} : Set H₂)))
        (WithLp.toLp 2 (WithLp.toLp 2 (xBar, r), yBar)) := by
    rw [mem_innerLimitingNormalCone_prodLp_iff]
    exact ⟨hξ_epi, by dsimp; rw [innerLimitingNormalCone_singleton_self]; exact mem_univ _⟩
  have hpre : (WithLp.ofLp ⁻¹' epigraph F : Set Z) ∩ {p : Z | p.ofLp.1.ofLp.2 = yBar} =
      e ⁻¹' (WithLp.ofLp ⁻¹' ((WithLp.ofLp ⁻¹' epigraph (fun x ↦ F (WithLp.toLp 2 (x, yBar))) :
        Set (WithLp 2 (H₁ × ℝ))) ×ˢ ({yBar} : Set H₂))) := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_epigraph_iff, mem_ofPred_eq, mem_prod,
      mem_singleton_iff]
    constructor
    · rintro ⟨hpF, hpy⟩
      have hpeq : p.ofLp.1 = WithLp.toLp 2 (p.ofLp.1.ofLp.1, yBar) := by
        apply (WithLp.equiv 2 (H₁ × H₂)).injective
        exact Prod.ext rfl hpy
      refine ⟨?_, by simpa [e] using hpy⟩
      change F (WithLp.toLp 2 (p.ofLp.1.ofLp.1, yBar)) ≤ (p.ofLp.2 : EReal)
      rwa [← hpeq]
    · rintro ⟨hpF, hpy⟩
      have hpy' : p.ofLp.1.ofLp.2 = yBar := by simpa [e] using hpy
      have hpeq : WithLp.toLp 2 (p.ofLp.1.ofLp.1, yBar) = p.ofLp.1 := by
        apply (WithLp.equiv 2 (H₁ × H₂)).injective
        exact Prod.ext rfl hpy'.symm
      refine ⟨?_, hpy'⟩
      rw [← hpeq]
      exact hpF
  have hlin : (innerSL ℝ (WithLp.toLp 2 (WithLp.toLp 2 (ξ, (0 : H₂)), s))).comp
      (e.symm : W →L[ℝ] Z) =
      innerSL ℝ (WithLp.toLp 2 (WithLp.toLp 2 (ξ, s), (0 : H₂))) := by
    ext q
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
    change ⟪WithLp.toLp 2 (WithLp.toLp 2 (ξ, (0 : H₂)), s),
        WithLp.toLp 2 (WithLp.toLp 2 (q.ofLp.1.ofLp.1, q.ofLp.2), q.ofLp.1.ofLp.2)⟫_ℝ =
      ⟪WithLp.toLp 2 (WithLp.toLp 2 (ξ, s), (0 : H₂)), q⟫_ℝ
    simp only [WithLp.prod_inner_apply]
    dsimp
    simp only [inner_zero_left, add_zero]
  have hmem_Z : WithLp.toLp 2 (WithLp.toLp 2 (ξ, (0 : H₂)), s) ∈
      innerLimitingNormalCone
        ((WithLp.ofLp ⁻¹' epigraph F) ∩ {p : Z | p.ofLp.1.ofLp.2 = yBar})
        (WithLp.toLp 2 (WithLp.toLp 2 (xBar, yBar), r)) := by
    rw [hpre, mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_preimage_iff e, hlin,
      ← mem_innerLimitingNormalCone_iff]
    exact hmem_W
  obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ := partial_epi_inter_subset hF hr hqual hmem_Z
  obtain ⟨hw₂_11, hw₂_2⟩ := partial_cone_yBar_char w₂ hw₂
  have hw₁_eq1 : w₁.ofLp.1.ofLp.1 = ξ := by
    have hsum := congrArg (fun p : Z ↦ p.ofLp.1.ofLp.1) hw_eq
    change w₁.ofLp.1.ofLp.1 + w₂.ofLp.1.ofLp.1 = ξ at hsum
    rwa [hw₂_11, add_zero] at hsum
  have hw₁_eq2 : w₁.ofLp.2 = s := by
    have hsum := congrArg (fun p : Z ↦ p.ofLp.2) hw_eq
    change w₁.ofLp.2 + w₂.ofLp.2 = s at hsum
    linarith [hw₂_2]
  refine ⟨w₁.ofLp.1.ofLp.2, ?_⟩
  have hvec : WithLp.toLp 2 (WithLp.toLp 2 (ξ, w₁.ofLp.1.ofLp.2), s) = w₁ := by
    apply (WithLp.equiv 2 (WithLp 2 (H₁ × H₂) × ℝ)).injective
    refine Prod.ext ?_ hw₁_eq2.symm
    apply (WithLp.equiv 2 (H₁ × H₂)).injective
    exact Prod.ext hw₁_eq1.symm rfl
  exact hvec ▸ hw₁

/-- **Partial limiting subdifferential rule** (Rockafellar–Wets Cor. 10.11): if `F` is locally
lower semicontinuous at `(xBar, yBar)` and `(0, η) ∈ innerHorizonSubdiff F (xBar, yBar) → η = 0`,
then every `ξ ∈ innerLimitingSubdiff (x ↦ F (x, yBar)) xBar` extends to
`(ξ, η) ∈ innerLimitingSubdiff F (xBar, yBar)`. -/
theorem innerLimitingSubdiff_partial_subset {F : WithLp 2 (H₁ × H₂) → EReal}
    {xBar : H₁} {yBar : H₂}
    (hF : IsLocallyLowerSemicontinuousAt F (WithLp.toLp 2 (xBar, yBar)))
    (hqual : ∀ η : H₂,
      WithLp.toLp 2 (0, η) ∈ innerHorizonSubdiff F (WithLp.toLp 2 (xBar, yBar)) → η = 0) :
    innerLimitingSubdiff (fun x ↦ F (WithLp.toLp 2 (x, yBar))) xBar ⊆
      {ξ : H₁ | ∃ η : H₂,
        WithLp.toLp 2 (ξ, η) ∈ innerLimitingSubdiff F (WithLp.toLp 2 (xBar, yBar))} := by
  set r : ℝ := (F (WithLp.toLp 2 (xBar, yBar))).toReal
  have hr : F (WithLp.toLp 2 (xBar, yBar)) = (r : EReal) :=
    (EReal.coe_toReal hF.ne_top hF.ne_bot).symm
  have hrx : (fun x ↦ F (WithLp.toLp 2 (x, yBar))) xBar = (r : EReal) := hr
  intro ξ hξ
  have hξ_epi : WithLp.toLp 2 (ξ, (-1 : ℝ)) ∈
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' epigraph (fun x ↦ F (WithLp.toLp 2 (x, yBar))))
        (WithLp.toLp 2 (xBar, r)) :=
    (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
      (f := fun x ↦ F (WithLp.toLp 2 (x, yBar))) hrx).1 hξ
  obtain ⟨η, hη⟩ := partial_epi_decouple_step hF hr hqual hξ_epi
  exact ⟨η, (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph hr).2 hη⟩

/-- **Partial horizon subdifferential rule** (Rockafellar–Wets Cor. 10.11): if `F` is locally
lower semicontinuous at `(xBar, yBar)` and `(0, η) ∈ innerHorizonSubdiff F (xBar, yBar) → η = 0`,
then every `ξ ∈ innerHorizonSubdiff (x ↦ F (x, yBar)) xBar` extends to
`(ξ, η) ∈ innerHorizonSubdiff F (xBar, yBar)`. -/
theorem innerHorizonSubdiff_partial_subset {F : WithLp 2 (H₁ × H₂) → EReal}
    {xBar : H₁} {yBar : H₂}
    (hF : IsLocallyLowerSemicontinuousAt F (WithLp.toLp 2 (xBar, yBar)))
    (hqual : ∀ η : H₂,
      WithLp.toLp 2 (0, η) ∈ innerHorizonSubdiff F (WithLp.toLp 2 (xBar, yBar)) → η = 0) :
    innerHorizonSubdiff (fun x ↦ F (WithLp.toLp 2 (x, yBar))) xBar ⊆
      {ξ : H₁ | ∃ η : H₂,
        WithLp.toLp 2 (ξ, η) ∈ innerHorizonSubdiff F (WithLp.toLp 2 (xBar, yBar))} := by
  set r : ℝ := (F (WithLp.toLp 2 (xBar, yBar))).toReal
  have hr : F (WithLp.toLp 2 (xBar, yBar)) = (r : EReal) :=
    (EReal.coe_toReal hF.ne_top hF.ne_bot).symm
  have hFx : IsLocallyLowerSemicontinuousAt (fun x ↦ F (WithLp.toLp 2 (x, yBar))) xBar := by
    obtain ⟨hbot, htop, ε₀, hε₀, hcl⟩ := hF
    refine ⟨hbot, htop, ε₀, hε₀, fun α hα ↦ ?_⟩
    have heq : {v : H₁ | ‖v - xBar‖ ≤ ε₀ ∧ F (WithLp.toLp 2 (v, yBar)) ≤ (α : EReal)} =
        (fun v : H₁ ↦ WithLp.toLp 2 (v, yBar)) ⁻¹'
          {p : WithLp 2 (H₁ × H₂) |
            ‖p - WithLp.toLp 2 (xBar, yBar)‖ ≤ ε₀ ∧ F p ≤ (α : EReal)} := by
      ext v
      simp only [mem_ofPred_eq, mem_preimage]
      have hnorm : ‖WithLp.toLp 2 (v, yBar) - WithLp.toLp 2 (xBar, yBar)‖ = ‖v - xBar‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          show WithLp.toLp 2 (v, yBar) - WithLp.toLp 2 (xBar, yBar) =
            WithLp.toLp 2 (v - xBar, (0 : H₂)) by
            apply (WithLp.equiv 2 (H₁ × H₂)).injective
            simp,
          WithLp.prod_norm_sq_eq_of_L2]
        simp
      rw [hnorm]
    rw [heq]
    exact (hcl α hα).preimage (by fun_prop)
  intro ξ hξ
  have hξ_epi : WithLp.toLp 2 (ξ, (0 : ℝ)) ∈
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' epigraph (fun x ↦ F (WithLp.toLp 2 (x, yBar))))
        (WithLp.toLp 2 (xBar, r)) := by
    simpa only [r] using
      (mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph hFx).1 hξ
  obtain ⟨η, hη⟩ := partial_epi_decouple_step hF hr hqual hξ_epi
  exact ⟨η, (mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph hF).2
    (by simpa only [r] using hη)⟩

end PartialSubdiff

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Positive `[Nontrivial]` witness for partial subdifferentiation on
`WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)`: for `F p = (‖p‖ : EReal)` at `(0, 0)`, the partial
qualification condition holds, `innerLimitingSubdiff (fun x ↦ F (WithLp.toLp 2 (x, 0))) 0` is
the closed unit ball containing a nonzero subgradient, and every slice subgradient lifts into
`innerLimitingSubdiff F 0`. -/
theorem exists_nontrivial_innerLimitingSubdiff_partial :
    ∃ (F : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) → EReal)
      (xBar : EuclideanSpace ℝ (Fin 2)) (yBar : ℝ),
      IsLocallyLowerSemicontinuousAt F (WithLp.toLp 2 (xBar, yBar)) ∧
      (∀ η : ℝ,
        WithLp.toLp 2 (0, η) ∈ innerHorizonSubdiff F (WithLp.toLp 2 (xBar, yBar)) → η = 0) ∧
      (∃ ξ ≠ 0, ξ ∈ innerLimitingSubdiff (fun x ↦ F (WithLp.toLp 2 (x, yBar))) xBar) ∧
      innerLimitingSubdiff (fun x ↦ F (WithLp.toLp 2 (x, yBar))) xBar ⊆
        {ξ : EuclideanSpace ℝ (Fin 2) | ∃ η : ℝ,
          WithLp.toLp 2 (ξ, η) ∈ innerLimitingSubdiff F (WithLp.toLp 2 (xBar, yBar))} := by
  let F : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) → EReal := fun p ↦ (‖p‖ : EReal)
  have hF_lip : IsLocallyLipschitzAt
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ ‖p‖)
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), 0)) :=
    ⟨1, zero_le_one, Set.univ, univ_mem, fun a _ b _ ↦ by
      simpa [one_mul, Real.dist_eq] using abs_norm_sub_norm_le a b⟩
  have hF_lsc : IsLocallyLowerSemicontinuousAt F
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), 0)) :=
    hF_lip.isLocallyLowerSemicontinuousAt_coe
  have hqual : ∀ η : ℝ,
      WithLp.toLp 2 (0, η) ∈
        innerHorizonSubdiff F (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), 0)) → η = 0 := by
    intro η hη
    dsimp only [F] at hη
    rw [mem_innerHorizonSubdiff_iff,
      horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hF_lip,
      mem_singleton_iff] at hη
    have h0 := congrArg (fun f ↦ f (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))) hη
    simpa [WithLp.prod_inner_apply] using h0
  have hslice_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ F (WithLp.toLp 2 (x, (0 : ℝ)))) =
      fun x ↦ (‖x - 0‖ : EReal) := by
    ext x
    dsimp only [F]
    congr 1
    rw [sub_zero, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp
  refine ⟨F, 0, 0, hF_lsc, hqual, ?_, innerLimitingSubdiff_partial_subset hF_lsc hqual⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  refine ⟨e₀, fun h ↦ by simpa [e₀] using congrArg (· 0) h, ?_⟩
  rw [hslice_eq, innerLimitingSubdiff_norm_sub_self_eq_closedBall, Metric.mem_closedBall,
    dist_zero_right]
  simp [e₀]

end Witnesses

end VariationalAnalysis
