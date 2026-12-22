module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Perturbed Saddle-Point Systems, Primal–Dual Inf–Sup Duality, and Minimum-Angle Stability

This module develops Hilbert-space theory for symmetric perturbed saddle-point systems (following
Boffi–Brezzi–Fortin §4.3) and supporting inf–sup / subspace-angle tools:

1. **Symmetric Closed-Range Invertibility**: for a continuous symmetric bilinear form `g` on a real
   Hilbert space `H`, invertibility is equivalent to trial inf–sup stability
   (`isInvertible_iff_infSup_of_symmetric`), yielding `symmetricEquiv`, inverse-norm bound `η⁻¹`,
   and unique solvability (`existsUnique_of_symmetric_satisfiesInfSupWith`).
2. **Kato–Xu Primal/Dual Inf–Sup Duality**: restricting `b : U →L[ℝ] W →L[ℝ] ℝ` to `b.kerᗮ` and
   `b.flip` to `b.flip.kerᗮ` (`bOnKerOrth`, `bFlipOnKerOrth`), primal and dual inf–sup conditions
   and inf–sup constants coincide (`satisfiesInfSupWith_bOnKerOrth_iff_bFlipOnKerOrth`,
   `infSupConstant_bOnKerOrth_eq_bFlipOnKerOrth`).
3. **Finite-Dimensional Disjoint-Subspace Minimum-Angle Lemma**: for a closed subspace `W` and
   finite-dimensional subspace `Z` of a real Hilbert space with `W ⊓ Z = ⊥`, there exists
   `0 < ξ ≤ 1` such that `ξ * ‖w‖ ≤ ‖w - Z.starProjection w‖` for all `w ∈ W`
   (`exists_norm_sub_starProjection_ge`), with `ξ = 1` when `Z = ⊥`
   (`norm_sub_starProjection_bot`).
4. **Perturbed Saddle-Point Well-Posedness and Sharp Stability**: for `perturbedSaddleForm a b d κ`
   on `WithLp 2 (W × U)`, proves symmetry, sharp componentwise a priori bounds
   (`norm_perturbedSaddle_bounds`), well-posedness via `perturbedSaddleEquiv` and
   `existsUnique_perturbedSaddle`, and uniform large-`κ` stability estimates
   (`norm_perturbedSaddle_largeKappa_bounds`).
5. **Concrete `[Nontrivial]` Witnesses**: positive well-posedness and non-uniqueness witnesses for
   `perturbedSaddleForm` on `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`, plus a concrete minimum-angle
   witness with `0 < ξ < 1`.

## Main declarations

- `ContinuousLinearMap.isAdjointNondegenerate_of_symmetric_satisfiesInfSupWith`,
  `ContinuousLinearMap.isInvertible_iff_infSup_of_symmetric`,
  `ContinuousLinearMap.symmetricEquiv`,
  `ContinuousLinearMap.existsUnique_of_symmetric_satisfiesInfSupWith`,
  `ContinuousLinearMap.norm_symmetricEquiv_symm_le`.
- `ContinuousLinearMap.bOnKerOrth`, `ContinuousLinearMap.bFlipOnKerOrth`,
  `ContinuousLinearMap.satisfiesInfSupWith_bOnKerOrth_iff_bFlipOnKerOrth`,
  `ContinuousLinearMap.infSupConstant_bOnKerOrth_eq_bFlipOnKerOrth`.
- `ContinuousLinearMap.exists_norm_sub_starProjection_ge`,
  `ContinuousLinearMap.norm_sub_starProjection_bot`.
- `ContinuousLinearMap.perturbedSaddleForm`, `ContinuousLinearMap.perturbedSaddleForm_symm`,
  `ContinuousLinearMap.perturbedSaddleQuadConst`,
  `ContinuousLinearMap.norm_perturbedSaddle_bounds`,
  `ContinuousLinearMap.perturbedSaddleForm_satisfiesInfSupWith`,
  `ContinuousLinearMap.perturbedSaddleEquiv`,
  `ContinuousLinearMap.existsUnique_perturbedSaddle`,
  `ContinuousLinearMap.norm_perturbedSaddle_largeKappa_bounds`.
- `ContinuousLinearMap.perturbedSaddleWellPosedWitness`,
  `ContinuousLinearMap.perturbedSaddleNonUniqueWitness`,
  `ContinuousLinearMap.exists_disjoint_subspace_strict_angle_witness`.
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### 1. Symmetric Closed-Range Invertibility -/

section SymmetricInvertible

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A symmetric continuous bilinear form satisfying the trial inf–sup condition is automatically
adjoint-nondegenerate. -/
theorem isAdjointNondegenerate_of_symmetric_satisfiesInfSupWith
    {g : H →L[ℝ] H →L[ℝ] ℝ} (hsym : ∀ x y : H, g x y = g y x) {η : ℝ}
    (hη : g.SatisfiesInfSupWith η) : g.IsAdjointNondegenerate := by
  rw [isAdjointNondegenerate_iff]
  intro y hy
  have hgy : g y = 0 := by ext x; rw [hsym y x, hy x, zero_apply]
  have h0 : η * ‖y‖ ≤ 0 := by simpa [hgy] using hη.mul_norm_le y
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hη.pos) (norm_nonneg y))

section Complete

variable [CompleteSpace H]

/-- **Symmetric Closed-Range Invertibility.** A continuous symmetric bilinear form `g` on a real
Hilbert space `H` induces an invertible operator `H →L[ℝ] StrongDual ℝ H` if and only if it
satisfies the trial inf–sup condition for some `η > 0`. -/
theorem isInvertible_iff_infSup_of_symmetric {g : H →L[ℝ] H →L[ℝ] ℝ}
    (hsym : ∀ x y : H, g x y = g y x) :
    g.IsInvertible ↔ ∃ η : ℝ, g.SatisfiesInfSupWith η := by
  rw [isInvertible_iff_infSup_and_isAdjointNondegenerate]
  exact ⟨fun h ↦ h.1, fun ⟨η, hη⟩ ↦
    ⟨⟨η, hη⟩, isAdjointNondegenerate_of_symmetric_satisfiesInfSupWith hsym hη⟩⟩

/-- Continuous linear isomorphism `H ≃L[ℝ] StrongDual ℝ H` induced by a symmetric inf–sup stable
bilinear form `g`. -/
def symmetricEquiv (g : H →L[ℝ] H →L[ℝ] ℝ) (hsym : ∀ x y : H, g x y = g y x)
    {η : ℝ} (hη : g.SatisfiesInfSupWith η) : H ≃L[ℝ] StrongDual ℝ H :=
  g.necasBabuskaEquiv hη (isAdjointNondegenerate_of_symmetric_satisfiesInfSupWith hsym hη)

/-- Definitional unfolding of `ContinuousLinearMap.symmetricEquiv`. -/
lemma symmetricEquiv_def (g : H →L[ℝ] H →L[ℝ] ℝ) (hsym : ∀ x y : H, g x y = g y x)
    {η : ℝ} (hη : g.SatisfiesInfSupWith η) :
    g.symmetricEquiv hsym hη =
      g.necasBabuskaEquiv hη (isAdjointNondegenerate_of_symmetric_satisfiesInfSupWith hsym hη) := by
  rfl

/-- Forward evaluation of `ContinuousLinearMap.symmetricEquiv` coincides with `g`. -/
@[simp, grind =]
lemma symmetricEquiv_apply (g : H →L[ℝ] H →L[ℝ] ℝ) (hsym : ∀ x y : H, g x y = g y x)
    {η : ℝ} (hη : g.SatisfiesInfSupWith η) (x : H) :
    g.symmetricEquiv hsym hη x = g x := by
  rw [symmetricEquiv_def, necasBabuskaEquiv_apply]

/-- The inverse of `symmetricEquiv` solves the variational equation `g (g⁻¹ ℓ) y = ℓ y`. -/
@[grind =]
lemma apply_symmetricEquiv_symm (g : H →L[ℝ] H →L[ℝ] ℝ) (hsym : ∀ x y : H, g x y = g y x)
    {η : ℝ} (hη : g.SatisfiesInfSupWith η) (ℓ : StrongDual ℝ H) (y : H) :
    g ((g.symmetricEquiv hsym hη).symm ℓ) y = ℓ y :=
  g.apply_necasBabuskaEquiv_symm hη
    (isAdjointNondegenerate_of_symmetric_satisfiesInfSupWith hsym hη) ℓ y

/-- Operator-norm bound `‖(g.symmetricEquiv hsym hη).symm‖ ≤ η⁻¹` on the inverse isomorphism. -/
theorem norm_symmetricEquiv_symm_le (g : H →L[ℝ] H →L[ℝ] ℝ) (hsym : ∀ x y : H, g x y = g y x)
    {η : ℝ} (hη : g.SatisfiesInfSupWith η) :
    ‖(g.symmetricEquiv hsym hη).symm.toContinuousLinearMap‖ ≤ η⁻¹ :=
  g.norm_necasBabuskaEquiv_symm_le hη
    (isAdjointNondegenerate_of_symmetric_satisfiesInfSupWith hsym hη)

/-- **Symmetric Unique Solvability.** If `g` is continuous, symmetric, and satisfies the trial
inf–sup condition with constant `η > 0`, then for every `ℓ : StrongDual ℝ H` there exists a unique
`x : H` solving `g x y = ℓ y` for all `y : H`. -/
theorem existsUnique_of_symmetric_satisfiesInfSupWith {g : H →L[ℝ] H →L[ℝ] ℝ}
    (hsym : ∀ x y : H, g x y = g y x) {η : ℝ} (hη : g.SatisfiesInfSupWith η)
    (ℓ : StrongDual ℝ H) : ∃! x : H, ∀ y : H, g x y = ℓ y :=
  g.existsUnique_of_satisfiesInfSupWith hη
    (isAdjointNondegenerate_of_symmetric_satisfiesInfSupWith hsym hη) ℓ

end Complete

end SymmetricInvertible

/-! ### 2. Kato–Xu Primal/Dual Inf–Sup Duality on Orthogonal Complements of Kernels -/

section InfSupDuality

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Restriction of a continuous bilinear form `b : U →L[ℝ] W →L[ℝ] ℝ` to the orthogonal complement
`b.kerᗮ` of its kernel. -/
def bOnKerOrth (b : U →L[ℝ] W →L[ℝ] ℝ) : b.kerᗮ →L[ℝ] W →L[ℝ] ℝ :=
  b.comp b.kerᗮ.subtypeL

/-- Definitional unfolding of `ContinuousLinearMap.bOnKerOrth`. -/
lemma bOnKerOrth_def (b : U →L[ℝ] W →L[ℝ] ℝ) :
    b.bOnKerOrth = b.comp b.kerᗮ.subtypeL := by rfl

/-- Evaluation formula for `ContinuousLinearMap.bOnKerOrth`. -/
@[simp, grind =]
lemma bOnKerOrth_apply (b : U →L[ℝ] W →L[ℝ] ℝ) (u : b.kerᗮ) (w : W) :
    b.bOnKerOrth u w = b u.val w := by rfl

/-- Restriction of the flipped bilinear form `b.flip : W →L[ℝ] U →L[ℝ] ℝ` to the orthogonal
complement `b.flip.kerᗮ` of its kernel. -/
def bFlipOnKerOrth (b : U →L[ℝ] W →L[ℝ] ℝ) : b.flip.kerᗮ →L[ℝ] U →L[ℝ] ℝ :=
  b.flip.comp b.flip.kerᗮ.subtypeL

/-- Definitional unfolding of `ContinuousLinearMap.bFlipOnKerOrth`. -/
lemma bFlipOnKerOrth_def (b : U →L[ℝ] W →L[ℝ] ℝ) :
    b.bFlipOnKerOrth = b.flip.comp b.flip.kerᗮ.subtypeL := by rfl

/-- Evaluation formula for `ContinuousLinearMap.bFlipOnKerOrth`. -/
@[simp, grind =]
lemma bFlipOnKerOrth_apply (b : U →L[ℝ] W →L[ℝ] ℝ) (w : b.flip.kerᗮ) (u : U) :
    b.bFlipOnKerOrth w u = b u w.val := by rfl

/-- Symmetry of the two restricted forms under flipping `b`:
`b.bFlipOnKerOrth = b.flip.bOnKerOrth`. -/
lemma bFlipOnKerOrth_eq_bOnKerOrth_flip (b : U →L[ℝ] W →L[ℝ] ℝ) :
    b.bFlipOnKerOrth = b.flip.bOnKerOrth := by rfl

section Complete

variable [CompleteSpace U] [CompleteSpace W]

/-- One-way implication of Kato–Xu duality: inf–sup stability of `b` on `b.kerᗮ` implies inf–sup
stability of `b.flip` on `b.flip.kerᗮ` with the same constant `β`. -/
private lemma satisfiesInfSupWith_bFlipOnKerOrth_of_bOnKerOrth (b : U →L[ℝ] W →L[ℝ] ℝ) {β : ℝ}
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) : b.bFlipOnKerOrth.SatisfiesInfSupWith β := by
  let RW := (InnerProductSpace.toDual ℝ W).symm
  let RU := (InnerProductSpace.toDual ℝ U).symm
  let T : U →L[ℝ] W := RW.toContinuousLinearEquiv.toContinuousLinearMap.comp b
  have hT_inner (u : U) (w : W) : ⟪T u, w⟫_ℝ = b u w := InnerProductSpace.toDual_symm_apply
  have hT_adj_inner (w : W) (u : U) : ⟪T.adjoint w, u⟫_ℝ = b u w := by
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, hT_inner]
  have hT_adj_norm (w : W) : ‖T.adjoint w‖ = ‖b.flip w‖ := by
    have heq : T.adjoint w = RU (b.flip w) := ext_inner_right ℝ fun u ↦ by
      rw [hT_adj_inner]; exact (InnerProductSpace.toDual_symm_apply (y := b.flip w) (x := u)).symm
    rw [heq, RU.norm_map]
  have hkerT : T.ker = b.ker := by
    ext u; exact map_eq_zero_iff RW RW.injective
  have hkerTadj : T.adjoint.ker = b.flip.ker := by
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_ker, coe_coe, coe_coe]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ext_inner_right ℝ fun u ↦ ?_⟩
    · ext u; have h0 := hT_adj_inner w u; rw [hw, inner_zero_left] at h0; exact h0.symm
    · rw [hT_adj_inner, inner_zero_left]; exact congr($hw u)
  have hT0_bound (u : T.kerᗮ) : β * ‖u‖ ≤ ‖T u.val‖ := by
    have h1 := hb.mul_norm_le ⟨u.val, hkerT ▸ u.property⟩
    have hnorm : ‖T u.val‖ = ‖b u.val‖ := RW.norm_map (b u.val)
    exact hnorm ▸ h1
  let T₀ : T.kerᗮ →L[ℝ] W := T.comp T.kerᗮ.subtypeL
  have hT₀_anti : AntilipschitzWith β⁻¹.toNNReal T₀ := T₀.antilipschitz_of_bound fun u ↦ by
    rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hb.pos.le), le_inv_mul_iff₀ hb.pos]
    exact hT0_bound u
  have hT₀_range : T₀.range = T.range := by
    have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
    refine le_antisymm (by rintro _ ⟨u, rfl⟩; exact ⟨u.val, rfl⟩) (by
      rintro _ ⟨u, rfl⟩
      refine ⟨T.kerᗮ.orthogonalProjectionOnto u, ?_⟩
      have hsub : u - T.kerᗮ.starProjection u ∈ T.ker := by
        have hmem := T.kerᗮ.sub_starProjection_mem_orthogonal u
        rw [T.ker.orthogonal_orthogonal] at hmem; exact hmem
      exact (sub_eq_zero.mp (map_sub T u _ ▸ hsub)).symm)
  have hclosed : IsClosed (T.range : Set W) :=
    hT₀_range ▸ hT₀_anti.isClosed_range T₀.uniformContinuous
  have hTrange_eq : T.range = T.adjoint.kerᗮ := by
    have : CompleteSpace T.range := hclosed.completeSpace_coe
    rw [← T.orthogonal_range, T.range.orthogonal_orthogonal]
  let S : T.kerᗮ →L[ℝ] T.adjoint.kerᗮ :=
    T₀.codRestrict T.adjoint.kerᗮ fun u ↦ hTrange_eq ▸ ⟨u.val, rfl⟩
  let e : T.kerᗮ ≃L[ℝ] T.adjoint.kerᗮ := ContinuousLinearEquiv.ofBijective S
    (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ hT₀_anti.injective (congr_arg Subtype.val h))
    (LinearMap.range_eq_top.mpr fun w ↦ by
      obtain ⟨u, hu⟩ : w.val ∈ T₀.range := by rw [hT₀_range, hTrange_eq]; exact w.property
      exact ⟨u, Subtype.ext hu⟩)
  let eInv : T.adjoint.kerᗮ →L[ℝ] T.kerᗮ := e.symm.toContinuousLinearMap
  have he_symm_norm : ‖eInv‖ ≤ β⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hb.pos.le) fun w ↦ by
      rw [le_inv_mul_iff₀ hb.pos]
      exact (hT0_bound (e.symm w)).trans_eq (by
        have h : T (e.symm w).val = w.val := congr_arg Subtype.val (e.apply_symm_apply w)
        rw [h]; rfl)
  have hS_adj (w : T.adjoint.kerᗮ) : (S.adjoint w).val = T.adjoint w.val := by
    have hmem : T.adjoint w.val ∈ T.kerᗮ := by
      rw [T.orthogonal_ker]; exact Submodule.le_topologicalClosure T.adjoint.range ⟨w.val, rfl⟩
    exact congr_arg Subtype.val (ext_inner_left ℝ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (T.adjoint_inner_right u.val w.val).symm : S.adjoint w = ⟨T.adjoint w.val, hmem⟩)
  have hS_adj_inv : eInv.adjoint ∘L S.adjoint = ContinuousLinearMap.id ℝ T.adjoint.kerᗮ := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : S ∘L eInv = ContinuousLinearMap.id ℝ T.adjoint.kerᗮ := by
      ext w; exact congr_arg Subtype.val (e.apply_symm_apply w)
    rw [hcomp, ContinuousLinearMap.adjoint_id]
  rw [satisfiesInfSupWith_iff]
  refine ⟨hb.pos, fun w ↦ (le_inv_mul_iff₀ hb.pos).mp ?_⟩
  let w' : T.adjoint.kerᗮ := ⟨w.val, hkerTadj.symm ▸ w.property⟩
  have hS_adj_norm : ‖S.adjoint w'‖ = ‖b.bFlipOnKerOrth w‖ := by
    change ‖(S.adjoint w').val‖ = ‖b.flip w.val‖; rw [hS_adj w', hT_adj_norm]
  rw [← hS_adj_norm]
  calc ‖w‖ = ‖eInv.adjoint (S.adjoint w')‖ := congr_arg norm (congr($hS_adj_inv w')).symm
    _ ≤ ‖eInv.adjoint‖ * ‖S.adjoint w'‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖eInv‖ * ‖S.adjoint w'‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ β⁻¹ * ‖S.adjoint w'‖ := mul_le_mul_of_nonneg_right he_symm_norm (norm_nonneg _)

/-- **Kato–Xu Primal/Dual Inf–Sup Duality.** For any continuous bilinear form
`b : U →L[ℝ] W →L[ℝ] ℝ` between real Hilbert spaces `U` and `W`, `b` satisfies the inf–sup
condition on `b.kerᗮ` with constant `β` if and only if `b.flip` satisfies the inf–sup condition on
`b.flip.kerᗮ` with the same constant `β`. -/
theorem satisfiesInfSupWith_bOnKerOrth_iff_bFlipOnKerOrth (b : U →L[ℝ] W →L[ℝ] ℝ) {β : ℝ} :
    b.bOnKerOrth.SatisfiesInfSupWith β ↔ b.bFlipOnKerOrth.SatisfiesInfSupWith β := by
  refine ⟨satisfiesInfSupWith_bFlipOnKerOrth_of_bOnKerOrth b, fun h ↦ ?_⟩
  have hres := satisfiesInfSupWith_bFlipOnKerOrth_of_bOnKerOrth b.flip h
  rw [bFlipOnKerOrth_eq_bOnKerOrth_flip, flip_flip] at hres
  exact hres

/-- One-sided inequality for Kato–Xu inf–sup constants. -/
private lemma infSupConstant_bOnKerOrth_le_bFlipOnKerOrth (b : U →L[ℝ] W →L[ℝ] ℝ) :
    b.bOnKerOrth.infSupConstant ≤ b.bFlipOnKerOrth.infSupConstant := by
  by_cases hpos : 0 < b.bOnKerOrth.infSupConstant
  · have hdual := (satisfiesInfSupWith_bOnKerOrth_iff_bFlipOnKerOrth b).mp
      (satisfiesInfSupWith_infSupConstant hpos)
    by_cases hnt : Nontrivial b.flip.kerᗮ
    · exact (satisfiesInfSupWith_iff_le_infSupConstant.mp hdual).2
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hbzero : b = 0 := by
        have hbot : b.flip.ker = ⊤ := Submodule.orthogonal_eq_bot_iff.mp <|
          (Submodule.eq_bot_iff _).mpr fun w hw ↦
            congr_arg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : b.flip.kerᗮ) 0)
        ext u w
        have hmem : w ∈ b.flip.ker := by rw [hbot]; trivial
        have hw : b.flip w = 0 := hmem
        simpa using congr($hw u)
      have : Subsingleton b.kerᗮ := ⟨fun x y ↦ Subtype.ext (by
        have hker : b.ker = ⊤ := by rw [hbzero]; ext u; simp
        have hx : x.val ∈ (⊤ : Submodule ℝ U)ᗮ := hker ▸ x.property
        have hy : y.val ∈ (⊤ : Submodule ℝ U)ᗮ := hker ▸ y.property
        rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hx hy; rw [hx, hy])⟩
      exact absurd (infSupConstant_of_subsingleton b.bOnKerOrth ▸ hpos) (lt_irrefl 0)
  · exact (not_lt.mp hpos).trans b.bFlipOnKerOrth.infSupConstant_nonneg

/-- **Kato–Xu Inf–Sup Constant Equality.** On real Hilbert spaces `U` and `W`, the primal inf–sup
constant of `b` on `b.kerᗮ` equals the dual inf–sup constant of `b.flip` on `b.flip.kerᗮ`. -/
theorem infSupConstant_bOnKerOrth_eq_bFlipOnKerOrth (b : U →L[ℝ] W →L[ℝ] ℝ) :
    b.bOnKerOrth.infSupConstant = b.bFlipOnKerOrth.infSupConstant := by
  refine le_antisymm (infSupConstant_bOnKerOrth_le_bFlipOnKerOrth b) ?_
  have h := infSupConstant_bOnKerOrth_le_bFlipOnKerOrth b.flip
  rw [bFlipOnKerOrth_eq_bOnKerOrth_flip, flip_flip] at h
  exact h

end Complete

end InfSupDuality

/-! ### 3. Finite-Dimensional Disjoint-Subspace Minimum-Angle Lemma -/

section DisjointAngle

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- When `Z = ⊥`, the projection residual is isometric (`ξ = 1`). -/
theorem norm_sub_starProjection_bot (w : U) :
    ‖w - (⊥ : Submodule ℝ U).starProjection w‖ = ‖w‖ := by
  rw [Submodule.starProjection_bot, zero_apply, sub_zero]

/-- **Minimum-Angle Lemma for Disjoint Closed and Finite-Dimensional Subspaces.** Let `W` be a
closed subspace and `Z` a finite-dimensional subspace of a real inner product space `U` with
`W ⊓ Z = ⊥`. Then there exists `ξ ∈ (0, 1]` such that `ξ * ‖w‖ ≤ ‖w - Z.starProjection w‖` for all
`w ∈ W`. -/
theorem exists_norm_sub_starProjection_ge (W Z : Submodule ℝ U)
    (hW : IsClosed (W : Set U)) [FiniteDimensional ℝ Z] (hWZ : W ⊓ Z = ⊥) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ w ∈ W, ξ * ‖w‖ ≤ ‖w - Z.starProjection w‖ := by
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  by_contra hnone
  push Not at hnone
  have hfail (n : ℕ) : ∃ w ∈ W, ‖w‖ = 1 ∧ ‖w - Z.starProjection w‖ < (1 / ((n : ℝ) + 1)) := by
    have hξpos : 0 < (1 / ((n : ℝ) + 1)) := by positivity
    have hξle : (1 / ((n : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨w, hwW, hlt⟩ := hnone (1 / ((n : ℝ) + 1)) hξpos hξle
    have hw0 : w ≠ 0 := by rintro rfl; simp at hlt
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    refine ⟨‖w‖⁻¹ • w, W.smul_mem _ hwW, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm), inv_mul_cancel₀ hwnorm.ne']
    · rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm)]
      calc ‖w‖⁻¹ * ‖w - Z.starProjection w‖
          < ‖w‖⁻¹ * (1 / ((n : ℝ) + 1) * ‖w‖) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.mpr hwnorm)
        _ = 1 / ((n : ℝ) + 1) := by field_simp [hwnorm.ne']
  choose w hwW hwnorm hwproj using hfail
  let z : ℕ → Z := fun n ↦ Z.orthogonalProjectionOnto (w n)
  have hz_mem (n : ℕ) : z n ∈ Metric.closedBall (0 : Z) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Z.norm_orthogonalProjectionOnto_apply_le (w n)).trans (hwnorm n).le
  obtain ⟨z₀, -, φ, hφ_mono, hφ_tendsto⟩ := (isCompact_closedBall (0 : Z) 1).tendsto_subseq hz_mem
  have hsub_tendsto : Filter.Tendsto (fun n ↦ w (φ n) - Z.starProjection (w (φ n)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hwproj (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hz_tendsto : Filter.Tendsto (fun n ↦ Z.starProjection (w (φ n)))
      Filter.atTop (nhds (z₀ : U)) :=
    (continuous_subtypeVal.tendsto z₀).comp hφ_tendsto
  have hw_tendsto : Filter.Tendsto (fun n ↦ w (φ n)) Filter.atTop (nhds (z₀ : U)) := by
    simpa [sub_add_cancel] using hsub_tendsto.add hz_tendsto
  have hz₀_bot : (z₀ : U) ∈ W ⊓ Z :=
    ⟨hW.mem_of_tendsto hw_tendsto (Filter.Eventually.of_forall fun n ↦ hwW (φ n)), z₀.property⟩
  rw [hWZ, Submodule.mem_bot] at hz₀_bot
  have hnorm_tendsto := hw_tendsto.norm
  have hconst : (fun n ↦ ‖w (φ n)‖) = fun _ ↦ (1 : ℝ) := funext fun n ↦ hwnorm (φ n)
  rw [hconst, hz₀_bot, norm_zero] at hnorm_tendsto
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm_tendsto)

end DisjointAngle

/-! ### 4. Perturbed Saddle-Point Systems: Form, Sharp Stability, and Well-Posedness -/

section PerturbedSaddleFormDef

variable {W U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The perturbed saddle-point bilinear form on `WithLp 2 (W × U)`:
`G((w, u), (w̃, ũ)) = a w w̃ + b u w̃ + b ũ w - κ * d u ũ`. -/
def perturbedSaddleForm (a : W →L[ℝ] W →L[ℝ] ℝ) (b : U →L[ℝ] W →L[ℝ] ℝ)
    (d : U →L[ℝ] U →L[ℝ] ℝ) (κ : ℝ) :
    WithLp 2 (W × U) →L[ℝ] WithLp 2 (W × U) →L[ℝ] ℝ :=
  a.bilinearComp (WithLp.fstL 2 ℝ W U) (WithLp.fstL 2 ℝ W U) +
    b.bilinearComp (WithLp.sndL 2 ℝ W U) (WithLp.fstL 2 ℝ W U) +
    b.flip.bilinearComp (WithLp.fstL 2 ℝ W U) (WithLp.sndL 2 ℝ W U) -
    κ • d.bilinearComp (WithLp.sndL 2 ℝ W U) (WithLp.sndL 2 ℝ W U)

/-- Definitional unfolding of `ContinuousLinearMap.perturbedSaddleForm`. -/
lemma perturbedSaddleForm_def (a : W →L[ℝ] W →L[ℝ] ℝ) (b : U →L[ℝ] W →L[ℝ] ℝ)
    (d : U →L[ℝ] U →L[ℝ] ℝ) (κ : ℝ) :
    perturbedSaddleForm a b d κ =
      a.bilinearComp (WithLp.fstL 2 ℝ W U) (WithLp.fstL 2 ℝ W U) +
        b.bilinearComp (WithLp.sndL 2 ℝ W U) (WithLp.fstL 2 ℝ W U) +
        b.flip.bilinearComp (WithLp.fstL 2 ℝ W U) (WithLp.sndL 2 ℝ W U) -
        κ • d.bilinearComp (WithLp.sndL 2 ℝ W U) (WithLp.sndL 2 ℝ W U) := by rfl

/-- Evaluation formula for `ContinuousLinearMap.perturbedSaddleForm`. -/
@[simp, grind =]
lemma perturbedSaddleForm_apply (a : W →L[ℝ] W →L[ℝ] ℝ) (b : U →L[ℝ] W →L[ℝ] ℝ)
    (d : U →L[ℝ] U →L[ℝ] ℝ) (κ : ℝ) (x y : WithLp 2 (W × U)) :
    perturbedSaddleForm a b d κ x y =
      a x.fst y.fst + b x.snd y.fst + b y.snd x.fst - κ * d x.snd y.snd := by
  simp [perturbedSaddleForm_def]

/-- Symmetry of `perturbedSaddleForm` whenever `a` and `d` are symmetric. -/
theorem perturbedSaddleForm_symm {a : W →L[ℝ] W →L[ℝ] ℝ} {b : U →L[ℝ] W →L[ℝ] ℝ}
    {d : U →L[ℝ] U →L[ℝ] ℝ} {κ : ℝ}
    (ha_sym : ∀ w₁ w₂ : W, a w₁ w₂ = a w₂ w₁) (hd_sym : ∀ u₁ u₂ : U, d u₁ u₂ = d u₂ u₁)
    (x y : WithLp 2 (W × U)) :
    perturbedSaddleForm a b d κ x y = perturbedSaddleForm a b d κ y x := by
  simp only [perturbedSaddleForm_apply, ha_sym x.fst y.fst, hd_sym x.snd y.snd]
  ring

/-- Characterization of the coupled perturbed saddle-point variational system in terms of
`perturbedSaddleForm`: `G((w, u), (w̃, ũ)) = f w̃ - κ * g ũ` for all `(w̃, ũ)` iff both block
equations hold. -/
theorem perturbedSaddleForm_eq_iff (a : W →L[ℝ] W →L[ℝ] ℝ) (b : U →L[ℝ] W →L[ℝ] ℝ)
    (d : U →L[ℝ] U →L[ℝ] ℝ) (κ : ℝ) (f : StrongDual ℝ W) (g : StrongDual ℝ U)
    (x : WithLp 2 (W × U)) :
    (∀ y : WithLp 2 (W × U),
      perturbedSaddleForm a b d κ x y = f y.fst - κ * g y.snd) ↔
    (∀ w' : W, a x.fst w' + b x.snd w' = f w') ∧
      (∀ u' : U, b u' x.fst - κ * d x.snd u' = -κ * g u') := by
  refine ⟨fun h ↦ ⟨fun w' ↦ ?_, fun u' ↦ ?_⟩, fun ⟨h1, h2⟩ y ↦ ?_⟩
  · simpa using h (WithLp.toLp 2 (w', (0 : U)))
  · simpa using h (WithLp.toLp 2 ((0 : W), u'))
  · rw [perturbedSaddleForm_apply]; linarith [h1 y.fst, h2 y.snd]

end PerturbedSaddleFormDef

section PerturbedSaddleEstimates

variable {W U : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Quadratic stability constant
`Q = (κ / (2 * α)) * (q_d * r_a + √(4 * α / (κ * δ) + (q_d * r_a)^2))` appearing in the sharp
Boffi–Brezzi–Fortin perturbed saddle-point bounds, where `q_d = M_d / δ` and `r_a = M_a / β`. -/
def perturbedSaddleQuadConst (α β δ M_a M_d κ : ℝ) : ℝ :=
  (κ / (2 * α)) * ((M_d / δ) * (M_a / β) +
    Real.sqrt (4 * α / (κ * δ) + ((M_d / δ) * (M_a / β)) ^ 2))

/-- Definitional unfolding of `ContinuousLinearMap.perturbedSaddleQuadConst`. -/
lemma perturbedSaddleQuadConst_def (α β δ M_a M_d κ : ℝ) :
    perturbedSaddleQuadConst α β δ M_a M_d κ =
      (κ / (2 * α)) * ((M_d / δ) * (M_a / β) +
        Real.sqrt (4 * α / (κ * δ) + ((M_d / δ) * (M_a / β)) ^ 2)) := by rfl

/-- Positivity of `perturbedSaddleQuadConst` when all parameters are positive. -/
lemma perturbedSaddleQuadConst_pos {α β δ M_a M_d κ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hMa : 0 < M_a) (hMd : 0 < M_d) (hκ : 0 < κ) :
    0 < perturbedSaddleQuadConst α β δ M_a M_d κ := by
  rw [perturbedSaddleQuadConst_def]
  have h1 : 0 < κ / (2 * α) := by positivity
  have h2 : 0 < (M_d / δ) * (M_a / β) := by positivity
  have h3 : 0 ≤ Real.sqrt (4 * α / (κ * δ) + ((M_d / δ) * (M_a / β)) ^ 2) := Real.sqrt_nonneg _
  nlinarith

/-- Quadratic root bound: if `B ≥ 0` and `x^2 ≤ A * x + B`, then
`x ≤ (A + √(A^2 + 4 * B)) / 2`. -/
private lemma le_quadratic_pos_root {x A B : ℝ} (hB : 0 ≤ B)
    (hx : x ^ 2 ≤ A * x + B) : x ≤ (A + Real.sqrt (A ^ 2 + 4 * B)) / 2 := by
  have hdisc : 0 ≤ A ^ 2 + 4 * B := by positivity
  have hsq : (2 * x - A) ^ 2 ≤ (Real.sqrt (A ^ 2 + 4 * B)) ^ 2 := by
    rw [Real.sq_sqrt hdisc]; linarith
  have habs : 2 * x - A ≤ Real.sqrt (A ^ 2 + 4 * B) := by
    nlinarith [Real.sqrt_nonneg (A ^ 2 + 4 * B),
      sq_nonneg ((2 * x - A) - Real.sqrt (A ^ 2 + 4 * B))]
  linarith

omit [CompleteSpace U] in
/-- Orthogonal decomposition `v = K.orthogonalProjectionOnto v + Kᗮ.orthogonalProjectionOnto v`. -/
private lemma eq_add_orthogonalProjectionOnto (K : Submodule ℝ U) [CompleteSpace K] (v : U) :
    v = (K.orthogonalProjectionOnto v : U) + (Kᗮ.orthogonalProjectionOnto v : U) := by
  have hproj : K.starProjection v + Kᗮ.starProjection v = v := by
    rw [Submodule.starProjection_orthogonal']; simp
  exact hproj.symm

omit [CompleteSpace U] in
/-- Orthogonal projection of an element in `Kᗮ` onto `K` vanishes. -/
private lemma starProjection_apply_eq_zero_of_mem_orthogonal (K : Submodule ℝ U) [CompleteSpace K]
    {v : U} (hv : v ∈ Kᗮ) : K.starProjection v = 0 :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem K) fun w hw ↦ by
    rw [sub_zero, real_inner_comm]; exact hv w hw

/-- Linear inequality `c * ‖x‖ ≤ r` from quadratic `c * ‖x‖ ^ 2 ≤ r * ‖x‖` when `c > 0`, `r ≥ 0`. -/
private lemma norm_le_inv_mul_of_sq {E : Type*} [SeminormedAddCommGroup E] {c r : ℝ} (hc : 0 < c)
    (hr : 0 ≤ r) {x : E} (h : c * ‖x‖ ^ 2 ≤ r * ‖x‖) : ‖x‖ ≤ c⁻¹ * r := by
  by_cases hx : ‖x‖ = 0
  · rw [hx]; positivity
  · exact (le_inv_mul_iff₀ hc).mpr
      (le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h)
        (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)))

/-- Core coupled a priori inequalities for any solution `(w, u)` with `u = u₀ + u₁` (`u₀ ∈ b.ker`,
`u₁ ∈ b.kerᗮ`) of the perturbed saddle-point system. -/
private lemma perturbedSaddle_core_ineqs
    {a : W →L[ℝ] W →L[ℝ] ℝ} {b : U →L[ℝ] W →L[ℝ] ℝ} {d : U →L[ℝ] U →L[ℝ] ℝ}
    {α β δ M_a M_d κ : ℝ}
    (ha_coer : ∀ w : W, α * ‖w‖ ^ 2 ≤ a w w)
    (hMa : 0 < M_a) (ha_bdd : ∀ w₁ w₂ : W, |a w₁ w₂| ≤ M_a * ‖w₁‖ * ‖w₂‖)
    (hd_psd : ∀ u : U, 0 ≤ d u u)
    (hMd : 0 < M_d) (hd_bdd : ∀ u₁ u₂ : U, |d u₁ u₂| ≤ M_d * ‖u₁‖ * ‖u₂‖)
    (hδ : 0 < δ) (hd_coer : ∀ u₀ ∈ b.ker, δ * ‖u₀‖ ^ 2 ≤ d u₀ u₀)
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) (hκ : 0 < κ)
    {f : StrongDual ℝ W} {g : StrongDual ℝ U} {w : W} {u : U}
    (h1 : ∀ w' : W, a w w' + b u w' = f w')
    (h2 : ∀ u' : U, b u' w - κ * d u u' = -κ * g u') :
    let u₀ : b.ker := b.ker.orthogonalProjectionOnto u
    let u₁ : b.kerᗮ := b.kerᗮ.orthogonalProjectionOnto u
    let g₀ : StrongDual ℝ b.ker := g.comp b.ker.subtypeL
    let g₁ : StrongDual ℝ b.kerᗮ := g.comp b.kerᗮ.subtypeL
    α * ‖w‖ ^ 2 ≤ ‖f‖ * ‖w‖ + κ * (‖g₀‖ * ‖u₀‖ + ‖g₁‖ * ‖u₁‖) ∧
      ‖u₀‖ ≤ δ⁻¹ * ‖g₀‖ + (M_d / δ) * ‖u₁‖ ∧
      ‖u₁‖ ≤ (M_a / β) * ‖w‖ + β⁻¹ * ‖f‖ := by
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  intro u₀ u₁ g₀ g₁
  have hu_split : u = u₀.val + u₁.val := eq_add_orthogonalProjectionOnto b.ker u
  have hbu₀ : b u₀.val = 0 := u₀.property
  have hgu : g u = g₀ u₀ + g₁ u₁ := by rw [hu_split, map_add]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have hsum : a w w + κ * d u u = f w + κ * g u := by
      have hw := h1 w; have hu := h2 (-u); simp only [map_neg, neg_apply] at hu; linarith
    have hpsd : 0 ≤ κ * d u u := mul_nonneg hκ.le (hd_psd u)
    have hfw : f w ≤ ‖f‖ * ‖w‖ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ f.le_opNorm w)
    have hg0 : g₀ u₀ ≤ ‖g₀‖ * ‖u₀‖ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ g₀.le_opNorm u₀)
    have hg1 : g₁ u₁ ≤ ‖g₁‖ * ‖u₁‖ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ g₁.le_opNorm u₁)
    nlinarith [ha_coer w, hgu]
  · have hdu : d u₀.val u₀.val = g₀ u₀ - d u₁.val u₀.val := by
      have hu := h2 u₀.val
      have hbu₀w : b u₀.val w = 0 := by simp [hbu₀]
      have hdu_eq : d u u₀.val = g u₀.val := by nlinarith [hκ]
      rw [hu_split, map_add, add_apply] at hdu_eq
      change d u₀.val u₀.val = g u₀.val - d u₁.val u₀.val; linarith
    have hsq : δ * ‖u₀‖ ^ 2 ≤ (‖g₀‖ + M_d * ‖u₁‖) * ‖u₀‖ := by
      have hg0 : |g₀ u₀| ≤ ‖g₀‖ * ‖u₀‖ := Real.norm_eq_abs _ ▸ g₀.le_opNorm u₀
      have hd1 : |d u₁.val u₀.val| ≤ M_d * ‖u₁‖ * ‖u₀‖ := hd_bdd u₁.val u₀.val
      calc δ * ‖u₀‖ ^ 2 ≤ d u₀.val u₀.val := hd_coer u₀.val u₀.property
        _ = g₀ u₀ - d u₁.val u₀.val := hdu
        _ ≤ |g₀ u₀| + |d u₁.val u₀.val| := by
            linarith [le_abs_self (g₀ u₀), neg_le_abs (d u₁.val u₀.val)]
        _ ≤ (‖g₀‖ + M_d * ‖u₁‖) * ‖u₀‖ := by linarith
    calc ‖u₀‖ ≤ δ⁻¹ * (‖g₀‖ + M_d * ‖u₁‖) := norm_le_inv_mul_of_sq hδ (by positivity) hsq
      _ = δ⁻¹ * ‖g₀‖ + (M_d / δ) * ‖u₁‖ := by field_simp [hδ.ne']
  · have hbu1 : b.bOnKerOrth u₁ = f - a w := by
      ext w'; have hw := h1 w'
      rw [hu_split, map_add, add_apply, hbu₀, zero_apply, zero_add] at hw
      simp only [bOnKerOrth_apply, sub_apply]; linarith
    have haw : ‖a w‖ ≤ M_a * ‖w‖ :=
      (a w).opNorm_le_bound (by positivity) fun w' ↦ Real.norm_eq_abs _ ▸ ha_bdd w w'
    have hβu1 : β * ‖u₁‖ ≤ M_a * ‖w‖ + ‖f‖ := by
      calc β * ‖u₁‖ ≤ ‖b.bOnKerOrth u₁‖ := hb.mul_norm_le u₁
        _ = ‖f - a w‖ := by rw [hbu1]
        _ ≤ ‖f‖ + ‖a w‖ := norm_sub_le f (a w)
        _ ≤ M_a * ‖w‖ + ‖f‖ := by linarith
    calc ‖u₁‖ ≤ β⁻¹ * (M_a * ‖w‖ + ‖f‖) := (le_inv_mul_iff₀ hb.pos).mpr hβu1
      _ = (M_a / β) * ‖w‖ + β⁻¹ * ‖f‖ := by field_simp [hb.pos.ne']

/-- Combined coarse bound for `perturbedSaddleForm a b d κ` establishing trial inf–sup stability. -/
private lemma norm_perturbedSaddle_coarse_le
    {a : W →L[ℝ] W →L[ℝ] ℝ} {b : U →L[ℝ] W →L[ℝ] ℝ} {d : U →L[ℝ] U →L[ℝ] ℝ}
    {α β δ M_a M_d κ : ℝ}
    (hα : 0 < α) (ha_coer : ∀ w : W, α * ‖w‖ ^ 2 ≤ a w w)
    (hMa : 0 < M_a) (ha_bdd : ∀ w₁ w₂ : W, |a w₁ w₂| ≤ M_a * ‖w₁‖ * ‖w₂‖)
    (hd_psd : ∀ u : U, 0 ≤ d u u)
    (hMd : 0 < M_d) (hd_bdd : ∀ u₁ u₂ : U, |d u₁ u₂| ≤ M_d * ‖u₁‖ * ‖u₂‖)
    (hδ : 0 < δ) (hd_coer : ∀ u₀ ∈ b.ker, δ * ‖u₀‖ ^ 2 ≤ d u₀ u₀)
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : WithLp 2 (W × U),
      ‖x‖ ≤ C * ‖perturbedSaddleForm a b d κ x‖ := by
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  have hβ : 0 < β := hb.pos
  let qd := M_d / δ; let ra := M_a / β
  let A := (1 + qd * ra + ra) / α
  let B := ((κ * δ)⁻¹ + qd * β⁻¹ + β⁻¹) / α
  let Cw := (A + Real.sqrt (A ^ 2 + 4 * B)) / 2
  let C1 := ra * Cw + β⁻¹
  let C0 := (κ * δ)⁻¹ + qd * C1
  let C := Cw + C0 + C1
  have hCw : 0 < Cw := by
    have hsqrt : 0 < Real.sqrt (A ^ 2 + 4 * B) := Real.sqrt_pos.mpr (by positivity)
    have hA : 0 ≤ A := by positivity
    change 0 < (A + Real.sqrt (A ^ 2 + 4 * B)) / 2; linarith
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  let ℓ := perturbedSaddleForm a b d κ x
  let f : StrongDual ℝ W := ℓ.comp (WithLp.inlL 2 ℝ W U)
  let g : StrongDual ℝ U := (-κ⁻¹) • (ℓ.comp (WithLp.inrL 2 ℝ W U))
  have hsys : (∀ w' : W, a x.fst w' + b x.snd w' = f w') ∧
      (∀ u' : U, b u' x.fst - κ * d x.snd u' = -κ * g u') := by
    rw [← perturbedSaddleForm_eq_iff]; intro y
    have hy : y = WithLp.inlL 2 ℝ W U y.fst + WithLp.inrL 2 ℝ W U y.snd :=
      WithLp.ofLp_injective 2 <| Prod.ext (add_zero _).symm (zero_add _).symm
    have hadd : ℓ y = ℓ (WithLp.inlL 2 ℝ W U y.fst) + ℓ (WithLp.inrL 2 ℝ W U y.snd) := by
      conv_lhs => rw [hy]
      exact map_add ℓ _ _
    change ℓ y = f y.fst - κ * g y.snd
    rw [hadd]; simp only [f, g, comp_apply, smul_apply, smul_eq_mul]; field_simp [hκ.ne']; ring
  obtain ⟨hw_ineq, hu0_ineq, hu1_ineq⟩ :=
    perturbedSaddle_core_ineqs ha_coer hMa ha_bdd hd_psd hMd hd_bdd hδ hd_coer hb hκ hsys.1 hsys.2
  have hf_le : ‖f‖ ≤ ‖ℓ‖ := f.opNorm_le_bound (norm_nonneg ℓ) fun w' ↦ by
    calc ‖f w'‖ = ‖ℓ (WithLp.inlL 2 ℝ W U w')‖ := rfl
      _ ≤ ‖ℓ‖ * ‖WithLp.inlL 2 ℝ W U w'‖ := ℓ.le_opNorm _
      _ = ‖ℓ‖ * ‖w'‖ := by rw [WithLp.inlL_apply, WithLp.norm_toLp_fst]
  have hκg_le : κ * ‖g‖ ≤ ‖ℓ‖ := by
    have hg_le : ‖g‖ ≤ κ⁻¹ * ‖ℓ‖ := g.opNorm_le_bound (by positivity) fun u' ↦ by
      change ‖(-κ⁻¹) * ℓ (WithLp.inrL 2 ℝ W U u')‖ ≤ κ⁻¹ * ‖ℓ‖ * ‖u'‖
      rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ)]
      exact (mul_le_mul_of_nonneg_left (ℓ.le_opNorm _) (by positivity)).trans_eq
        (by rw [WithLp.inrL_apply, WithLp.norm_toLp_snd]; ring)
    exact (mul_le_mul_of_nonneg_left hg_le hκ.le).trans_eq (by field_simp [hκ.ne'])
  have hκg0_le : κ * ‖g.comp b.ker.subtypeL‖ ≤ ‖ℓ‖ :=
    (mul_le_mul_of_nonneg_left ((g.comp b.ker.subtypeL).opNorm_le_bound (norm_nonneg g)
      fun u₀ ↦ g.le_opNorm u₀.val) hκ.le).trans hκg_le
  have hκg1_le : κ * ‖g.comp b.kerᗮ.subtypeL‖ ≤ ‖ℓ‖ :=
    (mul_le_mul_of_nonneg_left ((g.comp b.kerᗮ.subtypeL).opNorm_le_bound (norm_nonneg g)
      fun u₁ ↦ g.le_opNorm u₁.val) hκ.le).trans hκg_le
  have hg0_le : ‖g.comp b.ker.subtypeL‖ ≤ κ⁻¹ * ‖ℓ‖ := (le_inv_mul_iff₀ hκ).mpr hκg0_le
  let u₀ := b.ker.orthogonalProjectionOnto x.snd
  let u₁ := b.kerᗮ.orthogonalProjectionOnto x.snd
  have hu1_sub : ‖u₁‖ ≤ ra * ‖x.fst‖ + β⁻¹ * ‖ℓ‖ := hu1_ineq.trans (by gcongr)
  have hu0_sub : ‖u₀‖ ≤ (κ * δ)⁻¹ * ‖ℓ‖ + qd * (ra * ‖x.fst‖ + β⁻¹ * ‖ℓ‖) := by
    calc ‖u₀‖ ≤ δ⁻¹ * ‖g.comp b.ker.subtypeL‖ + qd * ‖u₁‖ := hu0_ineq
      _ ≤ δ⁻¹ * (κ⁻¹ * ‖ℓ‖) + qd * (ra * ‖x.fst‖ + β⁻¹ * ‖ℓ‖) := by gcongr
      _ = (κ * δ)⁻¹ * ‖ℓ‖ + qd * (ra * ‖x.fst‖ + β⁻¹ * ‖ℓ‖) := by rw [mul_inv]; ring
  have hw_quad : ‖x.fst‖ ^ 2 ≤ (A * ‖ℓ‖) * ‖x.fst‖ + (B * ‖ℓ‖ ^ 2) := by
    have hstep : α * ‖x.fst‖ ^ 2 ≤
        ‖ℓ‖ * ‖x.fst‖ + ‖ℓ‖ * ((κ * δ)⁻¹ * ‖ℓ‖ + qd * (ra * ‖x.fst‖ + β⁻¹ * ‖ℓ‖)) +
          ‖ℓ‖ * (ra * ‖x.fst‖ + β⁻¹ * ‖ℓ‖) := by
      calc α * ‖x.fst‖ ^ 2
          ≤ ‖f‖ * ‖x.fst‖ + (κ * ‖g.comp b.ker.subtypeL‖) * ‖u₀‖ +
              (κ * ‖g.comp b.kerᗮ.subtypeL‖) * ‖u₁‖ := by linarith
        _ ≤ ‖ℓ‖ * ‖x.fst‖ + ‖ℓ‖ * ‖u₀‖ + ‖ℓ‖ * ‖u₁‖ := by gcongr
        _ ≤ _ := by gcongr
    exact ((le_div_iff₀' hα).mpr hstep).trans_eq (by simp only [A, B]; field_simp [hα.ne']; ring)
  have hw_le : ‖x.fst‖ ≤ Cw * ‖ℓ‖ := by
    have hroot := le_quadratic_pos_root (by positivity) hw_quad
    have hdisc : (A * ‖ℓ‖) ^ 2 + 4 * (B * ‖ℓ‖ ^ 2) = ‖ℓ‖ ^ 2 * (A ^ 2 + 4 * B) := by ring
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg ℓ)] at hroot
    exact hroot.trans_eq (by simp only [Cw]; ring)
  have hu1_le : ‖u₁‖ ≤ C1 * ‖ℓ‖ :=
    hu1_sub.trans ((by gcongr : ra * ‖x.fst‖ + β⁻¹ * ‖ℓ‖ ≤ ra * (Cw * ‖ℓ‖) + β⁻¹ * ‖ℓ‖).trans_eq
      (by simp only [C1]; ring))
  have hu0_le : ‖u₀‖ ≤ C0 * ‖ℓ‖ := by
    calc ‖u₀‖ ≤ δ⁻¹ * (κ⁻¹ * ‖ℓ‖) + qd * (C1 * ‖ℓ‖) := hu0_ineq.trans (by gcongr)
      _ = C0 * ‖ℓ‖ := by simp only [C0]; rw [mul_inv]; ring
  have hx_le : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
    have h1 : x = WithLp.inlL 2 ℝ W U x.fst + WithLp.inrL 2 ℝ W U x.snd :=
      WithLp.ofLp_injective 2 <| Prod.ext (add_zero _).symm (zero_add _).symm
    conv_lhs => rw [h1]
    exact (norm_add_le _ _).trans_eq (by
      rw [WithLp.inlL_apply, WithLp.inrL_apply, WithLp.norm_toLp_fst, WithLp.norm_toLp_snd])
  have hsnd_le : ‖x.snd‖ ≤ ‖u₀‖ + ‖u₁‖ := by
    conv_lhs => rw [eq_add_orthogonalProjectionOnto b.ker x.snd]
    exact norm_add_le u₀.val u₁.val
  calc ‖x‖ ≤ ‖x.fst‖ + (‖u₀‖ + ‖u₁‖) := hx_le.trans (by gcongr)
    _ ≤ Cw * ‖ℓ‖ + (C0 * ‖ℓ‖ + C1 * ‖ℓ‖) := by gcongr
    _ = C * ‖ℓ‖ := by simp only [C]; ring

/-- Trial inf–sup stability of `perturbedSaddleForm a b d κ` under the Boffi–Brezzi–Fortin
perturbed saddle-point hypotheses. -/
theorem perturbedSaddleForm_satisfiesInfSupWith
    {a : W →L[ℝ] W →L[ℝ] ℝ} {b : U →L[ℝ] W →L[ℝ] ℝ} {d : U →L[ℝ] U →L[ℝ] ℝ}
    {α β δ M_a M_d κ : ℝ}
    (hα : 0 < α) (ha_coer : ∀ w : W, α * ‖w‖ ^ 2 ≤ a w w)
    (hMa : 0 < M_a) (ha_bdd : ∀ w₁ w₂ : W, |a w₁ w₂| ≤ M_a * ‖w₁‖ * ‖w₂‖)
    (hd_psd : ∀ u : U, 0 ≤ d u u)
    (hMd : 0 < M_d) (hd_bdd : ∀ u₁ u₂ : U, |d u₁ u₂| ≤ M_d * ‖u₁‖ * ‖u₂‖)
    (hδ : 0 < δ) (hd_coer : ∀ u₀ ∈ b.ker, δ * ‖u₀‖ ^ 2 ≤ d u₀ u₀)
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) (hκ : 0 < κ) :
    ∃ η : ℝ, (perturbedSaddleForm a b d κ).SatisfiesInfSupWith η := by
  obtain ⟨C, hC, hle⟩ :=
    norm_perturbedSaddle_coarse_le hα ha_coer hMa ha_bdd hd_psd hMd hd_bdd hδ hd_coer hb hκ
  exact ⟨C⁻¹, satisfiesInfSupWith_iff.mpr
    ⟨inv_pos.mpr hC, fun x ↦ (inv_mul_le_iff₀ hC).mpr (hle x)⟩⟩

/-- **Uniform Large-`κ` Stability Estimates.** When `d` is coercive on `d.kerᗮ` with constant
`δ > 0`, `d.ker ≤ b.kerᗮ`, `b` is bounded by `M_b > 0` and satisfies inf–sup on `b.kerᗮ`, and `g`
vanishes on `d.ker`, splitting `u = u₀ + u₁` (`u₀ ∈ d.kerᗮ`, `u₁ ∈ d.ker`) yields the uniform
large-`κ` bounds (with `s_a = M_b / α`, `s_d = M_b / δ`, `q_a = M_a / α`):
- `‖w‖ ≤ α⁻¹ * (‖f‖ + s_d * ‖g₀‖)`,
- `‖u₀‖ ≤ κ⁻¹ * s_a * δ⁻¹ * ‖f‖ + (1 + κ⁻¹ * s_a * s_d) * δ⁻¹ * ‖g₀‖`,
- `‖u₁‖ ≤ (1 + q_a + κ⁻¹ * s_a * s_d) * β⁻¹ * (‖f‖ + s_d * ‖g₀‖)`. -/
theorem norm_perturbedSaddle_largeKappa_bounds
    {a : W →L[ℝ] W →L[ℝ] ℝ} {b : U →L[ℝ] W →L[ℝ] ℝ} {d : U →L[ℝ] U →L[ℝ] ℝ}
    {α β δ M_a M_b κ : ℝ}
    (hα : 0 < α) (ha_coer : ∀ w : W, α * ‖w‖ ^ 2 ≤ a w w)
    (hMa : 0 < M_a) (ha_bdd : ∀ w₁ w₂ : W, |a w₁ w₂| ≤ M_a * ‖w₁‖ * ‖w₂‖)
    (hMb : 0 < M_b) (hb_bdd : ∀ u w, |b u w| ≤ M_b * ‖u‖ * ‖w‖)
    (hd_sym : ∀ u₁ u₂ : U, d u₁ u₂ = d u₂ u₁)
    (hd_psd : ∀ u : U, 0 ≤ d u u)
    (hδ : 0 < δ) (hd_coer : ∀ u₀ ∈ d.kerᗮ, δ * ‖u₀‖ ^ 2 ≤ d u₀ u₀)
    (hker_sub : d.ker ≤ b.kerᗮ)
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) (hκ : 0 < κ)
    {f : StrongDual ℝ W} {g : StrongDual ℝ U} (hg_ker : ∀ u₁ ∈ d.ker, g u₁ = 0)
    {w : W} {u : U}
    (h1 : ∀ w' : W, a w w' + b u w' = f w')
    (h2 : ∀ u' : U, b u' w - κ * d u u' = -κ * g u') :
    let u₀ : d.kerᗮ := d.kerᗮ.orthogonalProjectionOnto u
    let u₁ : d.ker := d.ker.orthogonalProjectionOnto u
    let g₀ : StrongDual ℝ d.kerᗮ := g.comp d.kerᗮ.subtypeL
    let s_a := M_b / α
    let s_d := M_b / δ
    let q_a := M_a / α
    ‖w‖ ≤ α⁻¹ * (‖f‖ + s_d * ‖g₀‖) ∧
      ‖u₀‖ ≤ κ⁻¹ * s_a * δ⁻¹ * ‖f‖ + (1 + κ⁻¹ * s_a * s_d) * δ⁻¹ * ‖g₀‖ ∧
      ‖u₁‖ ≤ (1 + q_a + κ⁻¹ * s_a * s_d) * β⁻¹ * (‖f‖ + s_d * ‖g₀‖) := by
  have : CompleteSpace d.ker := d.isClosed_ker.completeSpace_coe
  have hβ : 0 < β := hb.pos
  let g₀ : StrongDual ℝ d.kerᗮ := g.comp d.kerᗮ.subtypeL
  let d_orth : d.kerᗮ →L[ℝ] d.kerᗮ →L[ℝ] ℝ := d.bilinearComp d.kerᗮ.subtypeL d.kerᗮ.subtypeL
  have hd_orth_coer : IsCoercive d_orth := ⟨δ, hδ, fun v ↦ by
    change δ * ‖v‖ * ‖v‖ ≤ d v.val v.val; rw [← Submodule.norm_coe, mul_assoc, ← sq]
    exact hd_coer v.val v.property⟩
  let z₀ : d.kerᗮ := hd_orth_coer.solutionOfFunctional g₀
  have hz₀_eq (v : d.kerᗮ) : d z₀.val v.val = g v.val :=
      hd_orth_coer.apply_solutionOfFunctional_eq g₀ v
  have hz₀_all (u' : U) : d z₀.val u' = g u' := by
    let v₀ := d.kerᗮ.orthogonalProjectionOnto u'; let v₁ := d.ker.orthogonalProjectionOnto u'
    have hdv1 : d z₀.val v₁.val = 0 := by
        rw [hd_sym]; have hk : d v₁.val = 0 := v₁.property; simp [hk]
    rw [eq_add_orthogonalProjectionOnto d.ker u', map_add, map_add, hdv1, hg_ker v₁.val v₁.property,
      zero_add, zero_add]
    exact hz₀_eq v₀
  have hz₀_norm : ‖z₀‖ ≤ δ⁻¹ * ‖g₀‖ := norm_le_inv_mul_of_sq hδ (norm_nonneg g₀) <|
    calc δ * ‖z₀‖ ^ 2 ≤ d z₀.val z₀.val := hd_coer z₀.val z₀.property
      _ = g₀ z₀ := hz₀_eq z₀
      _ ≤ ‖g₀‖ * ‖z₀‖ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ g₀.le_opNorm z₀)
  let y := u - z₀.val; let h : StrongDual ℝ W := f - b z₀.val
  have hy1 (w' : W) : a w w' + b y w' = h w' := by
    have hw := h1 w'; simp only [y, h, map_sub, sub_apply]; linarith
  have hy2 (u' : U) : b u' w - κ * d y u' = 0 := by
    have hu := h2 u'; have hdz := hz₀_all u'; simp only [y, map_sub, sub_apply]; nlinarith
  have hh_norm : ‖h‖ ≤ ‖f‖ + (M_b / δ) * ‖g₀‖ := by
    have hbz : ‖b z₀.val‖ ≤ M_b * ‖z₀‖ :=
      (b z₀.val).opNorm_le_bound (by positivity) fun w' ↦ Real.norm_eq_abs _ ▸ hb_bdd z₀.val w'
    calc ‖h‖ ≤ ‖f‖ + ‖b z₀.val‖ := norm_sub_le f (b z₀.val)
      _ ≤ ‖f‖ + M_b * (δ⁻¹ * ‖g₀‖) := by gcongr; exact hbz.trans (by gcongr)
      _ = ‖f‖ + (M_b / δ) * ‖g₀‖ := by rw [div_eq_mul_inv]; ring
  have hw_le : ‖w‖ ≤ α⁻¹ * (‖f‖ + (M_b / δ) * ‖g₀‖) := by
    have hsum : a w w + κ * d y y = h w := by
      have hw := hy1 w; have hy' := hy2 (-y); simp only [map_neg, neg_apply] at hy'; linarith
    have hsq : α * ‖w‖ ^ 2 ≤ ‖h‖ * ‖w‖ := by
      have hpsd : 0 ≤ κ * d y y := mul_nonneg hκ.le (hd_psd y)
      have hhw : h w ≤ ‖h‖ * ‖w‖ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h.le_opNorm w)
      nlinarith [ha_coer w]
    exact (norm_le_inv_mul_of_sq hα (norm_nonneg h) hsq).trans
      (mul_le_mul_of_nonneg_left hh_norm (inv_nonneg.mpr hα.le))
  let y₀ := d.kerᗮ.orthogonalProjectionOnto y; let y₁ := d.ker.orthogonalProjectionOnto y
  have hy_split : y = y₁.val + y₀.val := eq_add_orthogonalProjectionOnto d.ker y
  have hy₀_norm : ‖y₀‖ ≤ κ⁻¹ * (M_b / α) * δ⁻¹ * (‖f‖ + (M_b / δ) * ‖g₀‖) := by
    have hdy : κ * d y₀.val y₀.val = b y₀.val w := by
      have hy' := hy2 y₀.val
      have hdy1 : d y₁.val y₀.val = 0 := by have hk : d y₁.val = 0 := y₁.property; simp [hk]
      rw [hy_split, map_add, add_apply, hdy1, zero_add] at hy'; linarith
    have hsq : (κ * δ) * ‖y₀‖ ^ 2 ≤ (M_b * ‖w‖) * ‖y₀‖ :=
      calc (κ * δ) * ‖y₀‖ ^ 2 = κ * (δ * ‖y₀‖ ^ 2) := by ring
        _ ≤ κ * d y₀.val y₀.val := mul_le_mul_of_nonneg_left (hd_coer y₀.val y₀.property) hκ.le
        _ = b y₀.val w := hdy
        _ ≤ |b y₀.val w| := le_abs_self _
        _ ≤ M_b * ‖y₀.val‖ * ‖w‖ := hb_bdd y₀.val w
        _ = (M_b * ‖w‖) * ‖y₀‖ := by change M_b * ‖y₀‖ * ‖w‖ = _; ring
    calc ‖y₀‖ ≤ (κ * δ)⁻¹ * (M_b * ‖w‖) := norm_le_inv_mul_of_sq (by positivity) (by positivity) hsq
      _ ≤ (κ * δ)⁻¹ * (M_b * (α⁻¹ * (‖f‖ + (M_b / δ) * ‖g₀‖))) := by gcongr
      _ = κ⁻¹ * (M_b / α) * δ⁻¹ * (‖f‖ + (M_b / δ) * ‖g₀‖) := by
          field_simp [hα.ne', hδ.ne', hκ.ne']
  have hu₀_le : ‖d.kerᗮ.orthogonalProjectionOnto u‖ ≤
      κ⁻¹ * (M_b / α) * δ⁻¹ * ‖f‖ + (1 + κ⁻¹ * (M_b / α) * (M_b / δ)) * δ⁻¹ * ‖g₀‖ := by
    have hu₀_eq : d.kerᗮ.orthogonalProjectionOnto u = y₀ + z₀ := by
      have hsplit : u = y + z₀.val := by simp [y]
      rw [hsplit, map_add]; simp [y₀]
    calc ‖d.kerᗮ.orthogonalProjectionOnto u‖ ≤ ‖y₀‖ + ‖z₀‖ := hu₀_eq ▸ norm_add_le y₀ z₀
      _ ≤ κ⁻¹ * (M_b / α) * δ⁻¹ * (‖f‖ + (M_b / δ) * ‖g₀‖) + δ⁻¹ * ‖g₀‖ := by gcongr
      _ = κ⁻¹ * (M_b / α) * δ⁻¹ * ‖f‖ + (1 + κ⁻¹ * (M_b / α) * (M_b / δ)) * δ⁻¹ * ‖g₀‖ := by ring
  have hu₁_le : ‖d.ker.orthogonalProjectionOnto u‖ ≤
      (1 + M_a / α + κ⁻¹ * (M_b / α) * (M_b / δ)) * β⁻¹ * (‖f‖ + (M_b / δ) * ‖g₀‖) := by
    have hu₁_eq : d.ker.orthogonalProjectionOnto u = y₁ := by
      have hsplit : u = y + z₀.val := by simp [y]
      rw [hsplit, map_add]
      have hz_ker : d.ker.orthogonalProjectionOnto z₀.val = 0 := Subtype.ext <| by
        simpa using starProjection_apply_eq_zero_of_mem_orthogonal d.ker z₀.property
      rw [hz_ker, add_zero]
    let u₁_orth : b.kerᗮ := ⟨y₁.val, hker_sub y₁.property⟩
    have hbu1 : b.bOnKerOrth u₁_orth = h - a w - b y₀.val := by
      ext w'; have hw := hy1 w'; rw [hy_split, map_add, add_apply] at hw
      simp only [bOnKerOrth_apply, u₁_orth, sub_apply]; linarith
    have haw : ‖a w‖ ≤ M_a * ‖w‖ :=
      (a w).opNorm_le_bound (by positivity) fun w' ↦ Real.norm_eq_abs _ ▸ ha_bdd w w'
    have hby0 : ‖b y₀.val‖ ≤ M_b * ‖y₀‖ :=
      (b y₀.val).opNorm_le_bound (by positivity) fun w' ↦ Real.norm_eq_abs _ ▸ hb_bdd y₀.val w'
    have hβu1 : β * ‖y₁‖ ≤ ‖h‖ + M_a * ‖w‖ + M_b * ‖y₀‖ :=
      calc β * ‖y₁‖ ≤ ‖b.bOnKerOrth u₁_orth‖ := hb.mul_norm_le u₁_orth
        _ = ‖h - a w - b y₀.val‖ := by rw [hbu1]
        _ ≤ ‖h‖ + ‖a w‖ + ‖b y₀.val‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ ≤ ‖h‖ + M_a * ‖w‖ + M_b * ‖y₀‖ := by gcongr
    rw [hu₁_eq]
    calc ‖y₁‖ ≤ β⁻¹ * (‖h‖ + M_a * ‖w‖ + M_b * ‖y₀‖) := (le_inv_mul_iff₀ hβ).mpr hβu1
      _ ≤ β⁻¹ * ((‖f‖ + (M_b / δ) * ‖g₀‖) +
            M_a * (α⁻¹ * (‖f‖ + (M_b / δ) * ‖g₀‖)) +
            M_b * (κ⁻¹ * (M_b / α) * δ⁻¹ * (‖f‖ + (M_b / δ) * ‖g₀‖))) := by gcongr
      _ = (1 + M_a / α + κ⁻¹ * (M_b / α) * (M_b / δ)) * β⁻¹ *
            (‖f‖ + (M_b / δ) * ‖g₀‖) := by field_simp [hα.ne', hδ.ne', hκ.ne', hβ.ne']
  exact ⟨hw_le, hu₀_le, hu₁_le⟩

section CompleteW

variable [CompleteSpace W]

/-- **Perturbed Saddle-Point Continuous Linear Equivalence.** Under the Boffi–Brezzi–Fortin
perturbed saddle-point hypotheses, `perturbedSaddleForm a b d κ` induces a continuous linear
isomorphism `WithLp 2 (W × U) ≃L[ℝ] StrongDual ℝ (WithLp 2 (W × U))`. -/
def perturbedSaddleEquiv
    (a : W →L[ℝ] W →L[ℝ] ℝ) (b : U →L[ℝ] W →L[ℝ] ℝ) (d : U →L[ℝ] U →L[ℝ] ℝ)
    {α β δ M_a M_d κ : ℝ}
    (ha_sym : ∀ w₁ w₂ : W, a w₁ w₂ = a w₂ w₁)
    (hα : 0 < α) (ha_coer : ∀ w : W, α * ‖w‖ ^ 2 ≤ a w w)
    (hMa : 0 < M_a) (ha_bdd : ∀ w₁ w₂ : W, |a w₁ w₂| ≤ M_a * ‖w₁‖ * ‖w₂‖)
    (hd_sym : ∀ u₁ u₂ : U, d u₁ u₂ = d u₂ u₁)
    (hd_psd : ∀ u : U, 0 ≤ d u u)
    (hMd : 0 < M_d) (hd_bdd : ∀ u₁ u₂ : U, |d u₁ u₂| ≤ M_d * ‖u₁‖ * ‖u₂‖)
    (hδ : 0 < δ) (hd_coer : ∀ u₀ ∈ b.ker, δ * ‖u₀‖ ^ 2 ≤ d u₀ u₀)
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) (hκ : 0 < κ) :
    WithLp 2 (W × U) ≃L[ℝ] StrongDual ℝ (WithLp 2 (W × U)) :=
  (perturbedSaddleForm a b d κ).symmetricEquiv
    (perturbedSaddleForm_symm ha_sym hd_sym)
    (perturbedSaddleForm_satisfiesInfSupWith hα ha_coer hMa ha_bdd hd_psd hMd hd_bdd hδ
      hd_coer hb hκ).choose_spec

/-- Definitional unfolding of `ContinuousLinearMap.perturbedSaddleEquiv`. -/
lemma perturbedSaddleEquiv_def
    (a : W →L[ℝ] W →L[ℝ] ℝ) (b : U →L[ℝ] W →L[ℝ] ℝ) (d : U →L[ℝ] U →L[ℝ] ℝ)
    {α β δ M_a M_d κ : ℝ}
    (ha_sym : ∀ w₁ w₂ : W, a w₁ w₂ = a w₂ w₁)
    (hα : 0 < α) (ha_coer : ∀ w : W, α * ‖w‖ ^ 2 ≤ a w w)
    (hMa : 0 < M_a) (ha_bdd : ∀ w₁ w₂ : W, |a w₁ w₂| ≤ M_a * ‖w₁‖ * ‖w₂‖)
    (hd_sym : ∀ u₁ u₂ : U, d u₁ u₂ = d u₂ u₁)
    (hd_psd : ∀ u : U, 0 ≤ d u u)
    (hMd : 0 < M_d) (hd_bdd : ∀ u₁ u₂ : U, |d u₁ u₂| ≤ M_d * ‖u₁‖ * ‖u₂‖)
    (hδ : 0 < δ) (hd_coer : ∀ u₀ ∈ b.ker, δ * ‖u₀‖ ^ 2 ≤ d u₀ u₀)
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) (hκ : 0 < κ) :
    perturbedSaddleEquiv a b d ha_sym hα ha_coer hMa ha_bdd hd_sym hd_psd hMd hd_bdd hδ
        hd_coer hb hκ =
      (perturbedSaddleForm a b d κ).symmetricEquiv
        (perturbedSaddleForm_symm ha_sym hd_sym)
        (perturbedSaddleForm_satisfiesInfSupWith hα ha_coer hMa ha_bdd hd_psd hMd hd_bdd hδ
          hd_coer hb hκ).choose_spec := by rfl

/-- Forward application of `perturbedSaddleEquiv` agrees with `perturbedSaddleForm`. -/
@[simp, grind =]
lemma perturbedSaddleEquiv_apply
    (a : W →L[ℝ] W →L[ℝ] ℝ) (b : U →L[ℝ] W →L[ℝ] ℝ) (d : U →L[ℝ] U →L[ℝ] ℝ)
    {α β δ M_a M_d κ : ℝ}
    (ha_sym : ∀ w₁ w₂ : W, a w₁ w₂ = a w₂ w₁)
    (hα : 0 < α) (ha_coer : ∀ w : W, α * ‖w‖ ^ 2 ≤ a w w)
    (hMa : 0 < M_a) (ha_bdd : ∀ w₁ w₂ : W, |a w₁ w₂| ≤ M_a * ‖w₁‖ * ‖w₂‖)
    (hd_sym : ∀ u₁ u₂ : U, d u₁ u₂ = d u₂ u₁)
    (hd_psd : ∀ u : U, 0 ≤ d u u)
    (hMd : 0 < M_d) (hd_bdd : ∀ u₁ u₂ : U, |d u₁ u₂| ≤ M_d * ‖u₁‖ * ‖u₂‖)
    (hδ : 0 < δ) (hd_coer : ∀ u₀ ∈ b.ker, δ * ‖u₀‖ ^ 2 ≤ d u₀ u₀)
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) (hκ : 0 < κ) (x : WithLp 2 (W × U)) :
    perturbedSaddleEquiv a b d ha_sym hα ha_coer hMa ha_bdd hd_sym hd_psd hMd hd_bdd hδ
        hd_coer hb hκ x =
      perturbedSaddleForm a b d κ x := by
  rw [perturbedSaddleEquiv_def, symmetricEquiv_apply]

/-- **Perturbed Saddle-Point Existence and Uniqueness.** For every `(f, g) ∈ W' × U'` and `κ > 0`,
under the Boffi–Brezzi–Fortin perturbed saddle-point hypotheses there exists a unique `(w, u)`
solving `a w w' + b u w' = f w'` and `b u' w - κ * d u u' = -κ * g u'`. -/
theorem existsUnique_perturbedSaddle
    {a : W →L[ℝ] W →L[ℝ] ℝ} {b : U →L[ℝ] W →L[ℝ] ℝ} {d : U →L[ℝ] U →L[ℝ] ℝ}
    {α β δ M_a M_d κ : ℝ}
    (ha_sym : ∀ w₁ w₂ : W, a w₁ w₂ = a w₂ w₁)
    (hα : 0 < α) (ha_coer : ∀ w : W, α * ‖w‖ ^ 2 ≤ a w w)
    (hMa : 0 < M_a) (ha_bdd : ∀ w₁ w₂ : W, |a w₁ w₂| ≤ M_a * ‖w₁‖ * ‖w₂‖)
    (hd_sym : ∀ u₁ u₂ : U, d u₁ u₂ = d u₂ u₁)
    (hd_psd : ∀ u : U, 0 ≤ d u u)
    (hMd : 0 < M_d) (hd_bdd : ∀ u₁ u₂ : U, |d u₁ u₂| ≤ M_d * ‖u₁‖ * ‖u₂‖)
    (hδ : 0 < δ) (hd_coer : ∀ u₀ ∈ b.ker, δ * ‖u₀‖ ^ 2 ≤ d u₀ u₀)
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) (hκ : 0 < κ)
    (f : StrongDual ℝ W) (g : StrongDual ℝ U) :
    ∃! wu : W × U,
      (∀ w' : W, a wu.1 w' + b wu.2 w' = f w') ∧
      (∀ u' : U, b u' wu.1 - κ * d wu.2 u' = -κ * g u') := by
  let ℓ : StrongDual ℝ (WithLp 2 (W × U)) :=
    f.comp (WithLp.fstL 2 ℝ W U) - κ • g.comp (WithLp.sndL 2 ℝ W U)
  obtain ⟨η, hη⟩ := perturbedSaddleForm_satisfiesInfSupWith hα ha_coer hMa ha_bdd hd_psd hMd
    hd_bdd hδ hd_coer hb hκ
  obtain ⟨x, hx, huniq⟩ :=
    existsUnique_of_symmetric_satisfiesInfSupWith (perturbedSaddleForm_symm ha_sym hd_sym) hη ℓ
  have hℓ (y : WithLp 2 (W × U)) : ℓ y = f y.fst - κ * g y.snd := by simp [ℓ]
  refine ⟨(x.fst, x.snd), (perturbedSaddleForm_eq_iff a b d κ f g x).mp fun y ↦ by
      rw [hx y, hℓ y], fun wu hwu ↦ ?_⟩
  let x' : WithLp 2 (W × U) := WithLp.toLp 2 wu
  have hx' : x' = x := huniq x' fun y ↦ by
    rw [hℓ y]; exact (perturbedSaddleForm_eq_iff a b d κ f g x').mpr hwu y
  exact Prod.ext (congr_arg WithLp.fst hx') (congr_arg WithLp.snd hx')

/-- **Sharp Boffi–Brezzi–Fortin Componentwise Stability Bounds.** For any solution `(w, u)` of the
perturbed saddle-point system with `u = u₀ + u₁` (`u₀ ∈ b.ker`, `u₁ ∈ b.kerᗮ`) and restricted
functionals `g₀ = g|_{b.ker}`, `g₁ = g|_{b.kerᗮ}`, with `q_a = M_a / α`, `q_d = M_d / δ`,
`r_a = M_a / β`, and `Q = perturbedSaddleQuadConst α β δ M_a M_d κ`:
- `‖w‖ ≤ α⁻¹ * ‖f‖ + Q * ‖g₀‖ + κ * β⁻¹ * q_a * ‖g₁‖`,
- `‖u₀‖ ≤ β⁻¹ * q_d * (1 + q_a) * ‖f‖ + (δ⁻¹ + q_d * r_a * Q) * ‖g₀‖`
  `+ κ * β⁻¹ * q_a * q_d * r_a * ‖g₁‖`,
- `‖u₁‖ ≤ β⁻¹ * (1 + q_a) * ‖f‖ + r_a * Q * ‖g₀‖ + κ * β⁻¹ * q_a * r_a * ‖g₁‖`. -/
theorem norm_perturbedSaddle_bounds
    {a : W →L[ℝ] W →L[ℝ] ℝ} {b : U →L[ℝ] W →L[ℝ] ℝ} {d : U →L[ℝ] U →L[ℝ] ℝ}
    {α β δ M_a M_d κ : ℝ}
    (ha_sym : ∀ w₁ w₂ : W, a w₁ w₂ = a w₂ w₁)
    (hα : 0 < α) (ha_coer : ∀ w : W, α * ‖w‖ ^ 2 ≤ a w w)
    (hMa : 0 < M_a) (ha_bdd : ∀ w₁ w₂ : W, |a w₁ w₂| ≤ M_a * ‖w₁‖ * ‖w₂‖)
    (hd_sym : ∀ u₁ u₂ : U, d u₁ u₂ = d u₂ u₁)
    (hd_psd : ∀ u : U, 0 ≤ d u u)
    (hMd : 0 < M_d) (hd_bdd : ∀ u₁ u₂ : U, |d u₁ u₂| ≤ M_d * ‖u₁‖ * ‖u₂‖)
    (hδ : 0 < δ) (hd_coer : ∀ u₀ ∈ b.ker, δ * ‖u₀‖ ^ 2 ≤ d u₀ u₀)
    (hb : b.bOnKerOrth.SatisfiesInfSupWith β) (hκ : 0 < κ)
    {f : StrongDual ℝ W} {g : StrongDual ℝ U} {w : W} {u : U}
    (h1 : ∀ w' : W, a w w' + b u w' = f w')
    (h2 : ∀ u' : U, b u' w - κ * d u u' = -κ * g u') :
    let u₀ : b.ker := b.ker.orthogonalProjectionOnto u
    let u₁ : b.kerᗮ := b.kerᗮ.orthogonalProjectionOnto u
    let g₀ : StrongDual ℝ b.ker := g.comp b.ker.subtypeL
    let g₁ : StrongDual ℝ b.kerᗮ := g.comp b.kerᗮ.subtypeL
    let q_a := M_a / α
    let q_d := M_d / δ
    let r_a := M_a / β
    let Q := perturbedSaddleQuadConst α β δ M_a M_d κ
    ‖w‖ ≤ α⁻¹ * ‖f‖ + Q * ‖g₀‖ + κ * β⁻¹ * q_a * ‖g₁‖ ∧
      ‖u₀‖ ≤ β⁻¹ * q_d * (1 + q_a) * ‖f‖ + (δ⁻¹ + q_d * r_a * Q) * ‖g₀‖ +
        κ * β⁻¹ * q_a * q_d * r_a * ‖g₁‖ ∧
      ‖u₁‖ ≤ β⁻¹ * (1 + q_a) * ‖f‖ + r_a * Q * ‖g₀‖ + κ * β⁻¹ * q_a * r_a * ‖g₁‖ := by
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  have hβ : 0 < β := hb.pos
  let g₀ := g.comp b.ker.subtypeL; let g₁ := g.comp b.kerᗮ.subtypeL
  let g0Ext : StrongDual ℝ U := g.comp b.ker.starProjection
  let g1Ext : StrongDual ℝ U := g.comp b.kerᗮ.starProjection
  have hg_sum (u' : U) : g0Ext u' + g1Ext u' = g u' := by
    change g (b.ker.starProjection u') + g (b.kerᗮ.starProjection u') = g u'
    rw [← map_add, Submodule.starProjection_orthogonal']; simp
  have hg0_k : g0Ext.comp b.ker.subtypeL = g₀ := by ext u₀; simp [g0Ext, g₀]
  have hg0_o : g0Ext.comp b.kerᗮ.subtypeL = 0 := by
    ext u₁; simp [g0Ext, starProjection_apply_eq_zero_of_mem_orthogonal b.ker u₁.property]
  have hg1_k : g1Ext.comp b.ker.subtypeL = 0 := by
    ext u₀; simp [g1Ext, Submodule.starProjection_orthogonal_apply_eq_zero u₀.property]
  have hg1_o : g1Ext.comp b.kerᗮ.subtypeL = g₁ := by ext u₁; simp [g1Ext, g₁]
  have hzero_k : (0 : StrongDual ℝ U).comp b.ker.subtypeL = 0 := by ext; simp
  have hzero_o : (0 : StrongDual ℝ U).comp b.kerᗮ.subtypeL = 0 := by ext; simp
  obtain ⟨wu_f, hwu_f, -⟩ := existsUnique_perturbedSaddle ha_sym hα ha_coer hMa ha_bdd hd_sym
    hd_psd hMd hd_bdd hδ hd_coer hb hκ f 0
  obtain ⟨wu_0, hwu_0, -⟩ := existsUnique_perturbedSaddle ha_sym hα ha_coer hMa ha_bdd hd_sym
    hd_psd hMd hd_bdd hδ hd_coer hb hκ 0 g0Ext
  obtain ⟨wu_1, hwu_1, -⟩ := existsUnique_perturbedSaddle ha_sym hα ha_coer hMa ha_bdd hd_sym
    hd_psd hMd hd_bdd hδ hd_coer hb hκ 0 g1Ext
  have hsum_sol : (w, u) = (wu_f.1 + wu_0.1 + wu_1.1, wu_f.2 + wu_0.2 + wu_1.2) := by
    obtain ⟨wu, -, huniq⟩ := existsUnique_perturbedSaddle ha_sym hα ha_coer hMa ha_bdd hd_sym
      hd_psd hMd hd_bdd hδ hd_coer hb hκ f g
    refine (huniq (w, u) ⟨h1, h2⟩).trans (huniq _ ⟨fun w' ↦ ?_, fun u' ↦ ?_⟩).symm
    · have hf' := hwu_f.1 w'; have h0' := hwu_0.1 w'; have h1' := hwu_1.1 w'
      simp only [map_add, add_apply, zero_apply] at hf' h0' h1' ⊢; linarith
    · have hf' := hwu_f.2 u'; have h0' := hwu_0.2 u'; have h1' := hwu_1.2 u'
      have hg' := hg_sum u'
      simp only [map_add, add_apply, zero_apply] at hf' h0' h1' ⊢; nlinarith
  -- Case 1: `(f, 0)`
  obtain ⟨hwf_in, hu0f_in, hu1f_in⟩ :=
    perturbedSaddle_core_ineqs ha_coer hMa ha_bdd hd_psd hMd hd_bdd hδ hd_coer hb hκ hwu_f.1 hwu_f.2
  rw [hzero_k, hzero_o] at hwf_in; rw [hzero_k] at hu0f_in
  simp only [norm_zero, zero_mul, add_zero, mul_zero] at hwf_in
  simp only [norm_zero, mul_zero, zero_add] at hu0f_in
  have hwf : ‖wu_f.1‖ ≤ α⁻¹ * ‖f‖ := norm_le_inv_mul_of_sq hα (norm_nonneg f) hwf_in
  have hu1f : ‖b.kerᗮ.orthogonalProjectionOnto wu_f.2‖ ≤ β⁻¹ * (1 + M_a / α) * ‖f‖ :=
    hu1f_in.trans ((by gcongr : (M_a / β) * ‖wu_f.1‖ + β⁻¹ * ‖f‖ ≤
      (M_a / β) * (α⁻¹ * ‖f‖) + β⁻¹ * ‖f‖).trans_eq (by field_simp [hα.ne', hβ.ne']; ring))
  have hu0f : ‖b.ker.orthogonalProjectionOnto wu_f.2‖ ≤
      β⁻¹ * (M_d / δ) * (1 + M_a / α) * ‖f‖ :=
    hu0f_in.trans ((by gcongr : (M_d / δ) * ‖b.kerᗮ.orthogonalProjectionOnto wu_f.2‖ ≤
      (M_d / δ) * (β⁻¹ * (1 + M_a / α) * ‖f‖)).trans_eq (by ring))
  -- Case 2: `(0, g0Ext)`
  obtain ⟨hw0_in, hu00_in, hu10_in⟩ :=
    perturbedSaddle_core_ineqs ha_coer hMa ha_bdd hd_psd hMd hd_bdd hδ hd_coer hb hκ hwu_0.1 hwu_0.2
  simp only [hg0_o, hg0_k, norm_zero, zero_mul, zero_add, add_zero] at hw0_in
  simp only [hg0_k, norm_zero, mul_zero, add_zero] at hu00_in hu10_in
  let qd := M_d / δ; let ra := M_a / β; let Q := perturbedSaddleQuadConst α β δ M_a M_d κ
  have hw0 : ‖wu_0.1‖ ≤ Q * ‖g₀‖ := by
    have hquad : ‖wu_0.1‖ ^ 2 ≤
        (κ / α * (qd * ra) * ‖g₀‖) * ‖wu_0.1‖ + (κ / (α * δ) * ‖g₀‖ ^ 2) := by
      have h1' : ‖b.ker.orthogonalProjectionOnto wu_0.2‖ ≤ δ⁻¹ * ‖g₀‖ + qd * ra * ‖wu_0.1‖ :=
        hu00_in.trans ((by gcongr : δ⁻¹ * ‖g₀‖ + qd * ‖b.kerᗮ.orthogonalProjectionOnto wu_0.2‖ ≤
          δ⁻¹ * ‖g₀‖ + qd * (ra * ‖wu_0.1‖)).trans_eq (by ring))
      have h2' : α * ‖wu_0.1‖ ^ 2 ≤ κ * ‖g₀‖ * (δ⁻¹ * ‖g₀‖ + qd * ra * ‖wu_0.1‖) :=
        hw0_in.trans ((by gcongr : κ * (‖g₀‖ * ‖b.ker.orthogonalProjectionOnto wu_0.2‖) ≤
          κ * (‖g₀‖ * (δ⁻¹ * ‖g₀‖ + qd * ra * ‖wu_0.1‖))).trans_eq (by ring))
      exact ((le_div_iff₀' hα).mpr h2').trans_eq (by field_simp [hα.ne', hδ.ne']; ring)
    have hroot := le_quadratic_pos_root (by positivity) hquad
    have hdisc : (κ / α * (qd * ra) * ‖g₀‖) ^ 2 + 4 * (κ / (α * δ) * ‖g₀‖ ^ 2) =
        (κ / α * ‖g₀‖) ^ 2 * (4 * α / (κ * δ) + (qd * ra) ^ 2) := by
      field_simp [hα.ne', hδ.ne', hκ.ne']; ring
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hroot
    exact hroot.trans_eq (by
      simp only [Q, perturbedSaddleQuadConst_def, qd, ra]; field_simp [hα.ne'])
  have hu10 : ‖b.kerᗮ.orthogonalProjectionOnto wu_0.2‖ ≤ ra * Q * ‖g₀‖ :=
    hu10_in.trans ((by gcongr : ra * ‖wu_0.1‖ ≤ ra * (Q * ‖g₀‖)).trans_eq (by ring))
  have hu00 : ‖b.ker.orthogonalProjectionOnto wu_0.2‖ ≤ (δ⁻¹ + qd * ra * Q) * ‖g₀‖ :=
    hu00_in.trans ((by gcongr : δ⁻¹ * ‖g₀‖ + qd * ‖b.kerᗮ.orthogonalProjectionOnto wu_0.2‖ ≤
      δ⁻¹ * ‖g₀‖ + qd * (ra * Q * ‖g₀‖)).trans_eq (by ring))
  -- Case 3: `(0, g1Ext)`
  obtain ⟨hw1_in, hu01_in, hu11_in⟩ :=
    perturbedSaddle_core_ineqs ha_coer hMa ha_bdd hd_psd hMd hd_bdd hδ hd_coer hb hκ hwu_1.1 hwu_1.2
  simp only [hg1_k, hg1_o, norm_zero, zero_mul, zero_add] at hw1_in
  simp only [hg1_k, norm_zero, zero_add, mul_zero, add_zero] at hu01_in hu11_in
  have hw1 : ‖wu_1.1‖ ≤ κ * β⁻¹ * (M_a / α) * ‖g₁‖ := by
    have hsq : α * ‖wu_1.1‖ ^ 2 ≤ (κ * ‖g₁‖ * ra) * ‖wu_1.1‖ :=
      hw1_in.trans ((by gcongr : κ * (‖g₁‖ * ‖b.kerᗮ.orthogonalProjectionOnto wu_1.2‖) ≤
        κ * (‖g₁‖ * (ra * ‖wu_1.1‖))).trans_eq (by ring))
    exact (norm_le_inv_mul_of_sq hα (by positivity) hsq).trans_eq
      (by simp only [ra]; field_simp [hα.ne', hβ.ne'])
  have hu11 : ‖b.kerᗮ.orthogonalProjectionOnto wu_1.2‖ ≤ κ * β⁻¹ * (M_a / α) * ra * ‖g₁‖ :=
    hu11_in.trans ((by gcongr : ra * ‖wu_1.1‖ ≤ ra * (κ * β⁻¹ * (M_a / α) * ‖g₁‖)).trans_eq
      (by ring))
  have hu01 : ‖b.ker.orthogonalProjectionOnto wu_1.2‖ ≤ κ * β⁻¹ * (M_a / α) * qd * ra * ‖g₁‖ :=
    hu01_in.trans ((by gcongr : qd * ‖b.kerᗮ.orthogonalProjectionOnto wu_1.2‖ ≤
      qd * (κ * β⁻¹ * (M_a / α) * ra * ‖g₁‖)).trans_eq (by ring))
  -- Triangle inequality combining the three superposition components
  have hw_eq : w = wu_f.1 + wu_0.1 + wu_1.1 := congr_arg Prod.fst hsum_sol
  have hu_eq : u = wu_f.2 + wu_0.2 + wu_1.2 := congr_arg Prod.snd hsum_sol
  refine ⟨?_, ?_, ?_⟩
  · calc ‖w‖ ≤ ‖wu_f.1‖ + ‖wu_0.1‖ + ‖wu_1.1‖ := by
          rw [hw_eq]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ _ := by gcongr
  · calc ‖b.ker.orthogonalProjectionOnto u‖
        ≤ ‖b.ker.orthogonalProjectionOnto wu_f.2‖ + ‖b.ker.orthogonalProjectionOnto wu_0.2‖ +
            ‖b.ker.orthogonalProjectionOnto wu_1.2‖ := by
          rw [hu_eq, map_add, map_add]
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ _ := by gcongr
  · calc ‖b.kerᗮ.orthogonalProjectionOnto u‖
        ≤ ‖b.kerᗮ.orthogonalProjectionOnto wu_f.2‖ + ‖b.kerᗮ.orthogonalProjectionOnto wu_0.2‖ +
            ‖b.kerᗮ.orthogonalProjectionOnto wu_1.2‖ := by
          rw [hu_eq, map_add, map_add]
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ _ := by gcongr

end CompleteW

end PerturbedSaddleEstimates

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Standard inner-product bilinear form `(x, y) ↦ x * y` on `ℝ`, used for concrete witnesses. -/
private def realMulForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)

private lemma realMulForm_apply (x y : ℝ) : realMulForm x y = x * y := by simp [realMulForm]

/-- Positive well-posedness witness on the nontrivial Hilbert space `WithLp 2 (ℝ × ℝ)`: taking
`a = b = d = (x, y) ↦ x * y` and `κ = 1` satisfies every hypothesis of `perturbedSaddleEquiv`
(with `α = β = δ = M_a = M_d = 1`), yielding a genuine continuous linear isomorphism. -/
theorem perturbedSaddleWellPosedWitness :
    ∃ (a b d : ℝ →L[ℝ] ℝ →L[ℝ] ℝ),
      (∀ w₁ w₂, a w₁ w₂ = a w₂ w₁) ∧ (∀ w, 1 * ‖w‖ ^ 2 ≤ a w w) ∧
      (∀ w₁ w₂, |a w₁ w₂| ≤ 1 * ‖w₁‖ * ‖w₂‖) ∧ (∀ u₁ u₂, d u₁ u₂ = d u₂ u₁) ∧
      (∀ u, 0 ≤ d u u) ∧ (∀ u₁ u₂, |d u₁ u₂| ≤ 1 * ‖u₁‖ * ‖u₂‖) ∧
      (∀ u₀ ∈ b.ker, 1 * ‖u₀‖ ^ 2 ≤ d u₀ u₀) ∧ b.bOnKerOrth.SatisfiesInfSupWith 1 ∧
      (perturbedSaddleForm a b d 1).IsInvertible := by
  have hsym (x y : ℝ) : realMulForm x y = realMulForm y x := by simp [realMulForm_apply, mul_comm]
  have hcoer (x : ℝ) : 1 * ‖x‖ ^ 2 ≤ realMulForm x x := by
    rw [realMulForm_apply, one_mul, Real.norm_eq_abs, sq_abs, sq]
  have hbdd (x y : ℝ) : |realMulForm x y| ≤ 1 * ‖x‖ * ‖y‖ := by
    rw [realMulForm_apply, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hpsd (x : ℝ) : 0 ≤ realMulForm x x := realMulForm_apply x x ▸ mul_self_nonneg x
  have hb_infsup : realMulForm.bOnKerOrth.SatisfiesInfSupWith 1 := by
    rw [satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun u ↦ ?_⟩
    simpa [realMulForm_apply] using (realMulForm.bOnKerOrth u).le_opNorm 1
  refine ⟨realMulForm, realMulForm, realMulForm, hsym, hcoer, hbdd, hsym, hpsd, hbdd,
    fun u₀ _ ↦ hcoer u₀, hb_infsup, ?_⟩
  exact ⟨perturbedSaddleEquiv realMulForm realMulForm realMulForm hsym zero_lt_one hcoer
    zero_lt_one hbdd hsym hpsd zero_lt_one hbdd zero_lt_one (fun u₀ _ ↦ hcoer u₀) hb_infsup
    zero_lt_one, by ext x y; simp⟩

/-- Sharpness / failure-of-uniqueness witness when `b.ker ⊓ d.ker ≠ ⊥`: on
`EuclideanSpace ℝ (Fin 2)` with `a = inner`, `b = d = (x, y) ↦ x 0 * y 0`, and `κ = 1`, the
nonzero vector `e₁ = (0, 1)` lies in `b.ker ⊓ d.ker`, so `(0, 0)` and `(0, e₁)` are distinct
solutions of the homogeneous perturbed saddle-point system. -/
theorem perturbedSaddleNonUniqueWitness :
    ∃ (a b d : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (z : EuclideanSpace ℝ (Fin 2)),
      z ≠ 0 ∧ z ∈ b.ker ⊓ d.ker ∧
      (∀ y, perturbedSaddleForm a b d 1 (WithLp.toLp 2 (0, z)) y = 0) ∧
      ¬ (perturbedSaddleForm a b d 1).IsInvertible := by
  let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
  let b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := degenerateInfSupWitness
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by have := congr($h0 1); simp [e₁] at this
  have he₁_ker : e₁ ∈ b.ker := by rw [LinearMap.mem_ker]; ext y; simp [b, e₁]
  have hzero (y : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
      perturbedSaddleForm a b b 1 (WithLp.toLp 2 (0, e₁)) y = 0 := by simp [b, e₁]
  refine ⟨a, b, b, e₁, he₁_ne, ⟨he₁_ker, he₁_ker⟩, hzero, fun hinv ↦ ?_⟩
  have hker : perturbedSaddleForm a b b 1 (WithLp.toLp 2 (0, e₁)) = 0 := by ext y; exact hzero y
  exact he₁_ne (congr_arg WithLp.snd (hinv.injective (hker.trans (map_zero _).symm)))

/-- Concrete strict-angle witness (`0 < ξ < 1`) for `exists_norm_sub_starProjection_ge` on
`EuclideanSpace ℝ (Fin 2)`: taking `Z = span {(1, 0)}` and `W = span {(1, 1)}`, both subspaces are
closed and finite-dimensional with `W ⊓ Z = ⊥`, and every `w ∈ W` satisfies
`‖w - Z.starProjection w‖ = (1 / √2) * ‖w‖`, so `ξ = 1 / √2 ∈ (0, 1)` is sharp. -/
theorem exists_disjoint_subspace_strict_angle_witness :
    ∃ (W Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (ξ : ℝ),
      IsClosed (W : Set (EuclideanSpace ℝ (Fin 2))) ∧ W ⊓ Z = ⊥ ∧ 0 < ξ ∧ ξ < 1 ∧
      (∀ w ∈ W, ξ * ‖w‖ ≤ ‖w - Z.starProjection w‖) ∧
      ∃ w ∈ W, w ≠ 0 ∧ ‖w - Z.starProjection w‖ = ξ * ‖w‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v}
  have hWZ : W ⊓ Z = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hxW, hxZ⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxW
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hxZ
    have h1 : c = 0 := by have hcoord := congr($hd 1); simp [e₀, e₁, v] at hcoord; exact hcoord.symm
    simp [h1]
  have hproj (c : ℝ) : Z.starProjection (c • v) = c • e₀ :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem Z c (Submodule.subset_span (Set.mem_singleton e₀))) fun z hz ↦ by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [e₀, e₁, v]
  have hnorm_v : ‖v‖ = Real.sqrt 2 := by
    have hsq : ‖v‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; change ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 2
      simp [e₀, e₁, v]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg v), hsq]
  have hnorm_diff (c : ℝ) : ‖c • v - Z.starProjection (c • v)‖ = |c| := by
    rw [hproj c, ← smul_sub, norm_smul, Real.norm_eq_abs, show v - e₀ = e₁ by simp [v]]
    have he1 : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e₁]
      nlinarith [norm_nonneg e₁, sq_nonneg (‖e₁‖ - 1)]
    rw [he1, mul_one]
  let ξ : ℝ := (Real.sqrt 2)⁻¹
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hv_ne : v ≠ 0 := fun h0 ↦ by have := congr($h0 0); simp [e₀, e₁, v] at this
  refine ⟨W, Z, ξ, W.isClosed_of_finiteDimensional, hWZ, inv_pos.mpr (Real.sqrt_pos.mpr two_pos),
    inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).mpr (by norm_num)), fun w hw ↦ ?_, v,
    Submodule.subset_span (Set.mem_singleton v), hv_ne, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [hnorm_diff c, norm_smul, Real.norm_eq_abs, hnorm_v,
      show ξ * (|c| * Real.sqrt 2) = |c| by simp only [ξ]; field_simp [hne]]
  · have h1 := hnorm_diff 1; rw [one_smul, abs_one] at h1
    rw [h1, hnorm_v]; simp only [ξ]; field_simp [hne]

end Witnesses

end ContinuousLinearMap

end
