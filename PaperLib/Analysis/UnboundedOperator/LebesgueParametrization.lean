/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.RelationLebesgue

/-!
# Subspace Parametrization and Uniqueness for Lebesgue-Type Decompositions

Subspace parametrization `L ↦ ((I - P_M) T, P_M T)` of all Lebesgue-type decompositions
`T = T₁ +_op T₂` of a Hilbert-space linear relation `T : Submodule 𝕜 (E × F)`, Ando-type
uniqueness equivalence, and concrete non-vacuity witnesses on `ℝ` and `ℓ²(ℕ, ℝ)`.

## Main declarations

* `Submodule.IsRelLebesgueDecomp`, `isRelLebesgueDecomp_relRegPart_relSingPart`: Lebesgue-type
  decompositions and verification for `(T.relRegPart, T.relSingPart)`.
* `Submodule.IsRelLebesgueParam`, `isRelLebesgueParam_bot`, `relLebesgueSingSubspace`,
  `relLebesgueSingSubspace_eq_relIndet_sup`, `isClosed_relLebesgueSingSubspace`,
  `relLebesgueSingProj`, `range_relLebesgueSingProj_of_param`,
  `relLebesgueSingProj_eq_starProjection`, `relLebesgueRegOfParam`, `relLebesgueSingOfParam`,
  `relLebesgueSingProj_bot`, `relLebesgueRegOfParam_bot`, `relLebesgueSingOfParam_bot`:
  admissible parameter subspaces `L`, singular targets `M = (dom T†)ᗮ ⊔ L`, and projections.
* `Submodule.isRelLebesgueDecomp_of_param`, `relLebesgueParamOfDecomp`,
  `isRelLebesgueParam_and_eq_of_isRelLebesgueDecomp`,
  `relLebesgueParamOfDecomp_relLebesgueSingOfParam`, `relLebesgueDecompEquiv`:
  bijective parametrization of all Lebesgue-type decompositions under standard Lean axioms.
* `Submodule.existsUnique_relLebesgueDecomp_tfae`,
  `eq_relRegPart_relSingPart_of_isClosed_relDom_adjoint`: Ando-type uniqueness criterion.
* `Submodule.not_existsUnique_relLebesgueDecomp_invSuccDiagLp`,
  `existsUnique_relLebesgueDecomp_id_real`: concrete non-uniqueness and uniqueness witnesses.

## References

* S. Hassi, Z. Sebestyén, and H. S. V. de Snoo, *Lebesgue type decompositions for linear
  relations and Ando's uniqueness criterion*, Acta Sci. Math. (Szeged) 84 (2018), 465–507.
* Seppo Hassi, Henk de Snoo, *Lebesgue type decompositions and Radon-Nikodym derivatives for
  pairs of bounded linear operators*, arXiv:2103.15699 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Submodule

/-! ### Private subspace and projection helpers -/

private lemma orthogonal_sup_eq_inf_orthogonal {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (A B : Submodule 𝕜 F) :
    (A ⊔ B)ᗮ = Aᗮ ⊓ Bᗮ :=
  le_antisymm (le_inf (orthogonal_le le_sup_left) (orthogonal_le le_sup_right))
    fun x ⟨hxA, hxB⟩ ↦ (mem_orthogonal _ x).mpr fun y hy ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hy
      rw [inner_add_left, (mem_orthogonal A x).mp hxA a ha,
        (mem_orthogonal B x).mp hxB b hb, add_zero]

private lemma isClosed_sup_of_le_orthogonal {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {A B : Submodule 𝕜 F} (hA : IsClosed (A : Set F)) (hB : IsClosed (B : Set F))
    (hBA : B ≤ Aᗮ) : IsClosed ((A ⊔ B : Submodule 𝕜 F) : Set F) := by
  have : CompleteSpace ↥A := hA.completeSpace_coe
  have : CompleteSpace ↥B := hB.completeSpace_coe
  have hAB : A ≤ Bᗮ := (le_orthogonal_orthogonal A).trans (orthogonal_le hBA)
  have heq : A ⊔ B = (Aᗮ ⊓ Bᗮ)ᗮ := by
    refine le_antisymm (sup_le ((le_orthogonal_orthogonal A).trans (orthogonal_le inf_le_left))
        ((le_orthogonal_orthogonal B).trans (orthogonal_le inf_le_right))) fun x hx ↦ ?_
    let r : F := x - A.starProjection x - B.starProjection x
    have hrA : r ∈ Aᗮ :=
      Aᗮ.sub_mem (sub_starProjection_mem_orthogonal x) (hBA (B.starProjection_apply_mem x))
    have hrB : r ∈ Bᗮ := by
      rw [show r = (x - B.starProjection x) - A.starProjection x from sub_right_comm _ _ _]
      exact Bᗮ.sub_mem (sub_starProjection_mem_orthogonal x) (hAB (A.starProjection_apply_mem x))
    have hr_orth : r ∈ (Aᗮ ⊓ Bᗮ)ᗮ := (Aᗮ ⊓ Bᗮ)ᗮ.sub_mem ((Aᗮ ⊓ Bᗮ)ᗮ.sub_mem hx
      ((le_orthogonal_orthogonal A).trans (orthogonal_le inf_le_left)
        (A.starProjection_apply_mem x)))
      ((le_orthogonal_orthogonal B).trans (orthogonal_le inf_le_right)
        (B.starProjection_apply_mem x))
    have hr0 : r = 0 := (mem_bot 𝕜).mp <| (Aᗮ ⊓ Bᗮ).orthogonal_disjoint.eq_bot ▸
      (⟨⟨hrA, hrB⟩, hr_orth⟩ : r ∈ (Aᗮ ⊓ Bᗮ) ⊓ (Aᗮ ⊓ Bᗮ)ᗮ)
    have hx_eq : x = A.starProjection x + B.starProjection x := sub_eq_zero.mp <| by
      simpa only [r, sub_add_eq_sub_sub] using hr0
    exact hx_eq ▸
      mem_sup.mpr ⟨_, A.starProjection_apply_mem x, _, B.starProjection_apply_mem x, rfl⟩
  exact heq ▸ (Aᗮ ⊓ Bᗮ).isClosed_orthogonal

private lemma closure_inf_orth_eq_of_le_closure_of_finiteDim {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {D L : Submodule 𝕜 F} (hL : L ≤ D.topologicalClosure) [FiniteDimensional 𝕜 L] :
    (Lᗮ ⊓ D).topologicalClosure = Lᗮ ⊓ D.topologicalClosure := by
  let W : Submodule 𝕜 F := D.topologicalClosure
  have hW_cl : IsClosed (W : Set F) := D.isClosed_topologicalClosure
  have : CompleteSpace ↥W := hW_cl.completeSpace_coe
  let D₀ : Submodule 𝕜 ↥W := D.comap W.subtype
  let L₀ : Submodule 𝕜 ↥W := L.comap W.subtype
  have hD₀ : D₀.topologicalClosure = ⊤ := by
    rw [eq_top_iff]; rintro w -
    have hw_cl : (w : F) ∈ closure (D : Set F) := by rw [← topologicalClosure_coe]; exact w.property
    obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp hw_cl
    let v : ℕ → ↥W := fun n ↦ ⟨u n, le_topologicalClosure D (hu n)⟩
    have hvlim : Filter.Tendsto v Filter.atTop (nhds w) := tendsto_subtype_rng.mpr hulim
    rw [← SetLike.mem_coe, topologicalClosure_coe]
    exact mem_closure_of_tendsto hvlim
      (Filter.Eventually.of_forall fun n ↦ (mem_comap (f := W.subtype)).mpr (hu n))
  let e : L₀ ≃ₗ[𝕜] L :=
    { toFun := fun x ↦ ⟨(x : F), x.property⟩, invFun :=
        fun y ↦ ⟨⟨(y : F), hL y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional 𝕜 L₀ := Module.Finite.equiv e.symm
  have hL₀_orth : L₀ᗮ = Lᗮ.comap W.subtype := by
    ext w; simp only [mem_orthogonal, mem_comap, coe_subtype, L₀]
    exact ⟨fun hw y hy ↦ hw ⟨y, hL hy⟩ hy, fun hw v hv ↦ hw (v : F) hv⟩
  have hW_eq := topologicalClosure_inf_orthogonal_of_dense_of_finiteDimensional
    (D := D₀) (L := L₀) hD₀
  refine le_antisymm (topologicalClosure_minimal _ (inf_le_inf_left _ (le_topologicalClosure D))
      (L.isClosed_orthogonal.inter hW_cl)) fun y ⟨hyL, hyW⟩ ↦ ?_
  have hw : (⟨y, hyW⟩ : ↥W) ∈ closure ((D₀ ⊓ L₀ᗮ : Submodule 𝕜 ↥W) : Set ↥W) := by
    rw [← topologicalClosure_coe, hW_eq, hL₀_orth]; exact hyL
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hw
  rw [← SetLike.mem_coe, topologicalClosure_coe]
  refine mem_closure_of_tendsto (continuous_subtypeVal.continuousAt.tendsto.comp hvlim)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hvn : v n ∈ D₀ ⊓ L₀ᗮ := hv n; rw [mem_inf, hL₀_orth] at hvn; exact ⟨hvn.2, hvn.1⟩

/-! ### Lebesgue-type decompositions and parameter subspaces -/

section BasicDefs

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A pair `(T₁, T₂)` is a *Lebesgue-type decomposition* of `T` if `T = T₁ +_op T₂`, both parts
have domain `T.relDom`, their ranges are orthogonal, `T₁` is closable, and `T₂` is singular. -/
def IsRelLebesgueDecomp (T T₁ T₂ : Submodule 𝕜 (E × F)) : Prop :=
  T = T₁.relAdd T₂ ∧ T₁.relDom = T.relDom ∧ T₂.relDom = T.relDom ∧
    T₁.relRange ≤ T₂.relRangeᗮ ∧ IsRelClosable T₁ ∧ IsRelSingular T₂

theorem isRelLebesgueDecomp_def (T T₁ T₂ : Submodule 𝕜 (E × F)) :
    T.IsRelLebesgueDecomp T₁ T₂ = (T = T₁.relAdd T₂ ∧ T₁.relDom = T.relDom ∧
      T₂.relDom = T.relDom ∧ T₁.relRange ≤ T₂.relRangeᗮ ∧ IsRelClosable T₁ ∧ IsRelSingular T₂) :=
  by rfl

@[simp, grind =]
theorem isRelLebesgueDecomp_iff (T T₁ T₂ : Submodule 𝕜 (E × F)) :
    T.IsRelLebesgueDecomp T₁ T₂ ↔ (T = T₁.relAdd T₂ ∧ T₁.relDom = T.relDom ∧
      T₂.relDom = T.relDom ∧ T₁.relRange ≤ T₂.relRangeᗮ ∧ IsRelClosable T₁ ∧ IsRelSingular T₂) :=
  by exact Iff.rfl

/-- An *admissible parameter subspace* for Lebesgue-type decompositions of `T` is a closed
subspace `L ≤ cdom T†` disjoint from `dom T†` with `Lᗮ ∩ dom T†` dense in `Lᗮ ∩ cdom T†`. -/
def IsRelLebesgueParam (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) : Prop :=
  IsClosed (L : Set F) ∧ L ≤ T.adjoint.relDom.topologicalClosure ∧
    L ⊓ T.adjoint.relDom = ⊥ ∧
    (Lᗮ ⊓ T.adjoint.relDom).topologicalClosure = Lᗮ ⊓ T.adjoint.relDom.topologicalClosure

theorem isRelLebesgueParam_def (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) :
    T.IsRelLebesgueParam L = (IsClosed (L : Set F) ∧ L ≤ T.adjoint.relDom.topologicalClosure ∧
      L ⊓ T.adjoint.relDom = ⊥ ∧
      (Lᗮ ⊓ T.adjoint.relDom).topologicalClosure = Lᗮ ⊓ T.adjoint.relDom.topologicalClosure) :=
  by rfl

@[simp, grind =]
theorem isRelLebesgueParam_iff (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) :
    T.IsRelLebesgueParam L ↔ (IsClosed (L : Set F) ∧ L ≤ T.adjoint.relDom.topologicalClosure ∧
      L ⊓ T.adjoint.relDom = ⊥ ∧
      (Lᗮ ⊓ T.adjoint.relDom).topologicalClosure = Lᗮ ⊓ T.adjoint.relDom.topologicalClosure) :=
  by exact Iff.rfl

/-- The trivial subspace `⊥` is always an admissible parameter subspace. -/
theorem isRelLebesgueParam_bot (T : Submodule 𝕜 (E × F)) : T.IsRelLebesgueParam ⊥ := by
  refine ⟨by rw [bot_coe]; exact isClosed_singleton, bot_le, bot_inf_eq _, ?_⟩
  rw [bot_orthogonal_eq_top, top_inf_eq, top_inf_eq]

/-- The singular target subspace `(dom T†)ᗮ ⊔ L` associated with a parameter subspace `L`. -/
def relLebesgueSingSubspace (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) : Submodule 𝕜 F :=
  T.adjoint.relDomᗮ ⊔ L

theorem relLebesgueSingSubspace_def (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) :
    T.relLebesgueSingSubspace L = T.adjoint.relDomᗮ ⊔ L := by rfl

/-- Parameter subspace recovered from a Lebesgue-type decomposition `(T₁, T₂)`. -/
def relLebesgueParamOfDecomp (T T₂ : Submodule 𝕜 (E × F)) : Submodule 𝕜 F :=
  T₂.relRange.topologicalClosure ⊓ T.adjoint.relDom.topologicalClosure

theorem relLebesgueParamOfDecomp_def (T T₂ : Submodule 𝕜 (E × F)) :
    T.relLebesgueParamOfDecomp T₂ =
      T₂.relRange.topologicalClosure ⊓ T.adjoint.relDom.topologicalClosure := by rfl

end BasicDefs

section TargetProjections

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- If `L` is closed and contained in `cdom T†`, then `(dom T†)ᗮ ⊔ L` is closed in `F`. -/
theorem isClosed_relLebesgueSingSubspace {T : Submodule 𝕜 (E × F)} {L : Submodule 𝕜 F}
    (hL : IsClosed (L : Set F)) (hle : L ≤ T.adjoint.relDom.topologicalClosure) :
    IsClosed (T.relLebesgueSingSubspace L : Set F) := by
  rw [relLebesgueSingSubspace_def]
  exact isClosed_sup_of_le_orthogonal T.adjoint.relDom.isClosed_orthogonal hL
    (hle.trans_eq T.adjoint.relDom.orthogonal_orthogonal_eq_closure.symm)

/-- Orthogonal projection onto the closure of `T.relLebesgueSingSubspace L`. -/
def relLebesgueSingProj (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) : F →L[𝕜] F :=
  (T.relLebesgueSingSubspace L).topologicalClosure.starProjection

theorem relLebesgueSingProj_def (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) :
    T.relLebesgueSingProj L =
      (T.relLebesgueSingSubspace L).topologicalClosure.starProjection := by rfl

/-- For admissible `L`, `ran (T.relLebesgueSingProj L)` equals `T.relLebesgueSingSubspace L`. -/
theorem range_relLebesgueSingProj_of_param {T : Submodule 𝕜 (E × F)} {L : Submodule 𝕜 F}
    (hL : T.IsRelLebesgueParam L) :
    LinearMap.range (T.relLebesgueSingProj L).toLinearMap = T.relLebesgueSingSubspace L := by
  rw [relLebesgueSingProj_def, range_starProjection,
    (isClosed_relLebesgueSingSubspace hL.1 hL.2.1).submodule_topologicalClosure_eq]

/-- When `T.relLebesgueSingSubspace L` has orthogonal projection and `L` is admissible,
`T.relLebesgueSingProj L` coincides with its `starProjection`. -/
theorem relLebesgueSingProj_eq_starProjection {T : Submodule 𝕜 (E × F)} {L : Submodule 𝕜 F}
    [(T.relLebesgueSingSubspace L).HasOrthogonalProjection] (hL : T.IsRelLebesgueParam L) :
    T.relLebesgueSingProj L = (T.relLebesgueSingSubspace L).starProjection := by
  rw [relLebesgueSingProj_def, starProjection_inj]
  exact (isClosed_relLebesgueSingSubspace hL.1 hL.2.1).submodule_topologicalClosure_eq

/-- Regular part `(I - P_M) T` induced by a parameter subspace `L`. -/
def relLebesgueRegOfParam (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) : Submodule 𝕜 (E × F) :=
  T.lmCompRel (1 - T.relLebesgueSingProj L).toLinearMap

theorem relLebesgueRegOfParam_def (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) :
    T.relLebesgueRegOfParam L = T.lmCompRel (1 - T.relLebesgueSingProj L).toLinearMap := by rfl

/-- Singular part `P_M T` induced by a parameter subspace `L`. -/
def relLebesgueSingOfParam (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) : Submodule 𝕜 (E × F) :=
  T.lmCompRel (T.relLebesgueSingProj L).toLinearMap

theorem relLebesgueSingOfParam_def (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) :
    T.relLebesgueSingOfParam L = T.lmCompRel (T.relLebesgueSingProj L).toLinearMap := by rfl

private lemma relLebesgueSingSubspace_inf_closure_relDom_adjoint
    {T : Submodule 𝕜 (E × F)} {L : Submodule 𝕜 F}
    (hle : L ≤ T.adjoint.relDom.topologicalClosure) :
    T.relLebesgueSingSubspace L ⊓ T.adjoint.relDom.topologicalClosure = L := by
  rw [relLebesgueSingSubspace_def]; refine le_antisymm ?_ (le_inf le_sup_right hle)
  rintro x ⟨hxM, hxW⟩; obtain ⟨u, hu, l, hl, rfl⟩ := mem_sup.mp hxM
  have hu_W : u ∈ T.adjoint.relDom.topologicalClosure := by
    rw [show u = (u + l) - l from (add_sub_cancel_right u l).symm]
    exact T.adjoint.relDom.topologicalClosure.sub_mem hxW (hle hl)
  have hu0 : u = 0 := (mem_bot 𝕜).mp <| by
    rw [← T.adjoint.relDom.orthogonal_orthogonal_eq_closure] at hu_W
    exact T.adjoint.relDomᗮ.orthogonal_disjoint.eq_bot ▸
      (⟨hu, hu_W⟩ : u ∈ T.adjoint.relDomᗮ ⊓ T.adjoint.relDomᗮᗮ)
  simpa only [hu0, zero_add] using hl

private lemma relLebesgueSingSubspace_inf_relDom_adjoint_eq_bot
    {T : Submodule 𝕜 (E × F)} {L : Submodule 𝕜 F} (hL : T.IsRelLebesgueParam L) :
    T.relLebesgueSingSubspace L ⊓ T.adjoint.relDom = ⊥ := by
  rw [← inf_eq_right.mpr (le_topologicalClosure T.adjoint.relDom), ← inf_assoc,
    relLebesgueSingSubspace_inf_closure_relDom_adjoint hL.2.1, hL.2.2.1]

/-- Recovering the parameter from `(T.relLebesgueRegOfParam L, T.relLebesgueSingOfParam L)`
yields `L`. -/
theorem relLebesgueParamOfDecomp_relLebesgueSingOfParam
    {T : Submodule 𝕜 (E × F)} {L : Submodule 𝕜 F} (hL : T.IsRelLebesgueParam L) :
    T.relLebesgueParamOfDecomp (T.relLebesgueSingOfParam L) = L := by
  let M : Submodule 𝕜 F := T.relLebesgueSingSubspace L
  have hM_cl : IsClosed (M : Set F) := isClosed_relLebesgueSingSubspace hL.1 hL.2.1
  have : CompleteSpace ↥M := hM_cl.completeSpace_coe
  let P : F →L[𝕜] F := M.starProjection
  have hP_proj : T.relLebesgueSingProj L = P := by
    rw [relLebesgueSingProj_def, starProjection_inj, hM_cl.submodule_topologicalClosure_eq]
  let N : Submodule 𝕜 F := (T.relLebesgueSingOfParam L).relRange.topologicalClosure
  have hN_le_M : N ≤ M := topologicalClosure_minimal _ (by
    rw [relLebesgueSingOfParam_def, hP_proj, relRange_lmCompRel, ← range_starProjection M]
    exact LinearMap.map_le_range) hM_cl
  have hMN_disj : M ⊓ Nᗮ = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨hzM, hzN⟩
    have hz_ker : z ∈ T.adjoint.relKer := by
      rw [relKer_adjoint, mem_orthogonal']; intro y hy
      have hPy_N : P y ∈ N := le_topologicalClosure _ (by
        rw [relLebesgueSingOfParam_def, hP_proj, relRange_lmCompRel]; exact ⟨y, hy, rfl⟩)
      rw [← starProjection_eq_self_iff.mpr hzM, inner_starProjection_left_eq_right]
      exact (mem_orthogonal' N z).mp hzN (P y) hPy_N
    exact relLebesgueSingSubspace_inf_relDom_adjoint_eq_bot hL ▸
      (⟨hzM, mem_relDom.mpr ⟨0, mem_relKer.mp hz_ker⟩⟩ : z ∈ M ⊓ T.adjoint.relDom)
  have hN_eq_M : N = M := le_antisymm hN_le_M fun z hzM ↦ by
    have hsub : z - N.starProjection z = 0 := (mem_bot 𝕜).mp <| hMN_disj ▸
      (⟨M.sub_mem hzM (hN_le_M (N.starProjection_apply_mem z)),
        sub_starProjection_mem_orthogonal z⟩ : z - N.starProjection z ∈ M ⊓ Nᗮ)
    exact sub_eq_zero.mp hsub ▸ N.starProjection_apply_mem z
  rw [relLebesgueParamOfDecomp_def]; change N ⊓ T.adjoint.relDom.topologicalClosure = L
  rw [hN_eq_M]; exact relLebesgueSingSubspace_inf_closure_relDom_adjoint hL.2.1

end TargetProjections

/-! ### Parametrization bijection and Ando-type uniqueness criterion -/

section ParametrizationAndUniqueness

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma eq_lmCompRel_of_relAdd {T T₁ T₂ : Submodule 𝕜 (E × F)}
    (hadd : T = T₁.relAdd T₂) (hdom₁ : T₁.relDom = T.relDom) (hdom₂ : T₂.relDom = T.relDom)
    {Q : F →L[𝕜] F}
    (hQ : ∀ {x : E} {g₁ g₂ : F}, (x, g₁) ∈ T₁ → (x, g₂) ∈ T₂ → Q (g₁ + g₂) = g₁) :
    T₁ = T.lmCompRel Q.toLinearMap := le_antisymm
  (fun ⟨x, y₁⟩ hy₁ ↦ by
    obtain ⟨y₂, hy₂⟩ := mem_relDom.mp (hdom₂.symm ▸ hdom₁ ▸ mem_relDom.mpr ⟨y₁, hy₁⟩)
    exact mem_lmCompRel.mpr ⟨y₁ + y₂, hadd ▸ mem_relAdd.mpr ⟨y₁, y₂, hy₁, hy₂, rfl⟩,
      hQ hy₁ hy₂⟩)
  (fun ⟨x, z⟩ hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_lmCompRel.mp hz
    obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := mem_relAdd.mp (hadd ▸ hy)
    simpa only [ContinuousLinearMap.coe_coe, hQ hg₁ hg₂] using hg₁)

/-- The canonical parts `(T.relRegPart, T.relSingPart)` form a Lebesgue-type decomposition. -/
theorem isRelLebesgueDecomp_relRegPart_relSingPart (T : Submodule 𝕜 (E × F)) :
    T.IsRelLebesgueDecomp T.relRegPart T.relSingPart := by
  refine ⟨T.eq_relAdd_relRegPart_relSingPart, T.relDom_relRegPart, T.relDom_relSingPart, ?_,
    T.isRelClosable_relRegPart, T.isRelSingular_relSingPart⟩
  rw [relRegPart_def, relSingPart_def, relRange_lmCompRel, relRange_lmCompRel]
  calc T.relRange.map (1 - T.relSingProj).toLinearMap
      ≤ LinearMap.range (1 - T.relSingProj).toLinearMap := LinearMap.map_le_range
    _ = T.topologicalClosure.relIndetᗮ := by
      rw [range_one_sub_relSingProj, topologicalClosure_relDom_adjoint_eq_orthogonal_relIndet]
    _ = (LinearMap.range T.relSingProj.toLinearMap)ᗮ := by rw [range_relSingProj]
    _ ≤ (T.relRange.map T.relSingProj.toLinearMap)ᗮ := orthogonal_le LinearMap.map_le_range

/-- In Hilbert spaces `E` and `F`, `T.relLebesgueSingSubspace L = mul T** ⊔ L`. -/
theorem relLebesgueSingSubspace_eq_relIndet_sup (T : Submodule 𝕜 (E × F)) (L : Submodule 𝕜 F) :
    T.relLebesgueSingSubspace L = T.topologicalClosure.relIndet ⊔ L := by
  rw [relLebesgueSingSubspace_def, relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint]

/-- The singular projection for parameter `⊥` equals `T.relSingProj`. -/
@[simp]
theorem relLebesgueSingProj_bot (T : Submodule 𝕜 (E × F)) :
    T.relLebesgueSingProj ⊥ = T.relSingProj := by
  rw [relLebesgueSingProj_def, relSingProj_def, starProjection_inj,
    relLebesgueSingSubspace_eq_relIndet_sup, sup_bot_eq,
    (isClosed_relIndet_topologicalClosure T).submodule_topologicalClosure_eq]

/-- The regular part induced by parameter `⊥` equals `T.relRegPart`. -/
@[simp]
theorem relLebesgueRegOfParam_bot (T : Submodule 𝕜 (E × F)) :
    T.relLebesgueRegOfParam ⊥ = T.relRegPart := by
  rw [relLebesgueRegOfParam_def, relLebesgueSingProj_bot, relRegPart_def]

/-- The singular part induced by parameter `⊥` equals `T.relSingPart`. -/
@[simp]
theorem relLebesgueSingOfParam_bot (T : Submodule 𝕜 (E × F)) :
    T.relLebesgueSingOfParam ⊥ = T.relSingPart := by
  rw [relLebesgueSingOfParam_def, relLebesgueSingProj_bot, relSingPart_def]

/-- **Bijective parametrization (forward direction):** every admissible parameter subspace `L`
induces a Lebesgue-type decomposition `(T.relLebesgueRegOfParam L, T.relLebesgueSingOfParam L)`. -/
theorem isRelLebesgueDecomp_of_param {T : Submodule 𝕜 (E × F)} {L : Submodule 𝕜 F}
    (hL : T.IsRelLebesgueParam L) :
    T.IsRelLebesgueDecomp (T.relLebesgueRegOfParam L) (T.relLebesgueSingOfParam L) := by
  let M : Submodule 𝕜 F := T.relLebesgueSingSubspace L
  have hM_cl : IsClosed (M : Set F) := isClosed_relLebesgueSingSubspace hL.1 hL.2.1
  have : CompleteSpace ↥M := hM_cl.completeSpace_coe
  let P : F →L[𝕜] F := M.starProjection
  have hP_proj : T.relLebesgueSingProj L = P := by
    rw [relLebesgueSingProj_def, starProjection_inj, hM_cl.submodule_topologicalClosure_eq]
  have h1P_eq : 1 - P = Mᗮ.starProjection := by rw [← starProjection_orthogonal']
  have h1P_ker : LinearMap.ker (1 - P).toLinearMap = M := by
    rw [h1P_eq, ker_starProjection, orthogonal_orthogonal]
  have h1P_ran : LinearMap.range (1 - P).toLinearMap = Mᗮ := by rw [h1P_eq, range_starProjection]
  have hP_sa : IsSelfAdjoint P := isStarProjection_starProjection.isSelfAdjoint
  have hsub : T ≤ (T.relLebesgueRegOfParam L).relAdd (T.relLebesgueSingOfParam L) := by
    rw [relLebesgueRegOfParam_def, relLebesgueSingOfParam_def, hP_proj]
    exact fun ⟨x, y⟩ hxy ↦ mem_relAdd.mpr ⟨(1 - P) y, P y,
      mem_lmCompRel.mpr ⟨y, hxy, rfl⟩, mem_lmCompRel.mpr ⟨y, hxy, rfl⟩, sub_add_cancel y (P y)⟩
  have heq_add : T = (T.relLebesgueRegOfParam L).relAdd (T.relLebesgueSingOfParam L) := by
    rw [rel_eq_relAdd_iff_relIndet_le hsub (relDom_lmCompRel T _).symm
      (relDom_lmCompRel T _).symm, relLebesgueRegOfParam_def, relLebesgueSingOfParam_def,
      hP_proj, relIndet_lmCompRel, relIndet_lmCompRel]
    have hind_le : T.relIndet ≤ M := (relIndet_mono T.le_topologicalClosure).trans <| by
      rw [relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint]; exact le_sup_left
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h0 : (1 - P) y = 0 := LinearMap.mem_ker.mp (h1P_ker ▸ hind_le hy)
      change (1 - P) y ∈ T.relIndet; rw [h0]; exact zero_mem _
    · rintro _ ⟨y, hy, rfl⟩
      change P y ∈ T.relIndet
      rw [(starProjection_eq_self_iff (K := M)).mpr (hind_le hy)]; exact hy
  refine ⟨heq_add, relDom_lmCompRel T _, relDom_lmCompRel T _, ?_, ?_, ?_⟩
  · rw [relLebesgueRegOfParam_def, relLebesgueSingOfParam_def, hP_proj, relRange_lmCompRel,
      relRange_lmCompRel]
    calc T.relRange.map (1 - P).toLinearMap
        ≤ LinearMap.range (1 - P).toLinearMap := LinearMap.map_le_range
      _ = (LinearMap.range P.toLinearMap)ᗮ := by rw [h1P_ran, range_starProjection]
      _ ≤ (T.relRange.map P.toLinearMap)ᗮ := orthogonal_le LinearMap.map_le_range
  · rw [relLebesgueRegOfParam_def, hP_proj,
      isRelClosable_lmCompRel_iff_closure_range_inf_of_isClosed_range
        ((IsSelfAdjoint.one _).sub hP_sa) (h1P_ran ▸ M.isClosed_orthogonal),
      h1P_ran, M.isClosed_orthogonal.submodule_topologicalClosure_eq]
    have hM_orth : Mᗮ = Lᗮ ⊓ T.adjoint.relDom.topologicalClosure := by
      dsimp only [M]; rw [relLebesgueSingSubspace_def, orthogonal_sup_eq_inf_orthogonal,
        T.adjoint.relDom.orthogonal_orthogonal_eq_closure, inf_comm]
    rw [hM_orth, inf_assoc, inf_eq_right.mpr (le_topologicalClosure _)]; exact hL.2.2.2
  · rw [relLebesgueSingOfParam_def, hP_proj, isRelSingular_lmCompRel_iff hP_sa,
      range_starProjection M, relLebesgueSingSubspace_inf_relDom_adjoint_eq_bot hL]
    exact bot_le

/-- **Bijective parametrization (inverse construction):** every Lebesgue-type decomposition
`(T₁, T₂)` determines an admissible parameter subspace `L := T.relLebesgueParamOfDecomp T₂`
satisfying `T₂.relRange.topologicalClosure = T.relLebesgueSingSubspace L`,
`T₁ = T.relLebesgueRegOfParam L`, and `T₂ = T.relLebesgueSingOfParam L`. -/
theorem isRelLebesgueParam_and_eq_of_isRelLebesgueDecomp
    {T T₁ T₂ : Submodule 𝕜 (E × F)} (h : T.IsRelLebesgueDecomp T₁ T₂) :
    let L := T.relLebesgueParamOfDecomp T₂
    T.IsRelLebesgueParam L ∧
      T₂.relRange.topologicalClosure = T.relLebesgueSingSubspace L ∧
      T₁ = T.relLebesgueRegOfParam L ∧ T₂ = T.relLebesgueSingOfParam L := by
  intro L
  obtain ⟨hadd, hdom₁, hdom₂, horth, hclos₁, hsing₂⟩ := h
  let N : Submodule 𝕜 F := T₂.relRange.topologicalClosure
  let P_N : F →L[𝕜] F := N.starProjection
  have hT₁_le : T₁.relRange ≤ Nᗮ := by rw [orthogonal_closure]; exact horth
  have hsplit : ∀ {x : E} {g₁ g₂ : F}, (x, g₁) ∈ T₁ → (x, g₂) ∈ T₂ →
      P_N (g₁ + g₂) = g₂ ∧ (1 - P_N) (g₁ + g₂) = g₁ := fun {x} {g₁} {g₂} hg₁ hg₂ ↦ by
    have hPg₁ : P_N g₁ = 0 := by
      have hself := starProjection_eq_self_iff.mpr (hT₁_le (mem_relRange.mpr ⟨x, hg₁⟩))
      rw [starProjection_orthogonal_val] at hself; exact sub_eq_self.mp hself
    have hPg₂ : P_N g₂ = g₂ :=
      starProjection_eq_self_iff.mpr (le_topologicalClosure _ (mem_relRange.mpr ⟨x, hg₂⟩))
    have hPsum : P_N (g₁ + g₂) = g₂ := by rw [map_add, hPg₁, hPg₂, zero_add]
    exact ⟨hPsum, by change (g₁ + g₂) - P_N (g₁ + g₂) = g₁; rw [hPsum, add_sub_cancel_right]⟩
  have hT₁_eq : T₁ = T.lmCompRel (1 - P_N).toLinearMap :=
    eq_lmCompRel_of_relAdd hadd hdom₁ hdom₂ fun h1 h2 ↦ (hsplit h1 h2).2
  have hT₂_eq : T₂ = T.lmCompRel P_N.toLinearMap :=
    eq_lmCompRel_of_relAdd (hadd.trans (relAdd_comm T₁ T₂)) hdom₂ hdom₁
      fun {x} {g₂} {g₁} h2 h1 ↦ (add_comm g₁ g₂ ▸ (hsplit h1 h2).1)
  have h1PN_eq : 1 - P_N = Nᗮ.starProjection := by rw [starProjection_orthogonal']
  have hind_le_N : T.adjoint.relDomᗮ ≤ N := by
    rw [← relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint,
      ← show LinearMap.ker (1 - P_N).toLinearMap = N by
        rw [h1PN_eq, ker_starProjection, orthogonal_orthogonal]]
    exact relIndet_topologicalClosure_le_ker_of_isRelClosable_lmCompRel (hT₁_eq ▸ hclos₁)
  have hN_eq : N = T.relLebesgueSingSubspace L := by
    have hsup := sup_orthogonal_inf_of_hasOrthogonalProjection hind_le_N
    rw [T.adjoint.relDom.orthogonal_orthogonal_eq_closure, inf_comm] at hsup; exact hsup.symm
  have hPN_eq : T.relLebesgueSingProj L = P_N := by
    rw [relLebesgueSingProj_def, starProjection_inj, ← hN_eq]
    exact T₂.relRange.isClosed_topologicalClosure.submodule_topologicalClosure_eq
  have hN_disj : N ⊓ T.adjoint.relDom = ⊥ := by
    have hsing_le : N ⊓ T.adjoint.relDom ≤ T.adjoint.relKer := by
      rw [← Submodule.range_starProjection N]
      exact (isRelSingular_lmCompRel_iff
        (isStarProjection_starProjection (U := N)).isSelfAdjoint).mp (hT₂_eq ▸ hsing₂)
    rw [eq_bot_iff]; rintro z ⟨hzN, hzD⟩
    have hz_ker : z ∈ T.relRangeᗮ := relKer_adjoint T ▸ hsing_le ⟨hzN, hzD⟩
    have hz_orth : z ∈ Nᗮ := by
      rw [orthogonal_closure, mem_orthogonal']; intro w hw
      obtain ⟨x, hx⟩ := mem_relRange.mp hw
      obtain ⟨y, hy, rfl⟩ := mem_lmCompRel.mp (hT₂_eq ▸ hx)
      change ⟪z, P_N y⟫_𝕜 = 0
      rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hzN]
      exact (mem_orthogonal' T.relRange z).mp hz_ker y (mem_relRange.mpr ⟨x, hy⟩)
    exact N.orthogonal_disjoint.eq_bot ▸ (⟨hzN, hz_orth⟩ : z ∈ N ⊓ Nᗮ)
  have hN_orth : Nᗮ = Lᗮ ⊓ T.adjoint.relDom.topologicalClosure := by
    rw [hN_eq, relLebesgueSingSubspace_def, orthogonal_sup_eq_inf_orthogonal,
      T.adjoint.relDom.orthogonal_orthogonal_eq_closure, inf_comm]
  have hclos_eq : (Lᗮ ⊓ T.adjoint.relDom).topologicalClosure =
      Lᗮ ⊓ T.adjoint.relDom.topologicalClosure := by
    have h1PN_ran : LinearMap.range (1 - P_N).toLinearMap = Nᗮ := by
      rw [h1PN_eq, range_starProjection]
    have hcl := (isRelClosable_lmCompRel_iff_closure_range_inf_of_isClosed_range
      ((IsSelfAdjoint.one _).sub isStarProjection_starProjection.isSelfAdjoint)
      (h1PN_ran ▸ N.isClosed_orthogonal)).mp (hT₁_eq ▸ hclos₁)
    rw [h1PN_ran, N.isClosed_orthogonal.submodule_topologicalClosure_eq, hN_orth] at hcl
    rwa [inf_assoc, inf_eq_right.mpr (le_topologicalClosure _)] at hcl
  refine ⟨⟨T₂.relRange.isClosed_topologicalClosure.inter
    T.adjoint.relDom.isClosed_topologicalClosure, inf_le_right,
    eq_bot_iff.mpr (hN_disj ▸ inf_le_inf_right _ inf_le_left), hclos_eq⟩, hN_eq, ?_, ?_⟩
  · rw [relLebesgueRegOfParam_def, hPN_eq, hT₁_eq]
  · rw [relLebesgueSingOfParam_def, hPN_eq, hT₂_eq]

/-- Bijective equivalence between admissible parameter subspaces `L` and Lebesgue-type
decompositions `(T₁, T₂)` of `T`. -/
def relLebesgueDecompEquiv (T : Submodule 𝕜 (E × F)) :
    {L : Submodule 𝕜 F // T.IsRelLebesgueParam L} ≃
      {P : Submodule 𝕜 (E × F) × Submodule 𝕜 (E × F) // T.IsRelLebesgueDecomp P.1 P.2} where
  toFun L := ⟨(T.relLebesgueRegOfParam L.val, T.relLebesgueSingOfParam L.val),
    isRelLebesgueDecomp_of_param L.property⟩
  invFun P := ⟨T.relLebesgueParamOfDecomp P.val.2,
    (isRelLebesgueParam_and_eq_of_isRelLebesgueDecomp P.property).1⟩
  left_inv L := Subtype.ext (relLebesgueParamOfDecomp_relLebesgueSingOfParam L.property)
  right_inv P := by
    have h := isRelLebesgueParam_and_eq_of_isRelLebesgueDecomp P.property
    exact Subtype.ext (Prod.ext h.2.2.1.symm h.2.2.2.symm)

@[simp]
theorem relLebesgueDecompEquiv_apply (T : Submodule 𝕜 (E × F))
    (L : {L : Submodule 𝕜 F // T.IsRelLebesgueParam L}) :
    (T.relLebesgueDecompEquiv L).val =
      (T.relLebesgueRegOfParam L.val, T.relLebesgueSingOfParam L.val) := by rfl

@[simp]
theorem relLebesgueDecompEquiv_symm_apply (T : Submodule 𝕜 (E × F))
    (P : {P : Submodule 𝕜 (E × F) × Submodule 𝕜 (E × F) // T.IsRelLebesgueDecomp P.1 P.2}) :
    (T.relLebesgueDecompEquiv.symm P).val = T.relLebesgueParamOfDecomp P.val.2 := by rfl

/-- **Ando-type uniqueness criterion for Lebesgue-type decompositions:** five equivalent
characterizations of uniqueness for Lebesgue-type decompositions of `T`. -/
theorem existsUnique_relLebesgueDecomp_tfae (T : Submodule 𝕜 (E × F)) :
    [∃! P : Submodule 𝕜 (E × F) × Submodule 𝕜 (E × F), T.IsRelLebesgueDecomp P.1 P.2,
      ∀ L : Submodule 𝕜 F, T.IsRelLebesgueParam L → L = ⊥,
      IsClosed (T.adjoint.relDom : Set F),
      IsClosed (T.topologicalClosure.relDom : Set E),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E) (g : F), (f, g) ∈ T.relRegPart → ‖g‖ ≤ C * ‖f‖].TFAE := by
  tfae_have 1 → 2 := fun ⟨P, _, huniq⟩ L hL ↦ by
    have heq : T.relLebesgueDecompEquiv ⟨L, hL⟩ =
        T.relLebesgueDecompEquiv ⟨⊥, isRelLebesgueParam_bot T⟩ := Subtype.ext
      ((huniq _ (isRelLebesgueDecomp_of_param hL)).trans
        (huniq _ (isRelLebesgueDecomp_of_param (isRelLebesgueParam_bot T))).symm)
    exact congrArg Subtype.val (T.relLebesgueDecompEquiv.injective heq)
  tfae_have 2 → 1 := fun hbot ↦
    ⟨(T.relRegPart, T.relSingPart), isRelLebesgueDecomp_relRegPart_relSingPart T, fun P hP ↦ by
      have h := isRelLebesgueParam_and_eq_of_isRelLebesgueDecomp hP
      have hL : T.relLebesgueParamOfDecomp P.2 = ⊥ := hbot _ h.1
      exact Prod.ext (by rw [h.2.2.1, hL, relLebesgueRegOfParam_bot])
        (by rw [h.2.2.2, hL, relLebesgueSingOfParam_bot])⟩
  tfae_have 2 → 3 := fun hbot ↦ by
    by_contra hnc
    obtain ⟨L, hL_le, hL_disj, hL_dim⟩ := exists_finrank_eq_disjoint_relDom_adjoint hnc 1
    have : FiniteDimensional 𝕜 L := Module.finite_of_finrank_pos (hL_dim ▸ Nat.one_pos)
    have hL_bot : L = ⊥ := hbot L ⟨Submodule.isClosed_of_finiteDimensional L, hL_le, hL_disj,
      closure_inf_orth_eq_of_le_closure_of_finiteDim hL_le⟩
    rw [hL_bot, finrank_bot] at hL_dim; exact Nat.zero_ne_one hL_dim
  tfae_have 3 → 2 := fun hcl L hL ↦ by
    rw [← inf_eq_left.mpr (hL.2.1.trans_eq hcl.submodule_topologicalClosure_eq), hL.2.2.1]
  tfae_have 3 → 4 := (isClosed_relDom_adjoint_iff_isClosed_relDom_topologicalClosure T).mp
  tfae_have 4 → 5 := fun hcl ↦ (isBounded_relRegPart_iff_isClosed_relDom_adjoint T).mpr
    ((isClosed_relDom_adjoint_iff_isClosed_relDom_topologicalClosure T).mpr hcl)
  tfae_have 5 → 3 := (isBounded_relRegPart_iff_isClosed_relDom_adjoint T).mp
  tfae_finish

/-- When `dom T†` is closed, every Lebesgue-type decomposition of `T` coincides with
`(T.relRegPart, T.relSingPart)`. -/
theorem eq_relRegPart_relSingPart_of_isClosed_relDom_adjoint
    {T T₁ T₂ : Submodule 𝕜 (E × F)} (hcl : IsClosed (T.adjoint.relDom : Set F))
    (h : T.IsRelLebesgueDecomp T₁ T₂) :
    T₁ = T.relRegPart ∧ T₂ = T.relSingPart := by
  have hiff : IsClosed (T.adjoint.relDom : Set F) ↔
      ∀ L : Submodule 𝕜 F, T.IsRelLebesgueParam L → L = ⊥ :=
    (existsUnique_relLebesgueDecomp_tfae T).out 3 2
  have heq := isRelLebesgueParam_and_eq_of_isRelLebesgueDecomp h
  have hL : T.relLebesgueParamOfDecomp T₂ = ⊥ := hiff.mp hcl _ heq.1
  exact ⟨by rw [heq.2.2.1, hL, relLebesgueRegOfParam_bot],
    by rw [heq.2.2.2, hL, relLebesgueSingOfParam_bot]⟩

end ParametrizationAndUniqueness

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Non-uniqueness witness on `ℓ²(ℕ, ℝ)`: `L(invSuccDiagLp, id)` fails to have a unique
Lebesgue-type decomposition and admits a nontrivial parameter subspace `L ≠ ⊥`. -/
theorem not_existsUnique_relLebesgueDecomp_invSuccDiagLp :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let T : Submodule ℝ (H × H) :=
      ofOperatorPair (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℝ)).toLinearMap
        (ContinuousLinearMap.id ℝ H).toLinearMap
    ¬ (∃! P : Submodule ℝ (H × H) × Submodule ℝ (H × H), T.IsRelLebesgueDecomp P.1 P.2) ∧
      ∃ L : Submodule ℝ H, L ≠ ⊥ ∧ T.IsRelLebesgueParam L := by
  intro H T
  have hnc : ¬ IsClosed (T.adjoint.relDom : Set H) :=
    dense_relRange_and_not_isClosed_relDom_adjoint_invSuccDiagLp.2
  have hiff13 : (∃! P : Submodule ℝ (H × H) × Submodule ℝ (H × H), T.IsRelLebesgueDecomp P.1 P.2) ↔
      IsClosed (T.adjoint.relDom : Set H) := (existsUnique_relLebesgueDecomp_tfae T).out 1 3
  have hiff23 : (∀ L : Submodule ℝ H, T.IsRelLebesgueParam L → L = ⊥) ↔
      IsClosed (T.adjoint.relDom : Set H) := (existsUnique_relLebesgueDecomp_tfae T).out 2 3
  refine ⟨fun huniq ↦ hnc (hiff13.mp huniq), ?_⟩
  have hnot : ¬ ∀ L : Submodule ℝ H, T.IsRelLebesgueParam L → L = ⊥ :=
    fun hbot ↦ hnc (hiff23.mp hbot)
  push Not at hnot; obtain ⟨L, hL, hne⟩ := hnot; exact ⟨L, hne, hL⟩

/-- Uniqueness witness on `ℝ`: `(LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph` admits a unique
Lebesgue-type decomposition. -/
theorem existsUnique_relLebesgueDecomp_id_real :
    let T : Submodule ℝ (ℝ × ℝ) := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph
    ∃! P : Submodule ℝ (ℝ × ℝ) × Submodule ℝ (ℝ × ℝ), T.IsRelLebesgueDecomp P.1 P.2 := by
  intro T
  exact ((existsUnique_relLebesgueDecomp_tfae T).out 3 1).mp
    (Submodule.isClosed_of_finiteDimensional T.adjoint.relDom)

end Witnesses

end Submodule

end
