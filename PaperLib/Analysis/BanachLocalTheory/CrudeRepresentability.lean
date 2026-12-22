module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Finiteness.Cofinite
public import TauCeti.Analysis.Normed.Module.BanachMazur
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Finite Crude Representability and Local Minimality

This module develops quantitative finite crude representability and local minimality for normed
spaces:

* `NormedSpace.IsFinitelyCrudelyRepresentableWith`: every finite-dimensional subspace `E ≤ X`
  is linearly isomorphic to a subspace `F ≤ Y` with Banach--Mazur distortion `< C`.
* `NormedSpace.IsFinitelyCrudelyRepresentable`: existence of `C > 1` with `C`-finite crude
  representability.
* `NormedSpace.IsFinitelyCrudelyRepresentableInCof`: uniform `C`-finite crude representability
  in every closed finite-codimensional (`CoFG`) subspace of `Y`.
* `NormedSpace.IsLocallyMinimal`: `K`-finite crude representability in every closed
  infinite-dimensional subspace of `X`.

## Main declarations

* `Submodule.CoFG.of_comap_subtype`, `Submodule.CoFG.map_subtype`,
  `Submodule.mapLinearIsometryEquiv`, `Submodule.coe_mapLinearIsometryEquiv_apply`.
* `NormedSpace.IsFinitelyCrudelyRepresentableWith`,
  `NormedSpace.isFinitelyCrudelyRepresentableWith_def`,
  `NormedSpace.isFinitelyCrudelyRepresentableWith_iff_banachMazurDist_lt`,
  `NormedSpace.IsFinitelyCrudelyRepresentableWith.mono`,
  `NormedSpace.IsFinitelyCrudelyRepresentableWith.trans`,
  `NormedSpace.IsFinitelyCrudelyRepresentableWith.of_linearIsometry_left`,
  `NormedSpace.IsFinitelyCrudelyRepresentableWith.of_linearIsometry_right`,
  `NormedSpace.isFinitelyCrudelyRepresentableWith_self`,
  `NormedSpace.IsFinitelyCrudelyRepresentableWith.submodule_left`,
  `NormedSpace.isFinitelyCrudelyRepresentableWith_refl_iff`,
  `NormedSpace.IsFinitelyCrudelyRepresentableWith.of_finitelyRepresentable`.
* `NormedSpace.IsFinitelyCrudelyRepresentable`, `NormedSpace.isFinitelyCrudelyRepresentable_def`,
  `NormedSpace.isFinitelyCrudelyRepresentable_iff`,
  `NormedSpace.isFinitelyCrudelyRepresentable_self`,
  `NormedSpace.IsFinitelyCrudelyRepresentable.trans`,
  `NormedSpace.finitelyRepresentable_iff_forall_fcr`.
* `NormedSpace.IsFinitelyCrudelyRepresentableInCof`,
  `NormedSpace.isFinitelyCrudelyRepresentableInCof_def`,
  `NormedSpace.isFinitelyCrudelyRepresentableInCof_iff`,
  `NormedSpace.IsFinitelyCrudelyRepresentableInCof.isFinitelyCrudelyRepresentable`,
  `NormedSpace.IsFinitelyCrudelyRepresentableInCof.cof_mono`,
  `NormedSpace.isFinitelyCrudelyRepresentableInCof_of_isLocallyMinimal_of_finitelyRepresentable`.
* `NormedSpace.IsLocallyMinimal`, `NormedSpace.isLocallyMinimal_def`,
  `NormedSpace.isLocallyMinimal_iff`,
  `NormedSpace.isLocallyMinimal_iff_all_infiniteDimensional`.
* `NormedSpace.isLocallyMinimal_l2`, `NormedSpace.isFinitelyCrudelyRepresentableInCof_l2`,
  `NormedSpace.not_isFinitelyCrudelyRepresentable_l1_l2`,
  `NormedSpace.not_isLocallyMinimal_l1_prod_l2`.

## References

* François Netillard, *Almost bi-Lipschitz embeddings and proper subsets of a Banach space -- An
  extension of a theorem by M.I. Ostrovskii*, arXiv:2209.11828 (2022) (source licensed under CC
  BY 4.0).
-/

open Filter Set TauCeti Topology
open scoped ENNReal NNReal

@[expose] public section

namespace Submodule

section CoFGHelpers

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `N ≤ W` are submodules of `M`, `W.CoFG`, and `N` has finite codimension inside `W`, then
`N.CoFG` holds in `M`. -/
theorem CoFG.of_comap_subtype {N W : Submodule R M} (hNW : N ≤ W) (hW : W.CoFG)
    (hNW_cofg : (N.comap W.subtype).CoFG) : N.CoFG := by
  let f : W →ₗ[R] M ⧸ N := N.mkQ.comp W.subtype
  have hker : LinearMap.ker f = N.comap W.subtype := by ext x; simp [f]
  have hran : LinearMap.range f = W.map N.mkQ := by ext q; simp [f]
  have hfin_sub : Module.Finite R (W.map N.mkQ) := by
    have h1 : Module.Finite R (W ⧸ N.comap W.subtype) := hNW_cofg
    rw [← hker] at h1; rw [← hran]; exact Module.Finite.equiv f.quotKerEquivRange
  have hfin_quot : Module.Finite R ((M ⧸ N) ⧸ W.map N.mkQ) := by
    have h2 : Module.Finite R (M ⧸ W) := hW
    exact Module.Finite.equiv (N.quotientQuotientEquivQuotient W hNW).symm
  exact Module.Finite.of_submodule_quotient (W.map N.mkQ)

/-- A finite-codimensional submodule of a finite-codimensional submodule `W` embeds via
`W.subtype` as a finite-codimensional submodule of `M`. -/
theorem CoFG.map_subtype {W : Submodule R M} (hW : W.CoFG) {K : Submodule R W} (hK : K.CoFG) :
    (K.map W.subtype).CoFG :=
  CoFG.of_comap_subtype (Submodule.map_subtype_le (p := W) K) hW <| by
    simpa [comap_map_eq_of_injective W.subtype_injective] using hK

end CoFGHelpers

end Submodule

section SubmoduleIsometryHelpers

/-- Linear isometry equivalence between a submodule `F ≤ X` and its image `F.map f` under a
linear isometry `f : X →ₗᵢ[𝕜] Y`. -/
noncomputable def Submodule.mapLinearIsometryEquiv {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (f : X →ₗᵢ[𝕜] Y) (F : Submodule 𝕜 X) :
    F ≃ₗᵢ[𝕜] (F.map f.toLinearMap : Submodule 𝕜 Y) :=
  { F.equivMapOfInjective f.toLinearMap f.injective with
    norm_map' := fun x ↦ f.norm_map (x : X) }

/-- Evaluation of `Submodule.mapLinearIsometryEquiv` in the ambient space `Y`. -/
@[simp, grind =]
theorem Submodule.coe_mapLinearIsometryEquiv_apply {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (f : X →ₗᵢ[𝕜] Y) (F : Submodule 𝕜 X) (x : F) :
    ((F.mapLinearIsometryEquiv f x : (F.map f.toLinearMap : Submodule 𝕜 Y)) : Y) = f x :=
  rfl

private noncomputable def mapLinearIsometryEquivOfInj {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (f : X →ₗᵢ[𝕜] Y) (hf : Function.Injective f) (F : Submodule 𝕜 X) :
    F ≃ₗᵢ[𝕜] (F.map f.toLinearMap : Submodule 𝕜 Y) :=
  { F.equivMapOfInjective f.toLinearMap hf with
    norm_map' := fun x ↦ f.norm_map (x : X) }

private def submoduleTopLIE {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : (⊤ : Submodule 𝕜 X) ≃ₗᵢ[𝕜] X :=
  { Submodule.topEquiv with norm_map' := fun _ ↦ rfl }

private lemma opNorm_comp_linearIsometryEquiv {𝕜 E F F' : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F'] (T : E ≃L[𝕜] F) (e : F ≃ₗᵢ[𝕜] F') :
    ‖((T.trans e.toContinuousLinearEquiv : E ≃L[𝕜] F') : E →L[𝕜] F')‖ = ‖(T : E →L[𝕜] F)‖ ∧
      ‖((T.trans e.toContinuousLinearEquiv).symm : F' →L[𝕜] E)‖ = ‖(T.symm : F →L[𝕜] E)‖ := by
  let U := T.trans e.toContinuousLinearEquiv
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      change ‖e (T x)‖ ≤ _; rw [e.norm_map]; exact (T : E →L[𝕜] F).le_opNorm x
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa [U, e.norm_map] using (U : E →L[𝕜] F').le_opNorm x
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      change ‖T.symm (e.symm y)‖ ≤ _
      exact ((T.symm : F →L[𝕜] E).le_opNorm _).trans_eq (by rw [e.symm.norm_map])
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      calc ‖T.symm y‖ = ‖U.symm (e y)‖ := by simp [U]
        _ ≤ ‖(U.symm : F' →L[𝕜] E)‖ * ‖e y‖ := (U.symm : F' →L[𝕜] E).le_opNorm _
        _ = ‖(U.symm : F' →L[𝕜] E)‖ * ‖y‖ := by rw [e.norm_map]

private lemma opNorm_linearIsometryEquiv_comp {𝕜 E' E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E' ≃ₗᵢ[𝕜] E) (T : E ≃L[𝕜] F) :
    ‖((e.toContinuousLinearEquiv.trans T : E' ≃L[𝕜] F) : E' →L[𝕜] F)‖ = ‖(T : E →L[𝕜] F)‖ ∧
      ‖((e.toContinuousLinearEquiv.trans T).symm : F →L[𝕜] E')‖ = ‖(T.symm : F →L[𝕜] E)‖ := by
  let U := e.toContinuousLinearEquiv.trans T
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      change ‖T (e x)‖ ≤ _; exact ((T : E →L[𝕜] F).le_opNorm _).trans_eq (by rw [e.norm_map])
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      calc ‖T x‖ = ‖U (e.symm x)‖ := by simp [U]
        _ ≤ ‖(U : E' →L[𝕜] F)‖ * ‖e.symm x‖ := (U : E' →L[𝕜] F).le_opNorm _
        _ = ‖(U : E' →L[𝕜] F)‖ * ‖x‖ := by rw [e.symm.norm_map]
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      change ‖e.symm (T.symm y)‖ ≤ _; rw [e.symm.norm_map]; exact (T.symm : F →L[𝕜] E).le_opNorm y
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      have h := (U.symm : F →L[𝕜] E').le_opNorm y
      change ‖e.symm (T.symm y)‖ ≤ _ at h; simpa [e.symm.norm_map] using h

end SubmoduleIsometryHelpers

namespace NormedSpace

section FCRDefs

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (C : ℝ)
  (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A normed space `X` is **`C`-finitely crudely representable** in `Y` if every finite-dimensional
subspace `E ≤ X` is continuously linearly equivalent to a subspace `F ≤ Y` with distortion
`‖T‖ * ‖T⁻¹‖ < C`. -/
def IsFinitelyCrudelyRepresentableWith : Prop :=
  ∀ E : Submodule 𝕜 X, FiniteDimensional 𝕜 E →
    ∃ F : Submodule 𝕜 Y, ∃ T : E ≃L[𝕜] F, ‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖ < C

/-- `X` is **finitely crudely representable** in `Y` if there exists `C > 1` such that `X` is
`C`-finitely crudely representable in `Y`. -/
def IsFinitelyCrudelyRepresentable : Prop :=
  ∃ C : ℝ, 1 < C ∧ IsFinitelyCrudelyRepresentableWith 𝕜 C X Y

/-- `X` is **finitely crudely representable in the finite-codimensional subspaces** of `Y` if
there exists a uniform `C > 1` such that `X` is `C`-finitely crudely representable in every closed
`CoFG` subspace `Z ≤ Y`. -/
def IsFinitelyCrudelyRepresentableInCof : Prop :=
  ∃ C : ℝ, 1 < C ∧ ∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → Z.CoFG →
    IsFinitelyCrudelyRepresentableWith 𝕜 C X Z

end FCRDefs

section LocallyMinimalDef

variable (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A normed space `X` is **locally minimal** if there exists `K > 1` such that `X` is
`K`-finitely crudely representable in every closed infinite-dimensional subspace `Z ≤ X`. -/
def IsLocallyMinimal : Prop :=
  ∃ K : ℝ, 1 < K ∧ ∀ Z : Submodule 𝕜 X, IsClosed (Z : Set X) → ¬ FiniteDimensional 𝕜 Z →
    IsFinitelyCrudelyRepresentableWith 𝕜 K X Z

end LocallyMinimalDef

section FCRBasic

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Definitional unfolding of `NormedSpace.IsFinitelyCrudelyRepresentableWith`. -/
theorem isFinitelyCrudelyRepresentableWith_def (C : ℝ) :
    IsFinitelyCrudelyRepresentableWith 𝕜 C X Y ↔
      ∀ E : Submodule 𝕜 X, FiniteDimensional 𝕜 E →
        ∃ F : Submodule 𝕜 Y, ∃ T : E ≃L[𝕜] F,
          ‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖ < C :=
  Iff.rfl

/-- Banach--Mazur distance characterization of `NormedSpace.IsFinitelyCrudelyRepresentableWith`. -/
theorem isFinitelyCrudelyRepresentableWith_iff_banachMazurDist_lt {C : ℝ} :
    IsFinitelyCrudelyRepresentableWith 𝕜 C X Y ↔
      ∀ E : Submodule 𝕜 X, FiniteDimensional 𝕜 E →
        ∃ F : Submodule 𝕜 Y, Nonempty (E ≃L[𝕜] F) ∧ banachMazurDist 𝕜 E F < C := by
  refine ⟨fun h E hE ↦ ?_, fun h E hE ↦ ?_⟩
  · obtain ⟨F, T, hT⟩ := h E hE; exact ⟨F, ⟨T⟩, (banachMazurDist_le T).trans_lt hT⟩
  · obtain ⟨F, _, hdist⟩ := h E hE
    obtain ⟨T, hT⟩ := banachMazurDist_lt_iff.mp hdist; exact ⟨F, T, hT⟩

/-- Monotonicity of `IsFinitelyCrudelyRepresentableWith` in the distortion constant. -/
theorem IsFinitelyCrudelyRepresentableWith.mono {C C' : ℝ}
    (h : IsFinitelyCrudelyRepresentableWith 𝕜 C X Y) (hCC' : C ≤ C') :
    IsFinitelyCrudelyRepresentableWith 𝕜 C' X Y := fun E hE ↦
  let ⟨F, T, hT⟩ := h E hE; ⟨F, T, hT.trans_le hCC'⟩

/-- Transitivity of `IsFinitelyCrudelyRepresentableWith` with multiplicative constants. -/
theorem IsFinitelyCrudelyRepresentableWith.trans {C D : ℝ}
    (hXY : IsFinitelyCrudelyRepresentableWith 𝕜 C X Y)
    (hYZ : IsFinitelyCrudelyRepresentableWith 𝕜 D Y Z) :
    IsFinitelyCrudelyRepresentableWith 𝕜 (C * D) X Z := by
  intro E hE
  obtain ⟨F, T₁, hT₁⟩ := hXY E hE
  obtain ⟨G, T₂, hT₂⟩ := hYZ F T₁.toLinearEquiv.finiteDimensional
  refine ⟨G, T₁.trans T₂, ?_⟩
  have hsymm : ((T₁.trans T₂).symm : G →L[𝕜] E) =
      (T₁.symm : F →L[𝕜] E).comp (T₂.symm : G →L[𝕜] F) :=
    ContinuousLinearMap.ext fun g ↦ ContinuousLinearEquiv.symm_trans_apply T₂ T₁ g
  have hle : ‖((T₁.trans T₂ : E ≃L[𝕜] G) : E →L[𝕜] G)‖ *
      ‖((T₁.trans T₂).symm : G →L[𝕜] E)‖ ≤
      (‖(T₁ : E →L[𝕜] F)‖ * ‖(T₁.symm : F →L[𝕜] E)‖) *
        (‖(T₂ : F →L[𝕜] G)‖ * ‖(T₂.symm : G →L[𝕜] F)‖) := by
    rw [← ContinuousLinearEquiv.comp_coe, hsymm]
    calc ‖(T₂ : F →L[𝕜] G).comp (T₁ : E →L[𝕜] F)‖ *
          ‖(T₁.symm : F →L[𝕜] E).comp (T₂.symm : G →L[𝕜] F)‖
        ≤ (‖(T₂ : F →L[𝕜] G)‖ * ‖(T₁ : E →L[𝕜] F)‖) *
            (‖(T₁.symm : F →L[𝕜] E)‖ * ‖(T₂.symm : G →L[𝕜] F)‖) := by
          gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = _ := by ring
  have ha0 : 0 ≤ ‖(T₁ : E →L[𝕜] F)‖ * ‖(T₁.symm : F →L[𝕜] E)‖ := by positivity
  have hb0 : 0 ≤ ‖(T₂ : F →L[𝕜] G)‖ * ‖(T₂.symm : G →L[𝕜] F)‖ := by positivity
  calc ‖((T₁.trans T₂ : E ≃L[𝕜] G) : E →L[𝕜] G)‖ * ‖((T₁.trans T₂).symm : G →L[𝕜] E)‖
      ≤ _ := hle
    _ ≤ C * (‖(T₂ : F →L[𝕜] G)‖ * ‖(T₂.symm : G →L[𝕜] F)‖) :=
        mul_le_mul_of_nonneg_right hT₁.le hb0
    _ < C * D := mul_lt_mul_of_pos_left hT₂ (ha0.trans_lt hT₁)

private lemma ofLinearIsometryOfInjLeft {X' : Type*}
    [SeminormedAddCommGroup X'] [NormedSpace 𝕜 X'] {C : ℝ}
    (h : IsFinitelyCrudelyRepresentableWith 𝕜 C X Y) (f : X' →ₗᵢ[𝕜] X)
    (hf : Function.Injective f) :
    IsFinitelyCrudelyRepresentableWith 𝕜 C X' Y := by
  intro E' hE'
  let eE := mapLinearIsometryEquivOfInj f hf E'
  obtain ⟨F, T, hT⟩ := h (E'.map f.toLinearMap) eE.toLinearEquiv.finiteDimensional
  have hnorm := opNorm_linearIsometryEquiv_comp eE T
  refine ⟨F, eE.toContinuousLinearEquiv.trans T, ?_⟩; rwa [hnorm.1, hnorm.2]

private lemma ofLinearIsometryOfInjRight {Y' : Type*}
    [SeminormedAddCommGroup Y'] [NormedSpace 𝕜 Y'] {C : ℝ}
    (h : IsFinitelyCrudelyRepresentableWith 𝕜 C X Y) (g : Y →ₗᵢ[𝕜] Y')
    (hg : Function.Injective g) :
    IsFinitelyCrudelyRepresentableWith 𝕜 C X Y' := by
  intro E hE
  obtain ⟨F, T, hT⟩ := h E hE
  let eF := mapLinearIsometryEquivOfInj g hg F
  have hnorm := opNorm_comp_linearIsometryEquiv T eF
  refine ⟨F.map g.toLinearMap, T.trans eF.toContinuousLinearEquiv, ?_⟩; rwa [hnorm.1, hnorm.2]

/-- Self-crude finite representability for `C > 1`. -/
theorem isFinitelyCrudelyRepresentableWith_self {C : ℝ} (hC : 1 < C) :
    IsFinitelyCrudelyRepresentableWith 𝕜 C X X := fun E _ ↦ by
  refine ⟨E, ContinuousLinearEquiv.refl 𝕜 E, ?_⟩
  calc ‖(ContinuousLinearEquiv.refl 𝕜 E : E →L[𝕜] E)‖ *
        ‖((ContinuousLinearEquiv.refl 𝕜 E).symm : E →L[𝕜] E)‖
      ≤ 1 * 1 := by gcongr <;> exact ContinuousLinearMap.norm_id_le
    _ < C := by linarith

/-- Subspaces inherit `IsFinitelyCrudelyRepresentableWith` on the left. -/
theorem IsFinitelyCrudelyRepresentableWith.submodule_left {C : ℝ}
    (h : IsFinitelyCrudelyRepresentableWith 𝕜 C X Y) (W : Submodule 𝕜 X) :
    IsFinitelyCrudelyRepresentableWith 𝕜 C W Y :=
  ofLinearIsometryOfInjLeft h W.subtypeₗᵢ Subtype.coe_injective

/-- Definitional unfolding of `NormedSpace.IsFinitelyCrudelyRepresentable`. -/
theorem isFinitelyCrudelyRepresentable_def :
    IsFinitelyCrudelyRepresentable 𝕜 X Y ↔
      ∃ C : ℝ, 1 < C ∧ IsFinitelyCrudelyRepresentableWith 𝕜 C X Y :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsFinitelyCrudelyRepresentable`. -/
theorem isFinitelyCrudelyRepresentable_iff :
    IsFinitelyCrudelyRepresentable 𝕜 X Y ↔
      ∃ C : ℝ, 1 < C ∧ IsFinitelyCrudelyRepresentableWith 𝕜 C X Y :=
  Iff.rfl

/-- Every space is finitely crudely representable in itself. -/
@[simp]
theorem isFinitelyCrudelyRepresentable_self : IsFinitelyCrudelyRepresentable 𝕜 X X :=
  ⟨2, one_lt_two, isFinitelyCrudelyRepresentableWith_self one_lt_two⟩

/-- Transitivity of `IsFinitelyCrudelyRepresentable`. -/
theorem IsFinitelyCrudelyRepresentable.trans
    (hXY : IsFinitelyCrudelyRepresentable 𝕜 X Y)
    (hYZ : IsFinitelyCrudelyRepresentable 𝕜 Y Z) : IsFinitelyCrudelyRepresentable 𝕜 X Z := by
  obtain ⟨C, hC, hXY'⟩ := hXY; obtain ⟨D, hD, hYZ'⟩ := hYZ
  exact ⟨C * D, by nlinarith, hXY'.trans hYZ'⟩

/-- Definitional unfolding of `NormedSpace.IsFinitelyCrudelyRepresentableInCof`. -/
theorem isFinitelyCrudelyRepresentableInCof_def :
    IsFinitelyCrudelyRepresentableInCof 𝕜 X Y ↔
      ∃ C : ℝ, 1 < C ∧ ∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → Z.CoFG →
        IsFinitelyCrudelyRepresentableWith 𝕜 C X Z :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsFinitelyCrudelyRepresentableInCof`. -/
theorem isFinitelyCrudelyRepresentableInCof_iff :
    IsFinitelyCrudelyRepresentableInCof 𝕜 X Y ↔
      ∃ C : ℝ, 1 < C ∧ ∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → Z.CoFG →
        IsFinitelyCrudelyRepresentableWith 𝕜 C X Z :=
  Iff.rfl

/-- `IsFinitelyCrudelyRepresentableInCof` implies `IsFinitelyCrudelyRepresentable` by taking the
full subspace `⊤`. -/
theorem IsFinitelyCrudelyRepresentableInCof.isFinitelyCrudelyRepresentable
    (h : IsFinitelyCrudelyRepresentableInCof 𝕜 X Y) :
    IsFinitelyCrudelyRepresentable 𝕜 X Y := by
  obtain ⟨C, hC, hXY⟩ := h
  exact ⟨C, hC, ofLinearIsometryOfInjRight (hXY ⊤ isClosed_univ Submodule.CoFG.top)
    submoduleTopLIE.toLinearIsometry submoduleTopLIE.injective⟩

/-- `IsFinitelyCrudelyRepresentableInCof` passes to every closed finite-codimensional subspace `W`
of `Y`. -/
theorem IsFinitelyCrudelyRepresentableInCof.cof_mono
    (h : IsFinitelyCrudelyRepresentableInCof 𝕜 X Y) {W : Submodule 𝕜 Y}
    (hWc : IsClosed (W : Set Y)) (hWcofg : W.CoFG) :
    IsFinitelyCrudelyRepresentableInCof 𝕜 X W := by
  obtain ⟨C, hC, hXY⟩ := h
  refine ⟨C, hC, fun K hKc hKcofg ↦ ?_⟩
  let K' : Submodule 𝕜 Y := K.map W.subtype
  have hK'_closed : IsClosed (K' : Set Y) :=
    (IsClosed.isClosedEmbedding_subtypeVal hWc).isClosed_iff_image_isClosed.mp hKc
  have heK : K' ≃ₗᵢ[𝕜] K :=
    (mapLinearIsometryEquivOfInj W.subtypeₗᵢ Subtype.coe_injective K).symm
  exact ofLinearIsometryOfInjRight (hXY K' hK'_closed (hWcofg.map_subtype hKcofg))
    heK.toLinearIsometry heK.injective

/-- Definitional unfolding of `NormedSpace.IsLocallyMinimal`. -/
theorem isLocallyMinimal_def :
    IsLocallyMinimal 𝕜 X ↔
      ∃ K : ℝ, 1 < K ∧ ∀ Z : Submodule 𝕜 X, IsClosed (Z : Set X) → ¬ FiniteDimensional 𝕜 Z →
        IsFinitelyCrudelyRepresentableWith 𝕜 K X Z :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsLocallyMinimal`. -/
theorem isLocallyMinimal_iff :
    IsLocallyMinimal 𝕜 X ↔
      ∃ K : ℝ, 1 < K ∧ ∀ Z : Submodule 𝕜 X, IsClosed (Z : Set X) → ¬ FiniteDimensional 𝕜 Z →
        IsFinitelyCrudelyRepresentableWith 𝕜 K X Z :=
  Iff.rfl

end FCRBasic

section NormedBridge

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Pullback along a linear isometry on the left preserves `IsFinitelyCrudelyRepresentableWith`. -/
theorem IsFinitelyCrudelyRepresentableWith.of_linearIsometry_left {X' : Type*}
    [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] {C : ℝ}
    (h : IsFinitelyCrudelyRepresentableWith 𝕜 C X Y) (f : X' →ₗᵢ[𝕜] X) :
    IsFinitelyCrudelyRepresentableWith 𝕜 C X' Y :=
  ofLinearIsometryOfInjLeft h f f.injective

/-- Pushforward along a linear isometry on the right preserves
`IsFinitelyCrudelyRepresentableWith`. -/
theorem IsFinitelyCrudelyRepresentableWith.of_linearIsometry_right {Y' : Type*}
    [SeminormedAddCommGroup Y'] [NormedSpace 𝕜 Y'] {C : ℝ}
    (h : IsFinitelyCrudelyRepresentableWith 𝕜 C X Y) (g : Y →ₗᵢ[𝕜] Y') :
    IsFinitelyCrudelyRepresentableWith 𝕜 C X Y' :=
  ofLinearIsometryOfInjRight h g g.injective

/-- Self-crude finite representability characterization for nontrivial normed spaces. -/
@[simp, grind =]
theorem isFinitelyCrudelyRepresentableWith_refl_iff [Nontrivial X] {C : ℝ} :
    IsFinitelyCrudelyRepresentableWith 𝕜 C X X ↔ 1 < C := by
  refine ⟨fun h ↦ ?_, isFinitelyCrudelyRepresentableWith_self⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let E : Submodule 𝕜 X := Submodule.span 𝕜 {x}
  have hE_fin : FiniteDimensional 𝕜 E := FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton x)
  have hE_nontriv : Nontrivial E := ⟨⟨⟨x, Submodule.subset_span (Set.mem_singleton x)⟩, 0,
    fun h0 ↦ hx (congrArg Subtype.val h0)⟩⟩
  obtain ⟨F, T, hT⟩ := h E hE_fin
  exact (one_le_banachMazurDist ⟨T⟩).trans_lt ((banachMazurDist_le T).trans_lt hT)

/-- Finite representability implies `C`-finitely crudely representable for every `C > 1`. -/
theorem IsFinitelyCrudelyRepresentableWith.of_finitelyRepresentable
    (h : FinitelyRepresentable 𝕜 X Y) {C : ℝ} (hC : 1 < C) :
    IsFinitelyCrudelyRepresentableWith 𝕜 C X Y := by
  intro E hE
  set δ : ℝ := (C - 1) / (C + 2) with hδ_def
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ1 : 0 < 1 - δ := by
    rw [hδ_def, show 1 - (C - 1) / (C + 2) = 3 / (C + 2) by
      field_simp [show C + 2 ≠ 0 by linarith]; ring]
    positivity
  obtain ⟨T, hT⟩ := h.exists_continuousLinearMap E hδ
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx ↦
    norm_eq_zero.1 <| by
      have hlow := (hT x).1; rw [hx, norm_zero] at hlow; nlinarith [norm_nonneg x]
  let R : Submodule 𝕜 Y := LinearMap.range (T : E →ₗ[𝕜] Y)
  let e₀ : E ≃ₗ[𝕜] R := LinearEquiv.ofInjective (T : E →ₗ[𝕜] Y) hinj
  have he (x : E) : ‖e₀ x‖ = ‖T x‖ := by simp [e₀, R, ← Submodule.norm_coe]
  have hto (x : E) : ‖e₀ x‖ ≤ (1 + δ) * ‖x‖ := by simpa [he] using (hT x).2
  have hinv (y : R) : ‖e₀.symm y‖ ≤ (1 - δ)⁻¹ * ‖y‖ := by
    obtain ⟨x, rfl⟩ := e₀.surjective y; simpa [he, le_inv_mul_iff₀ hδ1] using (hT x).1
  let e : E ≃L[𝕜] R := e₀.toContinuousLinearEquivOfBounds (1 + δ) (1 - δ)⁻¹ hto hinv
  have h₁ : ‖(e : E →L[𝕜] R)‖ ≤ 1 + δ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hto
  have h₂ : ‖(e.symm : R →L[𝕜] E)‖ ≤ (1 - δ)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hinv
  refine ⟨R, e, ?_⟩
  calc ‖(e : E →L[𝕜] R)‖ * ‖(e.symm : R →L[𝕜] E)‖
      ≤ (1 + δ) * (1 - δ)⁻¹ := by gcongr
    _ < C := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hδ1, hδ_def]
      have hpos : 0 < C + 2 := by linarith
      field_simp [hpos.ne']; nlinarith

/-- If `Y` is locally minimal and infinite-dimensional, and `X` is finitely representable in `Y`,
then `X` is finitely crudely representable in the closed `CoFG` subspaces of `Y`. -/
theorem isFinitelyCrudelyRepresentableInCof_of_isLocallyMinimal_of_finitelyRepresentable
    (hY_inf : ¬ FiniteDimensional 𝕜 Y) (hY_min : IsLocallyMinimal 𝕜 Y)
    (hXY : FinitelyRepresentable 𝕜 X Y) :
    IsFinitelyCrudelyRepresentableInCof 𝕜 X Y := by
  obtain ⟨K, hK, hYK⟩ := hY_min
  refine ⟨2 * K, by linarith, fun Z hZc _ ↦ ?_⟩
  have hZ_inf : ¬ FiniteDimensional 𝕜 Z := fun _ ↦ hY_inf (Module.Finite.of_submodule_quotient Z)
  exact (IsFinitelyCrudelyRepresentableWith.of_finitelyRepresentable hXY one_lt_two).trans
    (hYK Z hZc hZ_inf)

end NormedBridge

section DenselyNormedBridge

variable {𝕜 X Y : Type*} [DenselyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Over a densely normed field (`ℝ`, `ℂ`, `ℚ`), finite representability is equivalent to
`C`-finitely crudely representable for every `C > 1`. -/
theorem finitelyRepresentable_iff_forall_fcr :
    FinitelyRepresentable 𝕜 X Y ↔
      ∀ C : ℝ, 1 < C → IsFinitelyCrudelyRepresentableWith 𝕜 C X Y := by
  refine ⟨fun h C hC ↦ IsFinitelyCrudelyRepresentableWith.of_finitelyRepresentable h hC, fun h ↦ ?_⟩
  rw [finitelyRepresentable_iff_banachMazurDist_lt]
  intro E hE ε hε
  exact isFinitelyCrudelyRepresentableWith_iff_banachMazurDist_lt.mp (h (1 + ε) (by linarith)) E hE

end DenselyNormedBridge

section LocallyMinimalAll

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Local minimality holds with constant `K` on all closed infinite-dimensional subspaces if and
only if it holds with the same constant `K` on all (not necessarily closed) infinite-dimensional
subspaces. -/
theorem isLocallyMinimal_iff_all_infiniteDimensional :
    IsLocallyMinimal 𝕜 X ↔
      ∃ K : ℝ, 1 < K ∧ ∀ Z : Submodule 𝕜 X, ¬ FiniteDimensional 𝕜 Z →
        IsFinitelyCrudelyRepresentableWith 𝕜 K X Z := by
  refine ⟨fun ⟨K, hK, hXK⟩ ↦ ⟨K, hK, fun Z hZ_inf ↦ ?_⟩,
    fun ⟨K, hK, hXZ⟩ ↦ ⟨K, hK, fun Z _ hZ_inf ↦ hXZ Z hZ_inf⟩⟩
  let Zbar : Submodule 𝕜 X := Z.topologicalClosure
  have hZbar_inf : ¬ FiniteDimensional 𝕜 Zbar := fun _ ↦
    hZ_inf (Module.Finite.of_injective (Submodule.inclusion Z.le_topologicalClosure)
      (Submodule.inclusion_injective _))
  have hXKZbar := hXK Zbar Z.isClosed_topologicalClosure hZbar_inf
  let ιZ : Z →ₗᵢ[𝕜] Zbar :=
    { toLinearMap := Submodule.inclusion Z.le_topologicalClosure, norm_map' := fun _ ↦ rfl }
  have hιZ_dense : DenseRange ιZ := by
    rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
    intro x hx; rw [Submodule.topologicalClosure_coe] at hx
    have hrange : Set.range (Subtype.val ∘ ⇑ιZ) = (Z : Set X) := by
      ext y; simp only [Set.mem_range, Function.comp_apply, SetLike.mem_coe]
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
    exact hrange.symm ▸ hx
  have hFR : FinitelyRepresentable 𝕜 Zbar Z := ιZ.finitelyRepresentable_of_denseRange hιZ_dense
  intro E hE
  obtain ⟨Fbar, T₁, hT₁⟩ := hXKZbar E hE
  let p : ℝ := ‖(T₁ : E →L[𝕜] Fbar)‖ * ‖(T₁.symm : Fbar →L[𝕜] E)‖
  have hp0 : 0 ≤ p := by positivity
  let C' : ℝ := if p = 0 then 2 else (1 + K / p) / 2
  have hC'1 : 1 < C' := by
    by_cases hp : p = 0
    · simp [C', hp]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hK_gt : 1 < K / p := (one_lt_div hp_pos).mpr hT₁
      simp [C', hp]; linarith
  have hpC' : p * C' < K := by
    by_cases hp : p = 0
    · simp [hp]; linarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      simp only [C', hp, ↓reduceIte]
      rw [show p * ((1 + K / p) / 2) = (p + K) / 2 by field_simp [hp_pos.ne']]
      linarith
  obtain ⟨F, T₂, hT₂⟩ := (IsFinitelyCrudelyRepresentableWith.of_finitelyRepresentable hFR hC'1)
    Fbar T₁.toLinearEquiv.finiteDimensional
  refine ⟨F, T₁.trans T₂, ?_⟩
  have hsymm : ((T₁.trans T₂).symm : F →L[𝕜] E) =
      (T₁.symm : Fbar →L[𝕜] E).comp (T₂.symm : F →L[𝕜] Fbar) :=
    ContinuousLinearMap.ext fun f ↦ ContinuousLinearEquiv.symm_trans_apply T₂ T₁ f
  have hle : ‖((T₁.trans T₂ : E ≃L[𝕜] F) : E →L[𝕜] F)‖ *
      ‖((T₁.trans T₂).symm : F →L[𝕜] E)‖ ≤
      p * (‖(T₂ : Fbar →L[𝕜] F)‖ * ‖(T₂.symm : F →L[𝕜] Fbar)‖) := by
    rw [← ContinuousLinearEquiv.comp_coe, hsymm]
    calc ‖(T₂ : Fbar →L[𝕜] F).comp (T₁ : E →L[𝕜] Fbar)‖ *
          ‖(T₁.symm : Fbar →L[𝕜] E).comp (T₂.symm : F →L[𝕜] Fbar)‖
        ≤ (‖(T₂ : Fbar →L[𝕜] F)‖ * ‖(T₁ : E →L[𝕜] Fbar)‖) *
            (‖(T₁.symm : Fbar →L[𝕜] E)‖ * ‖(T₂.symm : F →L[𝕜] Fbar)‖) := by
          gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = _ := by dsimp [p]; ring
  exact hle.trans_lt ((mul_le_mul_of_nonneg_left hT₂.le hp0).trans_lt hpC')

end LocallyMinimalAll

section Witnesses

private lemma exists_submodule_finrank_eq {𝕜 Z : Type*} [Field 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    (hZ : ¬ FiniteDimensional 𝕜 Z) :
    ∀ n : ℕ, ∃ F : Submodule 𝕜 Z, FiniteDimensional 𝕜 F ∧ Module.finrank 𝕜 F = n
  | 0 => ⟨⊥, inferInstance, by simp⟩
  | n + 1 => by
    obtain ⟨F, hF_fin, hF_dim⟩ := exists_submodule_finrank_eq hZ n
    have hF_ne_top : F ≠ ⊤ := fun htop ↦ hZ (by
      have hfin : Module.Finite 𝕜 (⊤ : Submodule 𝕜 Z) := htop ▸ hF_fin
      exact Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := Z)))
    obtain ⟨z, hz⟩ : ∃ z : Z, z ∉ F := by
      by_contra hnone; push Not at hnone; exact hF_ne_top (eq_top_iff.mpr fun x _ ↦ hnone x)
    let L : Submodule 𝕜 Z := Submodule.span 𝕜 {z}
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ F.zero_mem)
    have hdisj : Disjoint F L := by
      rw [Submodule.disjoint_def]; intro y hyF hyL
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyL
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; apply hz
        have hmem := F.smul_mem c⁻¹ hyF
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
    have hdim_sup : Module.finrank 𝕜 (F ⊔ L : Submodule 𝕜 Z) = n + 1 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq F L
      rw [hdisj.eq_bot, finrank_bot, add_zero, hF_dim, finrank_span_singleton hz0] at hsum
      exact hsum
    exact ⟨F ⊔ L, Submodule.finiteDimensional_sup F L, hdim_sup⟩

private lemma isLocallyMinimal_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : IsLocallyMinimal 𝕜 H := by
  refine ⟨2, one_lt_two, fun Z _ hZ_inf E hE ↦ ?_⟩
  obtain ⟨F, hF_fin, hF_dim⟩ := exists_submodule_finrank_eq hZ_inf (Module.finrank 𝕜 E)
  let Tlie : E ≃ₗᵢ[𝕜] F :=
    (stdOrthonormalBasis 𝕜 E).repr.trans
      (((stdOrthonormalBasis 𝕜 F).reindex (finCongr hF_dim)).repr.symm)
  refine ⟨F, Tlie.toContinuousLinearEquiv, ?_⟩
  calc ‖(Tlie.toContinuousLinearEquiv : E →L[𝕜] F)‖ *
        ‖(Tlie.toContinuousLinearEquiv.symm : F →L[𝕜] E)‖
      ≤ 1 * 1 := by
        gcongr
        · exact Tlie.toLinearIsometry.norm_toContinuousLinearMap_le
        · exact Tlie.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    _ < 2 := by norm_num

/-- Positive non-vacuity witness: `ℓ^2(ℕ, 𝕜)` is locally minimal. -/
theorem isLocallyMinimal_l2 (𝕜 : Type*) [RCLike 𝕜] :
    IsLocallyMinimal 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  isLocallyMinimal_of_innerProductSpace

/-- Positive non-vacuity witness: `ℓ^2(ℕ, 𝕜)` is finitely crudely representable in all closed
finite-codimensional subspaces of itself. -/
theorem isFinitelyCrudelyRepresentableInCof_l2 (𝕜 : Type*) [RCLike 𝕜] :
    IsFinitelyCrudelyRepresentableInCof 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  have hinf : ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := fun _ ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := 𝕜)).finite
  exact isFinitelyCrudelyRepresentableInCof_of_isLocallyMinimal_of_finitelyRepresentable
    hinf (isLocallyMinimal_l2 𝕜) (FinitelyRepresentable.refl 𝕜 _)

private lemma exists_sign_sum_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n : ℕ) (v : Fin n → H) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ‖∑ i, s i • v i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨s', hs', hle'⟩ := ih (Fin.init v)
    let w : H := ∑ i : Fin k, s' i • v i.castSucc
    have hpara := parallelogram_law_with_norm ℝ w (v (Fin.last k))
    have hinit : ∑ i : Fin k, ‖Fin.init v i‖ ^ 2 = ∑ i : Fin k, ‖v i.castSucc‖ ^ 2 := rfl
    have hsum_init : (∑ i : Fin k, s' i • Fin.init v i) = w := rfl
    rw [hinit, hsum_init] at hle'
    by_cases hcmp : ‖w + v (Fin.last k)‖ ^ 2 ≤ ‖w - v (Fin.last k)‖ ^ 2
    · refine ⟨Fin.snoc (α := fun _ ↦ ℝ) s' 1, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · left; exact Fin.snoc_last (α := fun _ ↦ ℝ) 1 s'
        · rw [Fin.snoc_castSucc (α := fun _ ↦ ℝ)]; exact hs' j
      · have hsum : (∑ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ ℝ) s' 1 i • v i) =
            w + v (Fin.last k) := by rw [Fin.sum_univ_castSucc]; simp [w]
        rw [hsum, Fin.sum_univ_castSucc]; linarith
    · push Not at hcmp
      refine ⟨Fin.snoc (α := fun _ ↦ ℝ) s' (-1), fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · right; exact Fin.snoc_last (α := fun _ ↦ ℝ) (-1) s'
        · rw [Fin.snoc_castSucc (α := fun _ ↦ ℝ)]; exact hs' j
      · have hsum : (∑ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ ℝ) s' (-1) i • v i) =
            w - v (Fin.last k) := by rw [Fin.sum_univ_castSucc]; simp [w, sub_eq_add_neg]
        rw [hsum, Fin.sum_univ_castSucc]; linarith

/-- Helper obstruction for `ℓ^1`-sign averages inside any real inner-product space. -/
theorem not_exists_sign_lower_bound_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : C ^ 2 < n)
    (v : Fin n → H) (hv : ∀ i, ‖v i‖ ≤ C)
    (hlb : ∀ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) → (n : ℝ) ≤ ‖∑ i, s i • v i‖) :
    False := by
  obtain ⟨s, hs, hsq⟩ := exists_sign_sum_sq_le n v
  have h1 : (n : ℝ) ≤ ‖∑ i, s i • v i‖ := hlb s hs
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_sq : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (n : ℝ) * C ^ 2 := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ∑ _i : Fin n, C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
      _ = (n : ℝ) * C ^ 2 := by simp
  have hcontra : (n : ℝ) ^ 2 ≤ (n : ℝ) * C ^ 2 := by nlinarith
  nlinarith

private lemma norm_sum_sign_single_l1 {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ‖∑ i : Fin n, s i • lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) i.val (1 : ℝ)‖ = n := by
  let g := ∑ i : Fin n, lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) i.val (s i)
  have heq : ∑ i : Fin n, s i • lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) i.val (1 : ℝ) = g := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext k
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
    by_cases hki : k = i.val
    · subst hki; simp
    · simp [Pi.single_eq_of_ne hki]
  rw [heq]
  have hhas : HasSum (fun k : ℕ ↦ ‖g k‖) ‖g‖ := lp.hasSum_norm_one g
  have hvan : ∀ k ∉ Finset.range n, ‖g k‖ = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    have hzero : g k = 0 := by
      dsimp [g]; rw [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [lp.coeFn_single]; exact Pi.single_eq_of_ne (i.isLt.trans_le hk).ne' _
    rw [hzero, norm_zero]
  have hfin : HasSum (fun k : ℕ ↦ ‖g k‖) (∑ k ∈ Finset.range n, ‖g k‖) :=
    hasSum_sum_of_ne_finset_zero hvan
  rw [hhas.unique hfin, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ i : Fin n, ‖g i.val‖ = 1 := fun i ↦ by
    have hcoord : g i.val = s i := by
      dsimp [g]; rw [FunLike.coe_sum, Finset.sum_apply]
      have hsingle : ∀ m : Fin n,
          (lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) m.val (s m) : ℕ → ℝ) i.val =
            if m = i then s i else 0 := fun m ↦ by
        rw [lp.coeFn_single]
        by_cases hm : m = i
        · subst hm; simp
        · have hne : i.val ≠ m.val := fun heq ↦ hm (Fin.ext heq.symm)
          simp [hm, Pi.single_eq_of_ne hne]
      rw [Finset.sum_congr rfl fun m _ ↦ hsingle m, Finset.sum_ite_eq']
      simp
    rw [hcoord]; rcases hs i with hi | hi <;> simp [hi]
  simp [hterm]

/-- Negative non-vacuity witness: `ℓ^1(ℕ, ℝ)` is not finitely crudely representable in
`ℓ^2(ℕ, ℝ)`. -/
theorem not_isFinitelyCrudelyRepresentable_l1_l2 :
    ¬ IsFinitelyCrudelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2) := by
  rintro ⟨C, hC, hCR⟩
  let n : ℕ := Nat.ceil (C ^ 2) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hC2_lt_n : C ^ 2 < n := by
    have hceil : C ^ 2 ≤ Nat.ceil (C ^ 2) := Nat.le_ceil _
    have hnat : ((Nat.ceil (C ^ 2) : ℕ) : ℝ) < n := by exact_mod_cast Nat.lt_succ_self _
    linarith
  let E : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    Submodule.span ℝ (Set.range fun i : Fin n ↦
      lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.val (1 : ℝ))
  have hE_fin : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨F, T, hT⟩ := hCR E hE_fin
  let e : Fin n → E := fun i ↦
    ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.val (1 : ℝ), Submodule.subset_span ⟨i, rfl⟩⟩
  let c : ℝ := ‖(T.symm : F →L[ℝ] E)‖
  let v : Fin n → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ c • (T (e i) : lp (fun _ : ℕ ↦ ℝ) 2)
  refine not_exists_sign_lower_bound_inner hn_pos hC2_lt_n v (fun i ↦ ?_) (fun s hs ↦ ?_)
  · have hc0 : 0 ≤ c := norm_nonneg (T.symm : F →L[ℝ] E)
    have hei : ‖e i‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) i.val (1 : ℝ)‖ = 1; simp
    calc ‖v i‖ = c * ‖T (e i)‖ := by simp [v, norm_smul, abs_of_nonneg hc0]
      _ ≤ c * (‖(T : E →L[ℝ] F)‖ * ‖e i‖) := by gcongr; exact (T : E →L[ℝ] F).le_opNorm _
      _ = ‖(T : E →L[ℝ] F)‖ * c := by rw [hei, mul_one, mul_comm]
      _ ≤ C := hT.le
  · have hsum_v : ∑ i, s i • v i = c • (T (∑ i, s i • e i) : lp (fun _ : ℕ ↦ ℝ) 2) := by
      rw [map_sum, Submodule.coe_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, SetLike.val_smul, smul_comm]
    have hnorm_e : ‖∑ i, s i • e i‖ = n := by
      have hval : ((∑ i, s i • e i : E) : lp (fun _ : ℕ ↦ ℝ) 1) =
          ∑ i : Fin n, s i • lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) i.val (1 : ℝ) := by
        simp [e]
      rw [← Submodule.norm_coe, hval]
      exact norm_sum_sign_single_l1 s hs
    have hc0 : 0 ≤ c := norm_nonneg (T.symm : F →L[ℝ] E)
    rw [hsum_v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, Submodule.norm_coe]
    calc (n : ℝ) = ‖∑ i, s i • e i‖ := hnorm_e.symm
      _ = ‖T.symm (T (∑ i, s i • e i))‖ := by simp
      _ ≤ c * ‖T (∑ i, s i • e i)‖ := (T.symm : F →L[ℝ] E).le_opNorm _

/-- Negative non-vacuity witness: `ℓ^1(ℕ, ℝ) × ℓ^2(ℕ, ℝ)` is not locally minimal. -/
theorem not_isLocallyMinimal_l1_prod_l2 :
    ¬ IsLocallyMinimal ℝ (lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 2) := by
  rintro ⟨K, hK, hmin⟩
  let fstCLM : (lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    ContinuousLinearMap.fst ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2)
  let Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 2) :=
    LinearMap.ker fstCLM.toLinearMap
  have hZc : IsClosed (Z : Set (lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 2)) :=
    fstCLM.isClosed_ker
  let eZ : lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ] Z :=
    { toFun := fun y ↦ ⟨(0, y), rfl⟩, invFun := fun z ↦ z.val.2,
      map_add' := fun x y ↦ Subtype.ext (Prod.ext (add_zero (0 : lp (fun _ : ℕ ↦ ℝ) 1)).symm rfl),
      map_smul' := fun c y ↦ Subtype.ext (Prod.ext (smul_zero c).symm rfl),
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl),
      norm_map' := fun y ↦ by
        change max ‖(0 : lp (fun _ : ℕ ↦ ℝ) 1)‖ ‖y‖ = ‖y‖
        simp [norm_zero] }
  have hZ_inf : ¬ FiniteDimensional ℝ Z := fun hZ_fin ↦ by
    let _ := hZ_fin
    let _ : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := eZ.symm.toLinearEquiv.finiteDimensional
    exact Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)).finite
  let f1 : lp (fun _ : ℕ ↦ ℝ) 1 →ₗᵢ[ℝ] (lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 2) :=
    { toFun := fun x ↦ (x, 0),
      map_add' := fun x y ↦ Prod.ext rfl (add_zero (0 : lp (fun _ : ℕ ↦ ℝ) 2)).symm,
      map_smul' := fun c x ↦ Prod.ext rfl (smul_zero c).symm,
      norm_map' := fun x ↦ by
        change max ‖x‖ ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖ = ‖x‖
        simp [norm_zero] }
  have h12 : IsFinitelyCrudelyRepresentableWith ℝ K
      (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ((hmin Z hZc hZ_inf).of_linearIsometry_left f1).of_linearIsometry_right
      eZ.symm.toLinearIsometry
  exact not_isFinitelyCrudelyRepresentable_l1_l2 ⟨K, hK, h12⟩

end Witnesses

end NormedSpace
