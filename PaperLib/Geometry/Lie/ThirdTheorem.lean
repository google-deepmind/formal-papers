/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import PaperLib.Geometry.Lie.Cohomology.Semidirect
public import TauCeti.Geometry.Lie.Functor

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Analysis.Convex.Contractible
import PaperLib.Geometry.Lie.SecondTheorem
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.Lie.SemiDirect.Basic
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.UniversalCover.Existence
import TauCeti.Geometry.Manifold.Algebra.TypeTags

/-!
# Integration of Lie Derivation Actions and Lie's Third Theorem

This module develops the global integration of Lie algebra derivation actions to smooth Lie group
automorphism actions and proves Lie's third theorem for finite-dimensional real Lie algebras under
standard Lean axioms:

1. **Integration of Lie derivation homomorphisms**
   (`PaperLib.LieGroup.smoothAutHomOfLieDerivationHom`):
   every Lie algebra homomorphism `ψ : Lie(G) →ₗ⁅ℝ⁆ LieDerivation ℝ Lie(H) Lie(H)` between the
   Lie algebras of simply connected finite-dimensional Hausdorff boundaryless real Lie groups `G`
   and `H` integrates to a smooth automorphism action `Θ : LieCohomology.SmoothAutHom I G J H`
   whose infinitesimal derivation homomorphism `Θ.toLieDerivationHom` equals `ψ`.
2. **Lie's third theorem** (`PaperLib.LieGroup.exists_simplyConnected_lieGroup_of_lieAlgebra`):
   every finite-dimensional real Lie algebra `L` is isomorphic to `LeftInvariantDerivation I G`
   for some finite-dimensional simply connected Hausdorff boundaryless smooth real Lie group `G`,
   proved via:
   - `PaperLib.LieGroup.exists_simplyConnected_lieGroup_of_hasTrivialRadical` (for Lie algebras with
     trivial radical, embedding via `ad` into `GL(L)` and taking the universal covering group);
   - `PaperLib.LieGroup.exists_simplyConnected_lieGroup_of_isSolvable` (for solvable Lie algebras,
     by induction on dimension via codimension-one ideals and semidirect products with `ℝ`);
   - Levi decomposition (`TauCeti.exists_leviDecomposition`) combining the solvable radical and
     semisimple Levi complement via `LieCohomology.SemidirectLieGroup`.

## Main declarations

- `PaperLib.LieGroup.smoothAutHomOfLieDerivationHom`
- `PaperLib.LieGroup.toLieDerivationHom_smoothAutHomOfLieDerivationHom`
- `PaperLib.LieGroup.exists_simplyConnected_lieGroup_of_hasTrivialRadical`
- `PaperLib.LieGroup.exists_simplyConnected_lieGroup_of_isSolvable`
- `PaperLib.LieGroup.exists_simplyConnected_lieGroup_of_lieAlgebra`

## References

- J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, DOI: `10.1007/978-0-387-84794-8`, Chapters 9 and 11.
- V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Springer, New York,
  1984, DOI: `10.1007/978-1-4612-1126-6`, Chapter 3.
* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Manifold Set TopologicalSpace Topology TauCeti TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace PaperLib.LieGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Topological and Lie-algebraic utilities -/

section Utilities

private lemma simplyConnectedSpace_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨inferInstance, fun {x y} p₁ p₂ ↦ ?_⟩
  rw [← Path.Homotopic.Quotient.eq,
    ← Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk p₁),
    ← Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk p₂)]
  congr 1 <;> exact Subsingleton.elim _ _

private lemma t2Space_of_injective_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hinj : Function.Injective f) (hcont : Continuous f) : T2Space X := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := t2_separation (hinj.ne hab)
  exact ⟨f ⁻¹' U, f ⁻¹' V, hUo.preimage hcont, hVo.preimage hcont, haU, hbV,
    hUV.preimage f⟩

private lemma t2Space_of_isCoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] {p : E → X} (hp : IsCoveringMap p) : T2Space E := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  by_cases hpab : p a = p b
  · obtain ⟨hdisc, U, hpaU, hUo, hpreU, ⟨Hcov, hH⟩⟩ := hp (p a)
    have ha_pre : a ∈ p ⁻¹' U := by simpa using hpaU
    have hb_pre : b ∈ p ⁻¹' U := by simpa [hpab] using hpaU
    let ia := (Hcov ⟨a, ha_pre⟩).2
    let ib := (Hcov ⟨b, hb_pre⟩).2
    have hne : ia ≠ ib := by
      intro heq
      apply hab
      have hfst : (Hcov ⟨a, ha_pre⟩).1 = (Hcov ⟨b, hb_pre⟩).1 :=
        Subtype.ext ((hH ⟨a, ha_pre⟩).trans (hpab.trans (hH ⟨b, hb_pre⟩).symm))
      have hp_eq : Hcov ⟨a, ha_pre⟩ = Hcov ⟨b, hb_pre⟩ := Prod.ext hfst heq
      exact congrArg Subtype.val (Hcov.injective hp_eq)
    let Va : Set (p ⁻¹' U) := (fun z ↦ (Hcov z).2) ⁻¹' {ia}
    let Vb : Set (p ⁻¹' U) := (fun z ↦ (Hcov z).2) ⁻¹' {ib}
    have hVa_open : IsOpen Va :=
      (isOpen_discrete {ia}).preimage (continuous_snd.comp Hcov.continuous)
    have hVb_open : IsOpen Vb :=
      (isOpen_discrete {ib}).preimage (continuous_snd.comp Hcov.continuous)
    let Oa : Set E := Subtype.val '' Va
    let Ob : Set E := Subtype.val '' Vb
    have hOa_open : IsOpen Oa := hpreU.isOpenMap_subtypeVal Va hVa_open
    have hOb_open : IsOpen Ob := hpreU.isOpenMap_subtypeVal Vb hVb_open
    refine ⟨Oa, Ob, hOa_open, hOb_open, ⟨⟨a, ha_pre⟩, rfl, rfl⟩, ⟨⟨b, hb_pre⟩, rfl, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨z₁, hz₁a, hz₁_eq⟩ ⟨z₂, hz₂b, hz₂_eq⟩
    have hz12 : z₁ = z₂ := Subtype.ext (hz₁_eq.trans hz₂_eq.symm)
    subst hz12
    exact hne (hz₁a.symm.trans hz₂b)
  · obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := t2_separation hpab
    exact ⟨p ⁻¹' U, p ⁻¹' V, hUo.preimage hp.continuous, hVo.preimage hp.continuous, haU, hbV,
      hUV.preimage p⟩

private lemma simplyConnectedSpace_multiplicative (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SimplyConnectedSpace (Multiplicative V) :=
  let e : Multiplicative V ≃ₜ V :=
    { toFun := Multiplicative.toAdd
      invFun := Multiplicative.ofAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  e.toHomotopyEquiv.simplyConnectedSpace

private def abelianOneDimLieEquiv {K : Type*} [Field K]
    {L : Type*} [LieRing L] [LieAlgebra K L] [Module.Finite K L] [instL : IsLieAbelian L]
    (hdim : Module.finrank K L = 1)
    {M : Type*} [LieRing M] [LieAlgebra K M] [Module.Finite K M] [instM : IsLieAbelian M]
    (hdimM : Module.finrank K M = 1) : L ≃ₗ⁅K⁆ M :=
  let e : L ≃ₗ[K] M := LinearEquiv.ofFinrankEq L M (hdim.trans hdimM.symm)
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := e.map_smul
    map_lie' := fun {x y} ↦ by
      rw [instL.trivial x y, instM.trivial (e x) (e y), map_zero] }

private def lieDerivationCongr {K : Type*} [Field K]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) :
    LieDerivation K L₁ L₁ ≃ₗ⁅K⁆ LieDerivation K L₂ L₂ where
  toFun D :=
    { toLinearMap := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
      leibniz' := fun x y ↦ by
        simp only [LinearMap.coe_comp, comp_apply]
        change e (D (e.symm ⁅x, y⁆)) = ⁅x, e (D (e.symm y))⁆ - ⁅y, e (D (e.symm x))⁆
        have hleib : D ⁅e.symm x, e.symm y⁆ =
            ⁅e.symm x, D (e.symm y)⁆ - ⁅e.symm y, D (e.symm x)⁆ :=
          D.leibniz' (e.symm x) (e.symm y)
        rw [e.symm.map_lie, hleib, map_sub, e.map_lie, e.map_lie]
        simp }
  invFun D :=
    { toLinearMap := e.symm.toLinearMap.comp (D.toLinearMap.comp e.toLinearMap)
      leibniz' := fun x y ↦ by
        simp only [LinearMap.coe_comp, comp_apply]
        change e.symm (D (e ⁅x, y⁆)) = ⁅x, e.symm (D (e y))⁆ - ⁅y, e.symm (D (e x))⁆
        have hleib : D ⁅e x, e y⁆ = ⁅e x, D (e y)⁆ - ⁅e y, D (e x)⁆ :=
          D.leibniz' (e x) (e y)
        rw [e.map_lie, hleib, map_sub, e.symm.map_lie, e.symm.map_lie]
        simp }
  left_inv D := LieDerivation.ext fun x ↦ by
    change e.symm (e (D (e.symm (e x)))) = D x
    simp
  right_inv D := LieDerivation.ext fun x ↦ by
    change e (e.symm (D (e (e.symm x)))) = D x
    simp
  map_add' D₁ D₂ := LieDerivation.ext fun x ↦ by
    change e ((D₁ + D₂) (e.symm x)) = e (D₁ (e.symm x)) + e (D₂ (e.symm x))
    simp
  map_smul' r D := LieDerivation.ext fun x ↦ by
    change e ((r • D) (e.symm x)) = r • e (D (e.symm x))
    simp
  map_lie' {D₁ D₂} := LieDerivation.ext fun x ↦ by
    rw [LieDerivation.commutator_apply]
    change e (⁅D₁, D₂⁆ (e.symm x)) = e (D₁ (e.symm (e (D₂ (e.symm x))))) -
      e (D₂ (e.symm (e (D₁ (e.symm x)))))
    rw [LieDerivation.commutator_apply]
    simp

private def semiDirectSumCongr {K : Type*} [Field K]
    {S₁ S₂ H₁ H₂ : Type*} [LieRing S₁] [LieAlgebra K S₁] [LieRing S₂] [LieAlgebra K S₂]
    [LieRing H₁] [LieAlgebra K H₁] [LieRing H₂] [LieAlgebra K H₂]
    (eS : S₁ ≃ₗ⁅K⁆ S₂) (eH : H₁ ≃ₗ⁅K⁆ H₂)
    {ψ₁ : H₁ →ₗ⁅K⁆ LieDerivation K S₁ S₁} {ψ₂ : H₂ →ₗ⁅K⁆ LieDerivation K S₂ S₂}
    (hψ : ∀ x : H₁, lieDerivationCongr eS (ψ₁ x) = ψ₂ (eH x)) :
    (S₁ ⋊⁅ψ₁⁆ H₁) ≃ₗ⁅K⁆ (S₂ ⋊⁅ψ₂⁆ H₂) where
  toFun p := ⟨eS p.left, eH p.right⟩
  invFun q := ⟨eS.symm q.left, eH.symm q.right⟩
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' p q := by
    apply LieAlgebra.SemiDirectSum.ext <;> simp [LieAlgebra.SemiDirectSum.add_eq_mk]
  map_smul' r p := by
    apply LieAlgebra.SemiDirectSum.ext <;> simp [LieAlgebra.SemiDirectSum.smul_eq_mk]
  map_lie' {p q} := by
    rw [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.lie_eq_mk]
    apply LieAlgebra.SemiDirectSum.ext
    · change eS (⁅p.left, q.left⁆ + (ψ₁ p.right) q.left - (ψ₁ q.right) p.left) =
        ⁅eS p.left, eS q.left⁆ + (ψ₂ (eH p.right)) (eS q.left) - (ψ₂ (eH q.right)) (eS p.left)
      have h1 : eS ((ψ₁ p.right) q.left) = (ψ₂ (eH p.right)) (eS q.left) := by
        have h := congrArg (fun D : LieDerivation K S₂ S₂ ↦ D (eS q.left)) (hψ p.right)
        simpa [lieDerivationCongr] using h
      have h2 : eS ((ψ₁ q.right) p.left) = (ψ₂ (eH q.right)) (eS p.left) := by
        have h := congrArg (fun D : LieDerivation K S₂ S₂ ↦ D (eS p.left)) (hψ q.right)
        simpa [lieDerivationCongr] using h
      rw [map_sub, map_add, eS.map_lie, h1, h2]
    · change eH ⁅p.right, q.right⁆ = ⁅eH p.right, eH q.right⁆
      exact eH.map_lie p.right q.right

end Utilities

/-! ### 2. Integrating Lie derivation homomorphisms to `SmoothAutHom` -/

section SmoothAutHomIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma expUnit_lie_eq_of_isDerivation {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [LieRing H'] [LieAlgebra ℝ H'] (e : H' ≃ₗ[ℝ] E')
    (D : LieDerivation ℝ H' H') (u v : H') :
    let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
    let D_E : E' →L[ℝ] E' :=
      LinearMap.toContinuousLinearMap (e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap))
    e.symm (((TauCeti.expUnitHom D_E (Multiplicative.ofAdd 1) : (E' →L[ℝ] E')ˣ) :
        E' →L[ℝ] E') (e ⁅u, v⁆)) =
      ⁅e.symm (((TauCeti.expUnitHom D_E (Multiplicative.ofAdd 1) : (E' →L[ℝ] E')ˣ) :
          E' →L[ℝ] E') (e u)),
       e.symm (((TauCeti.expUnitHom D_E (Multiplicative.ofAdd 1) : (E' →L[ℝ] E')ˣ) :
          E' →L[ℝ] E') (e v))⁆ := by
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let D_E : E' →L[ℝ] E' :=
    LinearMap.toContinuousLinearMap (e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap))
  let γ : ℝ → E' →L[ℝ] E' := fun t ↦ (TauCeti.expUnitHom D_E (Multiplicative.ofAdd t) : _)
  have hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t := fun s t ↦ by
    change ((TauCeti.expUnitHom D_E (Multiplicative.ofAdd (s + t)) : (E' →L[ℝ] E')ˣ) :
      E' →L[ℝ] E') = _
    rw [ofAdd_add, map_mul, Units.val_mul]
  have hγ_one : γ 1 * γ (-1) = 1 := by
    rw [← hγ_add, add_neg_cancel]
    change ((TauCeti.expUnitHom D_E 1 : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') = 1
    rw [map_one, Units.val_one]
  have hγ0 : HasDerivAt γ D_E 0 := TauCeti.hasDerivAt_expUnitHom_val_zero D_E
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (D_E * γ t) t := by
    intro t
    have hshift : ∀ s : ℝ, γ s = γ (s - t) * γ t := fun s ↦ by
      rw [← hγ_add, sub_add_cancel]
    have hγ_zero : HasDerivAt γ D_E (t - t) := by
      simpa [sub_self] using hγ0
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hc := HasDerivAt.scomp (h := fun s : ℝ ↦ s - t) (g₁ := γ) t hγ_zero hsub
    rw [one_smul] at hc
    have hm := hc.mul_const (γ t)
    exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hshift s)
  have hγ_deriv_right : ∀ t : ℝ, HasDerivAt γ (γ t * D_E) t := by
    intro t
    have hshift : ∀ s : ℝ, γ s = γ t * γ (s - t) := fun s ↦ by
      rw [← hγ_add, add_sub_cancel]
    have hγ_zero : HasDerivAt γ D_E (t - t) := by
      simpa [sub_self] using hγ0
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hc := HasDerivAt.scomp (h := fun s : ℝ ↦ s - t) (g₁ := γ) t hγ_zero hsub
    rw [one_smul] at hc
    have hm := (hasDerivAt_const t (γ t)).mul hc
    rw [zero_mul, zero_add] at hm
    exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hshift s)
  have hcomm_D : ∀ t : ℝ, D_E * γ t = γ t * D_E := fun t ↦
    (hγ_deriv t).unique (hγ_deriv_right t)
  have hγ_neg_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ γ (-s)) (-(D_E * γ (-t))) t := by
    intro t
    have hc := HasDerivAt.scomp t (hγ_deriv (-t)) (hasDerivAt_neg t)
    rw [neg_smul, one_smul] at hc
    exact hc
  let brk_E : E' →L[ℝ] (E' →L[ℝ] E') :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ LinearMap.toContinuousLinearMap
          { toFun := fun y ↦ e ⁅e.symm x, e.symm y⁆
            map_add' := fun y₁ y₂ ↦ by simp [map_add, lie_add]
            map_smul' := fun r y ↦ by simp [map_smul, lie_smul] }
        map_add' := fun x₁ x₂ ↦ ContinuousLinearMap.ext fun y ↦ by simp [add_lie, map_add]
        map_smul' := fun r x ↦ ContinuousLinearMap.ext fun y ↦ by simp [smul_lie, map_smul] }
  have hD_leib : ∀ x y : E', D_E (brk_E x y) = brk_E (D_E x) y + brk_E x (D_E y) := by
    intro x y
    change e (D (e.symm (e ⁅e.symm x, e.symm y⁆))) =
      e ⁅e.symm (e (D (e.symm x))), e.symm y⁆ + e ⁅e.symm x, e.symm (e (D (e.symm y)))⁆
    simp only [e.symm_apply_apply]
    have hleib : D ⁅e.symm x, e.symm y⁆ =
        ⁅e.symm x, D (e.symm y)⁆ - ⁅e.symm y, D (e.symm x)⁆ :=
      D.leibniz' (e.symm x) (e.symm y)
    rw [hleib, ← lie_skew (e.symm y) (D (e.symm x)), sub_neg_eq_add, add_comm, map_add]
  let f : ℝ → E' := fun t ↦ γ (-t) (brk_E (γ t (e u)) (γ t (e v)))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hu : HasDerivAt (fun s ↦ γ s (e u)) (D_E (γ t (e u))) t := by
      simpa [mul_apply_eq_comp] using (hγ_deriv t).clm_apply (hasDerivAt_const t (e u))
    have hv : HasDerivAt (fun s ↦ γ s (e v)) (D_E (γ t (e v))) t := by
      simpa [mul_apply_eq_comp] using (hγ_deriv t).clm_apply (hasDerivAt_const t (e v))
    have hbrk : HasDerivAt (fun s ↦ brk_E (γ s (e u)) (γ s (e v)))
        (D_E (brk_E (γ t (e u)) (γ t (e v)))) t := by
      have hb := (brk_E.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv
      convert hb using 1
      · rfl
      · dsimp only [Function.comp_apply]
        rw [hD_leib, add_comm]
    have hprod := (hγ_neg_deriv t).clm_apply hbrk
    convert hprod using 1
    simp only [neg_apply, mul_apply_eq_comp]
    have hca : D_E (γ (-t) (brk_E (γ t (e u)) (γ t (e v)))) =
        γ (-t) (D_E (brk_E (γ t (e u)) (γ t (e v)))) :=
      congrArg (fun T : E' →L[ℝ] E' ↦ T (brk_E (γ t (e u)) (γ t (e v)))) (hcomm_D (-t))
    rw [hca, neg_add_cancel]
  have hf10 : f 1 = f 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hf_deriv t).differentiableAt)
      (fun t ↦ (hf_deriv t).deriv) 1 0
  have hγ0_id : γ 0 = 1 := by
    change ((TauCeti.expUnitHom D_E 1 : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') = 1
    rw [map_one, Units.val_one]
  have h10 : γ (-1) (brk_E (γ 1 (e u)) (γ 1 (e v))) = brk_E (e u) (e v) := by
    simpa [f, hγ0_id] using hf10
  have hres : γ 1 (brk_E (e u) (e v)) = brk_E (γ 1 (e u)) (γ 1 (e v)) := by
    calc
      γ 1 (brk_E (e u) (e v)) = γ 1 (γ (-1) (brk_E (γ 1 (e u)) (γ 1 (e v)))) := by rw [h10]
      _ = (γ 1 * γ (-1)) (brk_E (γ 1 (e u)) (γ 1 (e v))) := rfl
      _ = brk_E (γ 1 (e u)) (γ 1 (e v)) := by rw [hγ_one]; rfl
  have hres' := congrArg e.symm hres
  have hlhs : e.symm (γ 1 (brk_E (e u) (e v))) = e.symm (γ 1 (e ⁅u, v⁆)) := by
    congr 2
    simp [brk_E]
  have hrhs : e.symm (brk_E (γ 1 (e u)) (γ 1 (e v))) =
      ⁅e.symm (γ 1 (e u)), e.symm (γ 1 (e v))⁆ := by
    simp [brk_E]
  change e.symm (γ 1 (e ⁅u, v⁆)) = ⁅e.symm (γ 1 (e u)), e.symm (γ 1 (e v))⁆
  rw [← hlhs, ← hrhs]
  exact hres'

private def derivToModelEndHom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
    (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H] [LieGroup J ∞ H] [T2Space H]
    (ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H)) :
    LeftInvariantDerivation I G →ₗ⁅ℝ⁆ (E' →L[ℝ] E') :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' :=
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toContinuousLinearEquiv
  { toFun := fun X ↦
      e.conjContinuousAlgEquiv (LinearMap.toContinuousLinearMap (ψ X).toLinearMap)
    map_add' := fun X Y ↦ by ext v; simp [map_add]
    map_smul' := fun r X ↦ by ext v; simp [map_smul]
    map_lie' := fun {X Y} ↦ by
      ext v
      simp only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply,
        ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, comp_apply,
        LinearMap.coe_toContinuousLinearMap', LieHom.map_lie]
      rw [LieRing.of_associative_ring_bracket]
      simp [sub_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] }

private def integratedEndMorphism
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
    (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H]
    [LieGroup J ∞ H] [T2Space H]
    (ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H)) :
    let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
    ContMDiffMonoidMorphism I 𝓘(ℝ, E' →L[ℝ] E') ∞ G (E' →L[ℝ] E')ˣ :=
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let L_end : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, E' →L[ℝ] E') (E' →L[ℝ] E')ˣ :=
    unitsLieAlgebraLieEquiv.symm.toLieHom.comp (derivToModelEndHom G H ψ)
  Classical.choose (LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom L_end)

private lemma lieMap_integratedEndMorphism
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
    (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H]
    [LieGroup J ∞ H] [T2Space H]
    (ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H)) :
    let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
    lieMap (integratedEndMorphism G H ψ) =
      unitsLieAlgebraLieEquiv.symm.toLieHom.comp (derivToModelEndHom G H ψ) := by
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  exact (Classical.choose_spec (LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
    (unitsLieAlgebraLieEquiv.symm.toLieHom.comp (derivToModelEndHom G H ψ)))).1

private def integratedAutLieEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
    (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H]
    [LieGroup J ∞ H] [T2Space H]
    (ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H)) :
    G → (LeftInvariantDerivation J H ≃ₗ⁅ℝ⁆ LeftInvariantDerivation J H) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' :=
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toContinuousLinearEquiv
  let Φ := integratedEndMorphism G H ψ
  have hΦ_lie : lieMap Φ = unitsLieAlgebraLieEquiv.symm.toLieHom.comp (derivToModelEndHom G H ψ) :=
    lieMap_integratedEndMorphism G H ψ
  let A_lin : G →* (LeftInvariantDerivation J H ≃ₗ[ℝ] LeftInvariantDerivation J H) :=
    { toFun := fun a ↦
        { toFun := fun u ↦ e.symm (((Φ a : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u))
          invFun := fun u ↦ e.symm (((Φ a⁻¹ : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u))
          left_inv := fun u ↦ by
            dsimp only
            rw [e.apply_symm_apply, ← mul_apply_eq_comp, ← Units.val_mul, ← map_mul,
              inv_mul_cancel, map_one, Units.val_one, one_apply_eq_self, e.symm_apply_apply]
          right_inv := fun u ↦ by
            dsimp only
            rw [e.apply_symm_apply, ← mul_apply_eq_comp, ← Units.val_mul, ← map_mul,
              mul_inv_cancel, map_one, Units.val_one, one_apply_eq_self, e.symm_apply_apply]
          map_add' := fun u v ↦ by simp
          map_smul' := fun r u ↦ by simp }
      map_one' := by ext u; simp
      map_mul' := fun a b ↦ by ext u; simp }
  let brk : LeftInvariantDerivation J H →L[ℝ]
      (LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ LinearMap.toContinuousLinearMap
          { toFun := fun y ↦ ⁅x, y⁆
            map_add' := fun y₁ y₂ ↦ lie_add x y₁ y₂
            map_smul' := fun r y ↦ lie_smul r x y }
        map_add' := fun x₁ x₂ ↦ ContinuousLinearMap.ext fun y ↦ add_lie x₁ x₂ y
        map_smul' := fun r x ↦ ContinuousLinearMap.ext fun y ↦ smul_lie r x y }
  let S_aut : Subgroup G :=
    { carrier := {a : G | ∀ u v : LeftInvariantDerivation J H,
        A_lin a ⁅u, v⁆ = ⁅A_lin a u, A_lin a v⁆}
      one_mem' := fun u v ↦ by simp
      mul_mem' := fun {a b} ha hb u v ↦ by
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
        change A_lin a (A_lin b ⁅u, v⁆) = ⁅A_lin a (A_lin b u), A_lin a (A_lin b v)⁆
        rw [hb u v, ha (A_lin b u) (A_lin b v)]
      inv_mem' := fun {a} ha u v ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have happly (w : LeftInvariantDerivation J H) : A_lin a (A_lin a⁻¹ w) = w := by
          have hmul : A_lin a * A_lin a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          exact congrArg (fun f : _ ≃ₗ[ℝ] _ ↦ f w) hmul
        have h1 : A_lin a (A_lin a⁻¹ ⁅u, v⁆) = A_lin a ⁅A_lin a⁻¹ u, A_lin a⁻¹ v⁆ := by
          rw [ha (A_lin a⁻¹ u) (A_lin a⁻¹ v), happly ⁅u, v⁆, happly u, happly v]
        exact (A_lin a).injective h1 }
  have hS_closed : IsClosed (S_aut : Set G) := by
    have heq : (S_aut : Set G) =
        ⋂ p : LeftInvariantDerivation J H × LeftInvariantDerivation J H,
          {a : G | A_lin a ⁅p.1, p.2⁆ = ⁅A_lin a p.1, A_lin a p.2⁆} := by
      ext a
      simp [S_aut]
    rw [heq]
    refine isClosed_iInter fun ⟨u, v⟩ ↦ ?_
    have hcont_val : Continuous (fun a : G ↦ ((Φ a : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E')) :=
      Units.continuous_val.comp Φ.contMDiff_toFun.continuous
    have hcont_eval : ∀ w : LeftInvariantDerivation J H,
        Continuous (fun a : G ↦ A_lin a w) := fun w ↦
      e.symm.continuous.comp (hcont_val.clm_apply continuous_const)
    have hcont_brk : Continuous (fun a : G ↦ ⁅A_lin a u, A_lin a v⁆) := by
      change Continuous (fun a : G ↦ brk (A_lin a u) (A_lin a v))
      exact (brk.continuous.comp (hcont_eval u)).clm_apply (hcont_eval v)
    exact isClosed_eq (hcont_eval ⁅u, v⁆) hcont_brk
  have hS_exp : Set.range (lieExp (I := I) (G := G)) ⊆ S_aut := by
    rintro _ ⟨X, rfl⟩ u v
    have hΦ_exp : ((Φ (lieExp (I := I) X) : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') =
        ((TauCeti.expUnitHom (derivToModelEndHom G H ψ X) (Multiplicative.ofAdd 1) :
          (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') := by
      rw [map_lieExp Φ X, hΦ_lie, LieHom.comp_apply]
      have h1 : lieExp (I := 𝓘(ℝ, E' →L[ℝ] E')) ((1 : ℝ) • unitsLieAlgebraLieEquiv.symm
          (derivToModelEndHom G H ψ X)) =
          TauCeti.expUnitHom (derivToModelEndHom G H ψ X) (Multiplicative.ofAdd 1) := by
        have hm := DFunLike.congr_fun (oneParameterSubgroup_eq_expUnitHom (R := E' →L[ℝ] E')
          (unitsLieAlgebraLieEquiv.symm (derivToModelEndHom G H ψ X))) (Multiplicative.ofAdd 1)
        rw [oneParameterSubgroup_apply] at hm
        have h_eq : unitsLieAlgebraEquiv (unitsLieAlgebraLieEquiv.symm
            (derivToModelEndHom G H ψ X)) = derivToModelEndHom G H ψ X := by
          rw [← unitsLieAlgebraLieEquiv_apply]
          exact unitsLieAlgebraLieEquiv.apply_symm_apply _
        rw [h_eq] at hm
        exact hm
      rw [one_smul] at h1
      exact congrArg Units.val h1
    change e.symm (((Φ (lieExp X) : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e ⁅u, v⁆)) =
      ⁅e.symm (((Φ (lieExp X) : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)),
       e.symm (((Φ (lieExp X) : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e v))⁆
    rw [hΦ_exp]
    exact expUnit_lie_eq_of_isDerivation e.toLinearEquiv (ψ X) u v
  have hS_top : S_aut = ⊤ := by
    apply eq_top_iff.mpr
    rw [← TauCeti.closure_range_lieExp_eq_top (I := I) (G := G), Subgroup.closure_le]
    exact hS_exp
  exact fun a ↦
    { toFun := A_lin a
      invFun := (A_lin a).symm
      left_inv := (A_lin a).left_inv
      right_inv := (A_lin a).right_inv
      map_add' := (A_lin a).map_add
      map_smul' := (A_lin a).map_smul
      map_lie' := fun {u v} ↦ (hS_top ▸ Subgroup.mem_top a) u v }

private lemma integratedAutLieEquiv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
    (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H]
    [LieGroup J ∞ H] [T2Space H]
    (ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H))
    (a : G) (u : LeftInvariantDerivation J H) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
    let e : LeftInvariantDerivation J H ≃L[ℝ] E' :=
      leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toContinuousLinearEquiv
    integratedAutLieEquiv G H ψ a u =
      e.symm (((integratedEndMorphism G H ψ a : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) :=
  rfl

private def integratedAutMorphism
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
    (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H]
    [LieGroup J ∞ H] [T2Space H] [SimplyConnectedSpace H]
    (ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H))
    (a : G) : ContMDiffMonoidMorphism J J ∞ H H :=
  Classical.choose
    (LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
      (integratedAutLieEquiv G H ψ a).toLieHom)

private lemma lieMap_integratedAutMorphism
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
    (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H]
    [LieGroup J ∞ H] [T2Space H] [SimplyConnectedSpace H]
    (ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H))
    (a : G) :
    lieMap (integratedAutMorphism G H ψ a) = (integratedAutLieEquiv G H ψ a).toLieHom :=
  (Classical.choose_spec
    (LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
      (integratedAutLieEquiv G H ψ a).toLieHom)).1

/-- Given simply connected finite-dimensional Hausdorff boundaryless smooth real Lie groups `G`
and `H`, every Lie algebra homomorphism
`ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
  LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H)`
integrates to a smooth automorphism action `Θ : LieCohomology.SmoothAutHom I G J H` whose
infinitesimal derivation homomorphism `Θ.toLieDerivationHom` equals `ψ`. -/
def smoothAutHomOfLieDerivationHom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
    (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H]
    [LieGroup J ∞ H] [T2Space H] [SimplyConnectedSpace H]
    (ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H)) :
    LieCohomology.SmoothAutHom I G J H := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let _ : IsTopologicalGroup H := topologicalGroup_of_lieGroup J ∞
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' :=
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toContinuousLinearEquiv
  let Φ := integratedEndMorphism G H ψ
  let A_lie := integratedAutLieEquiv G H ψ
  let α := integratedAutMorphism G H ψ
  have hα_uniq : ∀ (a : G) (f : ContMDiffMonoidMorphism J J ∞ H H),
      lieMap f = (A_lie a).toLieHom → f = α a := fun a f hf ↦
    (Classical.choose_spec
      (LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom (A_lie a).toLieHom)).2 f hf
  have hA_one : (A_lie 1).toLieHom = LieHom.id := by
    apply LieHom.ext
    intro u
    change integratedAutLieEquiv G H ψ 1 u = u
    rw [integratedAutLieEquiv_apply]
    have h1 : ((Φ 1 : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') = 1 := by
      rw [map_one, Units.val_one]
    change e.symm (((Φ 1 : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) = u
    rw [h1, one_apply_eq_self, e.symm_apply_apply]
  have hA_mul : ∀ a b : G,
      (A_lie (a * b)).toLieHom = (A_lie a).toLieHom.comp (A_lie b).toLieHom := by
    intro a b
    apply LieHom.ext
    intro u
    change integratedAutLieEquiv G H ψ (a * b) u =
      integratedAutLieEquiv G H ψ a (integratedAutLieEquiv G H ψ b u)
    rw [integratedAutLieEquiv_apply, integratedAutLieEquiv_apply, integratedAutLieEquiv_apply]
    change e.symm (((Φ (a * b) : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) =
      e.symm (((Φ a : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E')
        (e (e.symm (((Φ b : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)))))
    rw [map_mul, Units.val_mul, mul_apply_eq_comp, e.apply_symm_apply]
  have hα_one : α 1 = ContMDiffMonoidMorphism.id := by
    refine (hα_uniq 1 ContMDiffMonoidMorphism.id ?_).symm
    rw [lieMap_id, hA_one]
    rfl
  have hα_mul : ∀ a b : G, α (a * b) = (α a).comp (α b) := by
    intro a b
    refine (hα_uniq (a * b) ((α a).comp (α b)) ?_).symm
    rw [lieMap_comp, lieMap_integratedAutMorphism G H ψ a,
      lieMap_integratedAutMorphism G H ψ b, hA_mul a b]
  let Θ_hom : G →* MulAut H :=
    { toFun := fun a ↦
        { toFun := α a
          invFun := α a⁻¹
          left_inv := fun h ↦ by
            have hc : (α a⁻¹).comp (α a) = ContMDiffMonoidMorphism.id := by
              rw [← hα_mul, inv_mul_cancel, hα_one]
            have hval := DFunLike.congr_fun hc h
            simpa [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id] using hval
          right_inv := fun h ↦ by
            have hc : (α a).comp (α a⁻¹) = ContMDiffMonoidMorphism.id := by
              rw [← hα_mul, mul_inv_cancel, hα_one]
            have hval := DFunLike.congr_fun hc h
            simpa [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id] using hval
          map_mul' := map_mul (α a) }
      map_one' := MulEquiv.ext fun h ↦ by
        have hval := DFunLike.congr_fun hα_one h
        simpa [ContMDiffMonoidMorphism.coe_id] using hval
      map_mul' := fun a b ↦ MulEquiv.ext fun h ↦ by
        have hval := DFunLike.congr_fun (hα_mul a b) h
        simpa [ContMDiffMonoidMorphism.coe_comp] using hval }
  have hΘ_exp : ∀ (a : G) (u : LeftInvariantDerivation J H),
      Θ_hom a (lieExp (I := J) u) = lieExp (I := J) (A_lie a u) := by
    intro a u
    change (α a) (lieExp u) = lieExp ((A_lie a).toLieHom u)
    rw [map_lieExp (α a) u, lieMap_integratedAutMorphism G H ψ a]
  have hΦ_val_sm : ContMDiff I 𝓘(ℝ, E' →L[ℝ] E') ∞
      (fun a : G ↦ ((Φ a : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E')) :=
    Units.contMDiff_val.comp Φ.contMDiff_toFun
  have hcont_pt : ∀ h : H, ContMDiff I J ∞ (fun a : G ↦ Θ_hom a h) := by
    let K : Subgroup H :=
      { carrier := {h : H | ContMDiff I J ∞ (fun a : G ↦ Θ_hom a h)}
        one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using contMDiff_const
        mul_mem' := fun {h₁ h₂} hh₁ hh₂ ↦ by
          have hm : ContMDiff I J ∞ (fun a : G ↦ Θ_hom a h₁ * Θ_hom a h₂) := hh₁.mul hh₂
          simpa only [Set.mem_ofPred_eq, map_mul] using hm
        inv_mem' := fun {h} hh ↦ by
          simpa only [Set.mem_ofPred_eq, map_inv] using hh.inv }
    have hK_exp : Set.range (lieExp (I := J) (G := H)) ⊆ K := by
      rintro _ ⟨u, rfl⟩
      change ContMDiff I J ∞ (fun a : G ↦ Θ_hom a (lieExp u))
      simp_rw [hΘ_exp]
      have hA_sm : ContMDiff I 𝓘(ℝ, LeftInvariantDerivation J H) ∞ (fun a : G ↦ A_lie a u) := by
        have hclm : ContMDiff I 𝓘(ℝ, E') ∞
            (fun a : G ↦ ((Φ a : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) :=
          hΦ_val_sm.clm_apply contMDiff_const
        have hcomp := e.symm.toContinuousLinearMap.contDiff.contMDiff.comp hclm
        convert hcomp using 1
        funext a
        exact integratedAutLieEquiv_apply G H ψ a u
      exact (contMDiff_lieExp (I := J) (G := H)).comp hA_sm
    have hK_top : K = ⊤ := by
      apply eq_top_iff.mpr
      rw [← TauCeti.closure_range_lieExp_eq_top (I := J) (G := H), Subgroup.closure_le]
      exact hK_exp
    intro h
    have hmem : h ∈ K := hK_top ▸ Subgroup.mem_top h
    exact hmem
  have hjoint : ContMDiff (I.prod J) J ∞ (fun p : G × H ↦ Θ_hom p.1 p.2) := by
    intro ⟨a₀, h₀⟩
    let φ_exp := isLocalDiffeomorphAt_lieExp_zero (I := J) (G := H)
    let U : Set H := φ_exp.localInverse.source
    have hUo : IsOpen U := φ_exp.localInverse.open_source
    have h1U : (1 : H) ∈ U := lieExp_zero (I := J) (G := H) ▸ φ_exp.localInverse_mem_source
    let V : Set (G × H) := {p : G × H | h₀⁻¹ * p.2 ∈ U}
    have hVo : IsOpen V := hUo.preimage (continuous_const.mul continuous_snd)
    have hp₀V : (a₀, h₀) ∈ V := by simp [V, h1U]
    have h_eq : ∀ᶠ p : G × H in 𝓝 (a₀, h₀),
        Θ_hom p.1 p.2 =
          Θ_hom p.1 h₀ * lieExp (I := J) (A_lie p.1 (φ_exp.localInverse (h₀⁻¹ * p.2))) := by
      refine Filter.eventually_of_mem (hVo.mem_nhds hp₀V) fun p hp ↦ ?_
      have hexp : lieExp (I := J) (φ_exp.localInverse (h₀⁻¹ * p.2)) = h₀⁻¹ * p.2 :=
        φ_exp.localInverse_right_inv hp
      calc
        Θ_hom p.1 p.2 = Θ_hom p.1 (h₀ * (h₀⁻¹ * p.2)) := by simp
        _ = Θ_hom p.1 h₀ * Θ_hom p.1 (h₀⁻¹ * p.2) := map_mul _ _ _
        _ = Θ_hom p.1 h₀ * lieExp (I := J) (A_lie p.1 (φ_exp.localInverse (h₀⁻¹ * p.2))) := by
            conv_lhs => rw [← hexp]
            rw [hΘ_exp]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h_eq
    have h1 : ContMDiffAt (I.prod J) J ∞ (fun p : G × H ↦ Θ_hom p.1 h₀) (a₀, h₀) :=
      (hcont_pt h₀).contMDiffAt.comp (a₀, h₀) contMDiffAt_fst
    have hlog : ContMDiffAt (I.prod J) 𝓘(ℝ, LeftInvariantDerivation J H) ∞
        (fun p : G × H ↦ φ_exp.localInverse (h₀⁻¹ * p.2)) (a₀, h₀) := by
      have h_mul : ContMDiffAt (I.prod J) J ∞ (fun p : G × H ↦ h₀⁻¹ * p.2) (a₀, h₀) :=
        contMDiffAt_const.mul contMDiffAt_snd
      have h_inv : ContMDiffAt J 𝓘(ℝ, LeftInvariantDerivation J H) ∞ φ_exp.localInverse
          (h₀⁻¹ * (a₀, h₀).2) := by
        simpa [lieExp_zero] using φ_exp.contMDiffAt_localInverse
      exact h_inv.comp (a₀, h₀) h_mul
    have hΦ_sm : ContMDiffAt (I.prod J) 𝓘(ℝ, E' →L[ℝ] E') ∞
        (fun p : G × H ↦ ((Φ p.1 : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E')) (a₀, h₀) :=
      hΦ_val_sm.contMDiffAt.comp (a₀, h₀) contMDiffAt_fst
    have hA_sm : ContMDiffAt (I.prod J) 𝓘(ℝ, LeftInvariantDerivation J H) ∞
        (fun p : G × H ↦ A_lie p.1 (φ_exp.localInverse (h₀⁻¹ * p.2))) (a₀, h₀) := by
      have he_log : ContMDiffAt (I.prod J) 𝓘(ℝ, E') ∞
          (fun p : G × H ↦ e (φ_exp.localInverse (h₀⁻¹ * p.2))) (a₀, h₀) :=
        e.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp (a₀, h₀) hlog
      have hcomp := e.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp (a₀, h₀)
        (hΦ_sm.clm_apply he_log)
      convert hcomp using 1
      funext p
      exact integratedAutLieEquiv_apply G H ψ p.1 (φ_exp.localInverse (h₀⁻¹ * p.2))
    exact h1.mul ((contMDiff_lieExp (I := J) (G := H)).contMDiffAt.comp (a₀, h₀) hA_sm)
  exact ⟨Θ_hom, hjoint⟩

/-- The infinitesimal derivation homomorphism of `smoothAutHomOfLieDerivationHom G H ψ`
coincides with `ψ`. -/
theorem toLieDerivationHom_smoothAutHomOfLieDerivationHom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
    (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H]
    [LieGroup J ∞ H] [T2Space H] [SimplyConnectedSpace H]
    (ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H)) :
    (smoothAutHomOfLieDerivationHom G H ψ).toLieDerivationHom = ψ := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let Θ := smoothAutHomOfLieDerivationHom G H ψ
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' :=
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toContinuousLinearEquiv
  let Φ := integratedEndMorphism G H ψ
  have hΦ_lie : lieMap Φ = unitsLieAlgebraLieEquiv.symm.toLieHom.comp (derivToModelEndHom G H ψ) :=
    lieMap_integratedEndMorphism G H ψ
  have hrep : ∀ (a : G) (u : LeftInvariantDerivation J H),
      Θ.toContRepresentation a u =
        e.symm (((Φ a : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) := by
    intro a u
    rw [LieCohomology.SmoothAutHom.toContRepresentation_apply,
      LieCohomology.SmoothAutHom.tilde_apply]
    have htm : Θ.toContMDiffMonoidMorphism a = integratedAutMorphism G H ψ a :=
      DFunLike.coe_injective rfl
    rw [htm, lieMap_integratedAutMorphism G H ψ a]
    exact integratedAutLieEquiv_apply G H ψ a u
  apply LieHom.ext
  intro X
  apply LieDerivation.ext
  intro u
  change Θ.toLieDerivationHom X u = (ψ X) u
  rw [LieCohomology.SmoothAutHom.toLieDerivationHom_apply_eval]
  let v : GroupLieAlgebra I G :=
    leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X
  have hv : v = pointDerivationEquivTangentSpace (I := I) 1
      BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X) :=
    leftInvariantDerivationEquivGroupLieAlgebra_apply (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X
  have hsm_E : ContMDiff I 𝓘(ℝ, E') ∞
      (fun g : G ↦ ((Φ g : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) :=
    (Units.contMDiff_val.comp Φ.contMDiff_toFun).clm_apply contMDiff_const
  have hmf : HasMFDerivAt I 𝓘(ℝ, E')
      (fun g : G ↦ ((Φ g : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) 1
      (mfderiv I 𝓘(ℝ, E') (fun g : G ↦ ((Φ g : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) 1) :=
    (hsm_E.mdifferentiable (by simp) 1).hasMFDerivAt
  have hd_lhs := hmf.hasDerivAt_comp_mulInvariantExp_smul_zero v
  have hfun : (fun t : ℝ ↦ ((Φ (mulInvariantExp (I := I) (G := G) (t • v)) :
        (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) =
      fun t : ℝ ↦ ((Φ (lieExp (I := I) (t • X)) : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u) := by
    funext t
    rw [lieExp_eq_mulInvariantExp, map_smul]
  rw [hfun] at hd_lhs
  let θ₀ : E' →L[ℝ] E' := unitsLieAlgebraLieEquiv (lieMap Φ X)
  have hθ₀ : θ₀ = derivToModelEndHom G H ψ X := by
    simp [θ₀, hΦ_lie]
  have hγ_eq : ∀ t : ℝ,
      ((Φ (lieExp (I := I) (t • X)) : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u) =
        ((TauCeti.expUnitHom θ₀ (Multiplicative.ofAdd t) : (E' →L[ℝ] E')ˣ) :
          E' →L[ℝ] E') (e u) := by
    intro t
    have h1 : Φ (lieExp (I := I) (t • X)) =
        lieExp (I := 𝓘(ℝ, E' →L[ℝ] E')) (t • lieMap Φ X) := by
      have hm := map_lieExp Φ (t • X)
      rw [map_smul] at hm
      exact hm
    have h2 : lieExp (I := 𝓘(ℝ, E' →L[ℝ] E')) (t • lieMap Φ X) =
        TauCeti.expUnitHom θ₀ (Multiplicative.ofAdd t) := by
      have hm := DFunLike.congr_fun
        (oneParameterSubgroup_eq_expUnitHom (R := E' →L[ℝ] E') (lieMap Φ X))
        (Multiplicative.ofAdd t)
      rw [oneParameterSubgroup_apply] at hm
      simpa [θ₀, unitsLieAlgebraLieEquiv_apply] using hm
    exact congrArg (fun g : (E' →L[ℝ] E')ˣ ↦ (g : E' →L[ℝ] E') (e u)) (h1.trans h2)
  have hderiv_unit : HasDerivAt
      (fun t : ℝ ↦ ((TauCeti.expUnitHom θ₀ (Multiplicative.ofAdd t) :
        (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u))
      (θ₀ (e u)) 0 := by
    have h0 := (TauCeti.hasDerivAt_expUnitHom_val_zero θ₀).clm_apply (hasDerivAt_const 0 (e u))
    simpa using h0
  have hd_rhs : HasDerivAt
      (fun t : ℝ ↦ ((Φ (lieExp (I := I) (t • X)) : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u))
      (θ₀ (e u)) 0 :=
    hderiv_unit.congr_of_eventuallyEq (Filter.Eventually.of_forall hγ_eq)
  have heq_E := hd_lhs.unique hd_rhs
  have hcomp_rep : ∀ g : G,
      Θ.toContRepresentation g u =
        e.symm.toContinuousLinearMap
          (((Φ g : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) :=
    fun g ↦ hrep g u
  have hmf_comp : HasMFDerivAt I 𝓘(ℝ, LeftInvariantDerivation J H)
      (fun g : G ↦ Θ.toContRepresentation g u) 1
      (e.symm.toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, E')
          (fun g : G ↦ ((Φ g : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) 1)) := by
    have h0 := (e.symm.toContinuousLinearMap.hasMFDerivAt (x :=
      ((Φ 1 : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u))).comp (1 : G) hmf
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun g ↦ hcomp_rep g)
  have hlhs_eq :
      (show LeftInvariantDerivation J H from
        mfderiv I 𝓘(ℝ, LeftInvariantDerivation J H)
          (fun g : G ↦ Θ.toContRepresentation g u) 1 v) =
        e.symm (θ₀ (e u)) := by
    have hmf_eq :
        (show LeftInvariantDerivation J H from
          mfderiv I 𝓘(ℝ, LeftInvariantDerivation J H)
            (fun g : G ↦ Θ.toContRepresentation g u) 1 v) =
          e.symm ((mfderiv I 𝓘(ℝ, E')
            (fun g : G ↦ ((Φ g : (E' →L[ℝ] E')ˣ) : E' →L[ℝ] E') (e u)) 1) v) :=
      congrArg (fun T : TangentSpace I 1 →L[ℝ] LeftInvariantDerivation J H ↦
        (T v : LeftInvariantDerivation J H)) hmf_comp.mfderiv
    exact hmf_eq.trans (congrArg e.symm heq_E)
  rw [← hv, hlhs_eq, hθ₀]
  change e.symm (e ((ψ X) (e.symm (e u)))) = (ψ X) u
  simp

end SmoothAutHomIntegration

/-! ### 3. Lie's Third Theorem -/

section LieThird

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every finite-dimensional real Lie algebra `L` with trivial radical integrates to a
finite-dimensional simply connected Hausdorff boundaryless smooth real Lie group. -/
theorem exists_simplyConnected_lieGroup_of_hasTrivialRadical
    {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.HasTrivialRadical ℝ L] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (M : Type) (_ : TopologicalSpace M) (I : ModelWithCorners ℝ E M)
      (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace M G) (_ : Group G)
      (_ : LieGroup I ∞ G) (_ : T2Space G) (_ : BoundarylessManifold I G),
      SimplyConnectedSpace G ∧ Nonempty (LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ L) := by
  let b := Module.finBasis ℝ L
  let V := Fin (Module.finrank ℝ L) → ℝ
  let E_end := V →L[ℝ] V
  let _ : CompleteSpace E_end := FiniteDimensional.completeSpace ℝ E_end
  let G_end := E_endˣ
  let adV : L →ₗ⁅ℝ⁆ E_end :=
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        (b.equivFun.toLinearMap.comp ((LieAlgebra.ad ℝ L x).comp b.equivFun.symm.toLinearMap))
      map_add' := fun x y ↦ by
        ext v i
        change (b.equivFun ⁅x + y, b.equivFun.symm v⁆) i = _
        rw [add_lie, map_add]
        rfl
      map_smul' := fun r x ↦ by
        ext v i
        change (b.equivFun ⁅r • x, b.equivFun.symm v⁆) i = _
        rw [smul_lie, map_smul]
        rfl
      map_lie' := fun {x y} ↦ by
        ext v i
        rw [LieRing.of_associative_ring_bracket]
        change (b.equivFun ⁅⁅x, y⁆, b.equivFun.symm v⁆) i =
          (b.equivFun ⁅x, b.equivFun.symm (b.equivFun ⁅y, b.equivFun.symm v⁆)⁆ -
           b.equivFun ⁅y, b.equivFun.symm (b.equivFun ⁅x, b.equivFun.symm v⁆)⁆) i
        rw [b.equivFun.symm_apply_apply, b.equivFun.symm_apply_apply, lie_lie, map_sub] }
  have hadV_inj : Function.Injective adV := by
    intro x y hxy
    have had : LieAlgebra.ad ℝ L x = LieAlgebra.ad ℝ L y := by
      ext z
      have h := congrArg (fun T : E_end ↦ b.equivFun.symm (T (b.equivFun z))) hxy
      have hl : b.equivFun.symm (adV x (b.equivFun z)) = LieAlgebra.ad ℝ L x z := by
        change b.equivFun.symm (b.equivFun ⁅x, b.equivFun.symm (b.equivFun z)⁆) = ⁅x, z⁆
        simp
      have hr : b.equivFun.symm (adV y (b.equivFun z)) = LieAlgebra.ad ℝ L y z := by
        change b.equivFun.symm (b.equivFun ⁅y, b.equivFun.symm (b.equivFun z)⁆) = ⁅y, z⁆
        simp
      exact hl.symm.trans (h.trans hr)
    have hker : x - y ∈ (LieAlgebra.ad ℝ L).ker := by
      rw [LieHom.mem_ker, map_sub, had, sub_self]
    rw [LieAlgebra.ad_ker_eq_bot_of_hasTrivialRadical, LieSubmodule.mem_bot, sub_eq_zero] at hker
    exact hker
  let f_emb : L →ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E_end) G_end :=
    unitsLieAlgebraLieEquiv.symm.toLieHom.comp adV
  have hf_inj : Function.Injective f_emb :=
    unitsLieAlgebraLieEquiv.symm.injective.comp hadV_inj
  let S₀ : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, E_end) G_end) := f_emb.range
  have h_int : S₀ ≠ ⊥ ∨ (0 : E_end) ∈ interior (Set.range (𝓘(ℝ, E_end))) :=
    Or.inr (by simp)
  obtain ⟨K, d, hd_range⟩ :=
    LieIntegration.exists_immersedLieSubgroupData_of_lieSubalgebra (I := 𝓘(ℝ, E_end))
      (G := G_end) S₀ h_int
  let _ := d.group
  let _ := d.topologicalSpace
  let _ := d.normedAddCommGroup
  let _ := d.normedSpace
  let _ := d.finiteDimensional
  let _ := d.modelTopology
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let _ := d.connectedSpace
  have hX_t2 : T2Space d.X :=
    t2Space_of_injective_continuous d.injective d.contMDiff_toHom.continuous
  obtain ⟨Gt, htGt, hCGt, hMGt, hGGt, hGt_lie, p, hp_sm, hGt_sc, hp_cov, hp_bij⟩ :=
    TauCeti.UniversalCover.exists_universalCover (I := d.I') (G := d.X)
  have hGt_t2 : T2Space Gt := t2Space_of_isCoveringMap hp_cov
  let e_Gt_X : LeftInvariantDerivation d.I' Gt ≃ₗ⁅ℝ⁆ LeftInvariantDerivation d.I' d.X :=
    LieEquiv.ofBijective
      (lieMap ({ toMonoidHom := p, contMDiff_toFun := hp_sm } :
        ContMDiffMonoidMorphism d.I' d.I' ∞ Gt d.X)) hp_bij
  let e_X_S₀ : LeftInvariantDerivation d.I' d.X ≃ₗ⁅ℝ⁆ S₀ :=
    (LieEquiv.ofInjective d.lieMapToHom d.injective_lieMapToHom).trans
      (LieEquiv.ofEq _ _ (congrArg SetLike.coe hd_range))
  let e_S₀_L : S₀ ≃ₗ⁅ℝ⁆ L := (LieEquiv.ofInjective f_emb hf_inj).symm
  let e_Gt_L : LeftInvariantDerivation d.I' Gt ≃ₗ⁅ℝ⁆ L :=
    (e_Gt_X.trans e_X_S₀).trans e_S₀_L
  exact ⟨d.E', d.normedAddCommGroup, d.normedSpace, d.finiteDimensional,
    d.H', d.modelTopology, d.I', Gt, htGt, hCGt, hGGt, hGt_lie, hGt_t2, inferInstance,
    hGt_sc, ⟨e_Gt_L⟩⟩

private theorem exists_codimension_one_ideal_of_isSolvable
    {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSolvable L] (hpos : 0 < Module.finrank ℝ L) :
    ∃ (M : LieIdeal ℝ L) (K : LieSubalgebra ℝ L),
      Module.finrank ℝ M + 1 = Module.finrank ℝ L ∧
      IsLieAbelian K ∧ Module.finrank ℝ K = 1 ∧
      IsCompl M.toSubmodule K.toSubmodule := by
  have _ : Nontrivial L := Module.nontrivial_of_finrank_pos hpos
  have hD_lt : LieAlgebra.derivedSeries ℝ L 1 < ⊤ :=
    LieAlgebra.derivedSeries_lt_top_of_solvable ℝ L
  let D₁ : Submodule ℝ L := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
  have hD₁_lt : D₁ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hD_lt.ne
    exact SetLike.ext fun x ↦ by
      have hx : x ∈ D₁ := htop.symm ▸ Submodule.mem_top
      simpa [D₁] using hx
  obtain ⟨φ, hφ_ne, hD₁_ker⟩ := Submodule.exists_le_ker_of_lt_top D₁ hD₁_lt
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : L, φ y₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ_ne (LinearMap.ext h)
  let x₀ : L := (φ y₀)⁻¹ • y₀
  have hx₀ : φ x₀ = 1 := by simp [x₀, map_smul, inv_mul_cancel₀ hy₀]
  have hφ_surj : Function.Surjective φ := fun r ↦ ⟨r • x₀, by simp [map_smul, hx₀]⟩
  let M : LieIdeal ℝ L :=
    { toSubmodule := LinearMap.ker φ
      lie_mem := fun {x y} _ ↦ by
        change ⁅x, y⁆ ∈ LinearMap.ker φ
        rw [LinearMap.mem_ker]
        have hmem : ⁅x, y⁆ ∈ D₁ := LieAlgebra.lie_mem_derivedSeries_one x y
        exact hD₁_ker hmem }
  have hdimM : Module.finrank ℝ M + 1 = Module.finrank ℝ L := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, add_comm] at hrk
    exact hrk
  let K_sub : Submodule ℝ L := Submodule.span ℝ {x₀}
  let K : LieSubalgebra ℝ L :=
    { toSubmodule := K_sub
      lie_mem' := fun {u v} hu hv ↦ by
        change u ∈ Submodule.span ℝ {x₀} at hu
        change v ∈ Submodule.span ℝ {x₀} at hv
        rw [Submodule.mem_span_singleton] at hu hv
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨b, rfl⟩ := hv
        change ⁅a • x₀, b • x₀⁆ ∈ Submodule.span ℝ {x₀}
        simp only [smul_lie, lie_smul, lie_self, smul_zero, zero_mem] }
  have hK_ab : IsLieAbelian K := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
    change u ∈ Submodule.span ℝ {x₀} at hu
    change v ∈ Submodule.span ℝ {x₀} at hv
    rw [Submodule.mem_span_singleton] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    apply Subtype.ext
    simp⟩
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀
  have hdimK : Module.finrank ℝ K = 1 := finrank_span_singleton hx₀_ne
  have hcompl : IsCompl M.toSubmodule K.toSubmodule := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro z hz
      rw [Submodule.mem_inf] at hz
      rcases hz with ⟨hzM, hzK⟩
      change z ∈ Submodule.span ℝ {x₀} at hzK
      rw [Submodule.mem_span_singleton] at hzK
      obtain ⟨r, rfl⟩ := hzK
      have h0 : φ (r • x₀) = 0 := LinearMap.mem_ker.mp hzM
      rw [map_smul, smul_eq_mul, hx₀, mul_one] at h0
      simp [h0]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨x - φ x • x₀, ?_, φ x • x₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        sub_add_cancel _ _⟩
      change φ (x - φ x • x₀) = 0
      simp [map_sub, map_smul, hx₀]
  exact ⟨M, K, hdimM, hK_ab, hdimK, hcompl⟩

/-- Every finite-dimensional solvable real Lie algebra `L` integrates to a finite-dimensional
simply connected Hausdorff boundaryless smooth real Lie group. -/
theorem exists_simplyConnected_lieGroup_of_isSolvable :
    ∀ (n : ℕ) (L : Type) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
      [LieAlgebra.IsSolvable L], Module.finrank ℝ L = n →
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
        (M : Type) (_ : TopologicalSpace M) (I : ModelWithCorners ℝ E M)
        (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace M G) (_ : Group G)
        (_ : LieGroup I ∞ G) (_ : T2Space G) (_ : BoundarylessManifold I G),
        SimplyConnectedSpace G ∧ Nonempty (LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ L)
  | 0, L, _, _, _, _, hdim => by
    have _ : Subsingleton L := Module.finrank_zero_iff.mp hdim
    let E0 := Fin 0 → ℝ
    let G0 := Multiplicative E0
    have hsc : SimplyConnectedSpace G0 := simplyConnectedSpace_multiplicative E0
    have _ : Subsingleton (LeftInvariantDerivation 𝓘(ℝ, E0) G0) :=
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := 𝓘(ℝ, E0)) (G := G0)).toEquiv.subsingleton
    let e_triv : LeftInvariantDerivation 𝓘(ℝ, E0) G0 ≃ₗ⁅ℝ⁆ L :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        map_lie' := fun {_ _} ↦ by simp }
    exact ⟨E0, inferInstance, inferInstance, inferInstance, E0, inferInstance, 𝓘(ℝ, E0),
      G0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hsc, ⟨e_triv⟩⟩
  | k + 1, L, _, _, _, _, hdim => by
    obtain ⟨M, K, hdimM, hK_ab, hdimK, hcompl⟩ :=
      exists_codimension_one_ideal_of_isSolvable (L := L) (hdim ▸ Nat.succ_pos k)
    have hM_solv : LieAlgebra.IsSolvable M :=
      ((LieAlgebra.isSolvable_iff_ideal_quotient M).mp inferInstance).1
    have hdimM_eq : Module.finrank ℝ M = k := by omega
    obtain ⟨EM, _, _, _, HM, _, IM, GM, _, _, _, _, _, _, hGM_sc, ⟨eM⟩⟩ :=
      exists_simplyConnected_lieGroup_of_isSolvable k (↥M) hdimM_eq
    let EK := Fin 1 → ℝ
    let GK := Multiplicative EK
    have hGK_sc : SimplyConnectedSpace GK := simplyConnectedSpace_multiplicative EK
    have hGK_ab : IsLieAbelian (LeftInvariantDerivation 𝓘(ℝ, EK) GK) :=
      TauCeti.Lie.isLieAbelian_of_isMulCommutative (I := 𝓘(ℝ, EK)) (G := GK)
    have hdim_GK : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) GK) = 1 := by
      have he := (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := 𝓘(ℝ, EK)) (G := GK)).toLinearEquiv.finrank_eq
      simpa [EK] using he
    let _ : Module.Finite ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) GK) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let eK : LeftInvariantDerivation 𝓘(ℝ, EK) GK ≃ₗ⁅ℝ⁆ ↥K :=
      abelianOneDimLieEquiv hdim_GK hdimK
    let ψ : LeftInvariantDerivation 𝓘(ℝ, EK) GK →ₗ⁅ℝ⁆
        LieDerivation ℝ (LeftInvariantDerivation IM GM) (LeftInvariantDerivation IM GM) :=
      (lieDerivationCongr eM).symm.toLieHom.comp ((M.ad.comp K.incl).comp eK.toLieHom)
    let Θ := smoothAutHomOfLieDerivationHom GK GM ψ
    let G_sd := LieCohomology.SemidirectLieGroup Θ
    have hG_sd_sc : SimplyConnectedSpace G_sd := simplyConnectedSpace_prod
    have hθ_eq : Θ.toLieDerivationHom = ψ :=
      toLieDerivationHom_smoothAutHomOfLieDerivationHom GK GM ψ
    have hψ_compat : ∀ x : LeftInvariantDerivation 𝓘(ℝ, EK) GK,
        lieDerivationCongr eM (Θ.toLieDerivationHom x) = (M.ad.comp K.incl) (eK x) := by
      intro x
      rw [hθ_eq]
      simp [ψ]
    let e_sd : LeftInvariantDerivation (IM.prod 𝓘(ℝ, EK)) G_sd ≃ₗ⁅ℝ⁆ L :=
      ((LieCohomology.SemidirectLieGroup.lieEquiv Θ).trans
        (semiDirectSumCongr eM eK hψ_compat)).trans
        (LieIdeal.semiDirectSumEquiv M K hcompl)
    exact ⟨EM × EK, inferInstance, inferInstance, inferInstance,
      ModelProd HM EK, inferInstance, IM.prod 𝓘(ℝ, EK),
      G_sd, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hG_sd_sc, ⟨e_sd⟩⟩

private theorem exists_simplyConnected_lieGroup_of_lieAlgebra_type0
    {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (M : Type) (_ : TopologicalSpace M) (I : ModelWithCorners ℝ E M)
      (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace M G) (_ : Group G)
      (_ : LieGroup I ∞ G) (_ : T2Space G) (_ : BoundarylessManifold I G),
      SimplyConnectedSpace G ∧ Nonempty (LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ L) := by
  obtain ⟨S, ψ, hS_ss, ⟨e_levi⟩⟩ := TauCeti.exists_leviDecomposition ℝ L
  let R := LieAlgebra.radical ℝ L
  have hR_solv : LieAlgebra.IsSolvable R := LieAlgebra.radicalIsSolvable ℝ L
  obtain ⟨ER, _, _, _, MR, _, IR, GR, _, _, _, _, _, _, hGR_sc, ⟨eR⟩⟩ :=
    exists_simplyConnected_lieGroup_of_isSolvable (Module.finrank ℝ R) (↥R) rfl
  have _ : LieAlgebra.HasTrivialRadical ℝ ↥S := LieAlgebra.IsSemisimple.instHasTrivialRadical
  obtain ⟨ES, _, _, _, MS, _, IS, GS, _, _, _, _, _, _, hGS_sc, ⟨eS⟩⟩ :=
    exists_simplyConnected_lieGroup_of_hasTrivialRadical (L := ↥S)
  let ψ_grp : LeftInvariantDerivation IS GS →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation IR GR) (LeftInvariantDerivation IR GR) :=
    (lieDerivationCongr eR).symm.toLieHom.comp (ψ.comp eS.toLieHom)
  let Θ := smoothAutHomOfLieDerivationHom GS GR ψ_grp
  let G_sd := LieCohomology.SemidirectLieGroup Θ
  have hG_sd_sc : SimplyConnectedSpace G_sd := simplyConnectedSpace_prod
  have hθ_eq : Θ.toLieDerivationHom = ψ_grp :=
    toLieDerivationHom_smoothAutHomOfLieDerivationHom GS GR ψ_grp
  have hψ_compat : ∀ x : LeftInvariantDerivation IS GS,
      lieDerivationCongr eR (Θ.toLieDerivationHom x) = ψ (eS x) := by
    intro x
    rw [hθ_eq]
    simp [ψ_grp]
  let e_sd : LeftInvariantDerivation (IR.prod IS) G_sd ≃ₗ⁅ℝ⁆ L :=
    ((LieCohomology.SemidirectLieGroup.lieEquiv Θ).trans
      (semiDirectSumCongr eR eS hψ_compat)).trans e_levi.symm
  exact ⟨ER × ES, inferInstance, inferInstance, inferInstance,
    ModelProd MR MS, inferInstance, IR.prod IS,
    G_sd, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hG_sd_sc, ⟨e_sd⟩⟩

/-- **Lie's third theorem**: every finite-dimensional real Lie algebra `L` is isomorphic to the
Lie algebra of left-invariant derivations of a finite-dimensional simply connected Hausdorff
boundaryless smooth real Lie group. -/
theorem exists_simplyConnected_lieGroup_of_lieAlgebra
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (M : Type) (_ : TopologicalSpace M) (I : ModelWithCorners ℝ E M)
      (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace M G) (_ : Group G)
      (_ : LieGroup I ∞ G) (_ : T2Space G) (_ : BoundarylessManifold I G),
      SimplyConnectedSpace G ∧ Nonempty (LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ L) := by
  let b := Module.finBasis ℝ L
  let V := Fin (Module.finrank ℝ L) → ℝ
  let L0 := V
  let _ : LieRing L0 :=
    { bracket := fun x y ↦ b.equivFun ⁅b.equivFun.symm x, b.equivFun.symm y⁆
      add_lie := fun x y z ↦ by simp [map_add, add_lie]
      lie_add := fun x y z ↦ by simp [map_add, lie_add]
      lie_self := fun x ↦ by simp
      leibniz_lie := fun x y z ↦ by
        simp only [LinearEquiv.symm_apply_apply]
        rw [leibniz_lie, map_add] }
  let _ : LieAlgebra ℝ L0 :=
    { lie_smul := fun r x y ↦ by
        change b.equivFun ⁅b.equivFun.symm x, b.equivFun.symm (r • y)⁆ =
          r • b.equivFun ⁅b.equivFun.symm x, b.equivFun.symm y⁆
        simp }
  let eL : L0 ≃ₗ⁅ℝ⁆ L :=
    { toFun := b.equivFun.symm
      invFun := b.equivFun
      left_inv := b.equivFun.right_inv
      right_inv := b.equivFun.left_inv
      map_add' := b.equivFun.symm.map_add
      map_smul' := b.equivFun.symm.map_smul
      map_lie' := fun {x y} ↦ by
        change b.equivFun.symm (b.equivFun ⁅b.equivFun.symm x, b.equivFun.symm y⁆) =
          ⁅b.equivFun.symm x, b.equivFun.symm y⁆
        exact b.equivFun.symm_apply_apply _ }
  obtain ⟨E, h1, h2, h3, M, h4, I, G, h5, h6, h7, h8, h9, h10, hsc, ⟨eG⟩⟩ :=
    exists_simplyConnected_lieGroup_of_lieAlgebra_type0 (L := L0)
  exact ⟨E, h1, h2, h3, M, h4, I, G, h5, h6, h7, h8, h9, h10, hsc, ⟨eG.trans eL⟩⟩

end LieThird

end PaperLib.LieGroup
