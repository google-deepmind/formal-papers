/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Multigraph
public import PaperLib.Geometry.Euclidean.ReflectionGroup
public import PaperLib.Geometry.Euclidean.RigidMotion
public import Mathlib.Algebra.MvPolynomial.Funext
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Affine Orbit Rigidity Matrices, Switching Invariance, and Generic Rank

Affine orbit rigidity operators for gain multigraphs acting by Euclidean isometries:
* `Graph.GainGraph.derivedSimpleGraph`, `derivedSimpleGraph_adj`, `derivedSimpleGraph_adj_left_mul`
* `EuclideanGeometry.isometryLinearPart_inv_sub`, `EuclideanGeometry.sub_isometry_eq`
* `EuclideanGeometry.liftedAffineConfig`, `EuclideanGeometry.symAffineVelocitySubmodule`,
  `EuclideanGeometry.symAffineVelocityLinearEquiv`, `EuclideanGeometry.affineOrbitRigidityMap`,
  `EuclideanGeometry.affineOrbitRigidityMap_apply_nonloop`,
  `EuclideanGeometry.affineOrbitRigidityMap_apply_loop`,
  `EuclideanGeometry.kerDerivedFlexEquivKerAffineOrbit`
* `EuclideanGeometry.affineOrbitRigidityRow`,
  `EuclideanGeometry.linearIndependent_affineOrbitRigidityRow_iff_surjective`,
  `EuclideanGeometry.trivialAffineSymFlexSubmodule`,
  `EuclideanGeometry.trivialAffineSymFlexSubmodule_le_ker_affineOrbitRigidityMap`,
  `EuclideanGeometry.symRigidMotionSubmodule`,
  `EuclideanGeometry.symRigidMotion_restrict_mem_trivial`
* `EuclideanGeometry.IsOrbitSymRigid`, `EuclideanGeometry.orbitRank`,
  `EuclideanGeometry.IsOrbitGeneric`, `EuclideanGeometry.IsOrbitRigid`,
  `EuclideanGeometry.IsOrbitIndep`, `EuclideanGeometry.IsOrbitMinimallyRigid`,
  `EuclideanGeometry.isOrbitIndep_iff_exists_surjective`,
  `EuclideanGeometry.isOrbitIndep_iff_forall_isOrbitGeneric`,
  `EuclideanGeometry.isOrbitIndep_iff_orbitRank_eq`,
  `EuclideanGeometry.isOrbitRigid_iff_exists_isOrbitGeneric`
* `EuclideanGeometry.affineOrbitRigidityMap_switchPotential`,
  `Graph.GainGraph.IsSwitchingEquiv.isOrbitRigid_iff`,
  `Graph.GainGraph.IsSwitchingEquiv.isOrbitIndep_iff`,
  `Graph.GainGraph.IsSwitchingEquiv.isOrbitMinimallyRigid_iff`,
  `Graph.GainGraph.Iso.orbitRank_eq`, `Graph.GainGraph.Iso.isOrbitGeneric_iff`,
  `Graph.GainGraph.Iso.isOrbitSymRigid_iff`, `Graph.GainGraph.Iso.isOrbitRigid_iff`,
  `Graph.GainGraph.Iso.isOrbitIndep_iff`, `Graph.GainGraph.Iso.isOrbitMinimallyRigid_iff`
* `EuclideanGeometry.configToCoord`, `EuclideanGeometry.coordToConfig`,
  `EuclideanGeometry.affineOrbitRigidityEntryPoly`, `EuclideanGeometry.affineOrbitRigidityMatrix`,
  `EuclideanGeometry.exists_isOrbitGeneric_and_mvPoly_ne_zero`
* `EuclideanGeometry.xAxisReflection`, `EuclideanGeometry.xAxisReflectionHom`,
  `EuclideanGeometry.isOrbitMinimallyRigid_orderTwoLoopExample`,
  `EuclideanGeometry.not_isOrbitIndep_orderTwoLoopExample_one`,
  `EuclideanGeometry.not_isOrbitRigid_segmentExample_xAxisReflection`

## References

* Jack Esson, Eleftherios Kastis, Bernd Schulze, *Orientation-Reversing Crystallographic
  Rigidity*, arXiv:2502.14392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped EuclideanGeometry Graph InnerProductSpace Matrix

/-! ### Derived simple graph of a gain multigraph -/

namespace Graph

namespace GainGraph

section DerivedSimpleGraph

variable {α β Γ : Type*} [Group Γ] (M : GainGraph α β Γ)

/-- The derived `Γ`-symmetric simple graph `M.derivedSimpleGraph` on `V(M.graph) × Γ`. -/
def derivedSimpleGraph : SimpleGraph (V(M.graph) × Γ) where
  Adj u v := ∃ e : E(M.graph),
    (u.1 = M.orient.tail e ∧ v.1 = M.orient.head e ∧ u.2⁻¹ * v.2 = M.gain e) ∨
    (v.1 = M.orient.tail e ∧ u.1 = M.orient.head e ∧ v.2⁻¹ * u.2 = M.gain e)
  symm := ⟨fun _ _ ⟨e, h⟩ ↦ ⟨e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨e, h⟩ ↦ by
    rcases h with ⟨ht, hh, hg⟩ | ⟨ht, hh, hg⟩ <;>
      exact M.gain_ne_one_of_isLoop e (ht.symm.trans hh) (by rw [← hg, inv_mul_cancel])⟩

theorem derivedSimpleGraph_adj_def (u v : V(M.graph) × Γ) :
    M.derivedSimpleGraph.Adj u v =
      ∃ e : E(M.graph),
        (u.1 = M.orient.tail e ∧ v.1 = M.orient.head e ∧ u.2⁻¹ * v.2 = M.gain e) ∨
        (v.1 = M.orient.tail e ∧ u.1 = M.orient.head e ∧ v.2⁻¹ * u.2 = M.gain e) := rfl

@[simp, grind =]
theorem derivedSimpleGraph_adj (u v : V(M.graph) × Γ) :
    M.derivedSimpleGraph.Adj u v ↔
      ∃ e : E(M.graph),
        (u.1 = M.orient.tail e ∧ v.1 = M.orient.head e ∧ u.2⁻¹ * v.2 = M.gain e) ∨
        (v.1 = M.orient.tail e ∧ u.1 = M.orient.head e ∧ v.2⁻¹ * u.2 = M.gain e) := Iff.rfl

/-- Every edge `e : E(M.graph)` and sheet `g : Γ` induces an edge in `M.derivedSimpleGraph`. -/
theorem derivedSimpleGraph_adj_tail_head (e : E(M.graph)) (g : Γ) :
    M.derivedSimpleGraph.Adj (M.orient.tail e, g) (M.orient.head e, g * M.gain e) :=
  ⟨e, Or.inl ⟨rfl, rfl, by group⟩⟩

/-- Left sheet multiplication preserves and reflects adjacency in `M.derivedSimpleGraph`. -/
theorem derivedSimpleGraph_adj_left_mul (h : Γ) (v₁ v₂ : V(M.graph)) (g₁ g₂ : Γ) :
    M.derivedSimpleGraph.Adj (v₁, h * g₁) (v₂, h * g₂) ↔
      M.derivedSimpleGraph.Adj (v₁, g₁) (v₂, g₂) := by
  simp only [derivedSimpleGraph_adj, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Decidable adjacency for `M.derivedSimpleGraph`. -/
instance instDecidableRelDerivedSimpleGraphAdj [Fintype E(M.graph)] [DecidableEq V(M.graph)]
    [DecidableEq Γ] : DecidableRel M.derivedSimpleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (∃ e : E(M.graph),
    (u.1 = M.orient.tail e ∧ v.1 = M.orient.head e ∧ u.2⁻¹ * v.2 = M.gain e) ∨
    (v.1 = M.orient.tail e ∧ u.1 = M.orient.head e ∧ v.2⁻¹ * u.2 = M.gain e)))

end DerivedSimpleGraph

end GainGraph

end Graph

/-! ### Affine isometry helpers and affine orbit rigidity operator -/

namespace EuclideanGeometry

section IsometryHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Applying `isometryLinearPart γ` to `x - y` yields `γ x - γ y`. -/
theorem isometryLinearPart_sub (γ : V ≃ᵢ V) (x y : V) :
    isometryLinearPart γ (x - y) = γ x - γ y := by
  rw [map_sub, isometryLinearPart_apply, isometryLinearPart_apply]; abel

/-- Transporting `x - γ y` through `isometryLinearPart γ` yields
`isometryLinearPart γ (γ⁻¹ x - y)`. -/
theorem sub_isometry_eq (γ : V ≃ᵢ V) (x y : V) :
    x - γ y = isometryLinearPart γ (γ⁻¹ x - y) := by
  have h : γ (γ⁻¹ x) = x := γ.apply_symm_apply x; rw [isometryLinearPart_sub, h]

/-- Pulling back `x - γ y` by `(isometryLinearPart γ).symm` yields `γ⁻¹ x - y`. -/
theorem isometryLinearPart_inv_sub (γ : V ≃ᵢ V) (x y : V) :
    γ⁻¹ x - y = (isometryLinearPart γ).symm (x - γ y) := by
  have hinv : (isometryLinearPart γ).symm = isometryLinearPart γ⁻¹ :=
    (map_inv isometryLinearPart γ).symm
  rw [hinv, isometryLinearPart_sub]; simp

/-- Affine decomposition `γ x = isometryLinearPart γ x + γ 0` of a Euclidean isometry. -/
theorem isometry_apply_eq_linearPart_add (γ : V ≃ᵢ V) (x : V) :
    γ x = isometryLinearPart γ x + γ 0 := by rw [isometryLinearPart_apply, sub_add_cancel]

end IsometryHelpers

section AffineOrbitOperator

variable {α β Γ V : Type*} [Group Γ]

/-- Lifted `(Γ, ι)`-equivariant affine configuration `(v, γ) ↦ ι γ (p v)` on `α' × Γ`. -/
def liftedAffineConfig {α' : Type*} [PseudoMetricSpace V]
    (ι : Γ →* (V ≃ᵢ V)) (p : α' → V) : α' × Γ → V := fun vg ↦ ι vg.2 (p vg.1)

theorem liftedAffineConfig_def {α' : Type*} [PseudoMetricSpace V]
    (ι : Γ →* (V ≃ᵢ V)) (p : α' → V) :
    liftedAffineConfig ι p = fun vg ↦ ι vg.2 (p vg.1) := rfl

@[simp, grind =]
theorem liftedAffineConfig_apply {α' : Type*} [PseudoMetricSpace V]
    (ι : Γ →* (V ≃ᵢ V)) (p : α' → V) (vg : α' × Γ) :
    liftedAffineConfig ι p vg = ι vg.2 (p vg.1) := rfl

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Submodule of affine-equivariant velocities `u (v, γ) = isometryLinearPart (ι γ) (u (v, 1))`.
-/
def symAffineVelocitySubmodule (ι : Γ →* (V ≃ᵢ V)) (α' : Type*) :
    Submodule ℝ (α' × Γ → V) where
  carrier := {u | ∀ (v : α') (γ : Γ), u (v, γ) = isometryLinearPart (ι γ) (u (v, 1))}
  zero_mem' _ _ := by simp
  add_mem' {u₁ u₂} h₁ h₂ v γ := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at h₁ h₂ ⊢; rw [h₁ v γ, h₂ v γ, map_add]
  smul_mem' c {u} hu v γ := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply] at hu ⊢; rw [hu v γ, map_smul]

theorem symAffineVelocitySubmodule_def (ι : Γ →* (V ≃ᵢ V)) (α' : Type*) :
    (symAffineVelocitySubmodule ι α' : Set (α' × Γ → V)) =
      {u | ∀ (v : α') (γ : Γ), u (v, γ) = isometryLinearPart (ι γ) (u (v, 1))} := rfl

@[simp, grind =]
theorem mem_symAffineVelocitySubmodule_iff {ι : Γ →* (V ≃ᵢ V)} {α' : Type*} {u : α' × Γ → V} :
    u ∈ symAffineVelocitySubmodule ι α' ↔
      ∀ (v : α') (γ : Γ), u (v, γ) = isometryLinearPart (ι γ) (u (v, 1)) := Iff.rfl

/-- Sheet-`1` restriction `ℝ`-linear isomorphism `symAffineVelocitySubmodule ι α' ≃ₗ[ℝ] (α' → V)`.
-/
noncomputable def symAffineVelocityLinearEquiv (ι : Γ →* (V ≃ᵢ V)) (α' : Type*) :
    symAffineVelocitySubmodule ι α' ≃ₗ[ℝ] (α' → V) where
  toFun u v := u.val (v, 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun vg ↦ isometryLinearPart (ι vg.2) (w vg.1), fun v γ ↦ by simp [map_one]⟩
  left_inv u := by ext ⟨v, γ⟩; exact (u.property v γ).symm
  right_inv w := by ext v; simp [map_one]

@[simp, grind =]
theorem symAffineVelocityLinearEquiv_apply (ι : Γ →* (V ≃ᵢ V)) (α' : Type*)
    (u : symAffineVelocitySubmodule ι α') (v : α') :
    symAffineVelocityLinearEquiv ι α' u v = u.val (v, 1) := rfl

@[simp, grind =]
theorem symAffineVelocityLinearEquiv_symm_apply (ι : Γ →* (V ≃ᵢ V)) (α' : Type*)
    (w : α' → V) (vg : α' × Γ) :
    ((symAffineVelocityLinearEquiv ι α').symm w : α' × Γ → V) vg =
      isometryLinearPart (ι vg.2) (w vg.1) := rfl

variable (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V)) (p : V(M.graph) → V)

/-- The affine orbit rigidity operator `(V(M.graph) → V) →ₗ[ℝ] (E(M.graph) → ℝ)`. -/
noncomputable def affineOrbitRigidityMap : (V(M.graph) → V) →ₗ[ℝ] (E(M.graph) → ℝ) where
  toFun u e :=
    ⟪p (M.orient.tail e) - ι (M.gain e) (p (M.orient.head e)),
      u (M.orient.tail e) - isometryLinearPart (ι (M.gain e)) (u (M.orient.head e))⟫_ℝ
  map_add' u₁ u₂ := by
    ext e; simp only [Pi.add_apply, map_add]
    have hsub : (u₁ (M.orient.tail e) + u₂ (M.orient.tail e)) -
        (isometryLinearPart (ι (M.gain e)) (u₁ (M.orient.head e)) +
          isometryLinearPart (ι (M.gain e)) (u₂ (M.orient.head e))) =
        (u₁ (M.orient.tail e) - isometryLinearPart (ι (M.gain e)) (u₁ (M.orient.head e))) +
          (u₂ (M.orient.tail e) - isometryLinearPart (ι (M.gain e)) (u₂ (M.orient.head e))) := by
      abel
    rw [hsub, inner_add_right]
  map_smul' c u := by
    ext e; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul, ← smul_sub,
      real_inner_smul_right]

theorem affineOrbitRigidityMap_def :
    (affineOrbitRigidityMap M ι p : (V(M.graph) → V) → (E(M.graph) → ℝ)) =
      fun u e ↦
        ⟪p (M.orient.tail e) - ι (M.gain e) (p (M.orient.head e)),
          u (M.orient.tail e) -
            isometryLinearPart (ι (M.gain e)) (u (M.orient.head e))⟫_ℝ := rfl

@[simp, grind =]
theorem affineOrbitRigidityMap_apply (u : V(M.graph) → V) (e : E(M.graph)) :
    affineOrbitRigidityMap M ι p u e =
      ⟪p (M.orient.tail e) - ι (M.gain e) (p (M.orient.head e)),
        u (M.orient.tail e) - isometryLinearPart (ι (M.gain e)) (u (M.orient.head e))⟫_ℝ := rfl

/-- Tail/head decomposition of `affineOrbitRigidityMap`:
`⟪p t - ι g (p h), u t⟫_ℝ + ⟪p h - (ι g)⁻¹ (p t), u h⟫_ℝ`. -/
theorem affineOrbitRigidityMap_apply_nonloop (u : V(M.graph) → V) (e : E(M.graph)) :
    affineOrbitRigidityMap M ι p u e =
      ⟪p (M.orient.tail e) - ι (M.gain e) (p (M.orient.head e)), u (M.orient.tail e)⟫_ℝ +
        ⟪p (M.orient.head e) - (ι (M.gain e))⁻¹ (p (M.orient.tail e)),
          u (M.orient.head e)⟫_ℝ := by
  rw [affineOrbitRigidityMap_apply, inner_sub_right]
  let L := isometryLinearPart (ι (M.gain e))
  have hhead : ⟪p (M.orient.tail e) - ι (M.gain e) (p (M.orient.head e)),
      L (u (M.orient.head e))⟫_ℝ =
      -⟪p (M.orient.head e) - (ι (M.gain e))⁻¹ (p (M.orient.tail e)),
        u (M.orient.head e)⟫_ℝ := by
    calc ⟪p (M.orient.tail e) - ι (M.gain e) (p (M.orient.head e)), L (u (M.orient.head e))⟫_ℝ
        = ⟪L (L.symm (p (M.orient.tail e) - ι (M.gain e) (p (M.orient.head e)))),
            L (u (M.orient.head e))⟫_ℝ := by rw [L.apply_symm_apply]
      _ = ⟪L.symm (p (M.orient.tail e) - ι (M.gain e) (p (M.orient.head e))),
            u (M.orient.head e)⟫_ℝ := L.inner_map_map _ _
      _ = ⟪(ι (M.gain e))⁻¹ (p (M.orient.tail e)) - p (M.orient.head e),
            u (M.orient.head e)⟫_ℝ := by rw [← isometryLinearPart_inv_sub]
      _ = -⟪p (M.orient.head e) - (ι (M.gain e))⁻¹ (p (M.orient.tail e)),
            u (M.orient.head e)⟫_ℝ := by rw [← neg_sub (p (M.orient.head e)), inner_neg_left]
  rw [hhead, sub_neg_eq_add]

/-- Loop specialization of `affineOrbitRigidityMap` when `M.orient.tail e = M.orient.head e`. -/
theorem affineOrbitRigidityMap_apply_loop (u : V(M.graph) → V) {e : E(M.graph)}
    (hloop : M.orient.tail e = M.orient.head e) :
    affineOrbitRigidityMap M ι p u e =
      ⟪2 • p (M.orient.tail e) - ι (M.gain e) (p (M.orient.tail e)) -
        (ι (M.gain e))⁻¹ (p (M.orient.tail e)), u (M.orient.tail e)⟫_ℝ := by
  rw [affineOrbitRigidityMap_apply_nonloop, ← hloop, ← inner_add_left]; congr 1; rw [two_smul]; abel

private lemma lifted_strain_eq_of_mem_symAffineVelocity
    {u : V(M.graph) × Γ → V} (hu : u ∈ symAffineVelocitySubmodule ι V(M.graph))
    (e : E(M.graph)) (g : Γ) :
    ⟪liftedAffineConfig ι p (M.orient.tail e, g) -
        liftedAffineConfig ι p (M.orient.head e, g * M.gain e),
      u (M.orient.tail e, g) - u (M.orient.head e, g * M.gain e)⟫_ℝ =
      affineOrbitRigidityMap M ι p (fun v ↦ u (v, 1)) e := by
  simp only [liftedAffineConfig_apply, map_mul, IsometryEquiv.mul_apply]
  have hp_eq : ι g (p (M.orient.tail e)) - ι g (ι (M.gain e) (p (M.orient.head e))) =
      isometryLinearPart (ι g) (p (M.orient.tail e) - ι (M.gain e) (p (M.orient.head e))) :=
    (isometryLinearPart_sub (ι g) _ _).symm
  have hu_t := hu (M.orient.tail e) g
  have hu_h : u (M.orient.head e, g * M.gain e) =
      isometryLinearPart (ι g) (isometryLinearPart (ι (M.gain e)) (u (M.orient.head e, 1))) := by
    rw [hu (M.orient.head e) (g * M.gain e), map_mul, map_mul, LinearIsometryEquiv.coe_mul,
      Function.comp_apply]
  rw [hp_eq, hu_t, hu_h, ← map_sub, (isometryLinearPart (ι g)).inner_map_map,
    affineOrbitRigidityMap_apply]

/-- Explicit `ℝ`-linear isomorphism identifying `(Γ, ι)`-symmetric infinitesimal flexes of
`(M.derivedSimpleGraph, liftedAffineConfig ι p)` with
`LinearMap.ker (affineOrbitRigidityMap M ι p)`. -/
noncomputable def kerDerivedFlexEquivKerAffineOrbit :
    ↥(infinitesimalFlexSubmodule M.derivedSimpleGraph (liftedAffineConfig ι p) ⊓
      symAffineVelocitySubmodule ι V(M.graph)) ≃ₗ[ℝ]
      ↥(LinearMap.ker (affineOrbitRigidityMap M ι p)) where
  toFun u := ⟨fun v ↦ u.val (v, 1), LinearMap.mem_ker.mpr <| funext fun e ↦ by
    have h0 := (mem_infinitesimalFlexSubmodule_iff.mp u.property.1) _ _
      (M.derivedSimpleGraph_adj_tail_head e 1)
    rw [lifted_strain_eq_of_mem_symAffineVelocity M ι p u.property.2 e 1] at h0; exact h0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun vg ↦ isometryLinearPart (ι vg.2) (w.val vg.1), by
    have hsym : (fun vg : V(M.graph) × Γ ↦ isometryLinearPart (ι vg.2) (w.val vg.1)) ∈
        symAffineVelocitySubmodule ι V(M.graph) := fun v γ ↦ by simp [map_one]
    refine ⟨mem_infinitesimalFlexSubmodule_iff.mpr ?_, hsym⟩
    have hw1 : (fun v ↦ isometryLinearPart (ι 1) (w.val v)) = w.val := by ext v; simp [map_one]
    rintro ⟨v₁, g₁⟩ ⟨v₂, g₂⟩ hadj
    rw [Graph.GainGraph.derivedSimpleGraph_adj] at hadj
    rcases hadj with ⟨e, ⟨rfl, rfl, hg⟩ | ⟨rfl, rfl, hg⟩⟩
    · have hg2 : g₂ = g₁ * M.gain e := by rw [← hg]; group
      subst hg2; rw [lifted_strain_eq_of_mem_symAffineVelocity M ι p hsym e g₁, hw1,
        LinearMap.mem_ker.mp w.property, Pi.zero_apply]
    · have hg1 : g₁ = g₂ * M.gain e := by rw [← hg]; group
      subst hg1
      rw [← neg_sub (liftedAffineConfig ι p (M.orient.tail e, g₂)),
        ← neg_sub (isometryLinearPart (ι g₂) (w.val (M.orient.tail e))),
        inner_neg_left, inner_neg_right, neg_neg]
      change ⟪liftedAffineConfig ι p (M.orient.tail e, g₂) -
          liftedAffineConfig ι p (M.orient.head e, g₂ * M.gain e),
        (fun vg : V(M.graph) × Γ ↦ isometryLinearPart (ι vg.2) (w.val vg.1))
          (M.orient.tail e, g₂) -
        (fun vg : V(M.graph) × Γ ↦ isometryLinearPart (ι vg.2) (w.val vg.1))
          (M.orient.head e, g₂ * M.gain e)⟫_ℝ = 0
      rw [lifted_strain_eq_of_mem_symAffineVelocity M ι p hsym e g₂, hw1,
        LinearMap.mem_ker.mp w.property, Pi.zero_apply]⟩
  left_inv u := by ext ⟨v, γ⟩; exact (u.property.2 v γ).symm
  right_inv w := by ext v; simp [map_one]

@[simp, grind =]
theorem kerDerivedFlexEquivKerAffineOrbit_apply
    (u : ↥(infinitesimalFlexSubmodule M.derivedSimpleGraph (liftedAffineConfig ι p) ⊓
      symAffineVelocitySubmodule ι V(M.graph))) (v : V(M.graph)) :
    Subtype.val (kerDerivedFlexEquivKerAffineOrbit M ι p u) v = Subtype.val u (v, 1) := rfl

@[simp, grind =]
theorem kerDerivedFlexEquivKerAffineOrbit_symm_apply
    (w : ↥(LinearMap.ker (affineOrbitRigidityMap M ι p))) (vg : V(M.graph) × Γ) :
    Subtype.val ((kerDerivedFlexEquivKerAffineOrbit M ι p).symm w) vg =
      isometryLinearPart (ι vg.2) (Subtype.val w vg.1) := rfl

/-- The row linear functional `(V(M.graph) → V) →ₗ[ℝ] ℝ` associated to edge `e : E(M.graph)`. -/
noncomputable def affineOrbitRigidityRow (e : E(M.graph)) : (V(M.graph) → V) →ₗ[ℝ] ℝ where
  toFun u := affineOrbitRigidityMap M ι p u e
  map_add' u₁ u₂ := congr_fun ((affineOrbitRigidityMap M ι p).map_add u₁ u₂) e
  map_smul' c u := congr_fun ((affineOrbitRigidityMap M ι p).map_smul c u) e

theorem affineOrbitRigidityRow_def (e : E(M.graph)) :
    (affineOrbitRigidityRow M ι p e : (V(M.graph) → V) → ℝ) =
      fun u ↦ affineOrbitRigidityMap M ι p u e := rfl

@[simp, grind =]
theorem affineOrbitRigidityRow_apply (e : E(M.graph)) (u : V(M.graph) → V) :
    affineOrbitRigidityRow M ι p e u = affineOrbitRigidityMap M ι p u e := rfl

/-- For finite `E(M.graph)`, row linear independence is equivalent to surjectivity of
`affineOrbitRigidityMap M ι p`. -/
theorem linearIndependent_affineOrbitRigidityRow_iff_surjective (hE : E(M.graph).Finite) :
    LinearIndependent ℝ (affineOrbitRigidityRow M ι p) ↔
      Function.Surjective (affineOrbitRigidityMap M ι p) := by
  classical
  have _ : Fintype E(M.graph) := hE.fintype
  refine ⟨fun hli ↦ ?_, fun hsurj ↦ Fintype.linearIndependent_iff.mpr fun c hc e₀ ↦ ?_⟩
  · by_contra hnsurj
    have hlt : LinearMap.range (affineOrbitRigidityMap M ι p) < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ hnsurj (LinearMap.range_eq_top.mp htop)
    obtain ⟨φ, hφ_ne, hφ_le⟩ :=
      Submodule.exists_le_ker_of_lt_top (LinearMap.range (affineOrbitRigidityMap M ι p)) hlt
    let c : E(M.graph) → ℝ := fun e ↦ φ (Pi.single e 1)
    have hc_ne : ∃ e₀, c e₀ ≠ 0 := by
      by_contra hc_all; push Not at hc_all; apply hφ_ne
      refine LinearMap.ext fun y ↦ ?_
      have hy : y = ∑ e : E(M.graph), y e • Pi.single e (1 : ℝ) := by
        ext e'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]; simp [c, hc_all]
    have hsum : ∑ e : E(M.graph), c e • affineOrbitRigidityRow M ι p e = 0 := by
      ext u; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        affineOrbitRigidityRow_apply, LinearMap.zero_apply]
      have hu_eq : affineOrbitRigidityMap M ι p u =
          ∑ e : E(M.graph), affineOrbitRigidityMap M ι p u e • Pi.single e (1 : ℝ) := by
        ext e'; simp [Finset.sum_apply, Pi.single_apply]
      have hker : φ (affineOrbitRigidityMap M ι p u) = 0 := LinearMap.mem_ker.mp (hφ_le ⟨u, rfl⟩)
      rw [hu_eq, map_sum] at hker; simp only [map_smul, smul_eq_mul] at hker
      simpa only [c, mul_comm] using hker
    obtain ⟨e₀, he₀⟩ := hc_ne; exact he₀ (Fintype.linearIndependent_iff.mp hli c hsum e₀)
  · obtain ⟨u, hu⟩ := hsurj (Pi.single e₀ 1)
    have h0 := congrArg (fun f : (V(M.graph) → V) →ₗ[ℝ] ℝ ↦ f u) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      affineOrbitRigidityRow_apply, LinearMap.zero_apply, hu, Pi.single_apply] at h0
    simpa using h0

end AffineOrbitOperator

/-! ### Trivial symmetric flexes, rigidity, independence, and generic rank -/

section RigidityAndGeneric

variable {α β Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Submodule of trivial `(Γ, ι)`-symmetric infinitesimal flexes at `p`. -/
noncomputable def trivialAffineSymFlexSubmodule (M : Graph.GainGraph α β Γ)
    (ι : Γ →* (V ≃ᵢ V)) (p : V(M.graph) → V) : Submodule ℝ (V(M.graph) → V) where
  carrier := {u | ∃ w : V → V, IsInfinitesimalRigidMotion w ∧
    ∀ (v : V(M.graph)) (γ : Γ), w (ι γ (p v)) = isometryLinearPart (ι γ) (u v)}
  zero_mem' := ⟨0, (infinitesimalRigidMotionSubmodule V).zero_mem, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨w₁, hw₁, he₁⟩ ⟨w₂, hw₂, he₂⟩
    refine ⟨w₁ + w₂, (infinitesimalRigidMotionSubmodule V).add_mem hw₁ hw₂, fun v γ ↦ ?_⟩
    simp [he₁ v γ, he₂ v γ, map_add]
  smul_mem' c := by
    rintro u ⟨w, hw, he⟩
    refine ⟨c • w, (infinitesimalRigidMotionSubmodule V).smul_mem c hw, fun v γ ↦ ?_⟩
    simp [he v γ, map_smul]

theorem trivialAffineSymFlexSubmodule_def (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    (p : V(M.graph) → V) :
    (trivialAffineSymFlexSubmodule M ι p : Set (V(M.graph) → V)) =
      {u | ∃ w : V → V, IsInfinitesimalRigidMotion w ∧
        ∀ (v : V(M.graph)) (γ : Γ), w (ι γ (p v)) = isometryLinearPart (ι γ) (u v)} := rfl

@[simp, grind =]
theorem mem_trivialAffineSymFlexSubmodule_iff {M : Graph.GainGraph α β Γ}
    {ι : Γ →* (V ≃ᵢ V)} {p u : V(M.graph) → V} :
    u ∈ trivialAffineSymFlexSubmodule M ι p ↔
      ∃ w : V → V, IsInfinitesimalRigidMotion w ∧
        ∀ (v : V(M.graph)) (γ : Γ), w (ι γ (p v)) = isometryLinearPart (ι γ) (u v) := Iff.rfl

/-- Every trivial `(Γ, ι)`-symmetric flex lies in `LinearMap.ker (affineOrbitRigidityMap M ι p)`.
-/
theorem trivialAffineSymFlexSubmodule_le_ker_affineOrbitRigidityMap
    (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V)) (p : V(M.graph) → V) :
    trivialAffineSymFlexSubmodule M ι p ≤ LinearMap.ker (affineOrbitRigidityMap M ι p) := by
  rintro u ⟨w, hw, hwu⟩
  rw [LinearMap.mem_ker]; ext e; rw [Pi.zero_apply, affineOrbitRigidityMap_apply]
  have ht : w (p (M.orient.tail e)) = u (M.orient.tail e) := by
    simpa [map_one] using hwu (M.orient.tail e) 1
  have hh := hwu (M.orient.head e) (M.gain e)
  rw [← ht, ← hh, real_inner_comm]
  exact hw (p (M.orient.tail e)) (ι (M.gain e) (p (M.orient.head e)))

/-- Submodule of `(Γ, ι)`-equivariant ambient infinitesimal rigid motions on `V`. -/
noncomputable def symRigidMotionSubmodule (ι : Γ →* (V ≃ᵢ V)) : Submodule ℝ (V → V) where
  carrier := {w | IsInfinitesimalRigidMotion w ∧
    ∀ (γ : Γ) (x : V), w (ι γ x) = isometryLinearPart (ι γ) (w x)}
  zero_mem' := ⟨(infinitesimalRigidMotionSubmodule V).zero_mem, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨h₁, he₁⟩ ⟨h₂, he₂⟩
    refine ⟨(infinitesimalRigidMotionSubmodule V).add_mem h₁ h₂, fun γ x ↦ ?_⟩
    simp [he₁ γ x, he₂ γ x, map_add]
  smul_mem' c := by
    rintro w ⟨hw, he⟩
    refine ⟨(infinitesimalRigidMotionSubmodule V).smul_mem c hw, fun γ x ↦ ?_⟩
    simp [he γ x, map_smul]

theorem symRigidMotionSubmodule_def (ι : Γ →* (V ≃ᵢ V)) :
    (symRigidMotionSubmodule ι : Set (V → V)) =
      {w | IsInfinitesimalRigidMotion w ∧
        ∀ (γ : Γ) (x : V), w (ι γ x) = isometryLinearPart (ι γ) (w x)} := rfl

@[simp, grind =]
theorem mem_symRigidMotionSubmodule_iff {ι : Γ →* (V ≃ᵢ V)} {w : V → V} :
    w ∈ symRigidMotionSubmodule ι ↔
      IsInfinitesimalRigidMotion w ∧
        ∀ (γ : Γ) (x : V), w (ι γ x) = isometryLinearPart (ι γ) (w x) := Iff.rfl

/-- Restricting a `(Γ, ι)`-equivariant rigid motion to `p` gives a trivial symmetric flex. -/
theorem symRigidMotion_restrict_mem_trivial (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    (p : V(M.graph) → V) {w : V → V} (hw : w ∈ symRigidMotionSubmodule ι) :
    restrictToConfig p w ∈ trivialAffineSymFlexSubmodule M ι p :=
  ⟨w, hw.1, fun v γ ↦ hw.2 γ (p v)⟩

section Predicates

variable (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))

/-- `(M, ι, p)` is symmetrically infinitesimally rigid iff every kernel flex is trivial. -/
def IsOrbitSymRigid (p : V(M.graph) → V) : Prop :=
  LinearMap.ker (affineOrbitRigidityMap M ι p) = trivialAffineSymFlexSubmodule M ι p

theorem isOrbitSymRigid_def (p : V(M.graph) → V) :
    IsOrbitSymRigid M ι p =
      (LinearMap.ker (affineOrbitRigidityMap M ι p) =
        trivialAffineSymFlexSubmodule M ι p) := rfl

/-- Real rank of `affineOrbitRigidityMap M ι p`. -/
noncomputable def orbitRank (p : V(M.graph) → V) : ℕ :=
  Module.finrank ℝ (LinearMap.range (affineOrbitRigidityMap M ι p))

theorem orbitRank_def (p : V(M.graph) → V) :
    orbitRank M ι p = Module.finrank ℝ (LinearMap.range (affineOrbitRigidityMap M ι p)) := rfl

/-- A configuration `p` is orbit-generic iff it maximizes `orbitRank M ι`. -/
def IsOrbitGeneric (p : V(M.graph) → V) : Prop :=
  ∀ q : V(M.graph) → V, orbitRank M ι q ≤ orbitRank M ι p

theorem isOrbitGeneric_def (p : V(M.graph) → V) :
    IsOrbitGeneric M ι p = ∀ q : V(M.graph) → V, orbitRank M ι q ≤ orbitRank M ι p := rfl

/-- `M` is `(Γ, ι)`-orbit rigid iff every orbit-generic configuration is symmetrically rigid. -/
def IsOrbitRigid : Prop :=
  ∀ p : V(M.graph) → V, IsOrbitGeneric M ι p → IsOrbitSymRigid M ι p

theorem isOrbitRigid_def :
    IsOrbitRigid M ι = ∀ p : V(M.graph) → V, IsOrbitGeneric M ι p → IsOrbitSymRigid M ι p := rfl

/-- `M` is `(Γ, ι)`-orbit independent iff some configuration has linearly independent rows. -/
def IsOrbitIndep : Prop :=
  ∃ p : V(M.graph) → V, LinearIndependent ℝ (affineOrbitRigidityRow M ι p)

theorem isOrbitIndep_def :
    IsOrbitIndep M ι = ∃ p : V(M.graph) → V, LinearIndependent ℝ (affineOrbitRigidityRow M ι p) :=
  rfl

/-- `M` is minimally `(Γ, ι)`-orbit rigid iff it is both orbit-rigid and orbit-independent. -/
def IsOrbitMinimallyRigid : Prop := IsOrbitRigid M ι ∧ IsOrbitIndep M ι

theorem isOrbitMinimallyRigid_def :
    IsOrbitMinimallyRigid M ι = (IsOrbitRigid M ι ∧ IsOrbitIndep M ι) := rfl

end Predicates

@[simp, grind =]
theorem isOrbitSymRigid_iff {M : Graph.GainGraph α β Γ} {ι : Γ →* (V ≃ᵢ V)}
    {p : V(M.graph) → V} :
    IsOrbitSymRigid M ι p ↔
      LinearMap.ker (affineOrbitRigidityMap M ι p) =
        trivialAffineSymFlexSubmodule M ι p := Iff.rfl

@[simp, grind =]
theorem isOrbitGeneric_iff {M : Graph.GainGraph α β Γ} {ι : Γ →* (V ≃ᵢ V)}
    {p : V(M.graph) → V} :
    IsOrbitGeneric M ι p ↔ ∀ q : V(M.graph) → V, orbitRank M ι q ≤ orbitRank M ι p := Iff.rfl

@[simp, grind =]
theorem isOrbitRigid_iff {M : Graph.GainGraph α β Γ} {ι : Γ →* (V ≃ᵢ V)} :
    IsOrbitRigid M ι ↔ ∀ p : V(M.graph) → V, IsOrbitGeneric M ι p → IsOrbitSymRigid M ι p :=
  Iff.rfl

@[simp, grind =]
theorem isOrbitIndep_iff {M : Graph.GainGraph α β Γ} {ι : Γ →* (V ≃ᵢ V)} :
    IsOrbitIndep M ι ↔ ∃ p : V(M.graph) → V, LinearIndependent ℝ (affineOrbitRigidityRow M ι p) :=
  Iff.rfl

@[simp, grind =]
theorem isOrbitMinimallyRigid_iff {M : Graph.GainGraph α β Γ} {ι : Γ →* (V ≃ᵢ V)} :
    IsOrbitMinimallyRigid M ι ↔ IsOrbitRigid M ι ∧ IsOrbitIndep M ι := Iff.rfl

/-- Any two orbit-generic configurations have equal `orbitRank`. -/
theorem IsOrbitGeneric.orbitRank_eq {M : Graph.GainGraph α β Γ} {ι : Γ →* (V ≃ᵢ V)}
    {p q : V(M.graph) → V} (hp : IsOrbitGeneric M ι p) (hq : IsOrbitGeneric M ι q) :
    orbitRank M ι p = orbitRank M ι q := le_antisymm (hq p) (hp q)

private lemma exists_isOrbitGeneric_of_bddAbove (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    {N : ℕ} (hbdd : ∀ q : V(M.graph) → V, orbitRank M ι q ≤ N) :
    ∃ p : V(M.graph) → V, IsOrbitGeneric M ι p := by
  classical
  let S : Set ℕ := {r | ∃ q : V(M.graph) → V, orbitRank M ι q = r}
  have hne : S.Nonempty := ⟨orbitRank M ι 0, 0, rfl⟩
  have hB : BddAbove S := ⟨N, fun r ⟨q, hq⟩ ↦ hq ▸ hbdd q⟩
  obtain ⟨p, hp⟩ := Nat.sSup_mem hne hB; exact ⟨p, fun q ↦ hp ▸ le_csSup hB ⟨q, rfl⟩⟩

private lemma finrank_edgeFun_eq_ncard (M : Graph.GainGraph α β Γ) (hE : E(M.graph).Finite) :
    Module.finrank ℝ (E(M.graph) → ℝ) = E(M.graph).ncard := by
  have _ : Fintype E(M.graph) := hE.fintype
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]

/-- When `E(M.graph)` is finite, an orbit-generic configuration exists. -/
theorem exists_isOrbitGeneric_of_finite_edge (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    (hE : E(M.graph).Finite) : ∃ p : V(M.graph) → V, IsOrbitGeneric M ι p := by
  have _ : Fintype E(M.graph) := hE.fintype
  have _ : Module.Finite ℝ (E(M.graph) → ℝ) := Module.Finite.of_basis (Pi.basisFun ℝ _)
  exact exists_isOrbitGeneric_of_bddAbove M ι (N := E(M.graph).ncard) fun q ↦
    (Submodule.finrank_le _).trans_eq (finrank_edgeFun_eq_ncard M hE)

/-- When `V(M.graph)` is finite and `V` is finite-dimensional, an orbit-generic configuration
exists. -/
theorem exists_isOrbitGeneric_of_finite_vertex (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    (hV : V(M.graph).Finite) [FiniteDimensional ℝ V] :
    ∃ p : V(M.graph) → V, IsOrbitGeneric M ι p := by
  have _ : Fintype V(M.graph) := hV.fintype
  exact exists_isOrbitGeneric_of_bddAbove M ι (N := Module.finrank ℝ (V(M.graph) → V)) fun q ↦
    LinearMap.finrank_range_le (affineOrbitRigidityMap M ι q)

/-- For finite `E(M.graph)`, `IsOrbitIndep M ι` holds iff some configuration has surjective
`affineOrbitRigidityMap`. -/
theorem isOrbitIndep_iff_exists_surjective (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    (hE : E(M.graph).Finite) :
    IsOrbitIndep M ι ↔ ∃ p : V(M.graph) → V, Function.Surjective (affineOrbitRigidityMap M ι p) :=
  exists_congr fun p ↦ linearIndependent_affineOrbitRigidityRow_iff_surjective M ι p hE

private lemma orbitRank_eq_ncard_iff_surjective (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    (p : V(M.graph) → V) (hE : E(M.graph).Finite) :
    orbitRank M ι p = E(M.graph).ncard ↔ Function.Surjective (affineOrbitRigidityMap M ι p) := by
  have _ : Fintype E(M.graph) := hE.fintype
  have _ : Module.Finite ℝ (E(M.graph) → ℝ) := Module.Finite.of_basis (Pi.basisFun ℝ _)
  rw [orbitRank_def, ← finrank_edgeFun_eq_ncard M hE, ← LinearMap.range_eq_top]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq h, fun h ↦ by rw [h, finrank_top]⟩

/-- For finite `E(M.graph)`, `IsOrbitIndep M ι` holds iff some configuration achieves
`orbitRank M ι p = E(M.graph).ncard`. -/
theorem isOrbitIndep_iff_orbitRank_eq (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    (hE : E(M.graph).Finite) :
    IsOrbitIndep M ι ↔ ∃ p : V(M.graph) → V, orbitRank M ι p = E(M.graph).ncard := by
  rw [isOrbitIndep_iff_exists_surjective M ι hE]
  exact exists_congr fun p ↦ (orbitRank_eq_ncard_iff_surjective M ι p hE).symm

/-- For finite `E(M.graph)`, `IsOrbitIndep M ι` holds iff every orbit-generic configuration has
linearly independent orbit rigidity rows. -/
theorem isOrbitIndep_iff_forall_isOrbitGeneric (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    (hE : E(M.graph).Finite) :
    IsOrbitIndep M ι ↔
      ∀ p : V(M.graph) → V, IsOrbitGeneric M ι p →
        LinearIndependent ℝ (affineOrbitRigidityRow M ι p) := by
  have _ : Fintype E(M.graph) := hE.fintype
  have _ : Module.Finite ℝ (E(M.graph) → ℝ) := Module.Finite.of_basis (Pi.basisFun ℝ _)
  refine ⟨fun hind p hp ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨q, hq⟩ := (isOrbitIndep_iff_orbitRank_eq M ι hE).mp hind
    have hle : orbitRank M ι p ≤ E(M.graph).ncard :=
      (Submodule.finrank_le _).trans_eq (finrank_edgeFun_eq_ncard M hE)
    have hp_rank : orbitRank M ι p = E(M.graph).ncard := le_antisymm hle (hq ▸ hp q)
    exact (linearIndependent_affineOrbitRigidityRow_iff_surjective M ι p hE).mpr
      ((orbitRank_eq_ncard_iff_surjective M ι p hE).mp hp_rank)
  · obtain ⟨p, hp⟩ := exists_isOrbitGeneric_of_finite_edge M ι hE; exact ⟨p, hall p hp⟩

/-- When `V(M.graph)` is finite, `V` is finite-dimensional, and trivial flex dimension is constant
across orbit-generic configurations, `IsOrbitRigid` reduces to a single generic witness. -/
theorem isOrbitRigid_iff_exists_isOrbitGeneric (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V))
    (hV : V(M.graph).Finite) [FiniteDimensional ℝ V]
    (htriv : ∀ p q : V(M.graph) → V, IsOrbitGeneric M ι p → IsOrbitGeneric M ι q →
      Module.finrank ℝ (trivialAffineSymFlexSubmodule M ι p) =
        Module.finrank ℝ (trivialAffineSymFlexSubmodule M ι q)) :
    IsOrbitRigid M ι ↔ ∃ p : V(M.graph) → V, IsOrbitGeneric M ι p ∧ IsOrbitSymRigid M ι p := by
  have _ : Fintype V(M.graph) := hV.fintype
  constructor
  · intro hrig
    obtain ⟨p, hp⟩ := exists_isOrbitGeneric_of_finite_vertex M ι hV
    exact ⟨p, hp, hrig p hp⟩
  · rintro ⟨p, hp, hrig_p⟩ q hq
    have hrk := hp.orbitRank_eq hq
    have hrn_p := (affineOrbitRigidityMap M ι p).finrank_range_add_finrank_ker
    have hrn_q := (affineOrbitRigidityMap M ι q).finrank_range_add_finrank_ker
    have hker : Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap M ι p)) =
        Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap M ι q)) := by
      change orbitRank M ι p + _ = _ at hrn_p; change orbitRank M ι q + _ = _ at hrn_q; omega
    have hq_dim : Module.finrank ℝ (trivialAffineSymFlexSubmodule M ι q) =
        Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap M ι q)) := by
      rw [← htriv p q hp hq, ← isOrbitSymRigid_iff.mp hrig_p, hker]
    exact (Submodule.eq_of_le_of_finrank_eq
      (trivialAffineSymFlexSubmodule_le_ker_affineOrbitRigidityMap M ι q) hq_dim).symm

end RigidityAndGeneric

/-! ### Switching invariance and gain-multigraph isomorphism invariance -/

section TransportHelpers

variable {α₁ β₁ α₂ β₂ Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M₁ : Graph.GainGraph α₁ β₁ Γ} {M₂ : Graph.GainGraph α₂ β₂ Γ} {ι : Γ →* (V ≃ᵢ V)}

private lemma linearIndependent_comp_linearEquiv {E A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (eAB : A ≃ₗ[ℝ] B) (f : E → (B →ₗ[ℝ] ℝ)) :
    LinearIndependent ℝ (fun e ↦ (f e).comp eAB.toLinearMap) ↔ LinearIndependent ℝ f := by
  rw [linearIndependent_iff, linearIndependent_iff]
  have hcomb : ∀ c : E →₀ ℝ,
      Finsupp.linearCombination ℝ (fun e ↦ (f e).comp eAB.toLinearMap) c =
        (Finsupp.linearCombination ℝ f c).comp eAB.toLinearMap := fun c ↦ by
    ext x; simp [Finsupp.linearCombination_apply]
  refine ⟨fun h c hc ↦ h c (by ext a; rw [hcomb]; exact congrArg (· (eAB a)) hc),
    fun h c hc ↦ h c (by rw [hcomb] at hc; ext b; simpa using congrArg (· (eAB.symm b)) hc)⟩

private lemma orbitRank_eq_of_equiv (fP : (V(M₂.graph) → V) ≃ (V(M₁.graph) → V))
    (eV : (V(M₂.graph) → V) ≃ₗ[ℝ] (V(M₁.graph) → V))
    (eE : (E(M₂.graph) → ℝ) ≃ₗ[ℝ] (E(M₁.graph) → ℝ))
    (hR : ∀ p u, affineOrbitRigidityMap M₁ ι (fP p) (eV u) =
      eE (affineOrbitRigidityMap M₂ ι p u))
    (p : V(M₂.graph) → V) :
    orbitRank M₁ ι (fP p) = orbitRank M₂ ι p := by
  have hcomp : (affineOrbitRigidityMap M₁ ι (fP p)).comp eV.toLinearMap =
      eE.toLinearMap.comp (affineOrbitRigidityMap M₂ ι p) := LinearMap.ext (hR p)
  have hrange : LinearMap.range (affineOrbitRigidityMap M₁ ι (fP p)) =
      (LinearMap.range (affineOrbitRigidityMap M₂ ι p)).map eE.toLinearMap := by
    rw [← LinearMap.range_comp, ← hcomp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [orbitRank_def, hrange, ← (eE.submoduleMap _).finrank_eq, orbitRank_def]

private lemma isOrbitGeneric_iff_of_equiv (fP : (V(M₂.graph) → V) ≃ (V(M₁.graph) → V))
    (hrk : ∀ p, orbitRank M₁ ι (fP p) = orbitRank M₂ ι p) (p : V(M₂.graph) → V) :
    IsOrbitGeneric M₁ ι (fP p) ↔ IsOrbitGeneric M₂ ι p := by
  refine ⟨fun h q ↦ ?_, fun h q' ↦ ?_⟩
  · rw [← hrk p, ← hrk q]; exact h (fP q)
  · rw [← fP.apply_symm_apply q', hrk, hrk]; exact h (fP.symm q')

private lemma isOrbitSymRigid_iff_of_equiv (fP : (V(M₂.graph) → V) → (V(M₁.graph) → V))
    (eV : (V(M₂.graph) → V) ≃ₗ[ℝ] (V(M₁.graph) → V))
    (eE : (E(M₂.graph) → ℝ) ≃ₗ[ℝ] (E(M₁.graph) → ℝ))
    (hR : ∀ p u, affineOrbitRigidityMap M₁ ι (fP p) (eV u) =
      eE (affineOrbitRigidityMap M₂ ι p u))
    (hT : ∀ p u, eV u ∈ trivialAffineSymFlexSubmodule M₁ ι (fP p) ↔
      u ∈ trivialAffineSymFlexSubmodule M₂ ι p)
    (p : V(M₂.graph) → V) :
    IsOrbitSymRigid M₁ ι (fP p) ↔ IsOrbitSymRigid M₂ ι p := by
  have hker : ∀ u, u ∈ LinearMap.ker (affineOrbitRigidityMap M₂ ι p) ↔
      eV u ∈ LinearMap.ker (affineOrbitRigidityMap M₁ ι (fP p)) := fun u ↦ by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hR p u, map_eq_zero_iff eE eE.injective]
  rw [isOrbitSymRigid_iff, isOrbitSymRigid_iff]
  refine ⟨fun h ↦ Submodule.ext fun u ↦ ?_, fun h ↦ Submodule.ext fun u' ↦ ?_⟩
  · rw [hker u, h, hT p u]
  · obtain ⟨u, rfl⟩ := eV.surjective u'; rw [← hker u, h, ← hT p u]

private lemma isOrbitRigid_iff_of_equiv (fP : (V(M₂.graph) → V) ≃ (V(M₁.graph) → V))
    (hgen : ∀ p, IsOrbitGeneric M₁ ι (fP p) ↔ IsOrbitGeneric M₂ ι p)
    (hsym : ∀ p, IsOrbitSymRigid M₁ ι (fP p) ↔ IsOrbitSymRigid M₂ ι p) :
    IsOrbitRigid M₁ ι ↔ IsOrbitRigid M₂ ι :=
  ⟨fun h p hp ↦ (hsym p).mp (h (fP p) ((hgen p).mpr hp)),
   fun h p' hp' ↦ by
    rw [← fP.apply_symm_apply p', hsym]; exact h _ ((hgen _).mp (by simpa using hp'))⟩

private lemma isOrbitIndep_iff_of_equiv (fP : (V(M₂.graph) → V) ≃ (V(M₁.graph) → V))
    (eV : (V(M₂.graph) → V) ≃ₗ[ℝ] (V(M₁.graph) → V)) (eE : E(M₁.graph) ≃ E(M₂.graph))
    (hRow : ∀ p e u, affineOrbitRigidityRow M₁ ι (fP p) e (eV u) =
      affineOrbitRigidityRow M₂ ι p (eE e) u) :
    IsOrbitIndep M₁ ι ↔ IsOrbitIndep M₂ ι := by
  have hrow : ∀ p, LinearIndependent ℝ (affineOrbitRigidityRow M₁ ι (fP p)) ↔
      LinearIndependent ℝ (affineOrbitRigidityRow M₂ ι p) := fun p ↦ by
    have hcomp : (fun e ↦ (affineOrbitRigidityRow M₁ ι (fP p) e).comp eV.toLinearMap) =
        affineOrbitRigidityRow M₂ ι p ∘ eE :=
      funext fun e ↦ LinearMap.ext (hRow p e)
    rw [← linearIndependent_equiv eE, show affineOrbitRigidityRow M₂ ι p ∘ eE =
      (fun e ↦ (affineOrbitRigidityRow M₁ ι (fP p) e).comp eV.toLinearMap) from hcomp.symm]
    exact (linearIndependent_comp_linearEquiv eV _).symm
  exact ⟨fun ⟨p', hp'⟩ ↦ ⟨fP.symm p', (hrow _).mp (by simpa using hp')⟩,
    fun ⟨p, hp⟩ ↦ ⟨fP p, (hrow p).mpr hp⟩⟩

end TransportHelpers

section SwitchingInvariance

variable {α β Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (M : Graph.GainGraph α β Γ) (ι : Γ →* (V ≃ᵢ V)) (η : V(M.graph) → Γ)

private def switchConfigEquiv :
    (V(M.graph) → V) ≃ (V((M.switchPotential η).graph) → V) where
  toFun p v := ι (η v) (p v)
  invFun p v := (ι (η v))⁻¹ (p v)
  left_inv p := funext fun v ↦ by simp
  right_inv p := funext fun v ↦ by simp

private noncomputable def switchVelEquiv :
    (V(M.graph) → V) ≃ₗ[ℝ] (V((M.switchPotential η).graph) → V) where
  toFun u v := isometryLinearPart (ι (η v)) (u v)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _
  invFun u v := (isometryLinearPart (ι (η v))).symm (u v)
  left_inv u := funext fun v ↦ (isometryLinearPart (ι (η v))).symm_apply_apply (u v)
  right_inv u := funext fun v ↦ (isometryLinearPart (ι (η v))).apply_symm_apply (u v)

/-- Potential switching preserves `affineOrbitRigidityMap` under `p' v = ι (η v) (p v)` and
`u' v = isometryLinearPart (ι (η v)) (u v)`. -/
theorem affineOrbitRigidityMap_switchPotential (p u : V(M.graph) → V) :
    affineOrbitRigidityMap (M.switchPotential η) ι
      (fun v ↦ ι (η v) (p v)) (fun v ↦ isometryLinearPart (ι (η v)) (u v)) =
      affineOrbitRigidityMap M ι p u := by
  ext e
  let e' : E(M.graph) := e
  change ⟪ι (η (M.orient.tail e')) (p (M.orient.tail e')) -
      ι ((M.switchPotential η).gain e') (ι (η (M.orient.head e')) (p (M.orient.head e'))),
      isometryLinearPart (ι (η (M.orient.tail e'))) (u (M.orient.tail e')) -
      isometryLinearPart (ι ((M.switchPotential η).gain e'))
        (isometryLinearPart (ι (η (M.orient.head e'))) (u (M.orient.head e')))⟫_ℝ =
    ⟪p (M.orient.tail e') - ι (M.gain e') (p (M.orient.head e')),
      u (M.orient.tail e') - isometryLinearPart (ι (M.gain e')) (u (M.orient.head e'))⟫_ℝ
  rw [Graph.GainGraph.switchPotential_gain]
  have hp_eq : ι (η (M.orient.tail e')) (p (M.orient.tail e')) -
      ι (η (M.orient.tail e') * M.gain e' * (η (M.orient.head e'))⁻¹)
        (ι (η (M.orient.head e')) (p (M.orient.head e'))) =
      isometryLinearPart (ι (η (M.orient.tail e')))
        (p (M.orient.tail e') - ι (M.gain e') (p (M.orient.head e'))) := by
    have hmul : ι (η (M.orient.tail e') * M.gain e' * (η (M.orient.head e'))⁻¹)
        (ι (η (M.orient.head e')) (p (M.orient.head e'))) =
        ι (η (M.orient.tail e')) (ι (M.gain e') (p (M.orient.head e'))) := by
      simp [map_mul, map_inv, IsometryEquiv.mul_apply]
    rw [hmul, isometryLinearPart_sub]
  have hu_eq : isometryLinearPart (ι (η (M.orient.tail e'))) (u (M.orient.tail e')) -
      isometryLinearPart (ι (η (M.orient.tail e') * M.gain e' * (η (M.orient.head e'))⁻¹))
        (isometryLinearPart (ι (η (M.orient.head e'))) (u (M.orient.head e'))) =
      isometryLinearPart (ι (η (M.orient.tail e')))
        (u (M.orient.tail e') - isometryLinearPart (ι (M.gain e')) (u (M.orient.head e'))) := by
    have hmul : isometryLinearPart
        (ι (η (M.orient.tail e') * M.gain e' * (η (M.orient.head e'))⁻¹))
        (isometryLinearPart (ι (η (M.orient.head e'))) (u (M.orient.head e'))) =
        isometryLinearPart (ι (η (M.orient.tail e')))
          (isometryLinearPart (ι (M.gain e')) (u (M.orient.head e'))) := by
      simp only [map_mul, map_inv, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      have hcancel : (isometryLinearPart (ι (η (M.orient.head e'))))⁻¹
          (isometryLinearPart (ι (η (M.orient.head e'))) (u (M.orient.head e'))) =
          u (M.orient.head e') :=
        (isometryLinearPart (ι (η (M.orient.head e')))).symm_apply_apply _
      rw [hcancel]
    rw [hmul, map_sub]
  rw [hp_eq, hu_eq, (isometryLinearPart (ι (η (M.orient.tail e')))).inner_map_map]

/-- Potential switching preserves `trivialAffineSymFlexSubmodule`. -/
theorem mem_trivialAffineSymFlexSubmodule_switchPotential_iff (p u : V(M.graph) → V) :
    (fun v ↦ isometryLinearPart (ι (η v)) (u v)) ∈
        trivialAffineSymFlexSubmodule (M.switchPotential η) ι (fun v ↦ ι (η v) (p v)) ↔
      u ∈ trivialAffineSymFlexSubmodule M ι p := by
  simp only [mem_trivialAffineSymFlexSubmodule_iff]
  have hmul (a b : Γ) (x : V) :
      isometryLinearPart (ι a) (isometryLinearPart (ι b) x) =
        isometryLinearPart (ι (a * b)) x := by
    rw [map_mul, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, fun v γ ↦ ?_⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, fun v γ ↦ ?_⟩⟩
  · have h' := h v (γ * (η v)⁻¹)
    have hp : ι (γ * (η v)⁻¹) (ι (η v) (p v)) = ι γ (p v) := by
      rw [← IsometryEquiv.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    have hu : isometryLinearPart (ι (γ * (η v)⁻¹)) (isometryLinearPart (ι (η v)) (u v)) =
        isometryLinearPart (ι γ) (u v) := by
      rw [hmul, mul_assoc, inv_mul_cancel, mul_one]
    change w (ι (γ * (η v)⁻¹) (ι (η v) (p v))) =
      isometryLinearPart (ι (γ * (η v)⁻¹)) (isometryLinearPart (ι (η v)) (u v)) at h'
    rwa [hp, hu] at h'
  · let v' : V(M.graph) := v
    have h' := h v' (γ * η v')
    have hp : ι (γ * η v') (p v') = ι γ (ι (η v') (p v')) := by
      rw [map_mul, IsometryEquiv.mul_apply]
    change w (ι γ (ι (η v') (p v'))) =
      isometryLinearPart (ι γ) (isometryLinearPart (ι (η v')) (u v'))
    rwa [← hp, hmul]

/-- Potential switching preserves `orbitRank`. -/
theorem orbitRank_switchPotential (p : V(M.graph) → V) :
    orbitRank (M.switchPotential η) ι (fun v ↦ ι (η v) (p v)) = orbitRank M ι p :=
  orbitRank_eq_of_equiv (switchConfigEquiv M ι η) (switchVelEquiv M ι η)
    (LinearEquiv.refl ℝ _) (affineOrbitRigidityMap_switchPotential M ι η) p

/-- Potential switching preserves `IsOrbitGeneric`. -/
theorem isOrbitGeneric_switchPotential_iff (p : V(M.graph) → V) :
    IsOrbitGeneric (M.switchPotential η) ι (fun v ↦ ι (η v) (p v)) ↔ IsOrbitGeneric M ι p :=
  isOrbitGeneric_iff_of_equiv (switchConfigEquiv M ι η) (orbitRank_switchPotential M ι η) p

/-- Potential switching preserves `IsOrbitSymRigid`. -/
theorem isOrbitSymRigid_switchPotential_iff (p : V(M.graph) → V) :
    IsOrbitSymRigid (M.switchPotential η) ι (fun v ↦ ι (η v) (p v)) ↔ IsOrbitSymRigid M ι p :=
  isOrbitSymRigid_iff_of_equiv (switchConfigEquiv M ι η) (switchVelEquiv M ι η)
    (LinearEquiv.refl ℝ _) (affineOrbitRigidityMap_switchPotential M ι η)
    (mem_trivialAffineSymFlexSubmodule_switchPotential_iff M ι η) p

/-- Potential switching preserves `IsOrbitRigid`. -/
theorem isOrbitRigid_switchPotential_iff :
    IsOrbitRigid (M.switchPotential η) ι ↔ IsOrbitRigid M ι :=
  isOrbitRigid_iff_of_equiv (switchConfigEquiv M ι η)
    (isOrbitGeneric_switchPotential_iff M ι η) (isOrbitSymRigid_switchPotential_iff M ι η)

/-- Potential switching preserves `IsOrbitIndep`. -/
theorem isOrbitIndep_switchPotential_iff :
    IsOrbitIndep (M.switchPotential η) ι ↔ IsOrbitIndep M ι :=
  isOrbitIndep_iff_of_equiv (switchConfigEquiv M ι η) (switchVelEquiv M ι η) (Equiv.refl _)
    fun p e u ↦ congr_fun (affineOrbitRigidityMap_switchPotential M ι η p u) e

/-- Potential switching preserves `IsOrbitMinimallyRigid`. -/
theorem isOrbitMinimallyRigid_switchPotential_iff :
    IsOrbitMinimallyRigid (M.switchPotential η) ι ↔ IsOrbitMinimallyRigid M ι := by
  rw [isOrbitMinimallyRigid_iff, isOrbitMinimallyRigid_iff,
    isOrbitRigid_switchPotential_iff, isOrbitIndep_switchPotential_iff]

end SwitchingInvariance

end EuclideanGeometry

namespace Graph

namespace GainGraph

section OrbitSwitchingAndIso

open EuclideanGeometry

variable {α β Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Switching equivalence preserves `IsOrbitRigid`. -/
theorem IsSwitchingEquiv.isOrbitRigid_iff {M₁ M₂ : GainGraph α β Γ}
    (h : M₁.IsSwitchingEquiv M₂) (ι : Γ →* (V ≃ᵢ V)) :
    IsOrbitRigid M₁ ι ↔ IsOrbitRigid M₂ ι := by
  rcases h with ⟨η, rfl⟩; exact (isOrbitRigid_switchPotential_iff M₁ ι η).symm

/-- Switching equivalence preserves `IsOrbitIndep`. -/
theorem IsSwitchingEquiv.isOrbitIndep_iff {M₁ M₂ : GainGraph α β Γ}
    (h : M₁.IsSwitchingEquiv M₂) (ι : Γ →* (V ≃ᵢ V)) :
    IsOrbitIndep M₁ ι ↔ IsOrbitIndep M₂ ι := by
  rcases h with ⟨η, rfl⟩; exact (isOrbitIndep_switchPotential_iff M₁ ι η).symm

/-- Switching equivalence preserves `IsOrbitMinimallyRigid`. -/
theorem IsSwitchingEquiv.isOrbitMinimallyRigid_iff {M₁ M₂ : GainGraph α β Γ}
    (h : M₁.IsSwitchingEquiv M₂) (ι : Γ →* (V ≃ᵢ V)) :
    IsOrbitMinimallyRigid M₁ ι ↔ IsOrbitMinimallyRigid M₂ ι := by
  rcases h with ⟨η, rfl⟩; exact (isOrbitMinimallyRigid_switchPotential_iff M₁ ι η).symm

namespace Iso

variable {α₁ β₁ α₂ β₂ : Type*} {M₁ : GainGraph α₁ β₁ Γ} {M₂ : GainGraph α₂ β₂ Γ}

private def isoConfigEquiv (φ : Iso M₁ M₂) : (V(M₂.graph) → V) ≃ (V(M₁.graph) → V) where
  toFun p := p ∘ φ.equivV
  invFun p := p ∘ φ.equivV.symm
  left_inv p := funext fun v ↦ congrArg p (φ.equivV.apply_symm_apply v)
  right_inv p := funext fun v ↦ congrArg p (φ.equivV.symm_apply_apply v)

private def equivVFun (φ : Iso M₁ M₂) : (V(M₂.graph) → V) ≃ₗ[ℝ] (V(M₁.graph) → V) where
  toFun u v := u (φ.equivV v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u v := u (φ.equivV.symm v)
  left_inv u := funext fun v ↦ congrArg u (φ.equivV.apply_symm_apply v)
  right_inv u := funext fun v ↦ congrArg u (φ.equivV.symm_apply_apply v)

private def equivEFun (φ : Iso M₁ M₂) : (E(M₂.graph) → ℝ) ≃ₗ[ℝ] (E(M₁.graph) → ℝ) where
  toFun ω e := ω (φ.equivE e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ω e := ω (φ.equivE.symm e)
  left_inv ω := funext fun e ↦ congrArg ω (φ.equivE.apply_symm_apply e)
  right_inv ω := funext fun e ↦ congrArg ω (φ.equivE.symm_apply_apply e)

private lemma affineOrbitRigidityMap_comp_iso (φ : Iso M₁ M₂) (ι : Γ →* (V ≃ᵢ V))
    (p u : V(M₂.graph) → V) (e : E(M₁.graph)) :
    affineOrbitRigidityMap M₁ ι (p ∘ φ.equivV) (u ∘ φ.equivV) e =
      affineOrbitRigidityMap M₂ ι p u (φ.equivE e) := by
  simp only [affineOrbitRigidityMap_apply, Function.comp_apply]
  have ht := φ.map_tail e; have hh := φ.map_head e; have hg := φ.map_gain e
  cases hfl : φ.flip e <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ht hh hg
  · rw [← ht, ← hh, ← hg]
  · rw [← ht, ← hh, ← hg, map_inv ι, map_inv isometryLinearPart]
    have hneg_p : p (M₂.orient.head (φ.equivE e)) -
        (ι (M₂.gain (φ.equivE e)))⁻¹ (p (M₂.orient.tail (φ.equivE e))) =
        -(isometryLinearPart (ι (M₂.gain (φ.equivE e)))).symm
          (p (M₂.orient.tail (φ.equivE e)) -
            ι (M₂.gain (φ.equivE e)) (p (M₂.orient.head (φ.equivE e)))) := by
      rw [← isometryLinearPart_inv_sub, neg_sub]
    have hneg_u : u (M₂.orient.head (φ.equivE e)) -
        (isometryLinearPart (ι (M₂.gain (φ.equivE e))))⁻¹ (u (M₂.orient.tail (φ.equivE e))) =
        -(isometryLinearPart (ι (M₂.gain (φ.equivE e)))).symm
          (u (M₂.orient.tail (φ.equivE e)) -
            isometryLinearPart (ι (M₂.gain (φ.equivE e)))
              (u (M₂.orient.head (φ.equivE e)))) := by
      change u _ - (isometryLinearPart _).symm (u _) = _
      rw [map_sub, LinearIsometryEquiv.symm_apply_apply, neg_sub]
    rw [hneg_p, hneg_u, inner_neg_left, inner_neg_right, neg_neg,
      (isometryLinearPart (ι (M₂.gain (φ.equivE e)))).symm.inner_map_map]

private lemma mem_trivial_comp_iso_iff (φ : Iso M₁ M₂) (ι : Γ →* (V ≃ᵢ V))
    (p u : V(M₂.graph) → V) :
    (u ∘ φ.equivV) ∈ trivialAffineSymFlexSubmodule M₁ ι (p ∘ φ.equivV) ↔
      u ∈ trivialAffineSymFlexSubmodule M₂ ι p := by
  simp only [mem_trivialAffineSymFlexSubmodule_iff, Function.comp_apply]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, fun v γ ↦ ?_⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, fun v γ ↦ h _ γ⟩⟩
  simpa using h (φ.equivV.symm v) γ

/-- Gain-multigraph isomorphisms preserve `orbitRank`. -/
theorem orbitRank_eq (φ : Iso M₁ M₂) (ι : Γ →* (V ≃ᵢ V)) (p : V(M₂.graph) → V) :
    orbitRank M₁ ι (p ∘ φ.equivV) = orbitRank M₂ ι p :=
  orbitRank_eq_of_equiv (isoConfigEquiv φ) (equivVFun φ) (equivEFun φ)
    (fun q u ↦ funext fun e ↦ affineOrbitRigidityMap_comp_iso φ ι q u e) p

/-- Gain-multigraph isomorphisms preserve `IsOrbitGeneric`. -/
theorem isOrbitGeneric_iff (φ : Iso M₁ M₂) (ι : Γ →* (V ≃ᵢ V)) (p : V(M₂.graph) → V) :
    IsOrbitGeneric M₁ ι (p ∘ φ.equivV) ↔ IsOrbitGeneric M₂ ι p :=
  isOrbitGeneric_iff_of_equiv (isoConfigEquiv φ) (φ.orbitRank_eq ι) p

/-- Gain-multigraph isomorphisms preserve `IsOrbitSymRigid`. -/
theorem isOrbitSymRigid_iff (φ : Iso M₁ M₂) (ι : Γ →* (V ≃ᵢ V)) (p : V(M₂.graph) → V) :
    IsOrbitSymRigid M₁ ι (p ∘ φ.equivV) ↔ IsOrbitSymRigid M₂ ι p :=
  isOrbitSymRigid_iff_of_equiv (isoConfigEquiv φ) (equivVFun φ) (equivEFun φ)
    (fun q u ↦ funext fun e ↦ affineOrbitRigidityMap_comp_iso φ ι q u e)
    (mem_trivial_comp_iso_iff φ ι) p

/-- Gain-multigraph isomorphisms preserve `IsOrbitRigid`. -/
theorem isOrbitRigid_iff (φ : Iso M₁ M₂) (ι : Γ →* (V ≃ᵢ V)) :
    IsOrbitRigid M₁ ι ↔ IsOrbitRigid M₂ ι :=
  isOrbitRigid_iff_of_equiv (isoConfigEquiv φ) (φ.isOrbitGeneric_iff ι) (φ.isOrbitSymRigid_iff ι)

/-- Gain-multigraph isomorphisms preserve `IsOrbitIndep`. -/
theorem isOrbitIndep_iff (φ : Iso M₁ M₂) (ι : Γ →* (V ≃ᵢ V)) :
    IsOrbitIndep M₁ ι ↔ IsOrbitIndep M₂ ι :=
  isOrbitIndep_iff_of_equiv (isoConfigEquiv φ) (equivVFun φ) φ.equivE
    (fun p e u ↦ affineOrbitRigidityMap_comp_iso φ ι p u e)

/-- Gain-multigraph isomorphisms preserve `IsOrbitMinimallyRigid`. -/
theorem isOrbitMinimallyRigid_iff (φ : Iso M₁ M₂) (ι : Γ →* (V ≃ᵢ V)) :
    IsOrbitMinimallyRigid M₁ ι ↔ IsOrbitMinimallyRigid M₂ ι := by
  rw [EuclideanGeometry.isOrbitMinimallyRigid_iff, EuclideanGeometry.isOrbitMinimallyRigid_iff,
    φ.isOrbitRigid_iff ι, φ.isOrbitIndep_iff ι]

end Iso

end OrbitSwitchingAndIso

end GainGraph

end Graph

/-! ### Polynomial representation and rank-maximizing configurations -/

namespace EuclideanGeometry

section PolynomialGenericity

/-- Flatten `p : α' → EuclideanSpace ℝ (Fin d)` to `α' × Fin d → ℝ`. -/
def configToCoord {α' : Type*} {d : ℕ} (p : α' → EuclideanSpace ℝ (Fin d)) :
    α' × Fin d → ℝ := fun vj ↦ p vj.1 vj.2

theorem configToCoord_def {α' : Type*} {d : ℕ} (p : α' → EuclideanSpace ℝ (Fin d)) :
    configToCoord p = fun vj ↦ p vj.1 vj.2 := rfl

@[simp, grind =]
theorem configToCoord_apply {α' : Type*} {d : ℕ} (p : α' → EuclideanSpace ℝ (Fin d))
    (vj : α' × Fin d) : configToCoord p vj = p vj.1 vj.2 := rfl

/-- Unflatten `x : α' × Fin d → ℝ` to `α' → EuclideanSpace ℝ (Fin d)`. -/
def coordToConfig {α' : Type*} {d : ℕ} (x : α' × Fin d → ℝ) :
    α' → EuclideanSpace ℝ (Fin d) := fun v ↦ WithLp.toLp 2 (fun j ↦ x (v, j))

theorem coordToConfig_def {α' : Type*} {d : ℕ} (x : α' × Fin d → ℝ) :
    coordToConfig x = fun v ↦ WithLp.toLp 2 (fun j ↦ x (v, j)) := rfl

@[simp, grind =]
theorem coordToConfig_apply {α' : Type*} {d : ℕ} (x : α' × Fin d → ℝ) (v : α') (j : Fin d) :
    coordToConfig x v j = x (v, j) := rfl

@[simp]
theorem configToCoord_coordToConfig {α' : Type*} {d : ℕ} (x : α' × Fin d → ℝ) :
    configToCoord (coordToConfig x) = x := funext fun ⟨_, _⟩ ↦ rfl

@[simp]
theorem coordToConfig_configToCoord {α' : Type*} {d : ℕ}
    (p : α' → EuclideanSpace ℝ (Fin d)) :
    coordToConfig (configToCoord p) = p := funext fun _ ↦ PiLp.ext fun _ ↦ rfl

/-- `ℝ`-linear isomorphism `(α' → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (α' × Fin d → ℝ)`. -/
def configCoordLinearEquiv (α' : Type*) (d : ℕ) :
    (α' → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (α' × Fin d → ℝ) where
  toFun := configToCoord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := coordToConfig
  left_inv := coordToConfig_configToCoord
  right_inv := configToCoord_coordToConfig

private lemma eucl_eq_sum_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ k : Fin d, x k • EuclideanSpace.single k (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

/-- Degree-1 multivariate polynomial giving the `j`-th coordinate of `γ (p v)`. -/
noncomputable def isometryCoordPoly {α' : Type*} {d : ℕ}
    (γ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (v : α') (j : Fin d) : MvPolynomial (α' × Fin d) ℝ :=
  MvPolynomial.C (γ 0 j) +
    ∑ k : Fin d, MvPolynomial.C (isometryLinearPart γ (EuclideanSpace.single k 1) j) *
      MvPolynomial.X (v, k)

@[simp, grind =]
theorem eval_isometryCoordPoly {α' : Type*} {d : ℕ}
    (γ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (p : α' → EuclideanSpace ℝ (Fin d)) (v : α') (j : Fin d) :
    MvPolynomial.eval (configToCoord p) (isometryCoordPoly γ v j) = γ (p v) j := by
  rw [isometryCoordPoly, map_add, MvPolynomial.eval_C, map_sum]
  have hlin : isometryLinearPart γ (p v) =
      ∑ k : Fin d, p v k • isometryLinearPart γ (EuclideanSpace.single k (1 : ℝ)) := by
    conv_lhs => rw [eucl_eq_sum_single (p v), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  have hj : γ (p v) j = ⟪EuclideanSpace.single j (1 : ℝ), isometryLinearPart γ (p v)⟫_ℝ +
      γ 0 j := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, ← PiLp.add_apply,
      ← isometry_apply_eq_linearPart_add]
  rw [hj, add_comm, hlin, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, configToCoord_apply, mul_comm]

/-- Entry `(e, vj)` of the affine orbit rigidity matrix as a polynomial in
`MvPolynomial (V(M.graph) × Fin d) ℝ`. -/
noncomputable def affineOrbitRigidityEntryPoly {α β Γ : Type*} [Group Γ] {d : ℕ}
    (M : Graph.GainGraph α β Γ)
    (ι : Γ →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (e : E(M.graph)) (vj : V(M.graph) × Fin d) : MvPolynomial (V(M.graph) × Fin d) ℝ :=
  let _ := Classical.decEq V(M.graph)
  (if vj.1 = M.orient.tail e then
      MvPolynomial.X (M.orient.tail e, vj.2) -
        isometryCoordPoly (ι (M.gain e)) (M.orient.head e) vj.2
    else 0) +
  (if vj.1 = M.orient.head e then
      MvPolynomial.X (M.orient.head e, vj.2) -
        isometryCoordPoly (ι (M.gain e))⁻¹ (M.orient.tail e) vj.2
    else 0)

/-- Evaluation of `affineOrbitRigidityEntryPoly M ι e vj` at `configToCoord p`. -/
theorem eval_affineOrbitRigidityEntryPoly {α β Γ : Type*} [Group Γ] {d : ℕ}
    (M : Graph.GainGraph α β Γ) [DecidableEq V(M.graph)]
    (ι : Γ →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (p : V(M.graph) → EuclideanSpace ℝ (Fin d)) (e : E(M.graph)) (vj : V(M.graph) × Fin d) :
    MvPolynomial.eval (configToCoord p) (affineOrbitRigidityEntryPoly M ι e vj) =
      (if vj.1 = M.orient.tail e then
        p (M.orient.tail e) vj.2 - ι (M.gain e) (p (M.orient.head e)) vj.2 else 0) +
      (if vj.1 = M.orient.head e then
        p (M.orient.head e) vj.2 - (ι (M.gain e))⁻¹ (p (M.orient.tail e)) vj.2 else 0) := by
  dsimp only [affineOrbitRigidityEntryPoly]; rw [map_add]; congr 1 <;> split_ifs <;> simp

/-- The `E(M.graph) × (V(M.graph) × Fin d)` real affine orbit rigidity matrix at `p`. -/
noncomputable def affineOrbitRigidityMatrix {α β Γ : Type*} [Group Γ] {d : ℕ}
    (M : Graph.GainGraph α β Γ)
    (ι : Γ →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (p : V(M.graph) → EuclideanSpace ℝ (Fin d)) :
    Matrix E(M.graph) (V(M.graph) × Fin d) ℝ :=
  Matrix.of fun e vj ↦ MvPolynomial.eval (configToCoord p) (affineOrbitRigidityEntryPoly M ι e vj)

/-- Coordinate matrix multiplication formula: multiplying `affineOrbitRigidityMatrix M ι p` by
`configToCoord u` equals `affineOrbitRigidityMap M ι p u`. -/
theorem affineOrbitRigidityMatrix_mulVec_configToCoord {α β Γ : Type*} [Group Γ] {d : ℕ}
    (M : Graph.GainGraph α β Γ) [Fintype V(M.graph)]
    (ι : Γ →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (p u : V(M.graph) → EuclideanSpace ℝ (Fin d)) :
    (affineOrbitRigidityMatrix M ι p) *ᵥ (configToCoord u) = affineOrbitRigidityMap M ι p u := by
  classical
  ext e
  change (∑ vj : V(M.graph) × Fin d,
    affineOrbitRigidityMatrix M ι p e vj * configToCoord u vj) =
    affineOrbitRigidityMap M ι p u e
  rw [Fintype.sum_prod_type, affineOrbitRigidityMap_apply_nonloop]
  simp only [affineOrbitRigidityMatrix, Matrix.of_apply, eval_affineOrbitRigidityEntryPoly,
    configToCoord_apply, add_mul, Finset.sum_add_distrib]
  congr 1 <;>
  · rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- For finite `V(M.graph)` and `E(M.graph)`, `orbitRank M ι p` equals the matrix rank of
`affineOrbitRigidityMatrix M ι p`. -/
theorem orbitRank_eq_rank_affineOrbitRigidityMatrix {α β Γ : Type*} [Group Γ] {d : ℕ}
    (M : Graph.GainGraph α β Γ) [Finite V(M.graph)]
    (ι : Γ →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (p : V(M.graph) → EuclideanSpace ℝ (Fin d)) :
    orbitRank M ι p = (affineOrbitRigidityMatrix M ι p).rank := by
  have _ : Fintype V(M.graph) := Fintype.ofFinite V(M.graph)
  have hcomp : (affineOrbitRigidityMatrix M ι p).mulVecLin.comp
      (configCoordLinearEquiv V(M.graph) d).toLinearMap = affineOrbitRigidityMap M ι p :=
    LinearMap.ext fun u ↦ affineOrbitRigidityMatrix_mulVec_configToCoord M ι p u
  rw [orbitRank_def, ← hcomp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact Matrix.finrank_range_mulVecLin _

/-- **Genericity and polynomial non-vanishing**: for finite `V(M.graph)` and `E(M.graph)` and
nonzero `P : MvPolynomial (V(M.graph) × Fin d) ℝ`, some orbit-generic `p` satisfies
`MvPolynomial.eval (configToCoord p) P ≠ 0`. -/
theorem exists_isOrbitGeneric_and_mvPoly_ne_zero {α β Γ : Type*} [Group Γ] {d : ℕ}
    (M : Graph.GainGraph α β Γ)
    (ι : Γ →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (hV : V(M.graph).Finite) (hE : E(M.graph).Finite)
    {P : MvPolynomial (V(M.graph) × Fin d) ℝ} (hP : P ≠ 0) :
    ∃ p : V(M.graph) → EuclideanSpace ℝ (Fin d),
      IsOrbitGeneric M ι p ∧ MvPolynomial.eval (configToCoord p) P ≠ 0 := by
  classical
  have _ : Fintype V(M.graph) := hV.fintype
  have _ : Fintype E(M.graph) := hE.fintype
  obtain ⟨p₀, hp₀⟩ := exists_isOrbitGeneric_of_finite_edge M ι hE
  set r : ℕ := orbitRank M ι p₀
  have hr_le : r ≤ (affineOrbitRigidityMatrix M ι p₀).rank :=
    (orbitRank_eq_rank_affineOrbitRigidityMatrix M ι p₀).le
  obtain ⟨rows, cols, hdet₀⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hr_le
  let Mpoly : Matrix E(M.graph) (V(M.graph) × Fin d) (MvPolynomial (V(M.graph) × Fin d) ℝ) :=
    Matrix.of (affineOrbitRigidityEntryPoly M ι)
  let D : MvPolynomial (V(M.graph) × Fin d) ℝ := (Mpoly.submatrix rows cols).det
  have heval_D : ∀ p : V(M.graph) → EuclideanSpace ℝ (Fin d),
      MvPolynomial.eval (configToCoord p) D =
        ((affineOrbitRigidityMatrix M ι p).submatrix rows cols).det := fun p ↦ by
    dsimp only [D]
    rw [RingHom.map_det (MvPolynomial.eval (configToCoord p) : MvPolynomial _ ℝ →+* ℝ)]
    rfl
  have hD_ne : D ≠ 0 := fun hD ↦ by
    have h0 := heval_D p₀; rw [hD, map_zero] at h0; exact hdet₀ h0.symm
  have hne_all : ¬ ∀ x : V(M.graph) × Fin d → ℝ, MvPolynomial.eval x (D * P) = 0 := fun hall ↦
    (mul_ne_zero hD_ne hP) (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  push Not at hne_all; obtain ⟨x, hx⟩ := hne_all
  let p : V(M.graph) → EuclideanSpace ℝ (Fin d) := coordToConfig x
  rw [← configToCoord_coordToConfig x, map_mul] at hx
  have hDp_ne := left_ne_zero_of_mul hx; rw [heval_D] at hDp_ne
  have hr_p : r ≤ orbitRank M ι p := by
    rw [orbitRank_eq_rank_affineOrbitRigidityMatrix M ι p]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rows, cols, hDp_ne⟩
  exact ⟨p, fun q ↦ (hp₀ q).trans hr_p, right_ne_zero_of_mul hx⟩

end PolynomialGenericity

/-! ### Concrete planar positive and negative witnesses -/

section PlanarWitnesses

/-- Affine reflection across the horizontal axis in `ℝ²`, sending `(x₀, x₁) ↦ (x₀, -x₁)`. -/
noncomputable def xAxisReflection : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  affineReflection 0 (EuclideanSpace.single (1 : Fin 2) 1) fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at h1

@[simp, grind =]
theorem xAxisReflection_apply (x : EuclideanSpace ℝ (Fin 2)) :
    xAxisReflection x = !₂[x 0, -x 1] := by
  ext i; fin_cases i
  · simp [xAxisReflection, affineReflection_apply, hyperplaneReflection_apply, PiLp.inner_apply]
  · simp [xAxisReflection, affineReflection_apply, hyperplaneReflection_apply, PiLp.inner_apply]
    ring

@[grind =]
theorem isometryLinearPart_xAxisReflection_apply (x : EuclideanSpace ℝ (Fin 2)) :
    isometryLinearPart xAxisReflection x = !₂[x 0, -x 1] := by
  rw [isometryLinearPart_apply, xAxisReflection_apply, xAxisReflection_apply]
  ext i; fin_cases i <;> simp

/-- Group homomorphism `ℤˣ →* (ℝ² ≃ᵢ ℝ²)` sending `1 ↦ 1` and `-1 ↦ xAxisReflection`. -/
noncomputable def xAxisReflectionHom :
    ℤˣ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) where
  toFun s := if s = 1 then 1 else xAxisReflection
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [xAxisReflection, affineReflection_mul_self]

@[simp, grind =]
theorem xAxisReflectionHom_one : xAxisReflectionHom 1 = 1 := by simp [xAxisReflectionHom]

@[simp, grind =]
theorem xAxisReflectionHom_neg_one : xAxisReflectionHom (-1) = xAxisReflection := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp [xAxisReflectionHom, hne]

private lemma orderTwoLoop_nonempty_edge :
    Nonempty E(Graph.GainGraph.orderTwoLoopExample.graph) := by
  by_contra h
  rw [not_nonempty_iff] at h
  apply Graph.GainGraph.not_isBalanced_orderTwoLoopExample
  rw [Graph.GainGraph.isBalanced_iff_exists_potential]
  exact ⟨1, fun e ↦ False.elim (h.false e)⟩

private lemma orderTwoLoop_rigidity_eval
    (e₀ : E(Graph.GainGraph.orderTwoLoopExample.graph))
    (p u : V(Graph.GainGraph.orderTwoLoopExample.graph) → EuclideanSpace ℝ (Fin 2)) :
    let v₀ := Graph.GainGraph.orderTwoLoopExample.orient.tail e₀
    affineOrbitRigidityMap Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom p u e₀ =
      4 * p v₀ 1 * u v₀ 1 := by
  intro v₀
  have hhead : Graph.GainGraph.orderTwoLoopExample.orient.head e₀ = v₀ := Subsingleton.elim _ _
  have hne1 : Graph.GainGraph.orderTwoLoopExample.gain e₀ ≠ 1 :=
    Graph.GainGraph.orderTwoLoopExample.gain_ne_one_of_isLoop e₀ hhead.symm
  have hgain : Graph.GainGraph.orderTwoLoopExample.gain e₀ = -1 :=
    (Int.units_eq_one_or _).resolve_left hne1
  rw [affineOrbitRigidityMap_apply, hhead, hgain, xAxisReflectionHom_neg_one,
    isometryLinearPart_xAxisReflection_apply, xAxisReflection_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma xAxisReflectionHom_trivial_snd_eq_zero
    {α' β' : Type*} {M : Graph.GainGraph α' β' ℤˣ}
    {p u : V(M.graph) → EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ trivialAffineSymFlexSubmodule M xAxisReflectionHom p) (v : V(M.graph)) :
    u v 1 = 0 := by
  obtain ⟨w, hw, hwu⟩ := hu
  have h1 : w (p v) = u v := by simpa [map_one] using hwu v 1
  have hm1 : w (xAxisReflection (p v)) = isometryLinearPart xAxisReflection (u v) := by
    simpa [xAxisReflectionHom_neg_one] using hwu v (-1)
  by_cases hb : p v 1 = 0
  · have hfix : xAxisReflection (p v) = p v := by ext i; fin_cases i <;> simp [hb]
    rw [hfix, h1] at hm1
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hm1
    simp only [isometryLinearPart_xAxisReflection_apply] at hcoord
    change (u v).ofLp 1 = -(u v).ofLp 1 at hcoord; linarith
  · have hrig := hw (p v) (xAxisReflection (p v))
    rw [h1, hm1, xAxisReflection_apply, isometryLinearPart_xAxisReflection_apply] at hrig
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] at hrig
    have hmul : (4 * p v 1) * u v 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hb)

private lemma mem_trivial_orderTwoLoop_iff
    (e₀ : E(Graph.GainGraph.orderTwoLoopExample.graph))
    (p u : V(Graph.GainGraph.orderTwoLoopExample.graph) → EuclideanSpace ℝ (Fin 2)) :
    u ∈ trivialAffineSymFlexSubmodule Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom p ↔
      u (Graph.GainGraph.orderTwoLoopExample.orient.tail e₀) 1 = 0 := by
  refine ⟨fun hu ↦ xAxisReflectionHom_trivial_snd_eq_zero hu _, fun hu ↦ ?_⟩
  refine ⟨fun _ ↦ u (Graph.GainGraph.orderTwoLoopExample.orient.tail e₀), fun _ _ ↦ by simp,
    fun v γ ↦ ?_⟩
  have hv : v = Graph.GainGraph.orderTwoLoopExample.orient.tail e₀ := Subsingleton.elim _ _
  rw [hv]
  rcases Int.units_eq_one_or γ with rfl | rfl
  · simp [map_one]
  · rw [xAxisReflectionHom_neg_one]; ext i; fin_cases i <;> simp [hu]

/-- **Positive planar witness**: `orderTwoLoopExample` under `xAxisReflectionHom` is orbit-rigid.
-/
theorem isOrbitRigid_orderTwoLoopExample :
    IsOrbitRigid Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom := by
  obtain ⟨e₀⟩ := orderTwoLoop_nonempty_edge
  have _ : Fintype E(Graph.GainGraph.orderTwoLoopExample.graph) := (Set.toFinite _).fintype
  have _ : Module.Finite ℝ (E(Graph.GainGraph.orderTwoLoopExample.graph) → ℝ) :=
    Module.Finite.of_basis (Pi.basisFun ℝ _)
  intro p hp
  rw [isOrbitSymRigid_iff]
  refine le_antisymm ?_ (trivialAffineSymFlexSubmodule_le_ker_affineOrbitRigidityMap _ _ _)
  intro u hu; rw [mem_trivial_orderTwoLoop_iff e₀]
  let p₁ : V(Graph.GainGraph.orderTwoLoopExample.graph) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ !₂[0, 1]
  have h01 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := rfl
  have hval : affineOrbitRigidityMap Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom
      p₁ p₁ e₀ = 4 := by
    rw [orderTwoLoop_rigidity_eval e₀]
    change 4 * (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 *
      (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 4
    rw [h01]; norm_num
  have hne : affineOrbitRigidityMap Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom
      p₁ p₁ ≠ 0 := fun h0 ↦ by rw [h0] at hval; norm_num at hval
  have hpos : 0 < orbitRank Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom p₁ :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨affineOrbitRigidityMap Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom p₁ p₁,
        ⟨p₁, rfl⟩⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩
  have hne_p : p (Graph.GainGraph.orderTwoLoopExample.orient.tail e₀) 1 ≠ 0 := fun hb ↦ by
    have hzero : affineOrbitRigidityMap Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom p =
        0 := by
      refine LinearMap.ext fun w ↦ funext fun e ↦ ?_
      have he : e = e₀ := Subsingleton.elim _ _
      subst he; rw [LinearMap.zero_apply, Pi.zero_apply, orderTwoLoop_rigidity_eval, hb]; ring
    have hr0 : orbitRank Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom p = 0 := by
      rw [orbitRank_def, hzero, LinearMap.range_zero, finrank_bot]
    have hle := hp p₁; omega
  have hker := congr_fun (LinearMap.mem_ker.mp hu) e₀
  rw [Pi.zero_apply, orderTwoLoop_rigidity_eval e₀] at hker
  have hmul : (4 * p (Graph.GainGraph.orderTwoLoopExample.orient.tail e₀) 1) *
      u (Graph.GainGraph.orderTwoLoopExample.orient.tail e₀) 1 = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hne_p)

/-- **Positive planar witness**: `orderTwoLoopExample` under `xAxisReflectionHom` is
orbit-independent. -/
theorem isOrbitIndep_orderTwoLoopExample :
    IsOrbitIndep Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom := by
  obtain ⟨e₀⟩ := orderTwoLoop_nonempty_edge
  have _ : Fintype E(Graph.GainGraph.orderTwoLoopExample.graph) := (Set.toFinite _).fintype
  let p₁ : V(Graph.GainGraph.orderTwoLoopExample.graph) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ !₂[0, 1]
  have h01 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := rfl
  refine ⟨p₁, Fintype.linearIndependent_iff.mpr fun c hc e ↦ ?_⟩
  have he : e = e₀ := Subsingleton.elim _ _
  have h0 := congrArg (fun f : (V(Graph.GainGraph.orderTwoLoopExample.graph) →
      EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ ↦ f p₁) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    affineOrbitRigidityRow_apply, LinearMap.zero_apply] at h0
  rw [Finset.sum_eq_single e₀ (fun x _ hx ↦ False.elim (hx (Subsingleton.elim _ _)))
    (fun hx ↦ False.elim (hx (Finset.mem_univ _)))] at h0
  change c e₀ *
      affineOrbitRigidityMap Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom
        p₁ p₁ e₀ = 0 at h0
  rw [orderTwoLoop_rigidity_eval e₀] at h0
  change c e₀ * (4 * (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 *
    (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1) = 0 at h0
  rw [h01] at h0; rw [he]; linarith

/-- **Positive planar witness**: `orderTwoLoopExample` under `xAxisReflectionHom` is minimally
orbit rigid. -/
theorem isOrbitMinimallyRigid_orderTwoLoopExample :
    IsOrbitMinimallyRigid Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom :=
  ⟨isOrbitRigid_orderTwoLoopExample, isOrbitIndep_orderTwoLoopExample⟩

/-- **Negative planar witness**: under the trivial representation `1 : ℤˣ →* (ℝ² ≃ᵢ ℝ²)`,
`orderTwoLoopExample` is not orbit-independent. -/
theorem not_isOrbitIndep_orderTwoLoopExample_one :
    ¬ IsOrbitIndep Graph.GainGraph.orderTwoLoopExample
      (1 : ℤˣ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨e₀⟩ := orderTwoLoop_nonempty_edge
  rintro ⟨p, hp⟩
  have hrow : affineOrbitRigidityRow Graph.GainGraph.orderTwoLoopExample
      (1 : ℤˣ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))) p e₀ = 0 := by
    refine LinearMap.ext fun u ↦ ?_
    have ht : Graph.GainGraph.orderTwoLoopExample.orient.tail e₀ =
        Graph.GainGraph.orderTwoLoopExample.orient.head e₀ := Subsingleton.elim _ _
    rw [affineOrbitRigidityRow_apply, affineOrbitRigidityMap_apply, ht, MonoidHom.one_apply,
      IsometryEquiv.coe_one, id_eq, sub_self, inner_zero_left, LinearMap.zero_apply]
  exact hp.ne_zero e₀ hrow

/-- **Negative planar witness**: `orderTwoLoopExample` under `1` is not minimally orbit rigid. -/
theorem not_isOrbitMinimallyRigid_orderTwoLoopExample_one :
    ¬ IsOrbitMinimallyRigid Graph.GainGraph.orderTwoLoopExample
      (1 : ℤˣ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))) :=
  fun h ↦ not_isOrbitIndep_orderTwoLoopExample_one h.2

/-- **Negative planar witness (rank-deficient 2-vertex segment)**: `segmentExample (1 : ℤˣ)` under
`xAxisReflectionHom` is not orbit-rigid. -/
theorem not_isOrbitRigid_segmentExample_xAxisReflection :
    ¬ IsOrbitRigid (Graph.GainGraph.segmentExample (1 : ℤˣ)) xAxisReflectionHom := by
  intro hrig
  have hE : E((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph).Finite := Set.toFinite _
  obtain ⟨p, hp⟩ := exists_isOrbitGeneric_of_finite_edge
    (Graph.GainGraph.segmentExample (1 : ℤˣ)) xAxisReflectionHom hE
  have hsym := hrig p hp
  have _ : Fintype E((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph) := hE.fintype
  have hV : V((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph).Finite := Set.toFinite _
  have _ : Fintype V((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph) := hV.fintype
  have _ : Module.Finite ℝ (E((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph) → ℝ) :=
    Module.Finite.of_basis (Pi.basisFun ℝ _)
  have hrn := (affineOrbitRigidityMap (Graph.GainGraph.segmentExample (1 : ℤˣ))
    xAxisReflectionHom p).finrank_range_add_finrank_ker
  have hVge : 2 ≤ Fintype.card V((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph) :=
    Fintype.one_lt_card_iff.mpr ⟨⟨false, Or.inl rfl⟩, ⟨true, Or.inr rfl⟩,
      fun h ↦ Bool.false_ne_true (congrArg Subtype.val h)⟩
  have hVle : Fintype.card V((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph) ≤ 2 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq Fintype.card_bool
  have hEle : Fintype.card E((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph) ≤ 1 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq Fintype.card_unit
  have hdom : 4 ≤ Module.finrank ℝ (V((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph) →
      EuclideanSpace ℝ (Fin 2)) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      finrank_euclideanSpace_fin]; omega
  have hrk : Module.finrank ℝ (LinearMap.range (affineOrbitRigidityMap
      (Graph.GainGraph.segmentExample (1 : ℤˣ)) xAxisReflectionHom p)) ≤ 1 := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one]; exact hEle
  let L : Submodule ℝ (V((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph) →
      EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {u | ∀ v, u v 1 = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun h₁ h₂ v ↦ by simp [h₁ v, h₂ v]
      smul_mem' := fun c _ hu v ↦ by simp [hu v] }
  let eL : L ≃ₗ[ℝ] (V((Graph.GainGraph.segmentExample (1 : ℤˣ)).graph) → ℝ) :=
    { toFun := fun u v ↦ u.val v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun v ↦ !₂[f v, 0], fun v ↦ by simp⟩
      left_inv := fun u ↦ Subtype.ext <| funext fun v ↦ PiLp.ext fun i ↦ by
        fin_cases i
        · rfl
        · exact (u.property v).symm
      right_inv := fun f ↦ funext fun v ↦ by simp }
  have hL_dim : Module.finrank ℝ L ≤ 2 := by
    rw [eL.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one]; exact hVle
  have htriv_le : Module.finrank ℝ (trivialAffineSymFlexSubmodule
      (Graph.GainGraph.segmentExample (1 : ℤˣ)) xAxisReflectionHom p) ≤ 2 :=
    (Submodule.finrank_mono fun _ hu v ↦ xAxisReflectionHom_trivial_snd_eq_zero hu v).trans hL_dim
  rw [isOrbitSymRigid_iff.mp hsym] at hrn; omega

/-- **Negative planar witness**: `segmentExample (1 : ℤˣ)` under `xAxisReflectionHom` is not
minimally orbit rigid. -/
theorem not_isOrbitMinimallyRigid_segmentExample_xAxisReflection :
    ¬ IsOrbitMinimallyRigid (Graph.GainGraph.segmentExample (1 : ℤˣ)) xAxisReflectionHom :=
  fun h ↦ not_isOrbitRigid_segmentExample_xAxisReflection h.1

/-- **Negative witness for degenerate placement**: at `p = 0`, `orderTwoLoopExample` under
`xAxisReflectionHom` is not symmetrically rigid. -/
theorem not_isOrbitSymRigid_orderTwoLoopExample_zero :
    ¬ IsOrbitSymRigid Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom 0 := by
  obtain ⟨e₀⟩ := orderTwoLoop_nonempty_edge
  intro hrig
  let u₁ : V(Graph.GainGraph.orderTwoLoopExample.graph) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ !₂[0, 1]
  have hker : u₁ ∈ LinearMap.ker (affineOrbitRigidityMap Graph.GainGraph.orderTwoLoopExample
      xAxisReflectionHom 0) := by
    rw [LinearMap.mem_ker]; ext e; have he : e = e₀ := Subsingleton.elim _ _
    rw [he, Pi.zero_apply, orderTwoLoop_rigidity_eval e₀]; simp
  rw [isOrbitSymRigid_iff.mp hrig, mem_trivial_orderTwoLoop_iff e₀] at hker
  change (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 0 at hker; norm_num at hker

/-- At `p = 0`, `orderTwoLoopExample` under `xAxisReflectionHom` is not orbit-generic. -/
theorem not_isOrbitGeneric_orderTwoLoopExample_zero :
    ¬ IsOrbitGeneric Graph.GainGraph.orderTwoLoopExample xAxisReflectionHom 0 := fun hgen ↦
  not_isOrbitSymRigid_orderTwoLoopExample_zero (isOrbitRigid_orderTwoLoopExample 0 hgen)

end PlanarWitnesses

end EuclideanGeometry
