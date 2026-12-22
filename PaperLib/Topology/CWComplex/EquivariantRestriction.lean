module

public import PaperLib.Topology.CWComplex.EquivariantSkeleton
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import Mathlib.GroupTheory.GroupAction.Quotient
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SemialgebraicTriangulation
import PaperLib.Geometry.Manifold.CompactLieSlice.OrbitTypeFiniteness
import PaperLib.Geometry.RealAlgebraic.CompactLieModel
import PaperLib.Topology.CWComplex.EquivariantTriangulationLift

/-!
# Equivariant CW Skeletons of Homogeneous Spaces Under Subgroup Restriction

This module proves Illman's equivariant triangulation and finite CW skeleton theorem for
homogeneous spaces `G ⧸ L` of compact finite-dimensional real Lie groups `G` restricted to a
closed subgroup `H ≤ G`, together with direct base cases and a hypothesis-sharpness counterexample,
all unconditionally under standard Lean axioms.

## Main declarations

- `TopologicalSpace.illman_homogeneous_space_equivariantFiniteCWSkeleton`: for a compact
  finite-dimensional real Lie group `G` and closed subgroups `H, L ≤ G`, the homogeneous space
  `G ⧸ L` equipped with the restricted `H`-action admits a finite `H`-CW skeleton
  (`EquivariantFiniteCWSkeleton`).
- `TopologicalSpace.equivariantFiniteCWSkeleton_homogeneous_top_left`: `0`-skeleton when `H = ⊤`.
- `TopologicalSpace.equivariantFiniteCWSkeleton_homogeneous_top_right`: `0`-skeleton when `L = ⊤`.
- `TopologicalSpace.equivariantFiniteCWSkeleton_homogeneous_of_finite`: `0`-skeleton for any finite
  discrete group `G` and arbitrary subgroups `H, L ≤ G`.
- `TopologicalSpace.not_equivariantFiniteCWSkeleton_cantorGroup` and
  `TopologicalSpace.exists_compact_t2_group_not_equivariantFiniteCWSkeleton_restriction`:
  sharpness counterexamples showing that the Lie group hypothesis on `G` cannot be weakened to
  compact Hausdorff topological groups (witnessed by `TopologicalGroup.CantorGroup`).

All results in this module are proved strictly under standard Lean axioms.

## References

* Aleksandar Miladinović, *$G\operatorname{-CGWH}$ spaces and their (homotopy) colimits*,
  arXiv:2508.19037 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace TopologicalSpace

/-- **Illman's equivariant finite CW skeleton theorem for restricted homogeneous spaces**: for any
compact Hausdorff finite-dimensional smooth real Lie group `G` and closed subgroups `H, L ≤ G`, the
homogeneous space `G ⧸ L` equipped with the restricted `H`-action admits a finite `H`-CW skeleton
structure of some dimension `d : ℕ`.

References:
- S. Illman, *The equivariant triangulation theorem for actions of compact Lie groups*, Math. Ann.
  262 (1983), 487-501, Theorem 7.1 and Corollary 7.2.
- S. Schwede, *Global Homotopy Theory*, New Math. Monogr. 34, Cambridge Univ. Press (2018),
  Proposition B.14 and Theorem B.15.
- T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Math. 8 (1987), Ch. II, Sec. 1. -/
theorem illman_homogeneous_space_equivariantFiniteCWSkeleton
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H L : Subgroup G) (hH : IsClosed (H : Set G)) (hL : IsClosed (L : Set G)) :
    ∃ d : ℕ, Nonempty (@EquivariantFiniteCWSkeleton H _ _ d (G ⧸ L) _
      (MulAction.compHom (G ⧸ L) H.subtype)) := by
  let _ : MulAction H (G ⧸ L) := MulAction.compHom (G ⧸ L) H.subtype
  obtain ⟨dH, dM, csH, csM, hLieH, hManM, hT2H, hCompH, hT2M, hCompM, _, hSmul⟩ :=
    PaperLib.Manifold.exists_smooth_restricted_homogeneous_action hG H L hH hL
  let _ := csH
  let _ := csM
  have _ := hLieH
  have _ := hManM
  have _ := hT2H
  have _ := hCompH
  have _ := hT2M
  have _ := hCompM
  have _ := hSmul
  obtain ⟨r, K_rep, hK_closed, hK_cov⟩ :=
    PaperLib.Manifold.finite_orbitTypes_of_compact_smooth_action (G := H) (M := G ⧸ L)
      (d := dH) (n := dM)
  obtain ⟨P, Y, θ, hY_comp, hY_sa, hStrata⟩ :=
    PaperLib.RealAlgebraic.exists_semialgebraic_homogeneous_orbit_model hG H L hH hL
  let S_K : Fin r → Set (MulAction.orbitRel.Quotient H (G ⧸ L)) := fun j ↦
    {q | ∃ x : G ⧸ L, Quotient.mk (MulAction.orbitRel H (G ⧸ L)) x = q ∧
      Subgroup.IsSubconjugate (K_rep j) (MulAction.stabilizer H x)}
  let T : Fin r → Set (Fin P → ℝ) := fun j ↦ (Subtype.val ∘ θ) '' S_K j
  have hT_sub : ∀ j : Fin r, T j ⊆ Y := by
    rintro j _ ⟨q, _, rfl⟩
    exact (θ q).property
  have hT_closed : ∀ j : Fin r, IsClosed (T j) := fun j ↦ (hStrata (K_rep j) (hK_closed j)).2.1
  have hT_sa : ∀ j : Fin r, TauCeti.IsSemialgebraic (T j) :=
    fun j ↦ (hStrata (K_rep j) (hK_closed j)).2.2
  obtain ⟨m, K, Ψ, P_sub, hP_le, hP_iff⟩ :=
    AlgebraicGeometry.exists_triangulation_compact_semialgebraic
      hY_comp hY_sa hT_sub hT_closed hT_sa
  let Φ : K.Realization ≃ₜ MulAction.orbitRel.Quotient H (G ⧸ L) :=
    Ψ.trans θ.symm
  have hΦ_iff : ∀ (j : Fin r) (x : K.Realization),
      (∃ y : G ⧸ L, Quotient.mk (MulAction.orbitRel H (G ⧸ L)) y = Φ x ∧
        Subgroup.IsSubconjugate (K_rep j) (MulAction.stabilizer H y)) ↔
        x.val.support ∈ P_sub j := by
    intro j x
    rw [← hP_iff j x]
    constructor
    · intro hx
      refine ⟨Φ x, hx, ?_⟩
      change (θ (θ.symm (Ψ x))).val = (Ψ x).val
      rw [θ.apply_symm_apply]
    · rintro ⟨q, hq, hq_eq⟩
      have hθ : θ q = Ψ x := Subtype.ext hq_eq
      have hqΦ : q = Φ x := by
        change q = θ.symm (Ψ x)
        rw [← hθ, θ.symm_apply_apply]
      exact hqΦ ▸ hq
  exact PaperLib.Topology.exists_equivariantFiniteCWSkeleton_of_orbit_triangulation
    (G := H) (M := G ⧸ L) (dG := dH) (dM := dM) K Φ K_rep hK_closed hK_cov P_sub hP_le hΦ_iff

/-- Base case `H = ⊤`: for any group `G` equipped with a topology and closed subgroup `L ≤ G`, the
homogeneous space `G ⧸ L` carries a `0`-dimensional finite `⊤`-CW skeleton under the restricted
`⊤`-action. -/
theorem equivariantFiniteCWSkeleton_homogeneous_top_left
    {G : Type u} [Group G] [TopologicalSpace G]
    (L : Subgroup G) (hL : IsClosed (L : Set G)) :
    Nonempty (@EquivariantFiniteCWSkeleton (⊤ : Subgroup G) _ _ 0 (G ⧸ L) _
      (MulAction.compHom (G ⧸ L) (⊤ : Subgroup G).subtype)) := by
  let Lsub : Subgroup (⊤ : Subgroup G) := L.subgroupOf (⊤ : Subgroup G)
  have hLsub : IsClosed (Lsub : Set (⊤ : Subgroup G)) := hL.preimage continuous_subtypeVal
  let sk₀ := @EquivariantFiniteCWSkeleton.orbit (⊤ : Subgroup G) _ _ Lsub hLsub
  let e : ((⊤ : Subgroup G) ⧸ Lsub) ≃ₜ (G ⧸ L) :=
    { toFun := Quotient.lift (fun x : (⊤ : Subgroup G) ↦ (QuotientGroup.mk x.val : G ⧸ L))
        fun _ _ hab ↦ QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := Lsub)).mp hab)
      invFun := Quotient.lift (fun g : G ↦
          (QuotientGroup.mk (⟨g, trivial⟩ : (⊤ : Subgroup G)) : (⊤ : Subgroup G) ⧸ Lsub))
        fun _ _ hab ↦ QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := L)).mp hab)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      continuous_toFun :=
        continuous_coinduced_dom.mpr (QuotientGroup.continuous_mk.comp continuous_subtypeVal)
      continuous_invFun :=
        continuous_coinduced_dom.mpr
          (QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _)) }
  have he : ∀ (h : (⊤ : Subgroup G)) (x : (⊤ : Subgroup G) ⧸ Lsub),
      e (h • x) = @SMul.smul (⊤ : Subgroup G) (G ⧸ L)
        (MulAction.compHom (G ⧸ L) (⊤ : Subgroup G).subtype).toSMul h (e x) :=
    fun _ x ↦ Quotient.inductionOn x fun _ ↦ rfl
  exact ⟨@EquivariantFiniteCWSkeleton.equivariantHomeomorph (⊤ : Subgroup G) _ _ 0
    ((⊤ : Subgroup G) ⧸ Lsub) (G ⧸ L) _ _ _ (MulAction.compHom (G ⧸ L) (⊤ : Subgroup G).subtype)
    sk₀ e he⟩

/-- Base case `L = ⊤`: for any group `G` equipped with a topology and any subgroup `H ≤ G`, the
trivial quotient `G ⧸ ⊤` carries a `0`-dimensional finite `H`-CW skeleton. -/
theorem equivariantFiniteCWSkeleton_homogeneous_top_right
    {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    Nonempty (@EquivariantFiniteCWSkeleton H _ _ 0 (G ⧸ (⊤ : Subgroup G)) _
      (MulAction.compHom (G ⧸ (⊤ : Subgroup G)) H.subtype)) := by
  let actPUnit : MulAction H PUnit.{u + 1} :=
    { smul := fun _ _ ↦ PUnit.unit
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let sk₀ := @EquivariantFiniteCWSkeleton.punit H _ _ actPUnit
  let e : PUnit.{u + 1} ≃ₜ (G ⧸ (⊤ : Subgroup G)) :=
    { toFun := fun _ ↦ (1 : G ⧸ (⊤ : Subgroup G))
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun g ↦ by
        change (QuotientGroup.mk (1 : G) : G ⧸ (⊤ : Subgroup G)) = QuotientGroup.mk g
        exact QuotientGroup.eq.mpr trivial
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have he : ∀ (h : H) (x : PUnit.{u + 1}),
      e (@SMul.smul H PUnit.{u + 1} actPUnit.toSMul h x) = @SMul.smul H (G ⧸ (⊤ : Subgroup G))
        (MulAction.compHom (G ⧸ (⊤ : Subgroup G)) H.subtype).toSMul h (e x) :=
    fun h _ ↦ by
      change (QuotientGroup.mk (1 : G) : G ⧸ (⊤ : Subgroup G)) = QuotientGroup.mk (h.val * 1)
      exact QuotientGroup.eq.mpr trivial
  exact ⟨@EquivariantFiniteCWSkeleton.equivariantHomeomorph H _ _ 0 PUnit.{u + 1}
    (G ⧸ (⊤ : Subgroup G)) _ actPUnit _ (MulAction.compHom (G ⧸ (⊤ : Subgroup G)) H.subtype)
    sk₀ e he⟩

/-- Base case for finite discrete groups: for any finite discrete group `G` and any subgroups
`H, L ≤ G`, the homogeneous space `G ⧸ L` carries a `0`-dimensional finite `H`-CW skeleton via
orbit decomposition. -/
theorem equivariantFiniteCWSkeleton_homogeneous_of_finite
    {G : Type u} [Group G] [TopologicalSpace G] [Finite G] [DiscreteTopology G]
    (H L : Subgroup G) :
    Nonempty (@EquivariantFiniteCWSkeleton H _ _ 0 (G ⧸ L) _
      (MulAction.compHom (G ⧸ L) H.subtype)) := by
  let actX : MulAction H (G ⧸ L) := MulAction.compHom (G ⧸ L) H.subtype
  let J : Type u := @Quotient (G ⧸ L) (@MulAction.orbitRel H (G ⧸ L) _ actX)
  let _ : Finite (G ⧸ L) := Quotient.finite _
  have hFinJ : Finite J := Quotient.finite _
  let stab : J → Subgroup H := fun j ↦ @MulAction.stabilizer H (G ⧸ L) _ actX j.out
  have hClosed : ∀ j : J, IsClosed (stab j : Set H) := fun _ ↦ isClosed_discrete _
  let eEquiv : (G ⧸ L) ≃ Σ j : J, H ⧸ stab j :=
    @MulAction.selfEquivSigmaOrbitsQuotientStabilizer H (G ⧸ L) _ actX
  have hdX : DiscreteTopology (G ⧸ L) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ isOpen_coinduced.mpr (isOpen_discrete _)
  have hdQ : ∀ j : J, DiscreteTopology (H ⧸ stab j) := fun _ ↦
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ isOpen_coinduced.mpr (isOpen_discrete _)
  have hdSig : DiscreteTopology (Σ j : J, H ⧸ stab j) := inferInstance
  let e : (G ⧸ L) ≃ₜ Σ j : J, H ⧸ stab j :=
    { toEquiv := eEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have he_symm : ∀ (h : H) (p : Σ j : J, H ⧸ stab j),
      eEquiv.symm (@SMul.smul H (Σ j : J, H ⧸ stab j)
        (EquivariantCW.sigmaMulAction (fun j ↦ H ⧸ stab j)).toSMul h p) =
        @SMul.smul H (G ⧸ L) actX.toSMul h (eEquiv.symm p) := by
    rintro h ⟨j, q⟩
    refine Quotient.inductionOn q fun k ↦ ?_
    change @SMul.smul H (G ⧸ L) actX.toSMul (h * k) j.out =
      @SMul.smul H (G ⧸ L) actX.toSMul h (@SMul.smul H (G ⧸ L) actX.toSMul k j.out)
    exact actX.mul_smul h k j.out
  have he : ∀ (h : H) (x : G ⧸ L),
      e (@SMul.smul H (G ⧸ L) actX.toSMul h x) =
        @SMul.smul H (Σ j : J, H ⧸ stab j)
          (EquivariantCW.sigmaMulAction (fun j ↦ H ⧸ stab j)).toSMul h (e x) := by
    intro h x
    apply eEquiv.symm.injective
    change eEquiv.symm (eEquiv (@SMul.smul H (G ⧸ L) actX.toSMul h x)) =
      eEquiv.symm (@SMul.smul H (Σ j : J, H ⧸ stab j)
        (EquivariantCW.sigmaMulAction (fun j ↦ H ⧸ stab j)).toSMul h (eEquiv x))
    rw [eEquiv.symm_apply_apply, he_symm, eEquiv.symm_apply_apply]
  exact ⟨@EquivariantFiniteCWSkeleton.zero H _ _ J hFinJ stab hClosed (G ⧸ L) _ actX e he⟩

/-- Sharpness counterexample: for `G = TopologicalGroup.CantorGroup` (a compact Hausdorff
topological group that is not a finite-dimensional real Lie group) and `H = L = ⊥`, the space
`CantorGroup ⧸ ⊥` admits no finite `⊥`-CW skeleton of any dimension. -/
theorem not_equivariantFiniteCWSkeleton_cantorGroup :
    ∀ d : ℕ, ¬ Nonempty (@EquivariantFiniteCWSkeleton
      (⊥ : Subgroup TopologicalGroup.CantorGroup) _ _ d
      (TopologicalGroup.CantorGroup ⧸ (⊥ : Subgroup TopologicalGroup.CantorGroup)) _
      (MulAction.compHom _ (⊥ : Subgroup TopologicalGroup.CantorGroup).subtype)) := by
  rintro d ⟨sk⟩
  have _ : Subsingleton (⊥ : Subgroup TopologicalGroup.CantorGroup) :=
    ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
  have :
      Finite (ConnectedComponents
        (TopologicalGroup.CantorGroup ⧸ (⊥ : Subgroup TopologicalGroup.CantorGroup))) :=
    EquivariantFiniteCWSkeleton.finite_connectedComponents_of_subsingleton sk
  let e :
      (TopologicalGroup.CantorGroup ⧸ (⊥ : Subgroup TopologicalGroup.CantorGroup)) ≃ₜ
        TopologicalGroup.CantorGroup :=
    { toEquiv := QuotientGroup.quotientBot.toEquiv
      continuous_toFun := continuous_coinduced_dom.mpr continuous_id
      continuous_invFun := QuotientGroup.continuous_mk }
  have hsurj : Function.Surjective e.continuous.connectedComponentsMap := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨ConnectedComponents.mk (e.symm x), ?_⟩
    change ConnectedComponents.mk (e (e.symm x)) = ConnectedComponents.mk x
    rw [e.apply_symm_apply]
  have : Finite (ConnectedComponents TopologicalGroup.CantorGroup) :=
    Finite.of_surjective e.continuous.connectedComponentsMap hsurj
  have hTD : TotallyDisconnectedSpace TopologicalGroup.CantorGroup :=
    TopologicalGroup.isLocallyProfinite_cantorGroup.totallyDisconnectedSpace
  have hinj :
      Function.Injective
        (ConnectedComponents.mk :
          TopologicalGroup.CantorGroup → ConnectedComponents TopologicalGroup.CantorGroup) := by
    intro x y hxy
    have hcomp : connectedComponent x = connectedComponent y :=
      ConnectedComponents.coe_eq_coe.mp hxy
    have hmem : x ∈ connectedComponent y := hcomp ▸ mem_connectedComponent
    rw [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp hTD y] at hmem
    exact hmem
  have hFinCG : Finite TopologicalGroup.CantorGroup :=
    Finite.of_injective ConnectedComponents.mk hinj
  have hne :
      (⟨(-1 : Circle), Or.inr rfl⟩ : TopologicalGroup.circleOrderTwoSubgroup) ≠ 1 := by
    intro h
    have h1 :
        ((⟨(-1 : Circle), Or.inr rfl⟩ :
          TopologicalGroup.circleOrderTwoSubgroup) : Circle) = (1 : Circle) :=
      congrArg Subtype.val h
    have h2 := congrArg (Subtype.val : Circle → ℂ) h1
    norm_num at h2
  classical
  let ι : ℕ → TopologicalGroup.CantorGroup := fun n k ↦
    if k = n then ⟨(-1 : Circle), Or.inr rfl⟩ else 1
  have hι : Function.Injective ι := by
    intro m n hmn
    have hm :
        (if m = m then (⟨(-1 : Circle), Or.inr rfl⟩ :
          TopologicalGroup.circleOrderTwoSubgroup) else 1) =
          if m = n then ⟨(-1 : Circle), Or.inr rfl⟩ else 1 :=
      congrFun hmn m
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc] at hm
    split_ifs at hm with h
    · exact h
    · exact (hne hm).elim
  have : Infinite TopologicalGroup.CantorGroup := Infinite.of_injective ι hι
  exact Infinite.not_finite hFinCG

/-- Existential sharpness witness: there exists a compact Hausdorff topological group `G` (failing
to be a finite-dimensional real Lie group) and closed subgroups `H, L ≤ G` such that `G ⧸ L`
admits no finite `H`-CW skeleton of any dimension. -/
theorem exists_compact_t2_group_not_equivariantFiniteCWSkeleton_restriction :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧
        ¬ TopologicalGroup.IsFiniteDimRealLieGroup G ∧
        ∃ (H L : Subgroup G), IsClosed (H : Set G) ∧ IsClosed (L : Set G) ∧
          ∀ d : ℕ, ¬ Nonempty (@EquivariantFiniteCWSkeleton H _ _ d (G ⧸ L) _
            (MulAction.compHom (G ⧸ L) H.subtype)) :=
  ⟨TopologicalGroup.CantorGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, TopologicalGroup.not_isFiniteDimRealLieGroup_cantorGroup, ⊥, ⊥,
    by rw [Subgroup.coe_bot]; exact isClosed_singleton,
    by rw [Subgroup.coe_bot]; exact isClosed_singleton,
    not_equivariantFiniteCWSkeleton_cantorGroup⟩

end TopologicalSpace
