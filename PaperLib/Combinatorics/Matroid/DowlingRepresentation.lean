/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.DowlingGeometry
public import PaperLib.Combinatorics.Matroid.KinserInequality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

import Mathlib.Algebra.Group.Shrink
import Mathlib.Basic.Finite.Prod
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Logic.Small.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Linear Representability and Kinser Inequalities for Dowling Geometries

This module develops the linear representation theory of the rank-`r` Dowling geometry
`Matroid.dowlingGeometry r G` over a finite group `G`, together with Kinser inequality consequences
and the Dowling–Kinser conjecture.

We prove Dowling's / Oxley's sharp linear representation theorem for `3 ≤ r`
(`Matroid.dowlingGeometry_isRepresentableOver_iff`) via `dowlingGeometry_isRepresentableOver_of_hom`
and `dowlingGeometry_isRepresentableOver_of_subsingleton`, exhibit explicit rank-`1` and rank-`2`
counterexamples showing that `3 ≤ r` is sharp (`Matroid.dowlingGeometry_rank_one_counterexample`,
`Matroid.dowlingGeometry_rank_two_counterexample`), deduce membership in `\mathcal{K}_\infty` for
groups embedding into `Fˣ` and for all finite cyclic groups
(`Matroid.dowlingGeometry_isRepresentableOver_complex_of_isCyclic`,
`Matroid.dowlingGeometry_isInKinserClassInf_of_isCyclic`), show non-representability over
`ZMod 2 × ZMod 2` for `3 ≤ r` (`Matroid.dowlingGeometry_zmodTwoProd_not_isRepresentableOver`),
construct group-isomorphism transport `Matroid.dowlingGeometryIsoOfMulEquiv`, and state the
open conjecture `Matroid.DowlingKinserConjecture` with its universe-lifting corollary
`.for_group`.

## Main declarations

- **Linear representability (`3 ≤ r`) & sharpness**:
  `Matroid.dowlingGeometry_isRepresentableOver_of_subsingleton`,
  `Matroid.dowlingGeometry_isRepresentableOver_of_hom`,
  `Matroid.dowlingGeometry_isRepresentableOver_iff`,
  `Matroid.dowlingGeometry_rank_one_counterexample`,
  `Matroid.dowlingGeometry_rank_two_counterexample`.
- **Kinser inequalities, cyclic groups & Klein four-group obstruction**:
  `Matroid.dowlingGeometry_isInKinserClassInf_of_exists_inj_hom`,
  `Matroid.dowlingGeometry_isRepresentableOver_complex_of_isCyclic`,
  `Matroid.dowlingGeometry_isInKinserClassInf_of_isCyclic`,
  `Matroid.dowlingGeometry_zmodTwoProd_not_isRepresentableOver`,
  `Matroid.dowlingGeometryIsoOfMulEquiv`.
- **Open conjecture**: `Matroid.DowlingKinserConjecture`,
  `Matroid.dowlingKinserConjecture_def`, `Matroid.DowlingKinserConjecture.for_group`.

## References

* Amanda Cameron, *Kinser inequalities and related matroids*, arXiv:1401.0500 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open Set Function Submodule Finset TauCeti
open scoped Graph

universe u v

namespace Matroid

/-! ### 1. Linear Representability and Oxley's Representation Theorem -/

section Representability

private def subsingletonSrc (r : ℕ) (G : Type u) : DowlingEdge r G → Option (Fin r)
  | .loop _ => none
  | .link u _ _ _ => some u

private def subsingletonTgt (r : ℕ) (G : Type u) : DowlingEdge r G → Option (Fin r)
  | .loop u => some u
  | .link _ v _ _ => some v

/-- Over any subsingleton group `G`, `dowlingGeometry r G` is isomorphic to the graphic cycle
matroid of `K_{r+1}` and is therefore linearly representable over every field `F`. -/
theorem dowlingGeometry_isRepresentableOver_of_subsingleton (r : ℕ) {G : Type u} [Group G]
    [Subsingleton G] (F : Type v) [Field F] :
    (dowlingGeometry r G).IsRepresentableOver F := by
  classical
  let Γ₁ := dowlingSerreGraph r G
  let Γ₂ := SerreGraph.ofDirected (subsingletonSrc r G) (subsingletonTgt r G)
  have _ : Finite Γ₂.V := inferInstanceAs (Finite (Option (Fin r)))
  have _ : Finite Γ₂.E := inferInstanceAs (Finite (DowlingEdge r G × Bool))
  let ψ₂ : Γ₂.E → Fˣ := fun _ ↦ 1
  have hψ₂ : Γ₂.IsGainAssignment ψ₂ := Γ₂.isGainAssignment_const_one
  let M₂ := Γ₂.frameMatroid ψ₂ hψ₂
  let eqv : Γ₁.Edge ≃ Γ₂.Edge :=
    (dowlingEdgeEquiv r G).trans
      (SerreGraph.ofDirectedEdgeEquiv (subsingletonSrc r G) (subsingletonTgt r G)).symm
  have hEdge_eq : ∀ (e : DowlingEdge r G) (b : Bool),
      eqv (Γ₁.edge (e, b)) = Γ₂.edge (e, true) := by
    intro e b
    cases e <;> simp [eqv, Γ₁, Γ₂]
  have hEdge2_eq : ∀ (e : DowlingEdge r G) (b : Bool),
      Γ₂.edge (e, b) = Γ₂.edge (e, true) := fun e b ↦ by
    cases b
    · exact Γ₂.edge_rev (e, true)
    · rfl
  have hiso : (dowlingGeometry r G).Iso M₂ := by
    refine Matroid.Iso.ofEquiv (f := eqv) (ext_indep (by simp [M₂]) fun J _ ↦ ?_)
    let I := eqv.symm '' J
    have hIeq : eqv '' I = J := Equiv.image_symm_image eqv J
    rw [mapEquiv_indep_iff, ← hIeq, Equiv.symm_image_image, dowlingGeometry_def,
      SerreGraph.frameMatroid_indep_iff, SerreGraph.frameMatroid_indep_iff,
      SerreGraph.isFrameIndep_iff, SerreGraph.isFrameIndep_iff,
      and_iff_right (toFinite I), and_iff_right (toFinite (eqv '' I))]
    have hbal₂ : ∀ T : Set Γ₂.Edge, Γ₂.IsBalancedOn ψ₂ (Γ₂.edgePreimageDarts T) :=
      fun T v c _ ↦ SerreGraph.pathGain_const_one Γ₂ c
    let apex : Γ₂.V := none
    let ι : Γ₁.V → Γ₂.V := fun u ↦ some (u : Fin r)
    have hι_inj : Function.Injective ι := fun _ _ h ↦ Option.some.inj h
    have hy : ∀ z : Γ₂.V, z = apex ∨ ∃ v : Γ₁.V, z = ι v := fun z ↦ by
      cases z with
      | none => exact Or.inl rfl
      | some v => exact Or.inr ⟨v, rfl⟩
    have hsome : ∀ (S : Set Γ₁.Edge) (v : Γ₁.V),
        ι v ∈ Γ₂.toGraph.edgeVertexSpan (eqv '' S) ↔ v ∈ Γ₁.toGraph.edgeVertexSpan S := by
      intro S v
      rw [Γ₂.toGraph_edgeVertexSpan_eq, Γ₁.toGraph_edgeVertexSpan_eq]
      constructor
      · rintro ⟨d₂, he, hst⟩
        rw [SerreGraph.mem_edgePreimageDarts_iff] at he
        rcases d₂ with ⟨e, b⟩
        rcases he with ⟨q, hqS, hqe⟩
        have hqeq : q = Γ₁.edge (e, true) :=
          eqv.injective ((hqe.trans (hEdge2_eq e b)).trans (hEdge_eq e true).symm)
        let d₁ : Γ₁.E := (e, b)
        have hd₁_eq : Γ₁.edge d₁ = q := by
          cases b
          · exact (Γ₁.edge_rev (e, true)).trans hqeq.symm
          · exact hqeq.symm
        refine ⟨d₁, ?_, ?_⟩
        · rw [SerreGraph.mem_edgePreimageDarts_iff, hd₁_eq]
          exact hqS
        · cases e <;> cases b <;>
            simp only [Γ₂, SerreGraph.ofDirected_src_true, SerreGraph.ofDirected_src_false,
              SerreGraph.ofDirected_tgt_true, SerreGraph.ofDirected_tgt_false,
              subsingletonSrc, subsingletonTgt, Γ₁, dowlingSerreGraph_src_true,
              dowlingSerreGraph_src_false, dowlingSerreGraph_tgt_true,
              dowlingSerreGraph_tgt_false, DowlingEdge.src_loop, DowlingEdge.tgt_loop,
              DowlingEdge.src_link, DowlingEdge.tgt_link, d₁] at hst ⊢ <;>
            rcases hst with h | h <;>
            first
            | (have h' : (none : Option (Fin r)) = some (v : Fin r) := h; cases h')
            | (dsimp only [ι] at h
               have h' : (some _ : Option (Fin r)) = some (v : Fin r) := h
               have huv := Option.some.inj h'
               simp [huv])
      · rintro ⟨d₁, he, hst⟩
        rw [SerreGraph.mem_edgePreimageDarts_iff] at he
        rcases d₁ with ⟨e, b⟩
        let d₂ : Γ₂.E := (e, b)
        refine ⟨d₂, ?_, ?_⟩
        · rw [SerreGraph.mem_edgePreimageDarts_iff]
          exact ⟨Γ₁.edge (e, b), he, (hEdge_eq e b).trans (hEdge2_eq e b).symm⟩
        · cases e <;> cases b <;>
            simp only [Γ₂, SerreGraph.ofDirected_src_true, SerreGraph.ofDirected_src_false,
              SerreGraph.ofDirected_tgt_true, SerreGraph.ofDirected_tgt_false,
              subsingletonSrc, subsingletonTgt, Γ₁, dowlingSerreGraph_src_true,
              dowlingSerreGraph_src_false, dowlingSerreGraph_tgt_true,
              dowlingSerreGraph_tgt_false, DowlingEdge.src_loop, DowlingEdge.tgt_loop,
              DowlingEdge.src_link, DowlingEdge.tgt_link, d₂] at hst ⊢ <;>
            rcases hst with h | h <;>
            first
            | exact Or.inl (congrArg (fun x : Fin r ↦ (some x : Γ₂.V)) h)
            | exact Or.inr (congrArg (fun x : Fin r ↦ (some x : Γ₂.V)) h)
    have hvertex : ∀ S : Set Γ₁.Edge,
        ((∃ u, dowlingLoop r G u ∈ S) →
          Γ₂.toGraph.edgeVertexSpan (eqv '' S) =
            insert apex (ι '' (Γ₁.toGraph.edgeVertexSpan S))) ∧
        ((¬ ∃ u, dowlingLoop r G u ∈ S) →
          Γ₂.toGraph.edgeVertexSpan (eqv '' S) =
            ι '' (Γ₁.toGraph.edgeVertexSpan S)) := by
      intro S
      constructor
      · rintro ⟨u₀, hu₀⟩
        ext y
        rcases hy y with rfl | ⟨v, rfl⟩
        · refine iff_of_true ?_ (mem_insert _ _)
          rw [Γ₂.toGraph_edgeVertexSpan_eq]
          let d₀ : Γ₂.E := (DowlingEdge.loop u₀, true)
          refine ⟨d₀, ?_, Or.inl rfl⟩
          rw [SerreGraph.mem_edgePreimageDarts_iff]
          exact ⟨dowlingLoop r G u₀, hu₀, hEdge_eq (DowlingEdge.loop u₀) true⟩
        · rw [Set.mem_insert_iff, Set.mem_image]
          have hne_apex : ι v ≠ apex := Option.some_ne_none _
          simp only [hne_apex, false_or, hι_inj.eq_iff, exists_eq_right]
          exact hsome S v
      · intro hno
        ext y
        rcases hy y with rfl | ⟨v, rfl⟩
        · refine iff_of_false ?_ (by rintro ⟨v, _, hv⟩; dsimp [apex, ι] at hv; cases hv)
          rw [Γ₂.toGraph_edgeVertexSpan_eq]
          rintro ⟨d₂, he, hst⟩
          rw [SerreGraph.mem_edgePreimageDarts_iff] at he
          rcases d₂ with ⟨e, b⟩
          rcases he with ⟨q, hqS, hqe⟩
          cases e with
          | loop u =>
            have hq : q = dowlingLoop r G u :=
              eqv.injective ((hqe.trans (hEdge2_eq (DowlingEdge.loop u) b)).trans
                (hEdge_eq (DowlingEdge.loop u) true).symm)
            exact hno ⟨u, hq ▸ hqS⟩
          | link u v huv g =>
            cases b <;> simp only [Γ₂, SerreGraph.ofDirected_src_true,
              SerreGraph.ofDirected_src_false, SerreGraph.ofDirected_tgt_true,
              SerreGraph.ofDirected_tgt_false, subsingletonSrc, subsingletonTgt] at hst <;>
              rcases hst with h | h <;> (dsimp [apex] at h; cases h)
        · rw [Set.mem_image]
          simp only [hι_inj.eq_iff, exists_eq_right]
          exact hsome S v
    have hcond : ∀ S : Set Γ₁.Edge, S ⊆ I → S.Nonempty →
        ((S.ncard ≤ (Γ₁.toGraph.edgeVertexSpan S).ncard ∧
          (Γ₁.IsBalancedOn (dowlingGain r G) (Γ₁.edgePreimageDarts S) →
            S.ncard + 1 ≤ (Γ₁.toGraph.edgeVertexSpan S).ncard)) ↔
        ((eqv '' S).ncard ≤ (Γ₂.toGraph.edgeVertexSpan (eqv '' S)).ncard ∧
          (Γ₂.IsBalancedOn ψ₂ (Γ₂.edgePreimageDarts (eqv '' S)) →
            (eqv '' S).ncard + 1 ≤ (Γ₂.toGraph.edgeVertexSpan (eqv '' S)).ncard))) := by
      intro S _ _
      rw [Set.ncard_image_of_injective S eqv.injective]
      by_cases hloop : ∃ u, dowlingLoop r G u ∈ S
      · obtain ⟨u, hu⟩ := hloop
        have hnone : apex ∉ ι '' (Γ₁.toGraph.edgeVertexSpan S) := by
          rintro ⟨v, _, hv⟩; dsimp [apex, ι] at hv; cases hv
        have hV : (Γ₂.toGraph.edgeVertexSpan (eqv '' S)).ncard =
            (Γ₁.toGraph.edgeVertexSpan S).ncard + 1 := by
          rw [(hvertex S).1 ⟨u, hu⟩, Set.ncard_insert_of_notMem hnone (toFinite _),
            Set.ncard_image_of_injective _ hι_inj]
        let d₀ : Γ₁.E := (DowlingEdge.loop u, true)
        have hd₀ : d₀ ∈ Γ₁.edgePreimageDarts S := by
          rw [SerreGraph.mem_edgePreimageDarts_iff]
          change dowlingLoop r G u ∈ S
          exact hu
        have hunbal : ¬ Γ₁.IsBalancedOn (dowlingGain r G) (Γ₁.edgePreimageDarts S) :=
          not_isBalancedOn_dowlingGain_of_loop hd₀
        rw [hV]
        exact ⟨fun h ↦ ⟨by omega, fun _ ↦ by omega⟩,
          fun ⟨_, h2⟩ ↦ ⟨by have := h2 (hbal₂ _); omega, fun hb ↦ (hunbal hb).elim⟩⟩
      · have hV : (Γ₂.toGraph.edgeVertexSpan (eqv '' S)).ncard =
            (Γ₁.toGraph.edgeVertexSpan S).ncard := by
          rw [(hvertex S).2 hloop, Set.ncard_image_of_injective _ hι_inj]
        have hbal₁ : Γ₁.IsBalancedOn (dowlingGain r G) (Γ₁.edgePreimageDarts S) := by
          intro v c hc
          suffices hc1 : ∀ (x y : Γ₁.V) (p : Γ₁.Path x y),
              (∀ d ∈ SerreGraph.Path.darts Γ₁ p, d ∈ Γ₁.edgePreimageDarts S) →
              Γ₁.pathGain (dowlingGain r G) p = 1 from hc1 v v c hc
          intro x y p hp
          induction p with
          | nil => simp
          | cons p' a ih =>
            rw [SerreGraph.pathGain_cons, ih (fun d hd ↦ hp d (by simp [hd])), one_mul]
            have haS : a.val ∈ Γ₁.edgePreimageDarts S := hp a.val (by simp)
            rcases a with ⟨⟨e, b⟩, _, _⟩
            cases e with
            | loop u =>
              exfalso
              rw [SerreGraph.mem_edgePreimageDarts_iff] at haS
              have ha' : Γ₁.edge (DowlingEdge.loop u, b) = dowlingLoop r G u :=
                dowlingSerreGraph_edge_loop r G u b
              exact hloop ⟨u, ha' ▸ haS⟩
            | link u v huv g =>
              have hg1 : g = 1 := Subsingleton.elim g 1
              subst hg1
              cases b <;> simp
        rw [hV]
        exact ⟨fun ⟨_, h2⟩ ↦ ⟨by have := h2 hbal₁; omega, fun _ ↦ h2 hbal₁⟩,
          fun ⟨_, h2⟩ ↦ ⟨by have := h2 (hbal₂ _); omega, fun _ ↦ h2 (hbal₂ _)⟩⟩
    constructor
    · intro h T hT hTne
      have hSub : eqv.symm '' T ⊆ I :=
        (Set.image_mono hT).trans_eq (Equiv.symm_image_image eqv I)
      have hEqT : eqv '' (eqv.symm '' T) = T := Equiv.image_symm_image eqv T
      have hNe : (eqv.symm '' T).Nonempty := hTne.image _
      rw [← hEqT]
      exact (hcond (eqv.symm '' T) hSub hNe).mp (h (eqv.symm '' T) hSub hNe)
    · intro h S hS hSne
      exact (hcond S hS hSne).mpr (h (eqv '' S) (Set.image_mono hS) (hSne.image _))
  exact hiso.isRepresentableOver_iff.mpr (Γ₂.frameMatroid_isRepresentableOver ψ₂ hψ₂)

/-- **Dowling's Representation Sufficiency**: if `G` admits an injective group homomorphism into
`Fˣ`, then `dowlingGeometry r G` is linearly representable over `F` for every rank `r : ℕ`. -/
theorem dowlingGeometry_isRepresentableOver_of_hom (r : ℕ) {G : Type u} [Group G] [Finite G]
    (F : Type v) [Field F] (hφ : ∃ φ : G →* Fˣ, Function.Injective φ) :
    (dowlingGeometry r G).IsRepresentableOver F := by
  obtain ⟨φ, hφ_inj⟩ := hφ
  by_cases hnt : Nontrivial Fˣ
  · obtain ⟨u₀, hu₀⟩ := exists_ne (1 : Fˣ)
    let Γ := dowlingSerreGraph r G
    let gF : DowlingEdge r G → Fˣ
      | .loop _ => u₀
      | .link _ _ _ g => φ g
    let ψF : Γ.E → Fˣ := SerreGraph.ofDirectedGain gF
    have hψF : Γ.IsGainAssignment ψF := SerreGraph.isGainAssignment_ofDirectedGain _ _ gF
    have hbal_iff : ∀ S : Set Γ.E,
        Γ.IsBalancedOn ψF S ↔ Γ.IsBalancedOn (dowlingGain r G) S := by
      intro S
      by_cases hloop : ∃ u b, ((DowlingEdge.loop u, b) : Γ.E) ∈ S
      · obtain ⟨u, b, hmem⟩ := hloop
        have hnot₁ : ¬ Γ.IsBalancedOn ψF S := fun hb ↦ by
          let u' : Γ.V := u
          let d : Γ.E := (DowlingEdge.loop u, b)
          have hsrc : Γ.src d = u' := by cases b <;> rfl
          have htgt : Γ.tgt d = u' := by cases b <;> rfl
          let a : @Quiver.Hom Γ.V Γ.toQuiver u' u' := ⟨d, hsrc, htgt⟩
          have h1 := hb u' a.toPath fun e he ↦ by
            rw [SerreGraph.Path.darts_toPath, List.mem_singleton] at he
            exact he ▸ hmem
          rw [SerreGraph.pathGain_toPath] at h1
          cases b
          · change ψF (DowlingEdge.loop u, false) = 1 at h1
            simp only [ψF, SerreGraph.ofDirectedGain_false, gF, inv_eq_one] at h1
            exact hu₀ h1
          · change ψF (DowlingEdge.loop u, true) = 1 at h1
            simp only [ψF, SerreGraph.ofDirectedGain_true, gF] at h1
            exact hu₀ h1
        exact iff_of_false hnot₁ (not_isBalancedOn_dowlingGain_of_loop hmem)
      · have hlink : ∀ d ∈ S, ∃ u v huv g b, d = ((DowlingEdge.link u v huv g, b) : Γ.E) := by
          intro d hmem
          rcases d with ⟨e, b⟩
          cases e with
          | loop u => exact absurd ⟨u, b, hmem⟩ hloop
          | link u v huv g => exact ⟨u, v, huv, g, b, rfl⟩
        have hpath : ∀ (x y : Γ.V) (p : Γ.Path x y),
            (∀ d ∈ SerreGraph.Path.darts Γ p, d ∈ S) →
            Γ.pathGain ψF p = φ (Γ.pathGain (dowlingGain r G) p).1 ∧
              (Γ.pathGain (dowlingGain r G) p).2 = 1 := by
          intro x y p hp
          induction p with
          | nil => simp
          | cons p' a ih =>
            obtain ⟨ih1, ih2⟩ := ih fun d hd ↦ hp d (by simp [hd])
            obtain ⟨u, v, huv, g, b, ha⟩ := hlink a.val (hp a.val (by simp))
            rw [SerreGraph.pathGain_cons, SerreGraph.pathGain_cons, ih1, ha]
            cases b <;> simp [ψF, gF, ih2]
        constructor <;> intro hb u c hc <;> obtain ⟨hc1, hc2⟩ := hpath u u c hc
        · have h1 := hb u c hc
          rw [hc1, map_eq_one_iff φ hφ_inj] at h1
          exact Prod.ext h1 hc2
        · have h1 := congrArg Prod.fst (hb u c hc)
          rw [hc1, h1, Prod.fst_one, map_one]
    have heq : dowlingGeometry r G = Γ.frameMatroid ψF hψF := by
      refine ext_indep rfl fun I _ ↦ ?_
      rw [dowlingGeometry_def, Γ.frameMatroid_indep_iff, Γ.frameMatroid_indep_iff]
      simp only [SerreGraph.isFrameIndep_iff, hbal_iff]
    rw [heq]
    exact Γ.frameMatroid_isRepresentableOver ψF hψF
  · have : Subsingleton Fˣ := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton G := hφ_inj.subsingleton
    exact dowlingGeometry_isRepresentableOver_of_subsingleton r F

private lemma linearIndependent_three_of_indep {α V F : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] {v : α → V} {x₀ x₁ x₂ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hli : LinearIndepOn F v {x₀, x₁, x₂}) :
    ∀ c₀ c₁ c₂ : F, c₀ • v x₀ + c₁ • v x₁ + c₂ • v x₂ = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  intro c₀ c₁ c₂ hsum
  let f : Fin 3 → ({x₀, x₁, x₂} : Set α)
    | 0 => ⟨x₀, mem_insert _ _⟩
    | 1 => ⟨x₁, mem_insert_of_mem _ (mem_insert _ _)⟩
    | 2 => ⟨x₂, mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [f, Subtype.mk.injEq] at hab
    all_goals first | rfl | exact absurd hab h01 | exact absurd hab h01.symm |
      exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 |
      exact absurd hab h12.symm
  have hli3 := hli.comp f hf_inj
  rw [linearIndependent_iff'] at hli3
  let g : Fin 3 → F | 0 => c₀ | 1 => c₁ | 2 => c₂
  have hsum3 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), g i • ((fun y : ↥({x₀, x₁, x₂} : Set α) ↦
      v y.val) ∘ f) i = 0 := by
    simp only [Fin.sum_univ_three, g, f, Function.comp_apply]
    exact hsum
  have hg := hli3 Finset.univ g hsum3
  exact ⟨hg 0 (Finset.mem_univ _), hg 1 (Finset.mem_univ _), hg 2 (Finset.mem_univ _)⟩

private lemma exists_units_pair_of_handcuff {r : ℕ} {G : Type u} [Group G] [Finite G]
    {F : Type v} [Field F]
    {v : (dowlingSerreGraph r G).Edge → ((dowlingGeometry r G).E →₀ F)}
    (hv : dowlingGeometry r G = vectorMatroid F v (dowlingGeometry r G).E)
    {u w : Fin r} (huw : u < w) (g : G) :
    ∃ c d : Fˣ,
      v (dowlingLink r G u w huw g) =
        (c : F) • v (dowlingLoop r G u) + (d : F) • v (dowlingLoop r G w) := by
  let lu := dowlingLoop r G u
  let lw := dowlingLoop r G w
  let e := dowlingLink r G u w huw g
  have hcirc := dowlingGeometry_isCircuit_handcuff (r := r) (G := G) huw g
  have hnot_ind : ¬ LinearIndepOn F v {lu, lw, e} := by
    intro hli
    apply hcirc.not_indep
    rw [hv, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (by simp)]
    exact hli
  have hind_loops : LinearIndepOn F v {lu, lw} := by
    have h := dowlingGeometry_indep_loops (r := r) (G := G) {u, w}
    rw [hv, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (by simp), image_pair] at h
    exact h
  have he_not : e ∉ ({lu, lw} : Set (dowlingSerreGraph r G).Edge) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨dowlingLink_ne_dowlingLoop u w huw g u, dowlingLink_ne_dowlingLoop u w huw g w⟩
  have hinsert : ({lu, lw, e} : Set (dowlingSerreGraph r G).Edge) = insert e {lu, lw} := by
    ext x; simp [or_comm, or_left_comm]
  rw [hinsert, linearIndepOn_insert he_not, not_and, not_not] at hnot_ind
  have hmem := hnot_ind hind_loops
  rw [image_pair, Submodule.mem_span_pair] at hmem
  obtain ⟨c, d, hcd⟩ := hmem
  have hsimp := dowlingGeometry_simple r G
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul, zero_add] at hcd
    have hind2 : LinearIndepOn F v {lw, e} := by
      have hi : (dowlingGeometry r G).Indep {lw, e} :=
        @Matroid.pair_indep _ _ hsimp lw e (mem_univ _) (mem_univ _)
      rw [hv, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (by simp)] at hi
      exact hi
    have hne : e ≠ lw := dowlingLink_ne_dowlingLoop u w huw g w
    rw [Set.pair_comm] at hind2
    have hnot_mem := (linearIndepOn_insert (mem_singleton_iff.not.mpr hne)).mp hind2
    apply hnot_mem.2
    rw [Set.image_singleton, Submodule.mem_span_singleton]
    exact ⟨d, hcd⟩
  have hd0 : d ≠ 0 := by
    intro hd
    rw [hd, zero_smul, add_zero] at hcd
    have hind2 : LinearIndepOn F v {lu, e} := by
      have hi : (dowlingGeometry r G).Indep {lu, e} :=
        @Matroid.pair_indep _ _ hsimp lu e (mem_univ _) (mem_univ _)
      rw [hv, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (by simp)] at hi
      exact hi
    have hne : e ≠ lu := dowlingLink_ne_dowlingLoop u w huw g u
    rw [Set.pair_comm] at hind2
    have hnot_mem := (linearIndepOn_insert (mem_singleton_iff.not.mpr hne)).mp hind2
    apply hnot_mem.2
    rw [Set.image_singleton, Submodule.mem_span_singleton]
    exact ⟨c, hcd⟩
  exact ⟨Units.mk0 c hc0, Units.mk0 d hd0, hcd.symm⟩

/-- **Repaired Oxley Representation Theorem (`3 ≤ r`)**: for any rank `r ≥ 3`, finite group `G`,
and field `F`, `dowlingGeometry r G` is linearly representable over `F` if and only if `G` embeds
into `Fˣ`. -/
theorem dowlingGeometry_isRepresentableOver_iff {r : ℕ} (hr : 3 ≤ r) {G : Type u} [Group G]
    [Finite G] (F : Type v) [Field F] :
    (dowlingGeometry r G).IsRepresentableOver F ↔
      ∃ φ : G →* Fˣ, Function.Injective φ := by
  refine ⟨fun hrep ↦ ?_, dowlingGeometry_isRepresentableOver_of_hom r F⟩
  obtain ⟨v, hv⟩ := hrep
  let v₀ : Fin r := ⟨0, by omega⟩
  let v₁ : Fin r := ⟨1, by omega⟩
  let v₂ : Fin r := ⟨2, by omega⟩
  have h01 : v₀ < v₁ := Fin.mk_lt_mk.mpr (by omega)
  have h12 : v₁ < v₂ := Fin.mk_lt_mk.mpr (by omega)
  have h02 : v₀ < v₂ := Fin.mk_lt_mk.mpr (by omega)
  let L₀ := dowlingLoop r G v₀
  let L₁ := dowlingLoop r G v₁
  let L₂ := dowlingLoop r G v₂
  have hli3 : LinearIndepOn F v {L₀, L₁, L₂} := by
    have h := dowlingGeometry_indep_loops (r := r) (G := G) {v₀, v₁, v₂}
    rw [hv, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (by simp),
      image_insert_eq, image_pair] at h
    exact h
  have hL01 : L₀ ≠ L₁ := fun h ↦ h01.ne (dowlingLoop_inj.mp h)
  have hL02 : L₀ ≠ L₂ := fun h ↦ h02.ne (dowlingLoop_inj.mp h)
  have hL12 : L₁ ≠ L₂ := fun h ↦ h12.ne (dowlingLoop_inj.mp h)
  have hzero := linearIndependent_three_of_indep hL01 hL02 hL12 hli3
  have hc01 : ∀ g : G, ∃ c d : Fˣ,
      v (dowlingLink r G v₀ v₁ h01 g) = (c : F) • v L₀ + (d : F) • v L₁ :=
    fun g ↦ exists_units_pair_of_handcuff hv h01 g
  have hd12 : ∀ h : G, ∃ c d : Fˣ,
      v (dowlingLink r G v₁ v₂ h12 h) = (c : F) • v L₁ + (d : F) • v L₂ :=
    fun h ↦ exists_units_pair_of_handcuff hv h12 h
  have he02 : ∀ k : G, ∃ c d : Fˣ,
      v (dowlingLink r G v₀ v₂ h02 k) = (c : F) • v L₀ + (d : F) • v L₂ :=
    fun k ↦ exists_units_pair_of_handcuff hv h02 k
  choose c₀ c₁ hc using hc01
  choose d₁ d₂ hd using hd12
  choose e₀ e₂ he using he02
  let α : G → Fˣ := fun g ↦ - c₁ g * (c₀ g)⁻¹
  let β : G → Fˣ := fun h ↦ - d₂ h * (d₁ h)⁻¹
  let γ : G → Fˣ := fun k ↦ - e₂ k * (e₀ k)⁻¹
  have hmul_eq : ∀ g h : G, γ (g * h) = α g * β h := by
    intro g h
    let q₁ := dowlingLink r G v₀ v₁ h01 g
    let q₂ := dowlingLink r G v₁ v₂ h12 h
    let q₃ := dowlingLink r G v₀ v₂ h02 (g * h)
    have hcirc := (dowlingGeometry_isCircuit_triangle_iff (r := r) (G := G) h01 h12 g h
      (g * h)).mpr rfl
    have hnot_ind : ¬ LinearIndepOn F v {q₁, q₂, q₃} := by
      intro hli
      apply hcirc.not_indep
      rw [hv, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (by simp)]
      exact hli
    have hsimp := dowlingGeometry_simple r G
    have hind12 : LinearIndepOn F v {q₁, q₂} := by
      have hi : (dowlingGeometry r G).Indep {q₁, q₂} :=
        @Matroid.pair_indep _ _ hsimp q₁ q₂ (mem_univ _) (mem_univ _)
      rw [hv, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (by simp)] at hi
      exact hi
    have hq3_not : q₃ ∉ ({q₁, q₂} : Set (dowlingSerreGraph r G).Edge) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h' ↦ h12.ne (dowlingLink_inj.mp h').2.1.symm,
        fun h' ↦ h01.ne (dowlingLink_inj.mp h').1⟩
    have hinsert : ({q₁, q₂, q₃} : Set (dowlingSerreGraph r G).Edge) = insert q₃ {q₁, q₂} := by
      ext x; simp [or_comm, or_left_comm]
    rw [hinsert, linearIndepOn_insert hq3_not, not_and, not_not] at hnot_ind
    have hmem := hnot_ind hind12
    rw [image_pair, Submodule.mem_span_pair] at hmem
    obtain ⟨t₁, t₂, ht⟩ := hmem
    have hcomb : (t₁ * (c₀ g : F) - (e₀ (g * h) : F)) • v L₀ +
        (t₁ * (c₁ g : F) + t₂ * (d₁ h : F)) • v L₁ +
        (t₂ * (d₂ h : F) - (e₂ (g * h) : F)) • v L₂ = 0 := by
      have h0 : t₁ • v q₁ + t₂ • v q₂ - v q₃ = 0 := sub_eq_zero.mpr ht
      rw [hc g, hd h, he (g * h)] at h0
      rw [← h0]
      simp only [add_smul, sub_smul, smul_add, smul_smul]
      abel
    obtain ⟨hcoeff0, hcoeff1, hcoeff2⟩ := hzero _ _ _ hcomb
    have ht1 : t₁ * (c₀ g : F) = (e₀ (g * h) : F) := sub_eq_zero.mp hcoeff0
    have ht2 : t₂ * (d₂ h : F) = (e₂ (g * h) : F) := sub_eq_zero.mp hcoeff2
    have hrel : (e₂ (g * h) : F) * (c₀ g : F) * (d₁ h : F) =
        -((e₀ (g * h) : F) * (c₁ g : F) * (d₂ h : F)) := by
      calc (e₂ (g * h) : F) * (c₀ g : F) * (d₁ h : F)
        _ = (t₂ * (d₂ h : F)) * (c₀ g : F) * (d₁ h : F) := by rw [ht2]
        _ = (t₂ * (d₁ h : F)) * (c₀ g : F) * (d₂ h : F) := by ring
        _ = -(t₁ * (c₁ g : F)) * (c₀ g : F) * (d₂ h : F) := by
            rw [eq_neg_of_add_eq_zero_right hcoeff1]
        _ = -(t₁ * (c₀ g : F)) * (c₁ g : F) * (d₂ h : F) := by ring
        _ = -((e₀ (g * h) : F) * (c₁ g : F) * (d₂ h : F)) := by rw [ht1]; ring
    apply Units.ext
    simp only [γ, α, β, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
    have h1 : (-(e₂ (g * h) : F) * (e₀ (g * h) : F)⁻¹) * ((e₀ (g * h) : F) * (c₀ g : F) *
        (d₁ h : F)) =
        (-(c₁ g : F) * (c₀ g : F)⁻¹ * (-(d₂ h : F) * (d₁ h : F)⁻¹)) *
          ((e₀ (g * h) : F) * (c₀ g : F) * (d₁ h : F)) := by
      have hc₀ : (c₀ g : F) ≠ 0 := (c₀ g).ne_zero
      have hd₁ : (d₁ h : F) ≠ 0 := (d₁ h).ne_zero
      have he₀ : (e₀ (g * h) : F) ≠ 0 := (e₀ (g * h)).ne_zero
      calc (-(e₂ (g * h) : F) * (e₀ (g * h) : F)⁻¹) *
            ((e₀ (g * h) : F) * (c₀ g : F) * (d₁ h : F))
        _ = -((e₂ (g * h) : F) * (c₀ g : F) * (d₁ h : F)) *
            ((e₀ (g * h) : F)⁻¹ * (e₀ (g * h) : F)) := by ring
        _ = -((e₂ (g * h) : F) * (c₀ g : F) * (d₁ h : F)) * 1 := by rw [inv_mul_cancel₀ he₀]
        _ = (e₀ (g * h) : F) * (c₁ g : F) * (d₂ h : F) := by rw [hrel, neg_neg, mul_one]
        _ = (e₀ (g * h) : F) * (c₁ g : F) * (d₂ h : F) *
            ((c₀ g : F)⁻¹ * (c₀ g : F)) * ((d₁ h : F)⁻¹ * (d₁ h : F)) := by
            rw [inv_mul_cancel₀ hc₀, inv_mul_cancel₀ hd₁, mul_one, mul_one]
        _ = (-(c₁ g : F) * (c₀ g : F)⁻¹ * (-(d₂ h : F) * (d₁ h : F)⁻¹)) *
            ((e₀ (g * h) : F) * (c₀ g : F) * (d₁ h : F)) := by ring
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (e₀ (g * h)).ne_zero (c₀ g).ne_zero)
      (d₁ h).ne_zero) h1
  let φ : G →* Fˣ :=
    { toFun := fun g ↦ (γ 1)⁻¹ * γ g
      map_one' := inv_mul_cancel (γ 1)
      map_mul' := fun g h ↦ by
        have hgh := hmul_eq g h
        have hg := hmul_eq g 1
        have hh := hmul_eq 1 h
        have h1 := hmul_eq 1 1
        rw [mul_one] at hg
        rw [one_mul] at hh h1
        rw [hgh, ← mul_assoc ((γ 1)⁻¹ * γ g), hg, hh, h1]
        group }
  refine ⟨φ, fun g h hgh ↦ ?_⟩
  have hγ : γ g = γ h := by
    have := congrArg (fun x ↦ γ 1 * x) hgh
    simpa [φ] using this
  have hratio : (e₂ g : F) * (e₀ g : F)⁻¹ = (e₂ h : F) * (e₀ h : F)⁻¹ := by
    have h' := congrArg (fun u : Fˣ ↦ -(u : F)) hγ
    simpa [γ] using h'
  have hscale : v (dowlingLink r G v₀ v₂ h02 g) =
      ((e₀ g : F) * (e₀ h : F)⁻¹) • v (dowlingLink r G v₀ v₂ h02 h) := by
    rw [he g, he h, smul_add, smul_smul, smul_smul]
    congr 1
    · rw [mul_assoc, inv_mul_cancel₀ (e₀ h).ne_zero, mul_one]
    · have hmul : ((e₀ g : F) * (e₀ h : F)⁻¹) * (e₂ h : F) = (e₂ g : F) := by
        calc ((e₀ g : F) * (e₀ h : F)⁻¹) * (e₂ h : F)
          _ = (e₀ g : F) * ((e₂ h : F) * (e₀ h : F)⁻¹) := by ring
          _ = (e₀ g : F) * ((e₂ g : F) * (e₀ g : F)⁻¹) := by rw [← hratio]
          _ = (e₂ g : F) * ((e₀ g : F) * (e₀ g : F)⁻¹) := by ring
          _ = (e₂ g : F) := by rw [mul_inv_cancel₀ (e₀ g).ne_zero, mul_one]
      rw [hmul]
  by_contra hne
  have hlink_ne : dowlingLink r G v₀ v₂ h02 g ≠ dowlingLink r G v₀ v₂ h02 h := fun heq ↦
    hne (dowlingLink_inj.mp heq).2.2
  have hind : (dowlingGeometry r G).Indep
      {dowlingLink r G v₀ v₂ h02 g, dowlingLink r G v₀ v₂ h02 h} :=
    @Matroid.pair_indep _ _ (dowlingGeometry_simple r G) _ _ (mem_univ _) (mem_univ _)
  rw [hv, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (by simp),
    linearIndepOn_insert (mem_singleton_iff.not.mpr hlink_ne), Set.image_singleton,
    Submodule.mem_span_singleton] at hind
  exact hind.2 ⟨(e₀ g : F) * (e₀ h : F)⁻¹, hscale.symm⟩

/-- **Rank-`1` Sharpness Counterexample**: `dowlingGeometry 1 (Multiplicative (ZMod 2))` is
representable over `ZMod 2`, even though `Multiplicative (ZMod 2)` does not embed into
`(ZMod 2)ˣ`. -/
theorem dowlingGeometry_rank_one_counterexample :
    (dowlingGeometry 1 (Multiplicative (ZMod 2))).IsRepresentableOver (ZMod 2) ∧
      ¬ ∃ φ : Multiplicative (ZMod 2) →* (ZMod 2)ˣ, Function.Injective φ := by
  refine ⟨?_, ?_⟩
  · rw [dowlingGeometry_rank_one_eq_freeOn]
    exact isRepresentableOver_freeOn (ZMod 2) Set.univ
  · rintro ⟨φ, hφ_inj⟩
    have h01 : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
    exact h01 (hφ_inj (Subsingleton.elim _ _))

private def rankTwoZModFiveVec : DowlingEdge 2 (Multiplicative (ZMod 3)) → Fin 2 → ZMod 5
  | .loop ⟨0, _⟩, 0 => 1
  | .loop ⟨0, _⟩, 1 => 0
  | .loop ⟨1, _⟩, 0 => 0
  | .loop ⟨1, _⟩, 1 => 1
  | .link _ _ _ _, 0 => 1
  | .link _ _ _ g, 1 => (g.toAdd.val : ZMod 5) + 1

private lemma rankTwoZModFiveVec_det_ne_zero :
    ∀ e₁ e₂ : DowlingEdge 2 (Multiplicative (ZMod 3)), e₁ ≠ e₂ →
      rankTwoZModFiveVec e₁ 0 * rankTwoZModFiveVec e₂ 1 -
        rankTwoZModFiveVec e₁ 1 * rankTwoZModFiveVec e₂ 0 ≠ 0 := by
  intro e₁ e₂ hne
  rcases e₁ with u₁ | ⟨u₁, v₁, huv₁, g₁⟩ <;> rcases e₂ with u₂ | ⟨u₂, v₂, huv₂, g₂⟩
  · fin_cases u₁ <;> fin_cases u₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  · fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
      first
      | exact absurd huv₂ (by decide)
      | (fin_cases g₂ <;> dsimp <;>
          simp only [rankTwoZModFiveVec] <;> decide)
  · fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;>
      first
      | exact absurd huv₁ (by decide)
      | (fin_cases g₁ <;> dsimp <;>
          simp only [rankTwoZModFiveVec] <;> decide)
  · fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
      first
      | exact absurd huv₁ (by decide)
      | exact absurd huv₂ (by decide)
      | (fin_cases g₁ <;> fin_cases g₂ <;>
          first
          | exact absurd rfl hne
          | (dsimp; simp only [rankTwoZModFiveVec]; decide))

private lemma rankTwoZModFiveVec_ne_zero (e : DowlingEdge 2 (Multiplicative (ZMod 3))) :
    rankTwoZModFiveVec e ≠ 0 := by
  intro h0
  rcases e with u | ⟨u, v, huv, g⟩
  · fin_cases u
    · exact absurd (congrFun h0 0) (by decide)
    · exact absurd (congrFun h0 1) (by decide)
  · have h := congrFun h0 0
    simp only [rankTwoZModFiveVec, Pi.zero_apply] at h
    exact absurd h (by decide)

/-- **Rank-`2` Sharpness Counterexample**: `dowlingGeometry 2 (Multiplicative (ZMod 3))` is
representable over `ZMod 5`, even though `Multiplicative (ZMod 3)` does not embed into
`(ZMod 5)ˣ`. -/
theorem dowlingGeometry_rank_two_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (dowlingGeometry 2 (Multiplicative (ZMod 3))).IsRepresentableOver (ZMod 5) ∧
      ¬ ∃ φ : Multiplicative (ZMod 3) →* (ZMod 5)ˣ, Function.Injective φ := by
  intro _
  refine ⟨?_, ?_⟩
  · let v : (dowlingSerreGraph 2 (Multiplicative (ZMod 3))).Edge → Fin 2 → ZMod 5 :=
      fun q ↦ rankTwoZModFiveVec (dowlingEdgeEquiv 2 (Multiplicative (ZMod 3)) q)
    rw [dowlingGeometry_rank_two_eq_unifOn]
    refine IsRepresentableOver.of_vectorMatroid (K := ZMod 5) (v := v)
      (ext_indep rfl fun I _ ↦ ?_)
    rw [unifOn_ground, unifOn_indep_iff, and_iff_right (subset_univ I),
      vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
    constructor
    · intro hle
      rcases le_or_gt I.encard 1 with h1 | h2
      · rcases encard_le_one_iff_eq.mp h1 with rfl | ⟨q, rfl⟩
        · exact linearIndependent_empty_type
        · exact LinearIndepOn.singleton (rankTwoZModFiveVec_ne_zero _)
      · obtain ⟨q₁, q₂, hne, rfl⟩ :=
          encard_eq_two.mp (le_antisymm hle (Order.add_one_le_of_lt h2))
        change LinearIndepOn (ZMod 5) v {q₁, q₂}
        rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hne)]
        refine ⟨LinearIndepOn.singleton (rankTwoZModFiveVec_ne_zero _), ?_⟩
        rw [Set.image_singleton, Submodule.mem_span_singleton]
        rintro ⟨c, hc⟩
        have h0 : c * v q₂ 0 = v q₁ 0 := congrFun hc 0
        have h1 : c * v q₂ 1 = v q₁ 1 := congrFun hc 1
        have hdet : v q₂ 0 * v q₁ 1 - v q₂ 1 * v q₁ 0 = 0 := by
          rw [← h0, ← h1]; ring
        have hne' : dowlingEdgeEquiv 2 (Multiplicative (ZMod 3)) q₂ ≠
            dowlingEdgeEquiv 2 (Multiplicative (ZMod 3)) q₁ :=
          fun heq ↦ hne ((dowlingEdgeEquiv 2 (Multiplicative (ZMod 3))).injective heq).symm
        exact rankTwoZModFiveVec_det_ne_zero _ _ hne' hdet
    · intro hli
      let _ : Fintype I := Set.Finite.fintype (Set.toFinite I)
      have hli' : LinearIndependent (ZMod 5) (fun x : I ↦ v x.val) := hli
      have hcard : Fintype.card I ≤ 2 := by
        simpa [Module.finrank_fin_fun] using hli'.fintype_card_le_finrank
      rw [← (Set.toFinite I).cast_ncard_eq, ncard_eq_toFinset_card' I, toFinset_card]
      exact Nat.cast_le.mpr hcard
  · rintro ⟨φ, hφ_inj⟩
    have hdvd : Fintype.card (Multiplicative (ZMod 3)) ∣ Fintype.card (ZMod 5)ˣ := by
      have hcard : Fintype.card (Multiplicative (ZMod 3)) = Nat.card φ.range := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
          ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩)
      rw [hcard, ← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card φ.range
    have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
    have h5 : Fintype.card (ZMod 5)ˣ = 4 := by decide
    rw [h3, h5] at hdvd
    omega

end Representability

/-! ### 2. Kinser Inequalities, Cyclic Representability, and Open Conjecture -/

section DowlingKinser

/-- Every Dowling geometry `dowlingGeometry r G` whose group `G` embeds into `Fˣ` for some
field `F` belongs to `\mathcal{K}_\infty`. -/
theorem dowlingGeometry_isInKinserClassInf_of_exists_inj_hom (r : ℕ) {G : Type u} [Group G]
    [Finite G] (F : Type v) [Field F] (hφ : ∃ φ : G →* Fˣ, Function.Injective φ) :
    (dowlingGeometry r G).IsInKinserClassInf :=
  (dowlingGeometry_isRepresentableOver_of_hom r F hφ).isInKinserClassInf

/-- Every Dowling geometry over a finite cyclic group `G` is linearly representable over `ℂ`. -/
theorem dowlingGeometry_isRepresentableOver_complex_of_isCyclic (r : ℕ) {G : Type u} [Group G]
    [Finite G] [_root_.IsCyclic G] :
    (dowlingGeometry r G).IsRepresentableOver ℂ := by
  apply dowlingGeometry_isRepresentableOver_of_hom
  obtain ⟨g, hg⟩ := _root_.IsCyclic.exists_generator (α := G)
  let n := orderOf g
  have hn_pos : 0 < n := orderOf_pos g
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  let u : ℂˣ := Units.mk0 ζ (Complex.exp_ne_zero _)
  have hu_order : orderOf u = n := by
    have hval : (u : ℂ) = ζ := rfl
    rw [← orderOf_units, hval]
    exact hζ.eq_orderOf.symm
  let powOf : G → ℤ := fun x ↦ Classical.choose (hg x)
  have hpowOf : ∀ x : G, g ^ powOf x = x := fun x ↦ Classical.choose_spec (hg x)
  have hzpow_inj : ∀ k m : ℤ, g ^ k = g ^ m → u ^ k = u ^ m := fun k m hkm ↦ by
    rw [zpow_eq_zpow_iff_modEq] at hkm ⊢
    rwa [hu_order]
  let φ : G →* ℂˣ :=
    { toFun := fun x ↦ u ^ powOf x
      map_one' := by
        have h1 : g ^ powOf (1 : G) = g ^ (0 : ℤ) := by rw [hpowOf, zpow_zero]
        rw [hzpow_inj _ _ h1, zpow_zero]
      map_mul' := fun x y ↦ by
        have hm : g ^ powOf (x * y) = g ^ (powOf x + powOf y) := by
          rw [hpowOf, zpow_add, hpowOf, hpowOf]
        rw [hzpow_inj _ _ hm, zpow_add] }
  refine ⟨φ, fun x y hxy ↦ ?_⟩
  have hxy' : u ^ powOf x = u ^ powOf y := hxy
  rw [zpow_eq_zpow_iff_modEq, hu_order] at hxy'
  rw [← hpowOf x, ← hpowOf y, zpow_eq_zpow_iff_modEq]
  exact hxy'

/-- Every Dowling geometry over a finite cyclic group `G` satisfies every Kinser inequality
(`\mathcal{K}_\infty`). -/
theorem dowlingGeometry_isInKinserClassInf_of_isCyclic (r : ℕ) {G : Type u} [Group G] [Finite G]
    [_root_.IsCyclic G] :
    (dowlingGeometry r G).IsInKinserClassInf :=
  (dowlingGeometry_isRepresentableOver_complex_of_isCyclic r).isInKinserClassInf

/-- For every rank `r ≥ 3` and every field `F`, the Dowling geometry over the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)` is not linearly representable over `F`. -/
theorem dowlingGeometry_zmodTwoProd_not_isRepresentableOver {r : ℕ} (hr : 3 ≤ r) (F : Type v)
    [Field F] :
    ¬ (dowlingGeometry r (Multiplicative (ZMod 2 × ZMod 2))).IsRepresentableOver F := by
  rw [dowlingGeometry_isRepresentableOver_iff hr]
  rintro ⟨φ, hφ⟩
  let a : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let b : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have ha2 : a * a = 1 := by decide
  have hb2 : b * b = 1 := by decide
  have h1a : (1 : Multiplicative (ZMod 2 × ZMod 2)) ≠ a := by decide
  have h1b : (1 : Multiplicative (ZMod 2 × ZMod 2)) ≠ b := by decide
  have hab : a ≠ b := by decide
  have hsq : ∀ x : Fˣ, x * x = 1 → x = 1 ∨ x = -1 := fun x hx ↦ by
    have hval : (x : F) * (x : F) = 1 := by rw [← Units.val_mul, hx, Units.val_one]
    rcases mul_self_eq_one_iff.mp hval with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  have hφa : φ a = -1 := (hsq (φ a) (by rw [← map_mul, ha2, map_one])).resolve_left
    (fun h ↦ h1a (hφ (by rw [map_one, h])))
  have hφb : φ b = -1 := (hsq (φ b) (by rw [← map_mul, hb2, map_one])).resolve_left
    (fun h ↦ h1b (hφ (by rw [map_one, h])))
  exact hab (hφ (hφa.trans hφb.symm))

/-- A group isomorphism `G ≃* H` induces a matroid isomorphism
`dowlingGeometry r G ≃ dowlingGeometry r H`. -/
noncomputable def dowlingGeometryIsoOfMulEquiv {r : ℕ} {G : Type u} {H : Type v}
    [Group G] [Finite G] [Group H] [Finite H] (e : G ≃* H) :
    (dowlingGeometry r G).Iso (dowlingGeometry r H) := by
  let mapEdge : DowlingEdge r G → DowlingEdge r H
    | .loop u => .loop u
    | .link u v huv g => .link u v huv (e g)
  let invEdge : DowlingEdge r H → DowlingEdge r G
    | .loop u => .loop u
    | .link u v huv h => .link u v huv (e.symm h)
  let eqvE : DowlingEdge r G ≃ DowlingEdge r H :=
    { toFun := mapEdge
      invFun := invEdge
      left_inv := fun x ↦ by cases x <;> simp [mapEdge, invEdge]
      right_inv := fun y ↦ by cases y <;> simp [mapEdge, invEdge] }
  let eqvEdge : (dowlingSerreGraph r G).Edge ≃ (dowlingSerreGraph r H).Edge :=
    (dowlingEdgeEquiv r G).trans (eqvE.trans (dowlingEdgeEquiv r H).symm)
  let isoΓ : (dowlingSerreGraph r G).Iso (dowlingSerreGraph r H) :=
    { equivV := Equiv.refl (Fin r)
      equivE := Equiv.prodCongr eqvE (Equiv.refl Bool)
      map_src := fun ⟨x, b⟩ ↦ by cases x <;> cases b <;> rfl
      map_rev := fun ⟨x, b⟩ ↦ by cases x <;> cases b <;> rfl }
  refine Matroid.Iso.ofEquiv (f := eqvEdge) (ext_indep (by simp) fun J _ ↦ ?_)
  let I := eqvEdge.symm '' J
  have hIeq : eqvEdge '' I = J := Equiv.image_symm_image eqvEdge J
  rw [mapEquiv_indep_iff, ← hIeq, Equiv.symm_image_image, dowlingGeometry_def,
    dowlingGeometry_def, SerreGraph.frameMatroid_indep_iff, SerreGraph.frameMatroid_indep_iff,
    SerreGraph.isFrameIndep_iff, SerreGraph.isFrameIndep_iff,
    and_iff_right (toFinite I), and_iff_right (toFinite (eqvEdge '' I))]
  let Γ₁ := dowlingSerreGraph r G
  let Γ₂ := dowlingSerreGraph r H
  have hsrc_tgt_map : ∀ d : Γ₁.E,
      Γ₂.src (isoΓ.equivE d) = Γ₁.src d ∧ Γ₂.tgt (isoΓ.equivE d) = Γ₁.tgt d := fun d ↦
    ⟨isoΓ.map_src d, isoΓ.map_tgt d⟩
  have hEdge_map : ∀ q : Γ₁.Edge, ∀ d : Γ₁.E,
      Γ₁.edge d = q ↔ Γ₂.edge (isoΓ.equivE d) = eqvEdge q := fun q d ↦ by
    induction q using dowlingEdge_ind with
    | hloop u =>
      rcases d with ⟨x, b⟩
      cases x with
      | loop u' =>
        have h1 : eqvEdge (dowlingLoop r G u) = dowlingLoop r H u := by
          simp [eqvEdge, eqvE, mapEdge]
        have h2 : Γ₁.edge (DowlingEdge.loop u', b) = dowlingLoop r G u' :=
          dowlingSerreGraph_edge_loop r G u' b
        have h3 : Γ₂.edge (isoΓ.equivE (DowlingEdge.loop u', b)) = dowlingLoop r H u' :=
          dowlingSerreGraph_edge_loop r H u' b
        rw [h1, h2, h3, dowlingLoop_inj, dowlingLoop_inj]
      | link u' v' huv' g' =>
        have h1 : Γ₁.edge (DowlingEdge.link u' v' huv' g', b) =
            dowlingLink r G u' v' huv' g' :=
          dowlingSerreGraph_edge_link r G u' v' huv' g' b
        have h2 : eqvEdge (dowlingLoop r G u) = dowlingLoop r H u := by
          simp [eqvEdge, eqvE, mapEdge]
        have h3 : Γ₂.edge (isoΓ.equivE (DowlingEdge.link u' v' huv' g', b)) =
            dowlingLink r H u' v' huv' (e g') :=
          dowlingSerreGraph_edge_link r H u' v' huv' (e g') b
        rw [h1, h2, h3]
        exact iff_of_false (dowlingLink_ne_dowlingLoop _ _ _ _ _)
          (dowlingLink_ne_dowlingLoop _ _ _ _ _)
    | hlink u v huv g =>
      rcases d with ⟨x, b⟩
      cases x with
      | loop u' =>
        have h1 : Γ₁.edge (DowlingEdge.loop u', b) = dowlingLoop r G u' :=
          dowlingSerreGraph_edge_loop r G u' b
        have h2 : eqvEdge (dowlingLink r G u v huv g) = dowlingLink r H u v huv (e g) := by
          simp [eqvEdge, eqvE, mapEdge]
        have h3 : Γ₂.edge (isoΓ.equivE (DowlingEdge.loop u', b)) = dowlingLoop r H u' :=
          dowlingSerreGraph_edge_loop r H u' b
        rw [h1, h2, h3]
        exact iff_of_false (dowlingLoop_ne_dowlingLink _ _ _ _ _)
          (dowlingLoop_ne_dowlingLink _ _ _ _ _)
      | link u' v' huv' g' =>
        have h1 : Γ₁.edge (DowlingEdge.link u' v' huv' g', b) =
            dowlingLink r G u' v' huv' g' :=
          dowlingSerreGraph_edge_link r G u' v' huv' g' b
        have h2 : eqvEdge (dowlingLink r G u v huv g) = dowlingLink r H u v huv (e g) := by
          simp [eqvEdge, eqvE, mapEdge]
        have h3 : Γ₂.edge (isoΓ.equivE (DowlingEdge.link u' v' huv' g', b)) =
            dowlingLink r H u' v' huv' (e g') :=
          dowlingSerreGraph_edge_link r H u' v' huv' (e g') b
        rw [h1, h2, h3, dowlingLink_inj, dowlingLink_inj, e.injective.eq_iff]
  have hpre : ∀ S : Set Γ₁.Edge, Γ₂.edgePreimageDarts (eqvEdge '' S) =
      isoΓ.equivE '' Γ₁.edgePreimageDarts S := fun S ↦ by
    ext d₂
    obtain ⟨d₁, rfl⟩ := isoΓ.equivE.surjective d₂
    simp only [SerreGraph.mem_edgePreimageDarts_iff, Set.mem_image]
    constructor
    · rintro ⟨q, hqS, hqd⟩
      exact ⟨d₁, (hEdge_map q d₁).mpr hqd.symm ▸ hqS, rfl⟩
    · rintro ⟨d₁', hd₁', hEq⟩
      have hd₁_eq := isoΓ.equivE.injective hEq
      rw [hd₁_eq] at hd₁'
      exact ⟨Γ₁.edge d₁, hd₁', ((hEdge_map (Γ₁.edge d₁) d₁).mp rfl).symm⟩
  have hspan : ∀ S : Set Γ₁.Edge,
      Γ₂.toGraph.edgeVertexSpan (eqvEdge '' S) = Γ₁.toGraph.edgeVertexSpan S := fun S ↦ by
    ext v
    rw [Γ₂.toGraph_edgeVertexSpan_eq, Γ₁.toGraph_edgeVertexSpan_eq, hpre S]
    simp only [mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨d, hdS, rfl⟩, hst⟩
      exact ⟨d, hdS, by rwa [← (hsrc_tgt_map d).1, ← (hsrc_tgt_map d).2]⟩
    · rintro ⟨d, hdS, hst⟩
      exact ⟨isoΓ.equivE d, ⟨d, hdS, rfl⟩, by
        rwa [(hsrc_tgt_map d).1, (hsrc_tgt_map d).2]⟩
  let eProd : G × Multiplicative (ZMod 2) ≃* H × Multiplicative (ZMod 2) :=
    MulEquiv.prodCongr e (MulEquiv.refl _)
  have hgain_map : ∀ d : Γ₁.E, dowlingGain r H (isoΓ.equivE d) = eProd (dowlingGain r G d) := by
    intro ⟨x, b⟩
    change dowlingGain r H (mapEdge x, b) =
      (e (dowlingGain r G (x, b)).1, (dowlingGain r G (x, b)).2)
    cases x <;> cases b <;> simp [mapEdge]
  have hgain_symm : ∀ d : Γ₂.E,
      dowlingGain r G (isoΓ.symm.equivE d) = eProd.symm (dowlingGain r H d) := fun d ↦ by
    have h := hgain_map (isoΓ.equivE.symm d)
    rw [Equiv.apply_symm_apply] at h
    rw [h, MulEquiv.symm_apply_apply]
    rfl
  have hbal_iff : ∀ S : Set Γ₁.Edge,
      Γ₁.IsBalancedOn (dowlingGain r G) (Γ₁.edgePreimageDarts S) ↔
        Γ₂.IsBalancedOn (dowlingGain r H) (Γ₂.edgePreimageDarts (eqvEdge '' S)) := fun S ↦ by
    rw [hpre S]
    refine ⟨fun hb u c hc ↦ ?_, fun hb u c hc ↦ ?_⟩
    · let c' := isoΓ.symm.toHom.toPrefunctor.mapPath c
      have hc' : ∀ d ∈ SerreGraph.Path.darts Γ₁ c', d ∈ Γ₁.edgePreimageDarts S := by
        intro d hd
        rw [SerreGraph.Hom.darts_mapPath, List.mem_map] at hd
        obtain ⟨d₂, hd₂, rfl⟩ := hd
        obtain ⟨d₁, hd₁, hd_eq⟩ := hc d₂ hd₂
        have h_eq : isoΓ.symm.toHom.mapE d₂ = d₁ := by
          rw [SerreGraph.Iso.toHom_mapE, isoΓ.symm_equivE, ← hd_eq, Equiv.symm_apply_apply]
        rwa [h_eq]
      have h1 : Γ₁.pathGain (dowlingGain r G) c' =
          eProd.symm (Γ₂.pathGain (dowlingGain r H) c) := by
        dsimp only [c']
        change Γ₁.pathGain (dowlingGain r G) (isoΓ.symm.toHom.toPrefunctor.mapPath c) =
          eProd.symm.toMonoidHom (Γ₂.pathGain (dowlingGain r H) c)
        have hfn : dowlingGain r G ∘ isoΓ.symm.toHom.mapE =
            eProd.symm.toMonoidHom ∘ dowlingGain r H := funext hgain_symm
        rw [SerreGraph.Hom.pathGain_mapPath, SerreGraph.map_pathGain, hfn]
      have h0 := hb _ c' hc'
      rw [h1] at h0
      exact eProd.symm.injective (h0.trans (map_one eProd.symm).symm)
    · let c' := isoΓ.toHom.toPrefunctor.mapPath c
      have hc' : ∀ d ∈ SerreGraph.Path.darts Γ₂ c',
          d ∈ isoΓ.equivE '' Γ₁.edgePreimageDarts S := by
        intro d hd
        rw [SerreGraph.Hom.darts_mapPath, List.mem_map] at hd
        obtain ⟨d₁, hd₁, rfl⟩ := hd
        exact ⟨d₁, hc d₁ hd₁, rfl⟩
      have h1 : Γ₂.pathGain (dowlingGain r H) c' =
          eProd (Γ₁.pathGain (dowlingGain r G) c) := by
        dsimp only [c']
        change Γ₂.pathGain (dowlingGain r H) (isoΓ.toHom.toPrefunctor.mapPath c) =
          eProd.toMonoidHom (Γ₁.pathGain (dowlingGain r G) c)
        have hfn : dowlingGain r H ∘ isoΓ.toHom.mapE =
            eProd.toMonoidHom ∘ dowlingGain r G := funext hgain_map
        rw [SerreGraph.Hom.pathGain_mapPath, SerreGraph.map_pathGain, hfn]
      have h0 := hb _ c' hc'
      rw [h1] at h0
      exact eProd.injective (h0.trans (map_one eProd).symm)
  have hcond : ∀ S : Set Γ₁.Edge, S ⊆ I → S.Nonempty →
      ((S.ncard ≤ (Γ₁.toGraph.edgeVertexSpan S).ncard ∧
        (Γ₁.IsBalancedOn (dowlingGain r G) (Γ₁.edgePreimageDarts S) →
          S.ncard + 1 ≤ (Γ₁.toGraph.edgeVertexSpan S).ncard)) ↔
      ((eqvEdge '' S).ncard ≤ (Γ₂.toGraph.edgeVertexSpan (eqvEdge '' S)).ncard ∧
        (Γ₂.IsBalancedOn (dowlingGain r H) (Γ₂.edgePreimageDarts (eqvEdge '' S)) →
          (eqvEdge '' S).ncard + 1 ≤ (Γ₂.toGraph.edgeVertexSpan (eqvEdge '' S)).ncard))) := by
    intro S _ _
    rw [Set.ncard_image_of_injective S eqvEdge.injective, hspan S, hbal_iff S]
    exact Iff.rfl
  constructor
  · intro h T hT hTne
    have hSub : eqvEdge.symm '' T ⊆ I :=
      (Set.image_mono hT).trans_eq (Equiv.symm_image_image eqvEdge I)
    have hEqT : eqvEdge '' (eqvEdge.symm '' T) = T := Equiv.image_symm_image eqvEdge T
    have hNe : (eqvEdge.symm '' T).Nonempty := hTne.image _
    rw [← hEqT]
    exact (hcond (eqvEdge.symm '' T) hSub hNe).mp (h (eqvEdge.symm '' T) hSub hNe)
  · intro h S hS hSne
    exact (hcond S hS hSne).mpr (h (eqvEdge '' S) (Set.image_mono hS) (hSne.image _))

/-- **Dowling–Kinser Conjecture** (open problem; see Cameron, Chapter 8): for every rank `r : ℕ`
and finite abelian group `G`, the Dowling geometry `dowlingGeometry r G` satisfies every Kinser
inequality (`IsInKinserClassInf`). Known unconditionally when `G` is cyclic, and open when `G` is
finite and non-cyclic. -/
def DowlingKinserConjecture : Prop :=
  ∀ (r : ℕ) (G : Type) [CommGroup G] [Finite G], (dowlingGeometry r G).IsInKinserClassInf

/-- Definitional characterization of `Matroid.DowlingKinserConjecture`. -/
@[simp]
theorem dowlingKinserConjecture_def :
    DowlingKinserConjecture ↔
      ∀ (r : ℕ) (G : Type) [CommGroup G] [Finite G], (dowlingGeometry r G).IsInKinserClassInf :=
  Iff.rfl

/-- Lift `Matroid.DowlingKinserConjecture` from `Type` to an arbitrary universe `Type u`. -/
theorem DowlingKinserConjecture.for_group (h : DowlingKinserConjecture) (r : ℕ) (G : Type u)
    [CommGroup G] [Finite G] :
    (dowlingGeometry r G).IsInKinserClassInf := by
  let _ : Small.{0} G := small_map (Finite.equivFin G)
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  have _ : Finite (Shrink.{0} G) := Finite.of_equiv G (equivShrink G)
  exact (dowlingGeometryIsoOfMulEquiv e.symm).isInKinserClassInf_iff.mpr
    (h r (Shrink.{0} G))

end DowlingKinser

end Matroid
