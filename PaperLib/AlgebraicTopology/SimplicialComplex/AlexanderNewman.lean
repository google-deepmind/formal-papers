/-
Copyright (c) 2026 The Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgeContraction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Equivalence
import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopalSlicing
import PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarComm
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Relabel
import TauCeti.Topology.PL.Simplicial
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.LinearAlgebra.StdBasis

/-!
# The Alexander--Newman Edge-Move Theorem

This file proves the Alexander--Newman edge-move theorem directly under standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`): two finite simplicial precomplexes with
piecewise-linearly homeomorphic geometric realizations can be transformed into one another (after
injective vertex relabeling into a common ambient vertex type of universe `max u v`) by a finite
sequence of elementary edge subdivisions (`IsEdgeSubdMove`) and valid edge contractions
(`IsContractibleEdgeMove`).

## Main results

* `PaperLib.exists_edgeMoveReachable_of_stellarEquivalent`: over an infinite ambient vertex type,
  intrinsic stellar equivalence of two finite complexes implies edge-move reachability up to an
  ambient vertex relabeling of the target.
* `PaperLib.exists_stellarEquivalent_of_plHomeomorphic`: any two finite simplicial precomplexes
  with piecewise-linearly homeomorphic weak polyhedra are intrinsically stellar equivalent after
  injective vertex relabeling into a common infinite ambient vertex type.
* `PaperLib.exists_edgeMoveReachable_of_plHomeomorphic`: the full Alexander--Newman edge-move
  theorem for arbitrary finite simplicial precomplexes with piecewise-linearly homeomorphic weak
  polyhedra.

## References

* J. W. Alexander, *The combinatorial theory of complexes*, Annals of Mathematics **31** (1930),
  292--320, Corollary 10:2d.
* M. H. A. Newman, *On the foundations of combinatory Analysis Situs. I, II*, Proc. Royal Acad.
  Amsterdam **29** (1926), 611--641; and *A theorem in combinatory topology*, J. London Math.
  Soc. **6** (1931), 186--192.
* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geometry & Topology
  Monographs **2** (1999), 299--320.
* Karim Adiprasito, Zuzana Patáková, *A higher-dimensional version of Fáry's theorem*,
  arXiv:2404.12265 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Finset PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti
open PaperLib.PreAbstractSimplicialComplex

namespace PaperLib

universe u v w

/-! ### 1. From intrinsic stellar equivalence to edge moves -/

section StellarToEdgeMoves

private lemma edgeMoveReachable_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A B : PreAbstractSimplicialComplex α} (h : EdgeMoveReachable A B)
    (f : α → β) (hf : Function.Injective f) :
    EdgeMoveReachable (A.map f) (B.map f) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.map f hf)

private lemma exists_perm_edgeMoveReachable_of_eqvGen {ω : Type*} [DecidableEq ω]
    {A B : PreAbstractSimplicialComplex ω}
    (h : Relation.EqvGen IsEdgeOrVertexStellarMove A B) :
    (∃ π : Equiv.Perm ω, EdgeMoveReachable A (B.map π)) ∧
    (∃ π : Equiv.Perm ω, EdgeMoveReachable B (A.map π)) := by
  induction h with
  | rel A B hM =>
    obtain ⟨σ, x, hσ, hcard, hx, rfl⟩ := isEdgeOrVertexStellarMove_iff.mp hM
    have hpos : 0 < σ.card := Finset.card_pos.mpr (A.isRelLowerSet_faces hσ).1
    have hcases : σ.card = 1 ∨ σ.card = 2 := by omega
    rcases hcases with hc1 | hc2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      have hswap := stellarSubdivision_singleton_eq_map_swap hσ hx
      refine ⟨⟨Equiv.swap a x, ?_⟩, ⟨Equiv.swap a x, ?_⟩⟩
      · rw [hswap, PreAbstractSimplicialComplex.map_map]
        have hcomp : (Equiv.swap a x : ω → ω) ∘ (Equiv.swap a x : ω → ω) = id := by
          funext y; simp
        rw [hcomp, PreAbstractSimplicialComplex.map_id]
        exact .refl
      · rw [hswap]
        exact .refl
    · obtain ⟨u, y, huy, rfl⟩ := Finset.card_eq_two.mp hc2
      have hfwd : IsEdgeSubdMove A (stellarSubdivision A {u, y} x) :=
        ⟨u, y, x, huy, hσ, hx, rfl⟩
      have hbwd : IsContractibleEdgeMove (stellarSubdivision A {u, y} x) A :=
        (edgeContract_stellarSubdivision_edge huy hσ hx).2
      refine ⟨⟨Equiv.refl ω, ?_⟩, ⟨Equiv.refl ω, ?_⟩⟩
      · change EdgeMoveReachable A ((stellarSubdivision A {u, y} x).map id)
        rw [PreAbstractSimplicialComplex.map_id]
        exact Relation.ReflTransGen.single (Or.inl hfwd)
      · change EdgeMoveReachable (stellarSubdivision A {u, y} x) (A.map id)
        rw [PreAbstractSimplicialComplex.map_id]
        exact Relation.ReflTransGen.single (Or.inr hbwd)
  | refl A =>
    refine ⟨⟨Equiv.refl ω, ?_⟩, ⟨Equiv.refl ω, ?_⟩⟩ <;>
    · change EdgeMoveReachable A (A.map id)
      rw [PreAbstractSimplicialComplex.map_id]
      exact .refl
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans A B C _ _ ih₁ ih₂ =>
    obtain ⟨π₁, h₁⟩ := ih₁.1
    obtain ⟨π₂, h₂⟩ := ih₂.1
    obtain ⟨ρ₁, hr₁⟩ := ih₂.2
    obtain ⟨ρ₂, hr₂⟩ := ih₁.2
    refine ⟨⟨π₂.trans π₁, ?_⟩, ⟨ρ₂.trans ρ₁, ?_⟩⟩
    · have h₂' := edgeMoveReachable_map h₂ π₁ π₁.injective
      rw [PreAbstractSimplicialComplex.map_map] at h₂'
      exact h₁.trans h₂'
    · have hr₂' := edgeMoveReachable_map hr₂ ρ₁ ρ₁.injective
      rw [PreAbstractSimplicialComplex.map_map] at hr₂'
      exact hr₁.trans hr₂'

/-- Over an infinite ambient vertex type `ω`, intrinsic stellar equivalence between two finite
simplicial precomplexes `K.map f` and `L.map g` implies that `K.map f` can be transformed into
`L.map g'` for some injective relabeling `g' : κ ↪ ω` by a finite sequence of elementary edge
subdivisions and valid edge contractions. -/
theorem exists_edgeMoveReachable_of_stellarEquivalent
    {ι : Type u} {κ : Type v} {ω : Type w} [DecidableEq ω] [Infinite ω]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (hKfin : K.faces.Finite) (f : ι ↪ ω) (g : κ ↪ ω)
    (hse : StellarEquivalent (K.map f) (L.map g)) :
    ∃ g' : κ ↪ ω, EdgeMoveReachable (K.map f) (L.map g') := by
  have hfin : (K.map f).faces.Finite := hKfin.image _
  have hEqv := (stellarEquivalent_card_le_two hfin).mp hse
  obtain ⟨π, hreach⟩ := (exists_perm_edgeMoveReachable_of_eqvGen hEqv).1
  refine ⟨g.trans π.toEmbedding, ?_⟩
  rw [PreAbstractSimplicialComplex.map_map] at hreach
  exact hreach

end StellarToEdgeMoves

/-! ### 2. Finite-support transfer of stellar equivalence between ambient types -/

section StellarTransfer

private lemma exists_injOn_extend_finset {γ ω : Type*} [DecidableEq γ]
    [Infinite ω] (S T : Finset γ) (φ₀ : γ → ω) (hφ₀ : Set.InjOn φ₀ T) :
    ∃ φ : γ → ω, Set.InjOn φ (T ∪ S : Finset γ) ∧ ∀ x ∈ T, φ x = φ₀ x := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨φ₀, by simpa using hφ₀, fun _ _ ↦ rfl⟩
  | @insert a S ha ih =>
    obtain ⟨φ, hφ_inj, hφ_eq⟩ := ih
    by_cases haT : a ∈ T
    · refine ⟨φ, ?_, hφ_eq⟩
      have hU : T ∪ insert a S = T ∪ S := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ h2.elim (fun e ↦ Or.inl (e ▸ haT)) Or.inr),
          fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr (Or.inr h2))⟩
      rwa [hU]
    · obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ((T ∪ S).image φ)
      have haTS : a ∉ T ∪ S := fun h ↦ (Finset.mem_union.mp h).elim haT ha
      refine ⟨Function.update φ a y, ?_, fun x hx ↦ ?_⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert] at hx₁ hx₂
        have hmem : ∀ z, z ∈ T ∨ z = a ∨ z ∈ S → z = a ∨ z ∈ T ∪ S := fun z hz ↦ by
          rcases hz with h | h | h
          · exact Or.inr (Finset.mem_union_left _ h)
          · exact Or.inl h
          · exact Or.inr (Finset.mem_union_right _ h)
        rcases hmem x₁ hx₁ with h1a | h1 <;> rcases hmem x₂ hx₂ with h2a | h2
        · exact h1a.trans h2a.symm
        · have hx₂_ne : x₂ ≠ a := fun e ↦ haTS (e ▸ h2)
          rw [h1a, Function.update_self, Function.update_of_ne hx₂_ne] at heq
          exact False.elim (hy (Finset.mem_image.mpr ⟨x₂, h2, heq.symm⟩))
        · have hx₁_ne : x₁ ≠ a := fun e ↦ haTS (e ▸ h1)
          rw [h2a, Function.update_self, Function.update_of_ne hx₁_ne] at heq
          exact False.elim (hy (Finset.mem_image.mpr ⟨x₁, h1, heq⟩))
        · have hx₁_ne : x₁ ≠ a := fun e ↦ haTS (e ▸ h1)
          have hx₂_ne : x₂ ≠ a := fun e ↦ haTS (e ▸ h2)
          rw [Function.update_of_ne hx₁_ne, Function.update_of_ne hx₂_ne] at heq
          exact hφ_inj h1 h2 heq
      · have hxa : x ≠ a := fun e ↦ haT (e ▸ hx)
        rw [Function.update_of_ne hxa, hφ_eq x hx]

private lemma exists_perm_agree_on_finset {α ω : Type*}
    (S : Finset α) (f g : α → ω)
    (hf : Set.InjOn f S) (hg : Set.InjOn g S) :
    ∃ π : Equiv.Perm ω, ∀ a ∈ S, π (f a) = g a := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨Equiv.refl ω, by simp⟩
  | @insert a S ha ih =>
    have hfS : Set.InjOn f S := hf.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    have hgS : Set.InjOn g S := hg.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    obtain ⟨π, hπ⟩ := ih hfS hgS
    refine ⟨π.trans (Equiv.swap (π (f a)) (g a)), fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · simp
    · have hxa : x ≠ a := fun e ↦ ha (e ▸ hxS)
      have h1 : π (f x) ≠ π (f a) := fun e ↦
        hxa (hf (Finset.mem_insert_of_mem hxS) (Finset.mem_insert_self _ _) (π.injective e))
      have h2 : π (f x) ≠ g a := by
        rw [hπ x hxS]
        exact fun e ↦ hxa (hg (Finset.mem_insert_of_mem hxS) (Finset.mem_insert_self _ _) e)
      change Equiv.swap (π (f a)) (g a) (π (f x)) = g x
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hπ x hxS]

private lemma transfer_stellarEquivalent
    {α β γ ω : Type*} [DecidableEq γ] [DecidableEq ω] [Infinite ω]
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    (hAfin : A.faces.Finite)
    {f₁ : α → γ} {g₁ : β → γ}
    (hf₁ : Set.InjOn f₁ {a | ({a} : Finset α) ∈ A})
    (hg₁ : Set.InjOn g₁ {b | ({b} : Finset β) ∈ B})
    (hse : StellarEquivalent (A.map f₁) (B.map g₁))
    {f₂ : α → ω} (hf₂ : Set.InjOn f₂ {a | ({a} : Finset α) ∈ A}) :
    ∃ g₂ : β → ω, Set.InjOn g₂ {b | ({b} : Finset β) ∈ B} ∧
      StellarEquivalent (A.map f₂) (B.map g₂) := by
  classical
  have hAf₁ : (A.map f₁).faces.Finite := hAfin.image _
  obtain ⟨U, hUfin, hUeq, hmap⟩ := hse.exists_finite_forall_map_of_injOn
  let S : Finset γ := (A.map f₁).faceUnion hAf₁ ∪ hUfin.toFinset
  have hAS : ∀ x, ({x} : Finset γ) ∈ A.map f₁ → x ∈ S := fun x hx ↦
    Finset.mem_union_left _ ((mem_faceUnion hAf₁).mpr hx)
  have hBS : ∀ y, ({y} : Finset γ) ∈ B.map g₁ → y ∈ S := fun y hy ↦ by
    have hyU : y ∈ {z | ({z} : Finset γ) ∈ B.map g₁} ∪ U := Or.inl hy
    rw [← hUeq] at hyU
    rcases hyU with hyA | hyU
    · exact hAS y hyA
    · exact Finset.mem_union_right _ (hUfin.mem_toFinset.mpr hyU)
  let T : Finset γ := S.filter (fun z ↦ ∃ a : α, ({a} : Finset α) ∈ A ∧ f₁ a = z)
  let φ₀ : γ → ω := fun z ↦
    if h : ∃ a : α, ({a} : Finset α) ∈ A ∧ f₁ a = z then f₂ (Classical.choose h)
    else Classical.choice (inferInstance : Nonempty ω)
  have hφ₀_apply : ∀ a : α, ({a} : Finset α) ∈ A → φ₀ (f₁ a) = f₂ a := fun a ha ↦ by
    have hex : ∃ a' : α, ({a'} : Finset α) ∈ A ∧ f₁ a' = f₁ a := ⟨a, ha, rfl⟩
    simp only [φ₀, hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    exact congrArg f₂ (hf₁ hch.1 ha hch.2)
  have hφ₀_inj : Set.InjOn φ₀ T := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    obtain ⟨_, ⟨a₁, ha₁, rfl⟩⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨_, ⟨a₂, ha₂, rfl⟩⟩ := Finset.mem_filter.mp hz₂
    rw [hφ₀_apply a₁ ha₁, hφ₀_apply a₂ ha₂] at heq
    exact congrArg f₁ (hf₂ ha₁ ha₂ heq)
  obtain ⟨φ, hφ_inj, hφ_eq⟩ := exists_injOn_extend_finset S T φ₀ hφ₀_inj
  have hφS : Set.InjOn φ S := hφ_inj.mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have hφU : Set.InjOn φ ({z | ({z} : Finset γ) ∈ A.map f₁} ∪ U) :=
    hφS.mono fun z hz ↦ by
      rcases hz with hz | hz
      · exact Finset.mem_coe.mpr (hAS z hz)
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hUfin.mem_toFinset.mpr hz))
  have hst := hmap φ hφU
  rw [PreAbstractSimplicialComplex.map_map, PreAbstractSimplicialComplex.map_map] at hst
  have hAeq : A.map (φ ∘ f₁) = A.map f₂ := by
    refine PreAbstractSimplicialComplex.map_congr fun a ha ↦ ?_
    have hfaS : f₁ a ∈ S := hAS (f₁ a) (singleton_mem_map_iff.mpr ⟨a, ha, rfl⟩)
    have hfaT : f₁ a ∈ T := Finset.mem_filter.mpr ⟨hfaS, ⟨a, ha, rfl⟩⟩
    exact (hφ_eq (f₁ a) hfaT).trans (hφ₀_apply a ha)
  rw [hAeq] at hst
  refine ⟨φ ∘ g₁, ?_, hst⟩
  intro b₁ hb₁ b₂ hb₂ heq
  have hg₁S : ∀ b, ({b} : Finset β) ∈ B → g₁ b ∈ S := fun b hb ↦
    hBS (g₁ b) (singleton_mem_map_iff.mpr ⟨b, hb, rfl⟩)
  exact hg₁ hb₁ hb₂ (hφS (hg₁S b₁ hb₁) (hg₁S b₂ hb₂) heq)

end StellarTransfer

/-! ### 3. Geometric simplex complexes and face-order equivalence -/

section GeometricSimplicialBridge

private lemma stellarEquivalent_self_faceOrderComplex
    {E ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ω] [Infinite ω]
    {C : Geometry.SimplicialComplex ℝ E} (hCfin : C.faces.Finite)
    {fC : E → ω} (hfC : Set.InjOn fC {x | ({x} : Finset E) ∈ C.toPreAbstractSimplicialComplex}) :
    ∃ gF : Set E → ω,
      Set.InjOn gF {X | ({X} : Finset (Set E)) ∈
        faceOrderComplex ((fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' C.faces)} ∧
      StellarEquivalent (C.toPreAbstractSimplicialComplex.map fC)
        ((faceOrderComplex ((fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' C.faces)).map gF) := by
  classical
  set Cabs := C.toPreAbstractSimplicialComplex
  set 𝒞 := (fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' C.faces
  have hst0 : StellarEquivalent
      (Cabs.map (Sum.inl : E → E ⊕ Finset E)) (biasedDerivedSubdivision ⊥ Cabs) :=
    stellarEquivalent_biasedDerivedSubdivision bot_le hCfin
  have hbd := map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot Cabs
  let g₁ : Set E → E ⊕ Finset E := fun X ↦
    if h : ∃ s ∈ C.faces, convexHull ℝ (s : Set E) = X then Sum.inr (Classical.choose h)
    else Sum.inr ∅
  have hch_inj : Set.InjOn (fun s : Finset E ↦ convexHull ℝ (s : Set E)) C.faces :=
    fun s hs t ht heq ↦ Finset.Subset.antisymm
      ((C.face_subset_face_iff hs ht).mp heq.subset)
      ((C.face_subset_face_iff ht hs).mp heq.symm.subset)
  have hg₁_apply : ∀ s ∈ C.faces, g₁ (convexHull ℝ (s : Set E)) = Sum.inr s := fun s hs ↦ by
    have hex : ∃ t ∈ C.faces, convexHull ℝ (t : Set E) = convexHull ℝ (s : Set E) := ⟨s, hs, rfl⟩
    simp only [g₁, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    exact congrArg Sum.inr (hch_inj hspec.1 hs hspec.2)
  have hg₁_inj : Set.InjOn g₁ {X | ({X} : Finset (Set E)) ∈ faceOrderComplex 𝒞} := by
    intro X₁ hX₁ X₂ hX₂ heq
    have h1 : X₁ ∈ 𝒞 := (mem_faceOrderComplex_iff.mp hX₁).2.1 (Finset.mem_singleton_self _)
    have h2 : X₂ ∈ 𝒞 := (mem_faceOrderComplex_iff.mp hX₂).2.1 (Finset.mem_singleton_self _)
    obtain ⟨s₁, hs₁, rfl⟩ := h1
    obtain ⟨s₂, hs₂, rfl⟩ := h2
    rw [hg₁_apply s₁ hs₁, hg₁_apply s₂ hs₂] at heq
    exact congrArg (fun s : Finset E ↦ convexHull ℝ (s : Set E)) (Sum.inr_injective heq)
  have hmap_eq : (faceOrderComplex 𝒞).map g₁ = biasedDerivedSubdivision ⊥ Cabs := by
    rw [← hbd]
    refine SetLike.ext fun τ ↦ ?_
    simp only [mem_map_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨hσne, hσsub, hσch⟩ := mem_faceOrderComplex_iff.mp hσ
      have hpre : ∀ X ∈ σ, ∃ s : TauCeti.SetLike.Face Cabs, convexHull ℝ (s.val : Set E) = X :=
        fun X hX ↦ let ⟨s, hs, hse⟩ := hσsub hX; ⟨⟨s, hs⟩, hse⟩
      let ρ : Finset (TauCeti.SetLike.Face Cabs) :=
        σ.attach.image fun X ↦ Classical.choose (hpre X.val X.property)
      refine ⟨ρ, TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mpr ⟨?_, ?_⟩,
        ?_⟩
      · exact (Finset.attach_nonempty_iff.mpr hσne).image _
      · intro a ha b hb
        obtain ⟨Xa, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨Xb, _, rfl⟩ := Finset.mem_image.mp hb
        set sa := Classical.choose (hpre Xa.val Xa.property)
        set sb := Classical.choose (hpre Xb.val Xb.property)
        have hsa : convexHull ℝ (sa.val : Set E) = Xa.val :=
            Classical.choose_spec (hpre Xa.val Xa.property)
        have hsb : convexHull ℝ (sb.val : Set E) = Xb.val :=
            Classical.choose_spec (hpre Xb.val Xb.property)
        by_cases hXab : Xa.val = Xb.val
        · exact Or.inl ((C.face_subset_face_iff sa.property sb.property).mp
            (by rw [hsa, hsb, hXab]))
        · rcases hσch Xa.property Xb.property hXab with h | h
          · exact Or.inl ((C.face_subset_face_iff sa.property sb.property).mp
              (by rw [hsa, hsb]; exact h))
          · exact Or.inr ((C.face_subset_face_iff sb.property sa.property).mp
              (by rw [hsa, hsb]; exact h))
      · ext z
        simp only [ρ, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨⟨X, hX⟩, rfl⟩, rfl⟩
          set s := Classical.choose (hpre X hX)
          have hs : convexHull ℝ (s.val : Set E) = X := Classical.choose_spec (hpre X hX)
          exact ⟨X, hX, by rw [← hs, hg₁_apply s.val s.property]⟩
        · rintro ⟨X, hX, rfl⟩
          set s := Classical.choose (hpre X hX)
          have hs : convexHull ℝ (s.val : Set E) = X := Classical.choose_spec (hpre X hX)
          exact ⟨s, ⟨⟨X, hX⟩, rfl⟩, by rw [← hs, hg₁_apply s.val s.property]⟩
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨hρne, hρch⟩ :=
        TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρ
      refine ⟨ρ.image (fun s : TauCeti.SetLike.Face Cabs ↦ convexHull ℝ (s.val : Set E)),
        mem_faceOrderComplex_iff.mpr ⟨hρne.image _, fun X hX ↦ ?_, fun X hX Y hY _ ↦ ?_⟩, ?_⟩
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hX
        exact ⟨s.val, s.property, rfl⟩
      · obtain ⟨sa, hsa, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨sb, hsb, rfl⟩ := Finset.mem_image.mp hY
        rcases hρch sa hsa sb hsb with h | h
        · exact Or.inl (convexHull_mono (Finset.coe_subset.mpr h))
        · exact Or.inr (convexHull_mono (Finset.coe_subset.mpr h))
      · rw [Finset.image_image]
        exact Finset.image_congr fun s _ ↦ hg₁_apply s.val s.property
  rw [← hmap_eq] at hst0
  exact transfer_stellarEquivalent hCfin Sum.inl_injective.injOn hg₁_inj hst0 hfC

private lemma stellarEquivalent_of_same_space_transfer
    {E ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq ω] [Infinite ω]
    {A B : Geometry.SimplicialComplex ℝ E}
    (hAfin : A.faces.Finite) (hBfin : B.faces.Finite)
    (hspace : A.space = B.space)
    {fA : E → ω} (hfA : Set.InjOn fA {x | ({x} : Finset E) ∈ A.toPreAbstractSimplicialComplex}) :
    ∃ fB : E → ω, Set.InjOn fB {x | ({x} : Finset E) ∈ B.toPreAbstractSimplicialComplex} ∧
      StellarEquivalent (A.toPreAbstractSimplicialComplex.map fA)
        (B.toPreAbstractSimplicialComplex.map fB) := by
  classical
  set 𝒞A := (fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' A.faces
  set 𝒞B := (fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' B.faces
  obtain ⟨gFA, hgFA_inj, hst1⟩ := stellarEquivalent_self_faceOrderComplex hAfin hfA
  have h𝒞A_fin : (faceOrderComplex 𝒞A).faces.Finite :=
    finite_faces_faceOrderComplex (hAfin.image _)
  have hsame : StellarEquivalent
      ((faceOrderComplex 𝒞A).map (Function.Embedding.inl : Set E ↪ Set E ⊕ ℕ))
      ((faceOrderComplex 𝒞B).map (Function.Embedding.inl : Set E ↪ Set E ⊕ ℕ)) :=
    stellarEquivalent_faceOrderComplex_of_same_space hAfin hBfin hspace Function.Embedding.inl
  obtain ⟨gFB, hgFB_inj, hst2⟩ := transfer_stellarEquivalent h𝒞A_fin
    Sum.inl_injective.injOn Sum.inl_injective.injOn hsame hgFA_inj
  -- Reverse `stellarEquivalent_self_faceOrderComplex` on `B`.
  obtain ⟨gFB', hgFB'_inj, hstB⟩ := stellarEquivalent_self_faceOrderComplex (ω := E ⊕ ℕ) hBfin
    Sum.inl_injective.injOn
  have h𝒞B_fin : (faceOrderComplex 𝒞B).faces.Finite :=
    finite_faces_faceOrderComplex (hBfin.image _)
  obtain ⟨fB, hfB_inj, hst3⟩ := transfer_stellarEquivalent h𝒞B_fin
    hgFB'_inj Sum.inl_injective.injOn hstB.symm hgFB_inj
  exact ⟨fB, hfB_inj, hst1.trans (hst2.trans hst3)⟩

end GeometricSimplicialBridge

/-! ### 4. Coordinate realization and the Alexander--Newman edge-move theorem -/

section RealizationAndMain

private lemma finite_vertSet_of_finite_faces {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) : {v : ι | ({v} : Finset ι) ∈ K}.Finite :=
  (hfin.biUnion fun s _ ↦ s.finite_toSet).subset fun v hv ↦
    Set.mem_biUnion hv (Finset.mem_singleton_self v)

private noncomputable def coordExtMap {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [DecidablePred fun i : ι ↦ ({i} : Finset ι) ∈ K] {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) :
    (Fin n → ℝ) →ᴬ[ℝ] (ι → ℝ) :=
  let L : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i ↦ if h : ({i} : Finset ι) ∈ K then x (e ⟨i, h⟩) else 0
      map_add' := fun x y ↦ funext fun i ↦ by by_cases h : ({i} : Finset ι) ∈ K <;> simp [h]
      map_smul' := fun r x ↦ funext fun i ↦ by by_cases h : ({i} : Finset ι) ∈ K <;> simp [h] }
  ⟨L.toAffineMap, continuous_pi fun i ↦ by
    dsimp [L]
    split_ifs with h
    · exact continuous_apply (e ⟨i, h⟩)
    · exact continuous_const⟩

private lemma coordExtMap_apply {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [DecidablePred fun i : ι ↦ ({i} : Finset ι) ∈ K] {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) (x : Fin n → ℝ) (i : ι) :
    coordExtMap K e x i = if h : ({i} : Finset ι) ∈ K then x (e ⟨i, h⟩) else 0 :=
  rfl

private noncomputable def coordResMap {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) :
    (ι → ℝ) →ᴬ[ℝ] (Fin n → ℝ) :=
  let L : (ι → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y k ↦ y (e.symm k).val
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  ⟨L.toAffineMap, continuous_pi fun k ↦ continuous_apply (e.symm k).val⟩

private lemma coordResMap_apply {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) (y : ι → ℝ) (k : Fin n) :
    coordResMap K e y k = y (e.symm k).val :=
  rfl

private noncomputable def finiteGeomEmb {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [DecidablePred fun i : ι ↦ ({i} : Finset ι) ∈ K] {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) :
    ι → (Fin n → ℝ) :=
  fun i ↦ if h : ({i} : Finset ι) ∈ K then Pi.single (e ⟨i, h⟩) (1 : ℝ) else 0

private lemma finiteGeomEmb_injOn {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [DecidablePred fun i : ι ↦ ({i} : Finset ι) ∈ K] {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) :
    Set.InjOn (finiteGeomEmb K e) {i | ({i} : Finset ι) ∈ K} := fun i₁ hi₁ i₂ hi₂ heq ↦ by
  change ({i₁} : Finset ι) ∈ K at hi₁
  change ({i₂} : Finset ι) ∈ K at hi₂
  simp only [finiteGeomEmb, hi₁, hi₂, ↓reduceDIte] at heq
  have hk := congrFun heq (e ⟨i₁, hi₁⟩)
  simp only [Pi.single_eq_same] at hk
  by_contra hne
  have hene : e ⟨i₁, hi₁⟩ ≠ e ⟨i₂, hi₂⟩ := fun h ↦
    hne (congrArg Subtype.val (e.injective h))
  rw [Pi.single_eq_of_ne hene] at hk
  exact one_ne_zero hk

private noncomputable def finiteGeomComplex {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [DecidablePred fun i : ι ↦ ({i} : Finset ι) ∈ K] {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) :
    Geometry.SimplicialComplex ℝ (Fin n → ℝ) :=
  Geometry.SimplicialComplex.ofAffineIndependent (K.map (finiteGeomEmb K e)) (by
    refine (Pi.basisFun ℝ (Fin n)).linearIndependent.affineIndependent.range.mono fun x hx ↦ ?_
    simp only [Set.mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hx⟩ := hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hiK : ({i} : Finset ι) ∈ K := singleton_mem_of_mem hσ hi
    refine ⟨e ⟨i, hiK⟩, ?_⟩
    simp [finiteGeomEmb, hiK, Pi.basisFun_apply])

private lemma toPreAbstract_finiteGeomComplex {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [DecidablePred fun i : ι ↦ ({i} : Finset ι) ∈ K] {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) :
    (finiteGeomComplex K e).toPreAbstractSimplicialComplex = K.map (finiteGeomEmb K e) :=
  rfl

private lemma coordExtMap_image_space {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [DecidablePred fun i : ι ↦ ({i} : Finset ι) ∈ K] {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) :
    (coordExtMap K e) '' (finiteGeomComplex K e).space = realizedCoords K := by
  classical
  let emb := finiteGeomEmb K e
  have hext_single : ∀ i : ι, ({i} : Finset ι) ∈ K →
      coordExtMap K e (emb i) = (Finsupp.single i (1 : ℝ) : ι → ℝ) := fun i hi ↦ by
    funext j
    rw [coordExtMap_apply, Finsupp.single_apply]
    simp only [emb, finiteGeomEmb, hi, ↓reduceDIte]
    by_cases hj : ({j} : Finset ι) ∈ K <;> by_cases hij : j = i
    · subst hij; simp [hj]
    · simp only [hj, hij, ↓reduceDIte, ↓reduceIte, Pi.single_apply]
      have hne : e ⟨j, hj⟩ ≠ e ⟨i, hi⟩ := fun h ↦
        hij (congrArg Subtype.val (e.injective h))
      simp [hne]
    · exact False.elim (hj (hij ▸ hi))
    · simp [hj, hij]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨τ, hτ, hxτ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨σ, hσ, rfl⟩ := hτ
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxτ
    let f : ι →₀ ℝ := ∑ i ∈ σ, w (emb i) • Finsupp.single i (1 : ℝ)
    have hemb_inj : Set.InjOn emb (σ : Set ι) :=
      (finiteGeomEmb_injOn K e).mono fun i hi ↦ singleton_mem_of_mem hσ hi
    have hf_mem : f ∈ convexHull ℝ ((fun i ↦ Finsupp.single i (1 : ℝ)) '' (σ : Set ι)) := by
      have hsum : ∑ i ∈ σ, w (emb i) = 1 := by
        rw [← Finset.sum_image hemb_inj]
        exact hw1
      exact (convex_convexHull ℝ _).sum_mem
        (fun i hi ↦ hw0 (emb i) (Finset.mem_image_of_mem emb hi)) hsum
        (fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
    have hf_std := (mem_standardSimplex_iff (σ := σ) (x := f)).mp hf_mem
    have hf_ne : f.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : f.sum (fun _ r ↦ r) = 0 := by simp [Finsupp.sum, hemp]
      linarith [hf_std.2.1]
    have hf_supp : f.support ∈ K := (K.isRelLowerSet_faces hσ).2 hf_std.2.2 hf_ne
    have hf_real : f ∈ (standardGeometricComplex (⊤ : AbstractSimplicialComplex ι)).space :=
      mem_realization_iff.mpr ⟨σ, (K.isRelLowerSet_faces hσ).1, by
        simpa [Finset.coe_image] using hf_mem⟩
    refine ⟨⟨⟨f, hf_real⟩, hf_supp⟩, ?_⟩
    dsimp only
    have hcoe : (f : ι → ℝ) = ∑ i ∈ σ, w (emb i) • (Finsupp.single i (1 : ℝ) : ι → ℝ) := by
      funext j
      simp only [f, sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        smul_apply]
    rw [hcoe, ← hwx]
    have hlin : coordExtMap K e (∑ z ∈ σ.image emb, w z • z) =
        ∑ z ∈ σ.image emb, w z • coordExtMap K e z := by
      funext j
      simp only [coordExtMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hlin, Finset.sum_image hemb_inj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hext_single i (singleton_mem_of_mem hσ hi)]
  · rintro ⟨⟨⟨f, hf_real⟩, hf_supp⟩, rfl⟩
    obtain ⟨τ, -, hfτ⟩ := mem_realization_iff.mp hf_real
    have hf_std := (mem_standardSimplex_iff (σ := τ) (x := f)).mp
      (by simpa [Finset.coe_image] using hfτ)
    let x : Fin n → ℝ := coordResMap K e (f : ι → ℝ)
    refine ⟨x, ?_, ?_⟩
    · refine Geometry.SimplicialComplex.mem_space_iff.mpr ⟨f.support.image emb,
        ⟨f.support, hf_supp, rfl⟩, ?_⟩
      have hx_sum : x = ∑ i ∈ f.support, f i • emb i := by
        funext k
        simp only [x, coordResMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : (e.symm k).val ∈ f.support
        · rw [Finset.sum_eq_single (e.symm k).val]
          · have hmem : ({(e.symm k).val} : Finset ι) ∈ K := (e.symm k).property
            simp [emb, finiteGeomEmb, hmem]
          · intro j hj hne
            have hjK : ({j} : Finset ι) ∈ K := singleton_mem_of_mem hf_supp hj
            have hene : k ≠ e ⟨j, hjK⟩ := fun h ↦
              hne (by have := congrArg (fun m ↦ (e.symm m).val) h; simpa using this.symm)
            simp [emb, finiteGeomEmb, hjK, Pi.single_eq_of_ne hene]
          · intro h; exact False.elim (h hk)
        · have hf0 : f (e.symm k).val = 0 := Finsupp.notMem_support_iff.mp hk
          rw [hf0]
          symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjK : ({j} : Finset ι) ∈ K := singleton_mem_of_mem hf_supp hj
          have hne : j ≠ (e.symm k).val := fun h ↦ hk (h ▸ hj)
          have hene : k ≠ e ⟨j, hjK⟩ := fun h ↦
            hne (by have := congrArg (fun m ↦ (e.symm m).val) h; simpa using this.symm)
          simp [emb, finiteGeomEmb, hjK, Pi.single_eq_of_ne hene]
      rw [hx_sum]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hf_std.1 i) hf_std.2.1
        (fun i hi ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem emb hi)))
    · funext i
      rw [coordExtMap_apply]
      split_ifs with hi
      · simp [x, coordResMap_apply]
      · symm
        exact Finsupp.notMem_support_iff.mp fun h ↦ hi (singleton_mem_of_mem hf_supp h)

private lemma coordResMap_coordExtMap {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [DecidablePred fun i : ι ↦ ({i} : Finset ι) ∈ K] {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) (x : Fin n → ℝ) :
    coordResMap K e (coordExtMap K e x) = x := by
  funext k
  rw [coordResMap_apply, coordExtMap_apply]
  simp [(e.symm k).property]

private lemma coordExtMap_coordResMap_of_mem {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [DecidablePred fun i : ι ↦ ({i} : Finset ι) ∈ K] {n : ℕ}
    (e : {v : ι // ({v} : Finset ι) ∈ K} ≃ Fin n) {y : ι → ℝ} (hy : y ∈ realizedCoords K) :
    coordExtMap K e (coordResMap K e y) = y := by
  obtain ⟨x, hx, rfl⟩ := (coordExtMap_image_space K e).symm ▸ hy
  rw [coordResMap_coordExtMap]

private lemma convexHull_image_eq_of_eqOn_affine
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [DecidableEq F] {s : Finset E} {f : E → F} {A : E →ᵃ[ℝ] F}
    (hA : EqOn f A (convexHull ℝ (s : Set E))) :
    convexHull ℝ ((s.image f : Finset F) : Set F) = f '' convexHull ℝ (s : Set E) := by
  have himg : ((s.image f : Finset F) : Set F) = A '' (s : Set E) := by
    rw [Finset.coe_image]
    exact Set.image_congr fun x hx ↦ hA (subset_convexHull ℝ _ hx)
  rw [himg, ← A.image_convexHull]
  exact Set.image_congr fun x hx ↦ (hA hx).symm

private noncomputable def mapGeomComplex
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) (f : E → F)
    (hf_inj : Set.InjOn f K.space)
    (hf_aff : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) :
    Geometry.SimplicialComplex ℝ F where
  toPreAbstractSimplicialComplex := K.toPreAbstractSimplicialComplex.map f
  indep := by
    rintro τ ⟨s, hs, rfl⟩
    obtain ⟨A, hA⟩ := hf_aff s hs
    have hpre : ∀ y : (s.image f : Set F), ∃ x ∈ s, f x = y.val := fun y ↦
      Finset.mem_image.mp (Finset.mem_coe.mp y.property)
    let φ : (s.image f : Set F) ↪ (s : Set E) :=
      ⟨fun y ↦ ⟨Classical.choose (hpre y), (Classical.choose_spec (hpre y)).1⟩,
       fun y₁ y₂ h ↦ Subtype.ext <| by
         have hx : Classical.choose (hpre y₁) = Classical.choose (hpre y₂) :=
           congrArg Subtype.val h
         rw [← (Classical.choose_spec (hpre y₁)).2, ← (Classical.choose_spec (hpre y₂)).2, hx]⟩
    have hφ_f : ∀ y : (s.image f : Set F), f (φ y).val = y.val := fun y ↦
      (Classical.choose_spec (hpre y)).2
    have hφ_A : ∀ y : (s.image f : Set F), A (φ y).val = y.val := fun y ↦
      (hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr (φ y).property))).symm.trans (hφ_f y)
    have hind : AffineIndependent ℝ (fun y : (s.image f : Set F) ↦ (φ y).val) :=
      (K.indep hs).comp_embedding φ
    rw [affineIndependent_iff]
    intro t w hw0 hwv
    have hlin : ∑ y ∈ t, w y • y.val = 0 := by
      simpa [t.weightedVSub_eq_linear_combination hw0] using hwv
    let wp : ↥(s.image f : Set F) → ℝ := fun y ↦ max (w y) 0
    let wn : ↥(s.image f : Set F) → ℝ := fun y ↦ max (-w y) 0
    have hwp_nn : ∀ y, 0 ≤ wp y := fun _ ↦ le_max_right _ _
    have hwn_nn : ∀ y, 0 ≤ wn y := fun _ ↦ le_max_right _ _
    have hsub_w : ∀ y, wp y - wn y = w y := fun y ↦ by
      simp only [wp, wn]
      rcases le_total 0 (w y) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hS_eq : ∑ y ∈ t, wp y = ∑ y ∈ t, wn y := by
      have : ∑ y ∈ t, (wp y - wn y) = 0 := by simpa [hsub_w] using hw0
      rw [Finset.sum_sub_distrib, sub_eq_zero] at this
      exact this
    set S := ∑ y ∈ t, wp y
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun y _ ↦ hwp_nn y
    rcases hS_nn.eq_or_lt with hS0 | hSpos
    · intro y hy
      have hp0 : wp y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hwp_nn z).mp hS0.symm y hy
      have hn0 : wn y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hwn_nn z).mp (hS_eq.symm.trans hS0.symm) y hy
      rw [← hsub_w y, hp0, hn0, sub_self]
    · let pp : E := ∑ y ∈ t, (wp y / S) • (φ y).val
      let pn : E := ∑ y ∈ t, (wn y / S) • (φ y).val
      have hpp_mem : pp ∈ convexHull ℝ (s : Set E) :=
        (convex_convexHull ℝ _).sum_mem
          (fun y _ ↦ div_nonneg (hwp_nn y) hSpos.le)
          (by rw [← Finset.sum_div, div_self hSpos.ne'])
          (fun y _ ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (φ y).property))
      have hpn_mem : pn ∈ convexHull ℝ (s : Set E) :=
        (convex_convexHull ℝ _).sum_mem
          (fun y _ ↦ div_nonneg (hwn_nn y) hSpos.le)
          (by rw [← Finset.sum_div, ← hS_eq, div_self hSpos.ne'])
          (fun y _ ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (φ y).property))
      have hdiff : pp - pn = ∑ y ∈ t, (w y / S) • (φ y).val := by
        simp only [pp, pn, ← Finset.sum_sub_distrib, ← sub_smul, ← sub_div, hsub_w]
      have hA_eq : A pp = A pn := by
        rw [← sub_eq_zero]
        have hAv : A pp - A pn = A.linear (pp - pn) := by
          have := A.map_vadd pn (pp - pn)
          simp only [vadd_eq_add, sub_add_cancel] at this
          exact sub_eq_of_eq_add this
        rw [hAv, hdiff, map_sum]
        have hA0 : ∀ y : (s.image f : Set F), A.linear (φ y).val = y.val - A 0 := fun y ↦ by
          have := A.map_vadd (0 : E) (φ y).val
          simp only [vadd_eq_add, add_zero] at this
          rw [hφ_A y] at this
          exact eq_sub_of_add_eq this.symm
        simp only [map_smul, hA0, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have hsum_div : ∑ y ∈ t, w y / S = 0 := by rw [← Finset.sum_div, hw0, zero_div]
        rw [hsum_div, zero_smul, sub_zero]
        have : ∑ y ∈ t, (w y / S) • y.val = S⁻¹ • ∑ y ∈ t, w y • y.val := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [div_eq_inv_mul, mul_smul]
        rw [this, hlin, smul_zero]
      have hpp_eq : pp = pn := hf_inj (K.convexHull_subset_space hs hpp_mem)
        (K.convexHull_subset_space hs hpn_mem) ((hA hpp_mem).trans (hA_eq.trans (hA hpn_mem).symm))
      have hsum_x : ∑ y ∈ t, w y • (φ y).val = 0 := by
        have h0 : ∑ y ∈ t, (w y / S) • (φ y).val = 0 := by rw [← hdiff, hpp_eq, sub_self]
        have h1 : S • ∑ y ∈ t, (w y / S) • (φ y).val = ∑ y ∈ t, w y • (φ y).val := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hSpos.ne']
        rw [← h1, h0, smul_zero]
      exact (affineIndependent_iff.mp hind) t w hw0
        (by simpa [t.weightedVSub_eq_linear_combination hw0] using hsum_x)
  inter_subset_convexHull := by
    rintro τ₁ τ₂ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ y ⟨hy₁, hy₂⟩
    obtain ⟨A₁, hA₁⟩ := hf_aff s₁ hs₁
    obtain ⟨A₂, hA₂⟩ := hf_aff s₂ hs₂
    rw [convexHull_image_eq_of_eqOn_affine hA₁] at hy₁
    rw [convexHull_image_eq_of_eqOn_affine hA₂] at hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := hy₁
    obtain ⟨x₂, hx₂, hx₂eq⟩ := hy₂
    have hx_eq : x₁ = x₂ :=
      hf_inj (K.convexHull_subset_space hs₁ hx₁) (K.convexHull_subset_space hs₂ hx₂) hx₂eq.symm
    have hx_inter : x₁ ∈ convexHull ℝ ((s₁ : Set E) ∩ (s₂ : Set E)) :=
      K.inter_subset_convexHull hs₁ hs₂ ⟨hx₁, hx_eq ▸ hx₂⟩
    have hch_sub : convexHull ℝ ((s₁ : Set E) ∩ (s₂ : Set E)) ⊆ convexHull ℝ (s₁ : Set E) :=
      convexHull_mono Set.inter_subset_left
    have hy_mem : f x₁ ∈ convexHull ℝ (A₁ '' ((s₁ : Set E) ∩ (s₂ : Set E))) := by
      rw [← A₁.image_convexHull]
      exact ⟨x₁, hx_inter, (hA₁ (hch_sub hx_inter)).symm⟩
    refine convexHull_mono ?_ hy_mem
    rintro _ ⟨x, ⟨hx₁s, hx₂s⟩, rfl⟩
    rw [← hA₁ (subset_convexHull ℝ _ hx₁s), Finset.coe_image, Finset.coe_image]
    exact ⟨⟨x, hx₁s, rfl⟩, ⟨x, hx₂s, rfl⟩⟩

private lemma space_mapGeomComplex
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) (f : E → F)
    (hf_inj : Set.InjOn f K.space)
    (hf_aff : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) :
    (mapGeomComplex K f hf_inj hf_aff).space = f '' K.space := by
  ext y
  simp only [Geometry.SimplicialComplex.mem_space_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    obtain ⟨A, hA⟩ := hf_aff s hs
    rw [convexHull_image_eq_of_eqOn_affine hA] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
  · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
    obtain ⟨A, hA⟩ := hf_aff s hs
    refine ⟨s.image f, ⟨s, hs, rfl⟩, ?_⟩
    rw [convexHull_image_eq_of_eqOn_affine hA]
    exact ⟨x, hx, rfl⟩

/-- **Finite PL Homeomorphism Implies Intrinsic Stellar Equivalence** (Alexander 1930; Newman
1931): any two finite simplicial precomplexes with piecewise-linearly homeomorphic geometric
realizations are intrinsically stellar equivalent after injective vertex relabelings into a common
infinite ambient vertex type of universe `max u v`.

Proved directly under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`). -/
theorem exists_stellarEquivalent_of_plHomeomorphic
    {ι : Type u} {κ : Type v}
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (hKfin : K.faces.Finite) (hLfin : L.faces.Finite)
    (hPL : PLHomeomorphic K L) :
    ∃ (ω : Type (max u v)) (_ : DecidableEq ω) (_ : Infinite ω) (f : ι ↪ ω) (g : κ ↪ ω),
      StellarEquivalent (K.map f) (L.map g) := by
  classical
  -- Step 1: Embed `K` and `L` as finite geometric simplicial complexes in `Fin nK → ℝ` and
  -- `Fin nL → ℝ`.
  have hVK_fin : Finite {v : ι // ({v} : Finset ι) ∈ K} :=
    (finite_vertSet_of_finite_faces hKfin).to_subtype
  have hVL_fin : Finite {v : κ // ({v} : Finset κ) ∈ L} :=
    (finite_vertSet_of_finite_faces hLfin).to_subtype
  obtain ⟨nK, ⟨eK⟩⟩ := Finite.exists_equiv_fin {v : ι // ({v} : Finset ι) ∈ K}
  obtain ⟨nL, ⟨eL⟩⟩ := Finite.exists_equiv_fin {v : κ // ({v} : Finset κ) ∈ L}
  let Kgeom := finiteGeomComplex K eK
  let Lgeom := finiteGeomComplex L eL
  have hKgeom_fin : Kgeom.faces.Finite := hKfin.image _
  have hLgeom_fin : Lgeom.faces.Finite := hLfin.image _
  -- Step 2: Transport the PL homeomorphism to `fV : (Fin nK → ℝ) → (Fin nL → ℝ)`.
  obtain ⟨e, f, g, hf, hg, he, heinv⟩ := plHomeomorphic_iff.mp hPL
  let extK := coordExtMap K eK
  let resK := coordResMap K eK
  let extL := coordExtMap L eL
  let resL := coordResMap L eL
  let fV : (Fin nK → ℝ) → (Fin nL → ℝ) := resL ∘ f ∘ extK
  let gV : (Fin nL → ℝ) → (Fin nK → ℝ) := resK ∘ g ∘ extL
  have hKsp : extK '' Kgeom.space = realizedCoords K := coordExtMap_image_space K eK
  have hLsp : extL '' Lgeom.space = realizedCoords L := coordExtMap_image_space L eL
  have hf_maps : MapsTo f (realizedCoords K) (realizedCoords L) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, (he x).symm⟩
  have hg_maps : MapsTo g (realizedCoords L) (realizedCoords K) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨e.symm y, (heinv y).symm⟩
  have hgf : ∀ y ∈ realizedCoords K, g (f y) = y := by
    rintro _ ⟨x, rfl⟩
    rw [he x, heinv (e x), e.symm_apply_apply]
  have hfg : ∀ z ∈ realizedCoords L, f (g z) = z := by
    rintro _ ⟨y, rfl⟩
    rw [heinv y, he (e.symm y), e.apply_symm_apply]
  have hfV_pl : IsPLOn fV Kgeom.space := by
    have h1 : IsPLOn (f ∘ extK) Kgeom.space :=
      hf.comp (isPLOn_continuousAffineMap extK Kgeom.space) fun x hx ↦
        hKsp ▸ mem_image_of_mem extK hx
    exact (isPLOn_continuousAffineMap resL univ).comp h1 fun _ _ ↦ mem_univ _
  have hgV_fV : ∀ x ∈ Kgeom.space, gV (fV x) = x := fun x hx ↦ by
    have hxK : extK x ∈ realizedCoords K := hKsp ▸ mem_image_of_mem extK hx
    have hfxL : f (extK x) ∈ realizedCoords L := hf_maps hxK
    simp only [gV, fV, Function.comp_apply]
    rw [coordExtMap_coordResMap_of_mem L eL hfxL, hgf _ hxK, coordResMap_coordExtMap]
  have hfV_gV : ∀ y ∈ Lgeom.space, fV (gV y) = y := fun y hy ↦ by
    have hyL : extL y ∈ realizedCoords L := hLsp ▸ mem_image_of_mem extL hy
    have hgyK : g (extL y) ∈ realizedCoords K := hg_maps hyL
    simp only [gV, fV, Function.comp_apply]
    rw [coordExtMap_coordResMap_of_mem K eK hgyK, hfg _ hyL, coordResMap_coordExtMap]
  have hfV_inj : Set.InjOn fV Kgeom.space := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    rw [← hgV_fV x₁ hx₁, ← hgV_fV x₂ hx₂, heq]
  have hfV_img : fV '' Kgeom.space = Lgeom.space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hfxL : f (extK x) ∈ realizedCoords L := hf_maps (hKsp ▸ mem_image_of_mem extK hx)
      obtain ⟨z, hz, hzeq⟩ := hLsp.symm ▸ hfxL
      have : resL (f (extK x)) = z := by rw [← hzeq, coordResMap_coordExtMap]
      simpa [fV, this] using hz
    · intro hy
      have hgyK : g (extL y) ∈ realizedCoords K := hg_maps (hLsp ▸ mem_image_of_mem extL hy)
      obtain ⟨x, hx, hxeq⟩ := hKsp.symm ▸ hgyK
      have hx_eq : gV y = x := by
        simp only [gV, Function.comp_apply]
        rw [← hxeq, coordResMap_coordExtMap]
      exact ⟨x, hx, by rw [← hx_eq, hfV_gV y hy]⟩
  -- Step 3: Subdivide `Kgeom` so `fV` is affine on every simplex, and push forward to `Mgeom`.
  obtain ⟨K'geom, hK'sub, hK'fin, hK'aff⟩ := hfV_pl.exists_isSubdivision_eqOn hKgeom_fin
  have hfV_inj' : Set.InjOn fV K'geom.space := hK'sub.space_eq.symm ▸ hfV_inj
  have hK'aff' : ∀ s ∈ K'geom.faces, ∃ A : (Fin nK → ℝ) →ᵃ[ℝ] (Fin nL → ℝ),
      EqOn fV A (convexHull ℝ (s : Set (Fin nK → ℝ))) := fun s hs ↦
    let ⟨A, hA⟩ := hK'aff s hs; ⟨A.toAffineMap, hA⟩
  let Mgeom := mapGeomComplex K'geom fV hfV_inj' hK'aff'
  have hMgeom_fin : Mgeom.faces.Finite := hK'fin.image _
  have hMspace : Mgeom.space = Lgeom.space := by
    rw [space_mapGeomComplex, hK'sub.space_eq, hfV_img]
  -- Step 4: Chain stellar equivalences inside `ω = (ι ⊕ κ) ⊕ ULift ℕ`.
  let ω := (ι ⊕ κ) ⊕ ULift.{max u v} ℕ
  let f₀ : ι ↪ ω :=
    ⟨fun i ↦ Sum.inl (Sum.inl i), fun _ _ h ↦ Sum.inl_injective (Sum.inl_injective h)⟩
  let g₀ : κ ↪ ω :=
    ⟨fun k ↦ Sum.inl (Sum.inr k), fun _ _ h ↦ Sum.inr_injective (Sum.inl_injective h)⟩
  let embK := finiteGeomEmb K eK
  let embL := finiteGeomEmb L eL
  let ψK : (Fin nK → ℝ) → ω := fun x ↦
    if h : ∃ i : ι, ({i} : Finset ι) ∈ K ∧ embK i = x then f₀ (Classical.choose h)
    else Sum.inr (ULift.up 0)
  have hembK_inj : Set.InjOn embK {i | ({i} : Finset ι) ∈ K} := finiteGeomEmb_injOn K eK
  have hψK_apply : ∀ i : ι, ({i} : Finset ι) ∈ K → ψK (embK i) = f₀ i := fun i hi ↦ by
    have hex : ∃ i' : ι, ({i'} : Finset ι) ∈ K ∧ embK i' = embK i := ⟨i, hi, rfl⟩
    simp only [ψK, hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    exact congrArg f₀ (hembK_inj hch.1 hi hch.2)
  have hψK_inj : Set.InjOn ψK {x | ({x} : Finset (Fin nK → ℝ)) ∈
      Kgeom.toPreAbstractSimplicialComplex} := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [toPreAbstract_finiteGeomComplex] at hx₁ hx₂
    obtain ⟨i₁, hi₁, rfl⟩ := singleton_mem_map_iff.mp hx₁
    obtain ⟨i₂, hi₂, rfl⟩ := singleton_mem_map_iff.mp hx₂
    rw [hψK_apply i₁ hi₁, hψK_apply i₂ hi₂] at heq
    exact congrArg embK (f₀.injective heq)
  have hKgeom_eq : Kgeom.toPreAbstractSimplicialComplex.map ψK = K.map f₀ := by
    rw [toPreAbstract_finiteGeomComplex, PreAbstractSimplicialComplex.map_map]
    exact PreAbstractSimplicialComplex.map_congr fun i hi ↦ hψK_apply i hi
  -- Hop 1: `Kgeom` to `K'geom` in `Fin nK → ℝ`.
  obtain ⟨ψK', hψK'_inj, hst1⟩ :=
    stellarEquivalent_of_same_space_transfer hKgeom_fin hK'fin hK'sub.space_eq.symm hψK_inj
  -- Hop 2: Identify `K'geom.map ψK'` with `Mgeom.map ψM`.
  let ψM : (Fin nL → ℝ) → ω := fun y ↦
    if h : ∃ x : Fin nK → ℝ, ({x} : Finset (Fin nK → ℝ)) ∈ K'geom.toPreAbstractSimplicialComplex ∧
        fV x = y
    then ψK' (Classical.choose h) else Sum.inr (ULift.up 0)
  have hfV_vert_inj : Set.InjOn fV
      {x | ({x} : Finset (Fin nK → ℝ)) ∈ K'geom.toPreAbstractSimplicialComplex} :=
    fun x₁ hx₁ x₂ hx₂ heq ↦ hfV_inj'
      (K'geom.subset_space hx₁ (Finset.mem_singleton_self x₁))
      (K'geom.subset_space hx₂ (Finset.mem_singleton_self x₂)) heq
  have hψM_apply : ∀ x : Fin nK → ℝ,
      ({x} : Finset (Fin nK → ℝ)) ∈ K'geom.toPreAbstractSimplicialComplex →
      ψM (fV x) = ψK' x := fun x hx ↦ by
    have hex : ∃ x' : Fin nK → ℝ,
        ({x'} : Finset (Fin nK → ℝ)) ∈ K'geom.toPreAbstractSimplicialComplex ∧ fV x' = fV x :=
      ⟨x, hx, rfl⟩
    simp only [ψM, hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    exact congrArg ψK' (hfV_vert_inj hch.1 hx hch.2)
  have hMabs : Mgeom.toPreAbstractSimplicialComplex =
      K'geom.toPreAbstractSimplicialComplex.map fV :=
    rfl
  have hψM_inj : Set.InjOn ψM
      {y | ({y} : Finset (Fin nL → ℝ)) ∈ Mgeom.toPreAbstractSimplicialComplex} := by
    intro y₁ hy₁ y₂ hy₂ heq
    rw [Set.mem_ofPred_eq, hMabs] at hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := singleton_mem_map_iff.mp hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := singleton_mem_map_iff.mp hy₂
    rw [hψM_apply x₁ hx₁, hψM_apply x₂ hx₂] at heq
    exact congrArg fV (hψK'_inj hx₁ hx₂ heq)
  have hMgeom_eq : Mgeom.toPreAbstractSimplicialComplex.map ψM =
      K'geom.toPreAbstractSimplicialComplex.map ψK' := by
    rw [hMabs, PreAbstractSimplicialComplex.map_map]
    exact PreAbstractSimplicialComplex.map_congr fun x hx ↦ hψM_apply x hx
  -- Hop 3: `Mgeom` to `Lgeom` in `Fin nL → ℝ`.
  obtain ⟨ψL, hψL_inj, hst2⟩ :=
    stellarEquivalent_of_same_space_transfer hMgeom_fin hLgeom_fin hMspace hψM_inj
  -- Combine into `StellarEquivalent (K.map f₀) (L.map (ψL ∘ embL))`.
  have hst_all : StellarEquivalent (K.map f₀) (L.map (ψL ∘ embL)) := by
    have hLgeom_eq : Lgeom.toPreAbstractSimplicialComplex.map ψL = L.map (ψL ∘ embL) := by
      rw [toPreAbstract_finiteGeomComplex, PreAbstractSimplicialComplex.map_map]
    rw [← hKgeom_eq, ← hLgeom_eq]
    exact hst1.trans (hMgeom_eq ▸ hst2)
  -- Step 5: Extend `ψL ∘ embL` on the finite vertex set of `L` to a global embedding `g₁ : κ ↪ ω`.
  have hembL_inj : Set.InjOn embL {k | ({k} : Finset κ) ∈ L} := finiteGeomEmb_injOn L eL
  have hψL_embL_inj : Set.InjOn (ψL ∘ embL) {k | ({k} : Finset κ) ∈ L} :=
    fun k₁ hk₁ k₂ hk₂ heq ↦ hembL_inj hk₁ hk₂ (hψL_inj
      (by rw [Set.mem_ofPred_eq, toPreAbstract_finiteGeomComplex]
          exact singleton_mem_map_iff.mpr ⟨k₁, hk₁, rfl⟩)
      (by rw [Set.mem_ofPred_eq, toPreAbstract_finiteGeomComplex]
          exact singleton_mem_map_iff.mpr ⟨k₂, hk₂, rfl⟩) heq)
  let SL : Finset κ := (finite_vertSet_of_finite_faces hLfin).toFinset
  have hSL_inj1 : Set.InjOn g₀ SL := g₀.injective.injOn
  have hSL_inj2 : Set.InjOn (ψL ∘ embL) SL := fun k₁ hk₁ k₂ hk₂ heq ↦
    hψL_embL_inj ((finite_vertSet_of_finite_faces hLfin).mem_toFinset.mp hk₁)
      ((finite_vertSet_of_finite_faces hLfin).mem_toFinset.mp hk₂) heq
  obtain ⟨π, hπ⟩ := exists_perm_agree_on_finset SL g₀ (ψL ∘ embL) hSL_inj1 hSL_inj2
  let g₁ : κ ↪ ω := g₀.trans π.toEmbedding
  have hLg₁ : L.map g₁ = L.map (ψL ∘ embL) :=
    PreAbstractSimplicialComplex.map_congr fun k hk ↦
      hπ k ((finite_vertSet_of_finite_faces hLfin).mem_toFinset.mpr hk)
  rw [← hLg₁] at hst_all
  exact ⟨ω, inferInstance, inferInstance, f₀, g₁, hst_all⟩

/-- **Alexander--Newman Edge-Move Theorem**: any two finite simplicial precomplexes with
piecewise-linearly homeomorphic geometric realizations can be transformed into one another (after
injective vertex relabelings into a common ambient vertex type of universe `max u v`) by a finite
sequence of elementary edge subdivisions (`IsEdgeSubdMove`) and valid edge contractions
(`IsContractibleEdgeMove`).

Proved directly under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`). -/
theorem exists_edgeMoveReachable_of_plHomeomorphic
    {ι : Type u} {κ : Type v}
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (hKfin : K.faces.Finite) (hLfin : L.faces.Finite)
    (hPL : PLHomeomorphic K L) :
    ∃ (ω : Type (max u v)) (_ : DecidableEq ω) (f : ι ↪ ω) (g : κ ↪ ω),
      EdgeMoveReachable (K.map f) (L.map g) := by
  obtain ⟨ω, _, _, f₀, g₁, hst⟩ :=
    exists_stellarEquivalent_of_plHomeomorphic hKfin hLfin hPL
  obtain ⟨g', hreach⟩ := exists_edgeMoveReachable_of_stellarEquivalent hKfin f₀ g₁ hst
  exact ⟨ω, inferInstance, f₀, g', hreach⟩

end RealizationAndMain

end PaperLib
