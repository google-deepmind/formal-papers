/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum
public import PaperLib.Combinatorics.Graph.Bipartite

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Binary Graft Matroids and Base-Case Isomorphisms

Given a multigraph `G : Graph α β` and a vertex subset `S ⊆ V(G)`, the **graft matroid**
`Matroid.graftMatroid G S` is the binary vector matroid on `insert none (some '' E(G))` extending
`G.cycleMatroid` by a single graft element `none` whose binary incidence vector is the indicator
of `S`.

This module establishes:
1. Basic properties (`Matroid.graftMatroid_ground`, `Matroid.isBinary_graftMatroid`,
   `Matroid.finite_graftMatroid`) and isomorphism transfer along graph equivalences.
2. Exact deletion and single-edge contraction formulas (`Matroid.graftMatroid_delete_image`,
   `Matroid.graftMatroid_delete_some`, `Matroid.graftMatroid_contract_some`) together with
   cardinality and parity preservation of the contracted graft set `Matroid.contractGraftSet`.
3. The two explicit base-case isomorphisms:
   - `Matroid.graftMatroid_K4_isIso_fano`: `graftMatroid K_4 Set.univ ≂ F_7`.
   - `Matroid.graftMatroid_W4_isIso_bondK33`: `graftMatroid W_4 {1, 2, 3, 4} ≂ M*(K_{3,3})`.
4. The binary graft-representation theorem (`Matroid.exists_graftMatroid_isIso_of_delete_graphic`):
   every finite `3`-connected non-graphic binary matroid `M` admitting an element `e₀ ∈ M.E` whose
   deletion `M ＼ {e₀}` is graphic is isomorphic to `graftMatroid G S` for a finite graph `G` with
   no isolated vertices, `G.cycleMatroid = M ＼ {e₀}`, and even `S ⊆ V(G)` with `4 ≤ S.ncard`.
-/

@[expose] public section

open Set Function Submodule
open scoped Graph Matrix

namespace Matroid

universe u v

/-! ### 1. Definition, Deletion, Contraction, and Graph-Equivalence Transfer -/

section GraftBasics

variable {α : Type u} {β : Type v}

/-- Binary incidence vector of an element of the graft matroid of `(G, S)`: `none` maps to the
indicator of `S`, while `some e` maps to `graphIncVec G e`. -/
noncomputable def graftVec (G : Graph α β) (S : Set α) : Option β → (α → ZMod 2) := by
  classical exact fun x ↦ match x with
    | none => fun v ↦ if v ∈ S then 1 else 0
    | some e => graphIncVec G e

/-- The binary graft matroid of a multigraph `G` with graft vertex set `S`, on ground set
`insert none (some '' E(G))`. -/
noncomputable def graftMatroid (G : Graph α β) (S : Set α) : Matroid (Option β) :=
  vectorMatroid (ZMod 2) (graftVec G S) (insert none (some '' E(G)))

/-- Unfolding characterization of `Matroid.graftMatroid`. -/
theorem graftMatroid_def (G : Graph α β) (S : Set α) :
    graftMatroid G S = vectorMatroid (ZMod 2) (graftVec G S) (insert none (some '' E(G))) := rfl

/-- Evaluation of `graftVec` at `none`. -/
@[simp]
theorem graftVec_none (G : Graph α β) (S : Set α) (v : α) :
    graftVec G S none v = (by classical exact if v ∈ S then 1 else 0) := by
  classical rfl

/-- Evaluation of `graftVec` at `some e`. -/
@[simp]
theorem graftVec_some (G : Graph α β) (S : Set α) (e : β) :
    graftVec G S (some e) = graphIncVec G e := by
  classical rfl

/-- The ground set of `graftMatroid G S` is `insert none (some '' E(G))`. -/
@[simp, grind =]
theorem graftMatroid_ground (G : Graph α β) (S : Set α) :
    (graftMatroid G S).E = insert none (some '' E(G)) := rfl

/-- Every graft matroid is binary. -/
theorem isBinary_graftMatroid (G : Graph α β) (S : Set α) : (graftMatroid G S).IsBinary :=
  vectorMatroid_isRepresentableOver (ZMod 2) (graftVec G S) _

/-- If `E(G)` is finite, then `graftMatroid G S` is a finite matroid. -/
theorem finite_graftMatroid (G : Graph α β) [Finite E(G)] (S : Set α) :
    (graftMatroid G S).Finite :=
  ⟨((Set.toFinite E(G)).image some).insert none⟩

private lemma vectorMatroid_eq_of_eqOn {K : Type*} [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] {γ : Type*} {E : Set γ} {v₁ v₂ : γ → V} (h : EqOn v₁ v₂ E) :
    vectorMatroid K v₁ E = vectorMatroid K v₂ E :=
  ext_indep rfl fun I hIE ↦ by
    rw [vectorMatroid_ground] at hIE
    rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
    have hfun : (fun x : I ↦ v₁ x.val) = (fun x : I ↦ v₂ x.val) := funext fun x ↦ h (hIE x.property)
    change LinearIndependent K (fun x : I ↦ v₁ x.val) ↔ LinearIndependent K (fun x : I ↦ v₂ x.val)
    rw [hfun]

private lemma vectorMatroid_eq_of_linearMap_inj {K : Type*} [DivisionRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {γ : Type*} (L : V →ₗ[K] W) (hL : LinearMap.ker L = ⊥) (v : γ → V) (E : Set γ) :
    vectorMatroid K (L ∘ v) E = vectorMatroid K v E :=
  ext_indep rfl fun I hIE ↦ by
    rw [vectorMatroid_ground] at hIE
    rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
    exact LinearMap.linearIndependent_iff L hL

/-- Two vector matroids over the same division ring are isomorphic if there is a bijection between
their ground sets intertwined by an injective linear map on their vector representations. -/
theorem vectorMatroid_isIso_of_equiv {K : Type*} [DivisionRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {γ₁ γ₂ : Type*} {E₁ : Set γ₁} {E₂ : Set γ₂} {v₁ : γ₁ → V} {v₂ : γ₂ → W}
    (e : E₁ ≃ E₂) (L : V →ₗ[K] W) (hL : LinearMap.ker L = ⊥)
    (hcomm : ∀ x : E₁, L (v₁ x.val) = v₂ (e x).val) :
    (vectorMatroid K v₁ E₁).IsIso (vectorMatroid K v₂ E₂) := by
  let M₁ := vectorMatroid K v₁ E₁
  let M₂ := vectorMatroid K v₂ E₂
  let e' : M₁.E ≃ M₂.E := e
  refine ⟨⟨e', ext_indep (by rw [mapEquiv_ground_eq, restrictSubtype_ground,
      restrictSubtype_ground, image_univ, Equiv.range_eq_univ]) fun J _ ↦ ?_⟩⟩
  rw [mapEquiv_indep_iff, restrictSubtype_indep_iff, restrictSubtype_indep_iff,
    vectorMatroid_indep_iff, vectorMatroid_indep_iff]
  have hsub₁ : (Subtype.val : M₁.E → γ₁) '' (e'.symm '' J) ⊆ E₁ := Subtype.coe_image_subset E₁ _
  have hsub₂ : (Subtype.val : M₂.E → γ₂) '' J ⊆ E₂ := Subtype.coe_image_subset E₂ J
  let g₁ : J ≃ ↑((Subtype.val : M₁.E → γ₁) '' (e'.symm '' J)) :=
    { toFun := fun y ↦ ⟨(e'.symm y.val).val, ⟨e'.symm y.val, ⟨y.val, y.property, rfl⟩, rfl⟩⟩
      invFun := fun x ↦ ⟨e' ⟨x.val, hsub₁ x.property⟩, by
        obtain ⟨a, ⟨b, hbJ, rfl⟩, hval⟩ := x.property
        have hEq : (⟨x.val, hsub₁ x.property⟩ : M₁.E) = e'.symm b := Subtype.ext hval.symm
        rw [hEq, Equiv.apply_symm_apply]; exact hbJ⟩
      left_inv := fun y ↦ Subtype.ext (Equiv.apply_symm_apply e' y.val)
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val
            (Equiv.symm_apply_apply e' ⟨x.val, hsub₁ x.property⟩)) }
  let g₂ : J ≃ ↑((Subtype.val : M₂.E → γ₂) '' J) :=
    { toFun := fun y ↦ ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩
      invFun := fun x ↦ ⟨⟨x.val, hsub₂ x.property⟩, by
        obtain ⟨a, haJ, hval⟩ := x.property
        have hEq : (⟨x.val, hsub₂ x.property⟩ : M₂.E) = a := Subtype.ext hval.symm
        rwa [hEq]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : (fun y : J ↦ L (v₁ (g₁ y).val)) =
      (fun x : ↑((Subtype.val : M₂.E → γ₂) '' J) ↦ v₂ x.val) ∘ g₂ :=
    funext fun y ↦ by
      change L (v₁ (e.symm y.val).val) = v₂ y.val.val
      have h1 := hcomm (e.symm y.val)
      rwa [Equiv.apply_symm_apply e y.val] at h1
  have hiff : LinearIndepOn K v₁ ((Subtype.val : M₁.E → γ₁) '' (e'.symm '' J)) ↔
      LinearIndepOn K v₂ ((Subtype.val : M₂.E → γ₂) '' J) :=
    calc LinearIndepOn K v₁ ((Subtype.val : M₁.E → γ₁) '' (e'.symm '' J))
        ↔ LinearIndependent K (fun y : J ↦ v₁ (g₁ y).val) := (linearIndependent_equiv g₁).symm
      _ ↔ LinearIndependent K (fun y : J ↦ L (v₁ (g₁ y).val)) :=
          (LinearMap.linearIndependent_iff L hL).symm
      _ ↔ LinearIndependent K
            ((fun x : ↑((Subtype.val : M₂.E → γ₂) '' J) ↦ v₂ x.val) ∘ g₂) := by rw [hcomp]
      _ ↔ LinearIndepOn K v₂ ((Subtype.val : M₂.E → γ₂) '' J) := linearIndependent_equiv g₂
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hsub₂, hiff.mp h⟩, fun ⟨_, h⟩ ↦ ⟨hsub₁, hiff.mpr h⟩⟩

/-- Deleting a set of graph edges `D` from `graftMatroid G S` yields
`graftMatroid (G.deleteEdges D) S`. -/
theorem graftMatroid_delete_image (G : Graph α β) (S : Set α) (D : Set β) :
    (graftMatroid G S) ＼ (some '' D) = graftMatroid (G.deleteEdges D) S := by
  have hE : insert none (some '' E(G)) \ (some '' D) =
      insert none (some '' E(G.deleteEdges D)) := by
    ext x; rcases x with _ | e <;> simp [Graph.edgeSet_deleteEdges]
  rw [graftMatroid_def, vectorMatroid_delete, hE, graftMatroid_def]
  refine vectorMatroid_eq_of_eqOn fun x hx ↦ ?_
  rcases hx with rfl | ⟨e, he, rfl⟩
  · rfl
  · simp only [graftVec_some]
    obtain ⟨u, w, huw⟩ := (G.deleteEdges D).exists_isLink_of_mem_edgeSet he
    ext v; rw [graphIncVec_of_isLink ((Graph.deleteEdges_isLink ..).mp huw).1,
      graphIncVec_of_isLink huw]

/-- Deleting a single graph edge `f` from `graftMatroid G S` yields
`graftMatroid (G.deleteEdges {f}) S`. -/
theorem graftMatroid_delete_some (G : Graph α β) (S : Set α) (f : β) :
    (graftMatroid G S) ＼ {some f} = graftMatroid (G.deleteEdges {f}) S := by
  simpa only [image_singleton] using graftMatroid_delete_image G S {f}

/-- Vertex identification under contracting a single edge `f` linking `u` and `v`. -/
theorem contractProj_singleton_eq_iff {G : Graph α β} {f : β} {u v x y : α}
    (huv : G.IsLink f u v) (hx : x ∈ V(G)) :
    G.contractProj {f} x = G.contractProj {f} y ↔
      x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  constructor
  · intro hr; obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b c g hgab r ih =>
      have hlink : G.IsLink f a b := (hgab.1 : g = f) ▸ hgab.2
      rcases hlink.left_eq_or_eq huv with rfl | rfl <;>
        rcases hlink.right_eq_or_eq huv with rfl | rfl
      · exact ih hgab.2.right_mem
      · rcases ih huv.right_mem with rfl | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, h2⟩)
        · exact Or.inl h2.symm
      · rcases ih huv.left_mem with rfl | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl h2.symm
        · exact Or.inr (Or.inr ⟨rfl, h2⟩)
      · exact ih hgab.2.right_mem
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Graph.Reachable.refl hx
    · exact Graph.IsLink.reachable (e := f) ⟨rfl, huv⟩
    · exact Graph.IsLink.reachable (e := f) ⟨rfl, huv.symm⟩

/-- The graft vertex set obtained after contracting a single edge `f` linking `u` and `v`, where
the merged vertex lies in the new graft set iff `u` and `v` have opposite membership in `S`. -/
noncomputable def contractGraftSet (G : Graph α β) (S : Set α) (f : β) (u v : α) :
    Set (Quotient (G.contractSetoid {f})) := by
  classical exact (G.contractProj {f} '' (S \ {u, v})) ∪
    if (u ∈ S) ≠ (v ∈ S) then {G.contractProj {f} u} else ∅

/-- Unfolded characterization of `Matroid.contractGraftSet`. -/
theorem contractGraftSet_def (G : Graph α β) (S : Set α) (f : β) (u v : α) :
    contractGraftSet G S f u v =
      (G.contractProj {f} '' (S \ {u, v})) ∪
        (by classical exact if (u ∈ S) ≠ (v ∈ S) then {G.contractProj {f} u} else ∅) := by
  classical rfl

private lemma graftVec_eq_zero_of_notMem {G : Graph α β} {S : Set α} (hS : S ⊆ V(G))
    (x : Option β) {v : α} (hv : v ∉ V(G)) : graftVec G S x v = 0 := by
  classical
  rcases x with _ | e
  · simp only [graftVec_none, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun hvS ↦ hv (hS hvS)
  · simp only [graftVec_some]
    by_cases he : e ∈ E(G)
    · obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
      rw [graphIncVec_of_isLink hab]
      simp [show v ≠ a from fun h ↦ hv (h ▸ hab.left_mem),
        show v ≠ b from fun h ↦ hv (h ▸ hab.right_mem)]
    · exact graphIncVec_of_notMem he v

private lemma graftMatroid_eq_restrict_verts {G : Graph α β} {S : Set α} (hS : S ⊆ V(G)) :
    graftMatroid G S =
      vectorMatroid (ZMod 2) (fun x (v : V(G)) ↦ graftVec G S x v.val)
        (insert none (some '' E(G))) := by
  classical
  let L : (V(G) → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2) :=
    { toFun := fun g a ↦ if ha : a ∈ V(G) then g ⟨a, ha⟩ else 0
      map_add' := fun _ _ ↦ funext fun a ↦ by by_cases ha : a ∈ V(G) <;> simp [ha]
      map_smul' := fun _ _ ↦ funext fun a ↦ by by_cases ha : a ∈ V(G) <;> simp [ha] }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ hEq ↦
    funext fun v ↦ by simpa [L, v.property] using congr_fun hEq v.val
  have hcomp : graftVec G S = L ∘ (fun x (v : V(G)) ↦ graftVec G S x v.val) := by
    ext x a; by_cases ha : a ∈ V(G)
    · simp [L, ha]
    · simp [L, ha, graftVec_eq_zero_of_notMem hS x ha]
  conv_lhs => rw [graftMatroid_def, hcomp]
  exact vectorMatroid_eq_of_linearMap_inj L hker _ _

/-- Contracting a single non-loop edge `f` linking `u` and `v` in `graftMatroid G S` (with
`S ⊆ V(G)`) equals `graftMatroid (G.contractEdges {f}) (contractGraftSet G S f u v)`. -/
theorem graftMatroid_contract_some (G : Graph α β) {S : Set α} (hS : S ⊆ V(G))
    {f : β} {u v : α} (huv : G.IsLink f u v) (hne : u ≠ v) :
    (graftMatroid G S) ／ {some f} =
      graftMatroid (G.contractEdges {f}) (contractGraftSet G S f u v) := by
  classical
  let π := G.contractProj {f}
  let S' : Set (Quotient (G.contractSetoid {f})) :=
    (π '' (S \ {u, v})) ∪ if (u ∈ S) ≠ (v ∈ S) then {π u} else ∅
  have hS'_eq : contractGraftSet G S f u v = S' := by
    rw [contractGraftSet_def]
  rw [hS'_eq]
  have hπuv : π u = π v :=
    (contractProj_singleton_eq_iff huv huv.left_mem).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hπ_eq_u : ∀ z : V(G), π z.val = π u ↔ z.val = u ∨ z.val = v := fun z ↦
    ⟨fun h ↦ by
      rcases (contractProj_singleton_eq_iff huv z.property).mp h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inr h1,
     by rintro (h | h); exacts [congr_arg π h, (congr_arg π h).trans hπuv.symm]⟩
  have hS'_sub : S' ⊆ V(G.contractEdges {f}) := by
    rw [Graph.vertexSet_contractEdges]
    rintro q (⟨a, ha, rfl⟩ | hq)
    · exact ⟨a, hS ha.1, rfl⟩
    · split_ifs at hq with hc
      · rw [mem_singleton_iff.mp hq]; exact ⟨u, huv.left_mem, rfl⟩
      · exact hq.elim
  let w : Option β → (V(G) → ZMod 2) := fun x z ↦ graftVec G S x z.val
  let Ψ : (V(G) → ZMod 2) →ₗ[ZMod 2] (Quotient (G.contractSetoid {f}) → ZMod 2) :=
    { toFun := fun g q ↦
        if q = π u then g ⟨u, huv.left_mem⟩ + g ⟨v, huv.right_mem⟩
        else if h : ∃ z : V(G), π z.val = q then g (Classical.choose h) else 0
      map_add' := fun _ _ ↦ funext fun q ↦ by
        by_cases hqu : q = π u
        · simp only [hqu, ↓reduceIte, Pi.add_apply]; ring
        · by_cases hex : ∃ z : V(G), π z.val = q
          · simp only [hqu, ↓reduceIte, hex, ↓reduceDIte, Pi.add_apply]
          · simp only [hqu, ↓reduceIte, hex, ↓reduceDIte, Pi.add_apply, add_zero]
      map_smul' := fun _ _ ↦ funext fun q ↦ by
        by_cases hqu : q = π u
        · simp only [hqu, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · by_cases hex : ∃ z : V(G), π z.val = q
          · simp only [hqu, ↓reduceIte, hex, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]
          · simp only [hqu, ↓reduceIte, hex, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, mul_zero] }
  have hΨ_not : ∀ g q, (¬ ∃ z : V(G), π z.val = q) → Ψ g q = 0 := fun g q hex ↦ by
    have hqu : q ≠ π u := fun h ↦ hex ⟨⟨u, huv.left_mem⟩, h.symm⟩
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, hqu, ↓reduceIte, hex, ↓reduceDIte]
  have hΨ_proj : ∀ (g : V(G) → ZMod 2) (z : V(G)),
      Ψ g (π z.val) =
        if z.val = u ∨ z.val = v then g ⟨u, huv.left_mem⟩ + g ⟨v, huv.right_mem⟩ else g z := by
    intro g z
    by_cases hzu : z.val = u ∨ z.val = v
    · simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, (hπ_eq_u z).mpr hzu, hzu, ↓reduceIte]
    · have hqne : π z.val ≠ π u := fun h ↦ hzu ((hπ_eq_u z).mp h)
      have hex : ∃ y : V(G), π y.val = π z.val := ⟨z, rfl⟩
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, hqne, hzu, ↓reduceIte, hex, ↓reduceDIte]
      congr 1
      rcases (contractProj_singleton_eq_iff huv (Classical.choose hex).property).mp
          (Classical.choose_spec hex) with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Subtype.ext h1
      · exact (hzu (Or.inr h2)).elim
      · exact (hzu (Or.inl h2)).elim
  have hwf : ∀ z : V(G),
      w (some f) z = (if z.val = u then 1 else 0) + (if z.val = v then 1 else 0) :=
    fun z ↦ by simp only [w, graftVec_some, graphIncVec_of_isLink huv]
  have hker : LinearMap.ker Ψ =
      span (ZMod 2) (w '' ({some f} ∩ insert none (some '' E(G)))) := by
    rw [inter_eq_left.mpr
        (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_image_of_mem _ huv.edge_mem))),
      image_singleton]
    apply le_antisymm
    · intro g hg; rw [LinearMap.mem_ker] at hg; rw [Submodule.mem_span_singleton]
      refine ⟨g ⟨u, huv.left_mem⟩, funext fun z ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hwf z]
      by_cases hzu : z.val = u
      · simp only [hzu, hne, ↓reduceIte, add_zero, mul_one]
        exact congr_arg g (show (⟨u, huv.left_mem⟩ : V(G)) = z from Subtype.ext hzu.symm)
      · by_cases hzv : z.val = v
        · have h0 : g ⟨u, huv.left_mem⟩ + g ⟨v, huv.right_mem⟩ = 0 := by
            simpa [Ψ] using congr_fun hg (π u)
          have hguv : g ⟨u, huv.left_mem⟩ = g ⟨v, huv.right_mem⟩ :=
            (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ h0
          simp only [hzv, Ne.symm hne, ↓reduceIte, zero_add, mul_one, hguv]
          exact congr_arg g (show (⟨v, huv.right_mem⟩ : V(G)) = z from Subtype.ext hzv.symm)
        · have h0 : g z = 0 := by
            have := congr_fun hg (π z.val)
            rw [hΨ_proj] at this; simpa [hzu, hzv] using this
          simp [hzu, hzv, h0]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; ext q
      by_cases hex : ∃ z : V(G), π z.val = q
      · obtain ⟨z, rfl⟩ := hex; rw [hΨ_proj]
        by_cases hzu : z.val = u ∨ z.val = v
        · simp only [hzu, ↓reduceIte, hwf, hne, Ne.symm hne, add_zero, zero_add, Pi.zero_apply]
          exact (by decide : (1 : ZMod 2) + 1 = 0)
        · push Not at hzu; simp [hzu.1, hzu.2, hwf]
      · exact hΨ_not _ q hex
  have hground : insert none (some '' E(G)) \ {some f} =
      insert none (some '' E(G.contractEdges {f})) := by
    ext x; rcases x with _ | e <;> simp [Graph.edgeSet_contractEdges]
  have hΨ_eq : EqOn (Ψ ∘ w) (graftVec (G.contractEdges {f}) S')
      (insert none (some '' E(G.contractEdges {f}))) := by
    rintro x (rfl | ⟨e, he, rfl⟩)
    · ext q; simp only [comp_apply, graftVec_none]
      by_cases hex : ∃ z : V(G), π z.val = q
      · obtain ⟨z, rfl⟩ := hex; rw [hΨ_proj]
        by_cases hzu : z.val = u ∨ z.val = v
        · have hmem : π z.val ∈ S' ↔ (u ∈ S) ≠ (v ∈ S) := by
            rw [(hπ_eq_u z).mpr hzu]; constructor
            · rintro (⟨a, ⟨haS, hauv⟩, hπa⟩ | hq)
              · exact (((hπ_eq_u ⟨a, hS haS⟩).mp hπa).elim
                  (fun h ↦ hauv (Or.inl h)) (fun h ↦ hauv (Or.inr h))).elim
              · by_contra hnc; simp [hnc] at hq
            · intro hc; exact Or.inr (by simp [hc])
          simp only [hzu, ↓reduceIte, w, graftVec_none, hmem]
          by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
          · simp only [huS, hvS, ↓reduceIte, ne_eq, not_true_eq_false]; decide
          · simp [huS, hvS]
          · simp [huS, hvS]
          · simp [huS, hvS]
        · have hmem : π z.val ∈ S' ↔ z.val ∈ S :=
            ⟨by rintro (⟨a, ⟨haS, hauv⟩, hπa⟩ | hq)
                · rcases (contractProj_singleton_eq_iff huv (hS haS)).mp hπa with
                    h1 | ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact h1 ▸ haS
                  · exact (hauv (Or.inl h1)).elim
                  · exact (hauv (Or.inr h1)).elim
                · split_ifs at hq with hc
                  · exact (hzu ((hπ_eq_u z).mp hq)).elim
                  · exact hq.elim,
             fun hzS ↦ Or.inl ⟨z.val, ⟨hzS, hzu⟩, rfl⟩⟩
          simp [hzu, w, hmem]
      · have hqnot : q ∉ S' := fun hq ↦ by
          have hqV := hS'_sub hq; rw [Graph.vertexSet_contractEdges] at hqV
          obtain ⟨z, hzV, rfl⟩ := hqV; exact hex ⟨⟨z, hzV⟩, rfl⟩
        rw [hΨ_not _ q hex]; simp [hqnot]
    · simp only [comp_apply, graftVec_some]
      obtain ⟨q₁, q₂, hq⟩ := (G.contractEdges {f}).exists_isLink_of_mem_edgeSet he
      obtain ⟨a, b, hab, -, rfl, rfl⟩ := (G.contractEdges_isLink {f} e q₁ q₂).mp hq
      have hδ : ∀ z : V(G),
          Ψ (fun t : V(G) ↦ if t.val = z.val then (1 : ZMod 2) else 0) =
            fun q ↦ if q = π z.val then 1 else 0 := fun z ↦ funext fun q ↦ by
        by_cases hex : ∃ t : V(G), π t.val = q
        · obtain ⟨t, rfl⟩ := hex; rw [hΨ_proj]
          by_cases htu : t.val = u ∨ t.val = v
          · simp only [htu, ↓reduceIte, (hπ_eq_u t).mpr htu]
            by_cases hzu : z.val = u
            · simp [hzu, Ne.symm hne]
            · by_cases hzv : z.val = v
              · simp [hzv, hne, hπuv]
              · have hne' : π u ≠ π z.val := fun h ↦ ((hπ_eq_u z).mp h.symm).elim hzu hzv
                simp [Ne.symm hzu, Ne.symm hzv, hne']
          · simp only [htu, ↓reduceIte]
            have hiff : t.val = z.val ↔ π t.val = π z.val :=
              ⟨congr_arg π, fun h ↦ by
                rcases (contractProj_singleton_eq_iff huv t.property).mp h with h1 | ⟨h1, _⟩ |
                    ⟨h1, _⟩
                · exact h1
                · exact (htu (Or.inl h1)).elim
                · exact (htu (Or.inr h1)).elim⟩
            simp [hiff]
        · have hne' : q ≠ π z.val := fun h ↦ hex ⟨z, h.symm⟩
          rw [hΨ_not _ q hex]; simp [hne']
      have hw_eq : w (some e) =
          (fun t : V(G) ↦ if t.val = a then (1 : ZMod 2) else 0) +
            (fun t : V(G) ↦ if t.val = b then (1 : ZMod 2) else 0) :=
        funext fun t ↦ by simp only [w, graftVec_some, graphIncVec_of_isLink hab, Pi.add_apply]
      rw [hw_eq, map_add, hδ ⟨a, hab.left_mem⟩, hδ ⟨b, hab.right_mem⟩]
      ext q; simp only [Pi.add_apply, graphIncVec_of_isLink hq]; congr 1 <;> split_ifs <;> rfl
  rw [graftMatroid_eq_restrict_verts hS, vectorMatroid_contract, hground, ← hker]
  let eQ := Submodule.liftQ (LinearMap.ker Ψ) Ψ le_rfl
  have heQ_ker : LinearMap.ker eQ = ⊥ := LinearMap.ker_eq_bot.mpr fun x y hxy ↦
    Quotient.inductionOn₂ x y (fun a b hab ↦
      (Submodule.Quotient.eq (LinearMap.ker Ψ)).mpr (by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hab)) hxy
  rw [← vectorMatroid_eq_of_linearMap_inj eQ heQ_ker,
    show eQ ∘ (Submodule.mkQ (LinearMap.ker Ψ) ∘ w) = Ψ ∘ w from funext fun _ ↦ rfl,
    graftMatroid_def]
  exact vectorMatroid_eq_of_eqOn hΨ_eq

/-- Basic properties of `contractGraftSet G S f u v`: it is contained in
`V(G.contractEdges {f})`, drops in cardinality by `2` iff both endpoints lie in `S` (and
otherwise preserves cardinality), and preserves even cardinality. -/
theorem contractGraftSet_props {G : Graph α β} {S : Set α} (hS : S ⊆ V(G))
    (hSfin : S.Finite) {f : β} {u v : α} (huv : G.IsLink f u v) (hne : u ≠ v) :
    contractGraftSet G S f u v ⊆ V(G.contractEdges {f}) ∧
      ((u ∈ S ∧ v ∈ S) → (contractGraftSet G S f u v).ncard = S.ncard - 2) ∧
      (¬ (u ∈ S ∧ v ∈ S) → (contractGraftSet G S f u v).ncard = S.ncard) ∧
      (Even S.ncard → Even (contractGraftSet G S f u v).ncard) := by
  classical
  let π := G.contractProj {f}; let S₀ : Set α := S \ {u, v}
  have hEq : contractGraftSet G S f u v =
      (π '' S₀) ∪ (if (u ∈ S) ≠ (v ∈ S) then {π u} else ∅) := by
    rw [contractGraftSet_def]
  rw [hEq]
  have hS'_sub : (π '' S₀) ∪ (if (u ∈ S) ≠ (v ∈ S) then {π u} else ∅) ⊆
      V(G.contractEdges {f}) := by
    rw [Graph.vertexSet_contractEdges]
    rintro q (⟨a, ha, rfl⟩ | hq)
    · exact ⟨a, hS ha.1, rfl⟩
    · split_ifs at hq with hc
      · rw [mem_singleton_iff.mp hq]; exact ⟨u, huv.left_mem, rfl⟩
      · exact hq.elim
  have hinj : InjOn π S₀ := fun a ha _ _ hπ ↦ by
    rcases (contractProj_singleton_eq_iff huv (hS ha.1)).mp hπ with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact (ha.2 (Or.inl h1)).elim
    · exact (ha.2 (Or.inr h1)).elim
  have hnotmem : π u ∉ π '' S₀ := by
    rintro ⟨a, ha, hπ⟩
    rcases (contractProj_singleton_eq_iff huv (hS ha.1)).mp hπ with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha.2 (Or.inl h1)
    · exact ha.2 (Or.inl h1)
    · exact ha.2 (Or.inr h1)
  have himg_card : (π '' S₀).ncard = S₀.ncard := hinj.ncard_image
  have hcard : ((π '' S₀) ∪ (if (u ∈ S) ≠ (v ∈ S) then {π u} else ∅)).ncard =
      if u ∈ S ∧ v ∈ S then S.ncard - 2 else S.ncard := by
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · have hne' : ¬ ((u ∈ S) ≠ (v ∈ S)) := by simp [huS, hvS]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', union_empty,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨huS, hvS⟩ h, himg_card]
      have h1 : S₀ = (S \ {u}) \ {v} := by ext a; simp [S₀]; tauto
      have hc1 := Set.ncard_sdiff_singleton_add_one (⟨hvS, hne.symm⟩ : v ∈ S \ {u}) hSfin.sdiff
      have hc2 := Set.ncard_sdiff_singleton_add_one huS hSfin
      rw [h1]; omega
    · have hne' : (u ∈ S) ≠ (v ∈ S) := by simp [huS, hvS]
      have h1 : S₀ = S \ {u} := by
        ext a; simp only [S₀, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Or.inl h)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, by rintro (rfl | rfl); exacts [h2 rfl, hvS h1]⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hne' h, union_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hvS,
        Set.ncard_insert_of_notMem hnotmem (hSfin.sdiff.image π), himg_card, h1,
        Set.ncard_sdiff_singleton_add_one huS hSfin]
    · have hne' : (u ∈ S) ≠ (v ∈ S) := by simp [huS, hvS]
      have h1 : S₀ = S \ {v} := by
        ext a; simp only [S₀, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Or.inr h)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, by rintro (rfl | rfl); exacts [huS h1, h2 rfl]⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hne' h, union_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 huS,
        Set.ncard_insert_of_notMem hnotmem (hSfin.sdiff.image π), himg_card, h1,
        Set.ncard_sdiff_singleton_add_one hvS hSfin]
    · have hne' : ¬ ((u ∈ S) ≠ (v ∈ S)) := by simp [huS, hvS]
      have h1 : S₀ = S := by
        ext a; simp only [S₀, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rintro (rfl | rfl); exacts [huS h, hvS h]⟩⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', union_empty,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 huS, himg_card, h1]
  refine ⟨hS'_sub, fun hboth ↦ by rw [hcard]; simp [hboth], fun hnot ↦ by rw [hcard]; simp [hnot],
    fun heven ↦ ?_⟩
  rw [hcard]; split_ifs with hboth
  · obtain ⟨k, hk⟩ := heven
    have h2 : 2 ≤ S.ncard := by
      have := Set.ncard_le_ncard (pair_subset hboth.1 hboth.2) hSfin
      rwa [Set.ncard_pair hne] at this
    exact ⟨k - 1, by omega⟩
  · exact heven

/-- A graph equivalence preserving graft-vertex membership induces an isomorphism of binary graft
matroids. -/
theorem graftMatroid_isIso_of_graphEquiv {α₁ α₂ β₁ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {S₁ : Set α₁} {S₂ : Set α₂}
    (hS₁ : S₁ ⊆ V(G₁)) (hS₂ : S₂ ⊆ V(G₂)) (eV : V(G₁) ≃ V(G₂)) (eE : E(G₁) ≃ E(G₂))
    (hlink : ∀ (e : E(G₁)) (x y : V(G₁)),
      G₁.IsLink e.val x.val y.val ↔ G₂.IsLink (eE e).val (eV x).val (eV y).val)
    (hS : ∀ x : V(G₁), x.val ∈ S₁ ↔ (eV x).val ∈ S₂) :
    (graftMatroid G₁ S₁).IsIso (graftMatroid G₂ S₂) := by
  classical
  rw [graftMatroid_eq_restrict_verts hS₁, graftMatroid_eq_restrict_verts hS₂]
  let eOpt : ↑(insert (none : Option β₁) (some '' E(G₁))) ≃
      ↑(insert (none : Option β₂) (some '' E(G₂))) :=
    { toFun := fun x ↦ match x with
        | ⟨none, _⟩ => ⟨none, mem_insert _ _⟩
        | ⟨some e, he⟩ =>
          have he₁ : e ∈ E(G₁) := by simpa using he
          ⟨some (eE ⟨e, he₁⟩).val, mem_insert_of_mem _ (mem_image_of_mem _ (eE ⟨e, he₁⟩).property)⟩
      invFun := fun y ↦ match y with
        | ⟨none, _⟩ => ⟨none, mem_insert _ _⟩
        | ⟨some e, he⟩ =>
          have he₂ : e ∈ E(G₂) := by simpa using he
          ⟨some (eE.symm ⟨e, he₂⟩).val,
            mem_insert_of_mem _ (mem_image_of_mem _ (eE.symm ⟨e, he₂⟩).property)⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        rcases x with _ | e
        · rfl
        · exact Subtype.ext (by simp)
      right_inv := fun ⟨y, _⟩ ↦ by
        rcases y with _ | e
        · rfl
        · exact Subtype.ext (by simp) }
  let L : (V(G₁) → ZMod 2) →ₗ[ZMod 2] (V(G₂) → ZMod 2) :=
    { toFun := fun g y ↦ g (eV.symm y), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ hEq ↦
    funext fun x ↦ by simpa [L] using congr_fun hEq (eV x)
  refine vectorMatroid_isIso_of_equiv eOpt L hker ?_
  rintro ⟨_ | e, he⟩
  · ext y; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, eOpt, Equiv.coe_fn_mk, graftVec_none]
    have hiff := hS (eV.symm y); simp only [Equiv.apply_symm_apply] at hiff; simp [hiff]
  · have he₁ : e ∈ E(G₁) := by simpa using he
    obtain ⟨u, w, huw⟩ := G₁.exists_isLink_of_mem_edgeSet he₁
    have huw₂ := (hlink ⟨e, he₁⟩ ⟨u, huw.left_mem⟩ ⟨w, huw.right_mem⟩).mp huw
    ext y; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, eOpt, Equiv.coe_fn_mk, graftVec_some]
    rw [graphIncVec_of_isLink huw, graphIncVec_of_isLink huw₂]
    have hEqV : ∀ (z : V(G₁)), (eV.symm y).val = z.val ↔ y.val = (eV z).val := fun z ↦
      ⟨fun h ↦ by have : eV.symm y = z := Subtype.ext h; rw [← Equiv.apply_symm_apply eV y, this],
       fun h ↦ by have : y = eV z := Subtype.ext h; rw [this, Equiv.symm_apply_apply]⟩
    simp only [hEqV ⟨u, huw.left_mem⟩, hEqV ⟨w, huw.right_mem⟩]

end GraftBasics

/-! ### 2. Explicit Base-Case Isomorphisms (`K_4 → F_7` and `W_4 → M*(K_{3,3})`) -/

section BaseCases

/-- Adjacency predicate for the `4`-wheel simple graph `W_4` on `Fin 5`. -/
def wheel4Adj (i j : Fin 5) : Prop :=
  (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 1) ∨ (i = 1 ∧ j = 4)

/-- Computable decidability of `wheel4Adj`. -/
instance (i j : Fin 5) : Decidable (wheel4Adj i j) := by unfold wheel4Adj; infer_instance

/-- The `4`-wheel simple graph `W_4` on `Fin 5`: hub `0` adjacent to rim `{1, 2, 3, 4}` with
rim `4`-cycle `1 - 2 - 3 - 4 - 1`. -/
def wheel4SimpleGraph : SimpleGraph (Fin 5) where
  Adj := wheel4Adj
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

/-- Explicit characterization of adjacency in `wheel4SimpleGraph`. -/
lemma wheel4SimpleGraph_adj_iff (i j : Fin 5) :
    wheel4SimpleGraph.Adj i j ↔
      (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 1) ∨ (i = 1 ∧ j = 4) :=
  Iff.rfl

/-- The graft matroid of `K_4` with all `4` vertices grafted is isomorphic to the Fano matroid
`fanoMatroid`. -/
theorem graftMatroid_K4_isIso_fano :
    (graftMatroid (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) Set.univ).IsIso
      fanoMatroid := by
  let K4 := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  let φ : Fin 7 → Option (Sym2 (Fin 4))
    | 0 => some s(0, 3) | 1 => some s(1, 3) | 2 => some s(2, 3)
    | 3 => some s(0, 1) | 4 => some s(1, 2) | 5 => some s(0, 2) | 6 => none
  have hφ_mem : ∀ i : Fin 7, φ i ∈ insert (none : Option (Sym2 (Fin 4))) (some '' E(K4)) := by
    intro i; fin_cases i
    all_goals first
      | exact mem_insert _ _
      | exact mem_insert_of_mem _ (mem_image_of_mem _ (by rw [Graph.edgeSet_ofSimpleGraph]; decide))
  have hφ_surj : ∀ x ∈ insert (none : Option (Sym2 (Fin 4))) (some '' E(K4)), ∃ i, φ i = x := by
    rintro (_ | e) hx
    · exact ⟨6, rfl⟩
    · have he : e ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet := by
        simpa [K4, Graph.edgeSet_ofSimpleGraph] using hx
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [SimpleGraph.mem_edgeSet] using he
        fin_cases a <;> fin_cases b
        all_goals first
          | exact (hab rfl).elim
          | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
          | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
  let e : (Set.univ : Set (Fin 7)) ≃ ↑(insert (none : Option (Sym2 (Fin 4))) (some '' E(K4))) :=
    Equiv.ofBijective (fun i ↦ ⟨φ i.val, hφ_mem i.val⟩)
      ⟨fun _ _ h ↦ Subtype.ext ((by decide : Injective φ) (Subtype.mk.inj h)),
       fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := hφ_surj x hx; ⟨⟨i, trivial⟩, Subtype.ext hi⟩⟩
  let L : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun u ↦ ![u 0, u 1, u 2, u 0 + u 1 + u 2]
      map_add' := fun _ _ ↦ by
        ext k; fin_cases k <;> simp [add_assoc, add_comm, add_left_comm]
      map_smul' := fun _ _ ↦ by
        ext k; fin_cases k <;> simp [mul_add] }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ hEq ↦ by
    ext k; fin_cases k
    · simpa [L] using congr_fun hEq 0
    · simpa [L] using congr_fun hEq 1
    · simpa [L] using congr_fun hEq 2
  have hlink : ∀ (a b : Fin 4), a ≠ b → K4.IsLink s(a, b) a b := fun _ _ hab ↦
    (Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, hab⟩
  have hstep : ∀ (a b : Fin 4) (hab : a ≠ b) (k : Fin 4),
      graphIncVec K4 s(a, b) k = (if k = a then 1 else 0) + (if k = b then 1 else 0) :=
    fun a b hab k ↦ by rw [graphIncVec_of_isLink (hlink a b hab)]; congr 1 <;> split_ifs <;> rfl
  have hcomm : ∀ i : (Set.univ : Set (Fin 7)), L (fanoVec i.val) =
      graftVec K4 Set.univ (e i).val := by
    rintro ⟨i, -⟩; ext k; fin_cases i
    · change (L (fanoVec 0)) k = graphIncVec K4 s(0, 3) k
      rw [hstep 0 3 (by decide) k]; revert k; decide
    · change (L (fanoVec 1)) k = graphIncVec K4 s(1, 3) k
      rw [hstep 1 3 (by decide) k]; revert k; decide
    · change (L (fanoVec 2)) k = graphIncVec K4 s(2, 3) k
      rw [hstep 2 3 (by decide) k]; revert k; decide
    · change (L (fanoVec 3)) k = graphIncVec K4 s(0, 1) k
      rw [hstep 0 1 (by decide) k]; revert k; decide
    · change (L (fanoVec 4)) k = graphIncVec K4 s(1, 2) k
      rw [hstep 1 2 (by decide) k]; revert k; decide
    · change (L (fanoVec 5)) k = graphIncVec K4 s(0, 2) k
      rw [hstep 0 2 (by decide) k]; revert k; decide
    · change (L (fanoVec 6)) k = graftVec K4 Set.univ none k
      rw [graftVec_none]; simp only [mem_univ, ↓reduceIte]; revert k; decide
  exact (vectorMatroid_isIso_of_equiv e L hker hcomm).symm

private lemma dual_vectorMatroid_isBase_of_orthog {n : ℕ} {I₁ I₂ : Type u} [Finite I₁] [Finite I₂]
    (u : Fin n → I₁ → ZMod 2) (w : Fin n → I₂ → ZMod 2)
    (horth : ∀ i j, ∑ e : Fin n, u e i * w e j = 0)
    (hrk : (vectorMatroid (ZMod 2) u Set.univ).rank +
      (vectorMatroid (ZMod 2) w Set.univ).rank = n)
    {B : Set (Fin n)} (hB : (vectorMatroid (ZMod 2) w Set.univ).IsBase B) :
    (vectorMatroid (ZMod 2) u Set.univ)✶.IsBase B := by
  classical
  let _ : Fintype I₁ := Fintype.ofFinite I₁
  let _ : Fintype I₂ := Fintype.ofFinite I₂
  have _ : (vectorMatroid (ZMod 2) u Set.univ).Finite := ⟨Set.finite_univ⟩
  have _ : (vectorMatroid (ZMod 2) w Set.univ).Finite := ⟨Set.finite_univ⟩
  let A₁ : Matrix I₁ (Fin n) (ZMod 2) := Matrix.of fun i e ↦ u e i
  let A₂ : Matrix I₂ (Fin n) (ZMod 2) := Matrix.of fun j e ↦ w e j
  let U := Matrix.mulVecLin A₁; let Wt := Matrix.mulVecLin A₂ᵀ
  have hrange : ∀ {I : Type u} [Fintype I] (v : Fin n → I → ZMod 2),
      LinearMap.range (Matrix.mulVecLin (Matrix.of fun i e ↦ v e i)) =
        span (ZMod 2) (v '' Set.univ) := fun {I} _ v ↦
    le_antisymm
      (by rintro _ ⟨c, rfl⟩
          rw [show Matrix.mulVecLin (Matrix.of fun i e ↦ v e i) c = ∑ e : Fin n, c e • v e from
            funext fun i ↦ by
              simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, mul_comm]]
          exact Submodule.sum_mem _ fun e _ ↦
            Submodule.smul_mem _ _ (subset_span ⟨e, trivial, rfl⟩))
      (Submodule.span_le.mpr fun _ ⟨e, _, he⟩ ↦ ⟨fun x ↦ if x = e then 1 else 0,
        funext fun i ↦ by rw [← he]; simp [Matrix.mulVec, dotProduct]⟩)
  have hWt_le : LinearMap.range Wt ≤ LinearMap.ker U := by
    rintro _ ⟨α, rfl⟩; rw [LinearMap.mem_ker]; ext i
    simp only [U, Wt, A₁, A₂, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.transpose_apply, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show ∑ e : Fin n, u e i * (w e j * α j) = α j * ∑ e : Fin n, u e i * w e j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      horth i j, mul_zero]
  have hkerU_eq : LinearMap.range Wt = LinearMap.ker U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker U
    have hrU : LinearMap.range U = span (ZMod 2) (u '' Set.univ) := hrange u
    rw [Module.finrank_fin_fun, hrU, ← vectorMatroid_rank_eq_finrank (ZMod 2) u Set.univ] at h1
    have h2 : Module.finrank (ZMod 2) (LinearMap.range Wt) =
        (vectorMatroid (ZMod 2) w Set.univ).rank := by
      rw [Matrix.finrank_range_mulVecLin A₂ᵀ, Matrix.rank_transpose A₂,
        ← Matrix.finrank_range_mulVecLin A₂, hrange w,
        ← vectorMatroid_rank_eq_finrank (ZMod 2) w Set.univ]
    exact Submodule.eq_of_le_of_finrank_eq hWt_le (by omega)
  rw [dual_isBase_iff, vectorMatroid_ground]
  have hBcard : B.ncard = (vectorMatroid (ZMod 2) w Set.univ).rank := by
    rw [← hB.indep.rk_eq_ncard, ← (vectorMatroid (ZMod 2) w Set.univ).rk_closure_eq B,
      hB.closure_eq, rk_ground]
  have hBc_card : (Set.univ \ B).ncard = (vectorMatroid (ZMod 2) u Set.univ).rank := by
    have hsum := Set.ncard_add_ncard_compl B
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    rw [show Set.univ \ B = Bᶜ by ext x; simp]; omega
  have hBc_ind : (vectorMatroid (ZMod 2) u Set.univ).Indep (Set.univ \ B) := by
    rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _)]
    let _ : Fintype ↑(Set.univ \ B) := (Set.finite_univ.subset (subset_univ _)).fintype
    rw [Fintype.linearIndependent_iff]; intro g hsum x
    let c : Fin n → ZMod 2 := fun e ↦ if h : e ∈ Set.univ \ B then g ⟨e, h⟩ else 0
    have hc_ker : c ∈ LinearMap.ker U := by
      rw [LinearMap.mem_ker]; ext i
      have hi := congr_fun hsum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [U, A₁, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Fin n ↦ e ∈ Set.univ \ B)]
      have h0 : ∑ e ∈ Finset.univ.filter (fun e : Fin n ↦ ¬ e ∈ Set.univ \ B), u e i * c e = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have hn : e ∉ Set.univ \ B := (Finset.mem_filter.mp he).2
          simp only [c, hn, ↓reduceDIte, mul_zero]
      rw [h0, add_zero, ← hi]
      exact Finset.sum_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun y _ ↦ ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, Subtype.ext rfl⟩)
        fun e he ↦ by
          have hm : e ∈ Set.univ \ B := (Finset.mem_filter.mp he).2
          simp only [c, hm, ↓reduceDIte, mul_comm]
    rw [← hkerU_eq] at hc_ker; obtain ⟨α, hα⟩ := hc_ker
    have hα_eval : ∀ e : Fin n, ∑ j : I₂, w e j * α j = c e := fun e ↦ by
      simpa only [Wt, A₂, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply] using congr_fun hα e
    have hα_zero : ∀ y ∈ span (ZMod 2) (w '' B), ∑ j : I₂, y j * α j = 0 := fun y hy ↦ by
      refine Submodule.span_induction (p := fun y _ ↦ ∑ j : I₂, y j * α j = 0)
        ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [add_mul, Finset.sum_add_distrib, ha, hb])
        (fun r _ _ ha ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← mul_zero r, ← ha, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring) hy
      rintro _ ⟨b, hbB, rfl⟩
      have hb0 : c b = 0 := by
        have hn : b ∉ Set.univ \ B := fun h ↦ h.2 hbB
        simp only [c, hn, ↓reduceDIte]
      rw [hα_eval b, hb0]
    have hspanB : span (ZMod 2) (w '' B) = span (ZMod 2) (w '' Set.univ) :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (image_mono (subset_univ B))) (by
        have h1 := vectorMatroid_rk_eq_finrank (ZMod 2) w Set.univ B
        rw [inter_univ] at h1
        have hBrk : (vectorMatroid (ZMod 2) w Set.univ).rk B =
            (vectorMatroid (ZMod 2) w Set.univ).rank := by
          rw [← rk_ground, ← (vectorMatroid (ZMod 2) w Set.univ).rk_closure_eq B, hB.closure_eq]
        rw [← vectorMatroid_rank_eq_finrank (ZMod 2) w Set.univ, ← hBrk, h1])
    have hcx : c x.val = 0 := by
      rw [← hα_eval x.val]; exact hα_zero _ (hspanB ▸ subset_span ⟨x.val, trivial, rfl⟩)
    simpa only [c, x.property, ↓reduceDIte] using hcx
  exact isBase_iff_maximal_indep.mpr ⟨hBc_ind, fun J hJ hsub ↦ by
    have hcard : J.ncard ≤ (vectorMatroid (ZMod 2) u Set.univ).rank := by
      have h1 : (vectorMatroid (ZMod 2) u Set.univ).rk J ≤
          (vectorMatroid (ZMod 2) u Set.univ).rank := by
        rw [← rk_ground]; exact (vectorMatroid (ZMod 2) u Set.univ).rk_mono hJ.subset_ground
      rwa [hJ.rk_eq_ncard] at h1
    exact (Set.eq_of_subset_of_ncard_le hsub (by omega)
      (Set.finite_univ.subset (Set.subset_univ _))).symm.subset⟩

private lemma dual_vectorMatroid_eq_of_orthog {n : ℕ} {I₁ I₂ : Type u} [Finite I₁] [Finite I₂]
    (u : Fin n → I₁ → ZMod 2) (w : Fin n → I₂ → ZMod 2)
    (horth : ∀ i j, ∑ e : Fin n, u e i * w e j = 0)
    (hrk : (vectorMatroid (ZMod 2) u Set.univ).rank +
      (vectorMatroid (ZMod 2) w Set.univ).rank = n) :
    (vectorMatroid (ZMod 2) u Set.univ)✶ = vectorMatroid (ZMod 2) w Set.univ := by
  refine ext_isBase rfl fun B _ ↦ ⟨fun hB1 ↦ ?_,
    dual_vectorMatroid_isBase_of_orthog u w horth hrk⟩
  rw [dual_isBase_iff, vectorMatroid_ground] at hB1
  have hB2 := dual_vectorMatroid_isBase_of_orthog w u
    (fun j i ↦ by simpa only [mul_comm] using horth i j) (by omega) hB1
  rwa [dual_isBase_iff, vectorMatroid_ground, sdiff_sdiff_eq_self (subset_univ B)] at hB2

private def k33Vec : Fin 9 → (Fin 3 ⊕ Fin 3) → ZMod 2
  | 0, x => (if x = Sum.inl 0 then 1 else 0) + (if x = Sum.inr 0 then 1 else 0)
  | 1, x => (if x = Sum.inl 1 then 1 else 0) + (if x = Sum.inr 0 then 1 else 0)
  | 2, x => (if x = Sum.inl 1 then 1 else 0) + (if x = Sum.inr 1 then 1 else 0)
  | 3, x => (if x = Sum.inl 0 then 1 else 0) + (if x = Sum.inr 1 then 1 else 0)
  | 4, x => (if x = Sum.inl 2 then 1 else 0) + (if x = Sum.inr 0 then 1 else 0)
  | 5, x => (if x = Sum.inl 1 then 1 else 0) + (if x = Sum.inr 2 then 1 else 0)
  | 6, x => (if x = Sum.inl 2 then 1 else 0) + (if x = Sum.inr 1 then 1 else 0)
  | 7, x => (if x = Sum.inl 0 then 1 else 0) + (if x = Sum.inr 2 then 1 else 0)
  | 8, x => (if x = Sum.inl 2 then 1 else 0) + (if x = Sum.inr 2 then 1 else 0)

private def w4GraftVec : Fin 9 → Fin 5 → ZMod 2
  | 0, x => (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0)
  | 1, x => (if x = 0 then 1 else 0) + (if x = 2 then 1 else 0)
  | 2, x => (if x = 0 then 1 else 0) + (if x = 3 then 1 else 0)
  | 3, x => (if x = 0 then 1 else 0) + (if x = 4 then 1 else 0)
  | 4, x => (if x = 1 then 1 else 0) + (if x = 2 then 1 else 0)
  | 5, x => (if x = 2 then 1 else 0) + (if x = 3 then 1 else 0)
  | 6, x => (if x = 3 then 1 else 0) + (if x = 4 then 1 else 0)
  | 7, x => (if x = 1 then 1 else 0) + (if x = 4 then 1 else 0)
  | 8, x => if x = 0 then 0 else 1

private lemma finrank_span_le_card_sub_one {I : Type*} [Fintype I] [Nonempty I] {n : ℕ}
    (v : Fin n → I → ZMod 2) (hsum : ∀ k, ∑ x : I, v k x = 0) :
    (vectorMatroid (ZMod 2) v Set.univ).rank ≤ Fintype.card I - 1 := by
  classical
  rw [vectorMatroid_rank_eq_finrank]
  let f0 : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun g ↦ ∑ x : I, g x
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [← Finset.mul_sum] }
  have hle : span (ZMod 2) (v '' Set.univ) ≤ LinearMap.ker f0 :=
    Submodule.span_le.mpr fun _ ⟨k, _, hk⟩ ↦ hk ▸ hsum k
  have h1 := LinearMap.finrank_range_add_finrank_ker f0
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hsurj : LinearMap.range f0 = ⊤ := eq_top_iff.mpr fun c _ ↦
    ⟨fun x ↦ if x = i₀ then c else 0, by simp [f0]⟩
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h1
  exact (Submodule.finrank_mono hle).trans (by omega)

private lemma rank_ge_of_indep_finset {n k : ℕ} {I : Type*} (v : Fin n → I → ZMod 2)
    (s : Fin k ↪ Fin n) (hli : LinearIndependent (ZMod 2) (v ∘ s)) :
    k ≤ (vectorMatroid (ZMod 2) v Set.univ).rank := by
  have _ : (vectorMatroid (ZMod 2) v Set.univ).Finite := ⟨Set.finite_univ⟩
  let S : Set (Fin n) := Set.range s
  have hInd : (vectorMatroid (ZMod 2) v Set.univ).Indep S := by
    rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _)]
    let eqv : Fin k ≃ S := Equiv.ofInjective s s.injective
    exact (linearIndependent_equiv eqv).mp hli
  have hle : (vectorMatroid (ZMod 2) v Set.univ).rk S ≤
      (vectorMatroid (ZMod 2) v Set.univ).rank := by
    rw [← rk_ground]; exact (vectorMatroid (ZMod 2) v Set.univ).rk_mono (subset_univ S)
  rw [hInd.rk_eq_ncard, Set.ncard_range_of_injective s.injective, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hle
  exact hle

/-- The graft matroid of `W_4` (`wheel4SimpleGraph`) with its `4`-vertex rim `{1, 2, 3, 4}`
grafted is isomorphic to the bond matroid $M^*(K_{3,3})$. -/
theorem graftMatroid_W4_isIso_bondK33 :
    (graftMatroid (Graph.ofSimpleGraph wheel4SimpleGraph) ({1, 2, 3, 4} : Set (Fin 5))).IsIso
      (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))).cycleMatroid✶ := by
  let K33 := Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))
  let W4 := Graph.ofSimpleGraph wheel4SimpleGraph
  let rim : Set (Fin 5) := {1, 2, 3, 4}
  let φ : Fin 9 → Sym2 (Fin 3 ⊕ Fin 3)
    | 0 => s(Sum.inl 0, Sum.inr 0) | 1 => s(Sum.inl 1, Sum.inr 0) | 2 => s(Sum.inl 1, Sum.inr 1)
    | 3 => s(Sum.inl 0, Sum.inr 1) | 4 => s(Sum.inl 2, Sum.inr 0) | 5 => s(Sum.inl 1, Sum.inr 2)
    | 6 => s(Sum.inl 2, Sum.inr 1) | 7 => s(Sum.inl 0, Sum.inr 2) | 8 => s(Sum.inl 2, Sum.inr 2)
  let ψ : Fin 9 → Option (Sym2 (Fin 5))
    | 0 => some s(0, 1) | 1 => some s(0, 2) | 2 => some s(0, 3) | 3 => some s(0, 4)
    | 4 => some s(1, 2) | 5 => some s(2, 3) | 6 => some s(3, 4) | 7 => some s(1, 4) | 8 => none
  have hφ_mem : ∀ k : Fin 9, φ k ∈ E(K33) := fun k ↦ by
    rw [Graph.edgeSet_ofSimpleGraph]
    fin_cases k <;> rw [SimpleGraph.mem_edgeSet] <;> simp [completeBipartiteGraph]
  have hφ_surj : ∀ e ∈ E(K33), ∃ k : Fin 9, φ k = e := by
    intro e he; rw [Graph.edgeSet_ofSimpleGraph] at he
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with i | i <;> rcases y with j | j
      · simp [SimpleGraph.mem_edgeSet, completeBipartiteGraph] at he
      · fin_cases i <;> fin_cases j
        all_goals first
          | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
          | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
          | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩
      · fin_cases i <;> fin_cases j
        all_goals first
          | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
          | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
          | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩
      · simp [SimpleGraph.mem_edgeSet, completeBipartiteGraph] at he
  have hψ_mem : ∀ k : Fin 9, ψ k ∈ insert (none : Option (Sym2 (Fin 5))) (some '' E(W4)) := by
    intro k; fin_cases k
    all_goals first
      | exact mem_insert _ _
      | exact mem_insert_of_mem _ (mem_image_of_mem _ (by
          rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
          simp [wheel4SimpleGraph, wheel4Adj]))
  have hψ_surj : ∀ x ∈ insert (none : Option (Sym2 (Fin 5))) (some '' E(W4)), ∃ k, ψ k = x := by
    rintro (_ | e) hx
    · exact ⟨8, rfl⟩
    · have he : e ∈ wheel4SimpleGraph.edgeSet := by
        simpa [W4, Graph.edgeSet_ofSimpleGraph] using hx
      induction e using Sym2.ind with
      | _ i j =>
        have hij : wheel4Adj i j := by simpa [SimpleGraph.mem_edgeSet, wheel4SimpleGraph] using he
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd hij (by decide)
          | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
          | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
          | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩
  have hu_eq : (fun k v ↦ graphIncVec K33 (φ k) v) = k33Vec := by
    ext k x
    have hlinkK : ∀ i j : Fin 3, K33.IsLink s(Sum.inl i, Sum.inr j) (Sum.inl i) (Sum.inr j) :=
      fun _ _ ↦ (Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    fin_cases k
    all_goals simp only [φ, k33Vec]; rw [graphIncVec_of_isLink (hlinkK _ _)]
              congr 1 <;> split_ifs <;> rfl
  have hw_eq : (fun k v ↦ graftVec W4 rim (ψ k) v) = w4GraftVec := by
    ext k x
    have hlinkW : ∀ i j : Fin 5, wheel4Adj i j → W4.IsLink s(i, j) i j :=
      fun _ _ h ↦ (Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, h⟩
    have hstep : ∀ i j : Fin 5, wheel4Adj i j →
        graphIncVec W4 s(i, j) x = (if x = i then 1 else 0) + (if x = j then 1 else 0) :=
      fun i j h ↦ by rw [graphIncVec_of_isLink (hlinkW i j h)]; congr 1 <;> split_ifs <;> rfl
    fin_cases k
    · exact hstep 0 1 (by decide)
    · exact hstep 0 2 (by decide)
    · exact hstep 0 3 (by decide)
    · exact hstep 0 4 (by decide)
    · exact hstep 1 2 (by decide)
    · exact hstep 2 3 (by decide)
    · exact hstep 3 4 (by decide)
    · exact hstep 1 4 (by decide)
    · change graftVec W4 rim none x = w4GraftVec 8 x
      rw [graftVec_none]; fin_cases x <;> simp [rim, w4GraftVec]
  let eK : (Set.univ : Set (Fin 9)) ≃ E(K33) :=
    Equiv.ofBijective (fun k ↦ ⟨φ k.val, hφ_mem k.val⟩)
      ⟨fun _ _ h ↦ Subtype.ext ((by decide : Injective φ) (Subtype.mk.inj h)),
       fun ⟨e, he⟩ ↦ let ⟨k, hk⟩ := hφ_surj e he; ⟨⟨k, trivial⟩, Subtype.ext hk⟩⟩
  let eW : (Set.univ : Set (Fin 9)) ≃ ↑(insert (none : Option (Sym2 (Fin 5))) (some '' E(W4))) :=
    Equiv.ofBijective (fun k ↦ ⟨ψ k.val, hψ_mem k.val⟩)
      ⟨fun _ _ h ↦ Subtype.ext ((by decide : Injective ψ) (Subtype.mk.inj h)),
       fun ⟨x, hx⟩ ↦ let ⟨k, hk⟩ := hψ_surj x hx; ⟨⟨k, trivial⟩, Subtype.ext hk⟩⟩
  obtain ⟨isoK⟩ : (vectorMatroid (ZMod 2) k33Vec Set.univ).IsIso K33.cycleMatroid := by
    rw [cycleMatroid_eq_vectorMatroid_zmod_two K33, ← hu_eq]
    exact vectorMatroid_isIso_of_equiv eK LinearMap.id LinearMap.ker_id fun _ ↦ rfl
  obtain ⟨isoW⟩ : (vectorMatroid (ZMod 2) w4GraftVec Set.univ).IsIso (graftMatroid W4 rim) := by
    rw [graftMatroid_def, ← hw_eq]
    exact vectorMatroid_isIso_of_equiv eW LinearMap.id LinearMap.ker_id fun _ ↦ rfl
  have hrk1 : (vectorMatroid (ZMod 2) k33Vec Set.univ).rank = 5 := by
    have hle : (vectorMatroid (ZMod 2) k33Vec Set.univ).rank ≤ 5 :=
      (finrank_span_le_card_sub_one k33Vec (by decide)).trans (by decide)
    have hge : 5 ≤ (vectorMatroid (ZMod 2) k33Vec Set.univ).rank := by
      let s : Fin 5 ↪ Fin 9 := ⟨![0, 1, 2, 4, 5], by decide⟩
      refine rank_ge_of_indep_finset k33Vec s (Fintype.linearIndependent_iff.mpr fun g hsum ↦ ?_)
      have h0 : ∀ x, ∑ i : Fin 5, g i * k33Vec (s i) x = 0 := fun x ↦ by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hsum x
      exact (by decide : ∀ g : Fin 5 → ZMod 2,
        (∀ x, ∑ i : Fin 5, g i * k33Vec (s i) x = 0) → ∀ i, g i = 0) g h0
    omega
  have hrk2 : (vectorMatroid (ZMod 2) w4GraftVec Set.univ).rank = 4 := by
    have hle : (vectorMatroid (ZMod 2) w4GraftVec Set.univ).rank ≤ 4 :=
      (finrank_span_le_card_sub_one w4GraftVec (by decide)).trans (by decide)
    have hge : 4 ≤ (vectorMatroid (ZMod 2) w4GraftVec Set.univ).rank := by
      let s : Fin 4 ↪ Fin 9 := ⟨![0, 1, 2, 3], by decide⟩
      refine rank_ge_of_indep_finset w4GraftVec s
        (Fintype.linearIndependent_iff.mpr fun g hsum ↦ ?_)
      have h0 : ∀ x, ∑ i : Fin 4, g i * w4GraftVec (s i) x = 0 := fun x ↦ by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hsum x
      exact (by decide : ∀ g : Fin 4 → ZMod 2,
        (∀ x, ∑ i : Fin 4, g i * w4GraftVec (s i) x = 0) → ∀ i, g i = 0) g h0
    omega
  have hdual_eq : (vectorMatroid (ZMod 2) k33Vec Set.univ)✶ =
      vectorMatroid (ZMod 2) w4GraftVec Set.univ :=
    dual_vectorMatroid_eq_of_orthog k33Vec w4GraftVec (by decide) (by omega)
  have hdual_iso : (vectorMatroid (ZMod 2) w4GraftVec Set.univ).IsIso K33.cycleMatroid✶ := by
    rw [← hdual_eq]; exact ⟨isoK.dual⟩
  exact ⟨isoW.symm.trans hdual_iso.some⟩

end BaseCases

/-! ### 3. Graft Representation of Single-Element Non-Graphic Binary Extensions -/

section GraftRepresentation

private def addSingleEdge {α β : Type*} (G : Graph α β) (e₀ : β) (he₀ : e₀ ∉ E(G))
    (u w : α) : Graph α β where
  vertexSet := insert u (insert w V(G))
  IsLink e x y := G.IsLink e x y ∨ (e = e₀ ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)))
  edgeSet := insert e₀ E(G)
  isLink_symm := fun _ _ ↦ ⟨by
    rintro x y (h | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun e x y a b h1 h2 ↦ by
    rcases h1 with h1 | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases h2 with h2 | ⟨heq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact G.eq_or_eq_of_isLink_of_isLink h1 h2
    · exact (he₀ (heq ▸ h1.edge_mem)).elim
    · exact (he₀ (heq ▸ h1.edge_mem)).elim
    · exact (he₀ h2.edge_mem).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (he₀ h2.edge_mem).elim
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink := fun e ↦ by
    constructor
    · rintro (rfl | he)
      · exact ⟨u, w, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
        exact ⟨x, y, Or.inl hxy⟩
    · rintro ⟨x, y, h | ⟨rfl, _⟩⟩
      · exact Or.inr h.edge_mem
      · exact Or.inl rfl
  left_mem_of_isLink := fun _ _ _ h ↦ by
    rcases h with h | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact Or.inr (Or.inr h.left_mem)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private lemma exists_mem_binaryCycleSpace_eq_one {α : Type u} {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) (h3 : M.ThreeConnected) (hng : ¬ M.IsGraphic)
    {e₀ : α} (he₀ : e₀ ∈ M.E) :
    ∃ z₀ ∈ M.binaryCycleSpace, z₀ ⟨e₀, he₀⟩ = 1 := by
  classical
  have _ : Finite M.E := M.ground_finite.to_subtype
  have _ : Finite (M ＼ {e₀}).E := (M ＼ {e₀}).ground_finite.to_subtype
  by_contra hnone; push Not at hnone
  have hall0 : ∀ z ∈ M.binaryCycleSpace, z ⟨e₀, he₀⟩ = 0 := fun z hz ↦ by
    have := hnone z hz; generalize z ⟨e₀, he₀⟩ = c at this; revert c this; decide
  by_cases hne : (M.E \ {e₀}).Nonempty
  · have hdel_sub : (M ＼ {e₀}).E ⊆ M.E := by rw [delete_ground]; exact sdiff_subset
    let emb : (M ＼ {e₀}).binaryCycleSpace →ₗ[ZMod 2] M.binaryCycleSpace :=
      { toFun := fun z ↦ ⟨fun e ↦ if h : e.val ∈ (M ＼ {e₀}).E then z.val ⟨e.val, h⟩ else 0,
          (mem_delete_binaryCycleSpace_iff hbin {e₀}).mp z.property⟩
        map_add' := fun x y ↦ Subtype.ext (funext fun e ↦ by
          change (if h : e.val ∈ (M ＼ {e₀}).E then x.val ⟨e.val, h⟩ + y.val ⟨e.val, h⟩ else 0) =
            (if h : e.val ∈ (M ＼ {e₀}).E then x.val ⟨e.val, h⟩ else 0) +
              (if h : e.val ∈ (M ＼ {e₀}).E then y.val ⟨e.val, h⟩ else 0)
          by_cases h : e.val ∈ (M ＼ {e₀}).E
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte, add_zero])
        map_smul' := fun c x ↦ Subtype.ext (funext fun e ↦ by
          change (if h : e.val ∈ (M ＼ {e₀}).E then c * x.val ⟨e.val, h⟩ else 0) =
            c * (if h : e.val ∈ (M ＼ {e₀}).E then x.val ⟨e.val, h⟩ else 0)
          by_cases h : e.val ∈ (M ＼ {e₀}).E
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte, mul_zero]) }
    have hsurj : Surjective emb := fun z ↦ by
      let w : (M ＼ {e₀}).E → ZMod 2 := fun e ↦ z.val ⟨e.val, hdel_sub e.property⟩
      have hw_eq : (fun e : M.E ↦ if h : e.val ∈ (M ＼ {e₀}).E then w ⟨e.val, h⟩ else 0) =
          z.val := by
        ext e; by_cases h : e.val ∈ (M ＼ {e₀}).E
        · simp only [h, ↓reduceDIte, w]
        · have heq : e = ⟨e₀, he₀⟩ := Subtype.ext (by
            rw [delete_ground] at h; by_contra hne'; exact h ⟨e.property, hne'⟩)
          simp only [h, ↓reduceDIte]; rw [heq, hall0 z.val z.property]
      have hwZ : w ∈ (M ＼ {e₀}).binaryCycleSpace :=
        (mem_delete_binaryCycleSpace_iff hbin {e₀}).mpr (hw_eq ▸ z.property)
      exact ⟨⟨w, hwZ⟩, Subtype.ext hw_eq⟩
    have hinj : Injective emb := fun x y hxy ↦ Subtype.ext (funext fun e ↦ by
      have h := congr_fun (congr_arg Subtype.val hxy) ⟨e.val, hdel_sub e.property⟩
      change (if h' : e.val ∈ (M ＼ {e₀}).E then x.val ⟨e.val, h'⟩ else 0) =
        (if h' : e.val ∈ (M ＼ {e₀}).E then y.val ⟨e.val, h'⟩ else 0) at h
      simpa only [e.property, ↓reduceDIte] using h)
    have hdim_eq : Module.finrank (ZMod 2) (M ＼ {e₀}).binaryCycleSpace =
        Module.finrank (ZMod 2) M.binaryCycleSpace :=
      (LinearEquiv.ofBijective emb ⟨hinj, hsurj⟩).finrank_eq
    have hd1 := ofBinaryCycleSpace_rank_add_finrank (E := M.E) M.binaryCycleSpace
    have hd2 := ofBinaryCycleSpace_rank_add_finrank (E := (M ＼ {e₀}).E)
      (M ＼ {e₀}).binaryCycleSpace
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin] at hd1
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq (hbin.delete {e₀})] at hd2
    have hdelE : (M ＼ {e₀}).E.ncard = (M.E \ {e₀}).ncard := by rw [delete_ground]
    rw [hdelE] at hd2
    have hcard := Set.ncard_sdiff_singleton_add_one he₀ M.ground_finite
    have hrk_del : (M ＼ {e₀}).rank = M.rk (M.E \ {e₀}) := by
      rw [← (M ＼ {e₀}).rk_ground, delete_ground, delete_rk_eq, Set.sdiff_sdiff, union_self]
    have htc0 : M.tutteConn {e₀} = 0 := by
      have h1 := M.tutteConn_add_rank {e₀}
      have h2 := M.rk_le_ncard (Set.finite_singleton e₀)
      rw [Set.ncard_singleton] at h2; omega
    have hpos : 0 < (M.E \ {e₀}).ncard := (Set.ncard_pos M.ground_finite.sdiff).mpr hne
    exact (h3 {e₀}).1 ⟨le_rfl, singleton_subset_iff.mpr he₀, by rw [Set.ncard_singleton],
      hpos, by omega⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hME : M.E = {e₀} := by
      ext x; constructor
      · intro hx; by_contra hne'
        have hxmem : x ∈ M.E \ {e₀} := ⟨hx, hne'⟩
        rw [hne] at hxmem; exact hxmem
      · rintro rfl; exact he₀
    have hbot : M.binaryCycleSpace = ⊥ := by
      rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]; ext x
      have hx : x = ⟨e₀, he₀⟩ := Subtype.ext (mem_singleton_iff.mp (hME ▸ x.property))
      rw [hx, hall0 z hz]; rfl
    have hGempty : e₀ ∉ E(Graph.noEdge (∅ : Set (α × Bool)) α) := by simp
    let G₁ := addSingleEdge (Graph.noEdge (∅ : Set (α × Bool)) α) e₀ hGempty
      (e₀, false) (e₀, true)
    have hE1 : E(G₁) = M.E := by change insert e₀ ∅ = M.E; rw [hME, insert_empty_eq]
    have _ : Finite E(G₁) := by rw [hE1]; infer_instance
    have hEq1 : M = G₁.cycleMatroid := by
      rw [← ofBinaryCycleSpace_binaryCycleSpace_eq hbin, hbot,
        cycleMatroid_eq_vectorMatroid_zmod_two G₁, hE1]
      refine ext_indep rfl fun I hIE ↦ ?_
      rw [ofBinaryCycleSpace_ground] at hIE
      rw [ofBinaryCycleSpace_indep_iff, vectorMatroid_indep_iff,
        and_iff_right hIE, and_iff_right hIE]
      constructor
      · intro _; let _ : Fintype I := (M.ground_finite.subset hIE).fintype
        rw [Fintype.linearIndependent_iff]; intro g hsum x
        have hxe : x.val = e₀ := mem_singleton_iff.mp (hME ▸ hIE x.property)
        have hI1 : ∀ y : I, y = x := fun y ↦
          Subtype.ext ((mem_singleton_iff.mp (hME ▸ hIE y.property)).trans hxe.symm)
        have hval := congr_fun hsum (e₀, false)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
        rw [Finset.sum_eq_single x (fun y _ hne' ↦ (hne' (hI1 y)).elim)
          (fun h ↦ (h (Finset.mem_univ x)).elim)] at hval
        have hlink : G₁.IsLink e₀ (e₀, false) (e₀, true) := Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        have hne_ft : (e₀, false) ≠ (e₀, true) := by simp
        simp only [hxe, graphIncVec_of_isLink hlink, hne_ft, ↓reduceIte, add_zero, mul_one] at hval
        exact hval
      · intro _ w hw _; exact (Submodule.mem_bot (R := ZMod 2)).mp hw
    exact hng ⟨G₁, hEq1⟩

private lemma eq_vectorMatroid_of_cycleSpace {α V : Type*} {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) (v : α → V → ZMod 2) [Fintype M.E]
    (hcyc : ∀ z : M.E → ZMod 2, z ∈ M.binaryCycleSpace ↔
      ∀ p : V, ∑ x : M.E, z x * v x.val p = 0) :
    M = vectorMatroid (ZMod 2) v M.E := by
  classical
  have hME : M.Indep = (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep := by
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [hME, ofBinaryCycleSpace_indep_iff, vectorMatroid_indep_iff,
    and_iff_right hIE, and_iff_right hIE]
  let _ : Fintype I := (M.ground_finite.subset hIE).fintype
  change _ ↔ LinearIndependent (ZMod 2) (fun x : I ↦ v x.val)
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hZ g hsum x
    let z : M.E → ZMod 2 := fun e ↦ if h : e.val ∈ I then g ⟨e.val, h⟩ else 0
    have hz_mem : z ∈ M.binaryCycleSpace := (hcyc z).mpr fun p ↦ by
      have hp := congr_fun hsum p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
      rw [← hp, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : M.E ↦ e.val ∈ I)]
      have h0 : ∑ e ∈ Finset.univ.filter (fun e : M.E ↦ ¬ e.val ∈ I), z e * v e.val p = 0 :=
        Finset.sum_eq_zero fun e he ↦ by simp [z, (Finset.mem_filter.mp he).2]
      rw [h0, add_zero]
      exact Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y _ ↦ ⟨⟨y.val, hIE y.property⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, Subtype.ext rfl⟩)
        (fun e he ↦ by simp [z, (Finset.mem_filter.mp he).2])
    have hz0 := hZ z hz_mem fun e he ↦ by by_contra hn; exact he (by simp [z, hn])
    simpa [z, x.property] using congr_fun hz0 ⟨x.val, hIE x.property⟩
  · intro hli z hz hsupp
    let g : I → ZMod 2 := fun x ↦ z ⟨x.val, hIE x.property⟩
    have hsum : ∑ x : I, g x • v x.val = 0 := by
      ext p; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hp := (hcyc z).mp hz p
      rw [← hp, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : M.E ↦ e.val ∈ I)]
      have h0 : ∑ e ∈ Finset.univ.filter (fun e : M.E ↦ ¬ e.val ∈ I), z e * v e.val p = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have hze : z e = 0 := by_contra fun hne' ↦ (Finset.mem_filter.mp he).2 (hsupp e hne')
          rw [hze, zero_mul]
      rw [h0, add_zero]
      exact Finset.sum_bij (fun x _ ↦ ⟨x.val, hIE x.property⟩)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun e he ↦ ⟨⟨e.val, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hg0 := hli g hsum
    ext e
    by_cases he : e.val ∈ I
    · exact hg0 ⟨e.val, he⟩
    · exact by_contra fun hne' ↦ he (hsupp e hne')

/-- **Graft Representation Theorem**: if `M` is a finite `3`-connected non-graphic binary matroid
and `e₀ ∈ M.E` is an element such that `M ＼ {e₀}` is graphic, then there exists a finite graph
`G` with no isolated vertices and an even-cardinality vertex subset `S ⊆ V(G)` with `4 ≤ S.ncard`
such that `G.cycleMatroid = M ＼ {e₀}` and `M ≂ graftMatroid G S`. -/
theorem exists_graftMatroid_isIso_of_delete_graphic {α : Type u} {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) (h3 : M.ThreeConnected) (hng : ¬ M.IsGraphic)
    {e₀ : α} (he₀ : e₀ ∈ M.E) (hgr : (M ＼ {e₀}).IsGraphic) :
    ∃ (G : Graph (α × Bool) α) (_ : Finite V(G)) (_ : Finite E(G)) (S : Set (α × Bool)),
      (∀ v ∈ V(G), ∃ e, G.Inc e v) ∧
      G.cycleMatroid = M ＼ {e₀} ∧
      S ⊆ V(G) ∧ Even S.ncard ∧ 4 ≤ S.ncard ∧ M.IsIso (graftMatroid G S) := by
  classical
  obtain ⟨G₀, hG₀⟩ := (isGraphic_def _).mp hgr
  let W : Set (α × Bool) := {v ∈ V(G₀) | ∃ e, G₀.Inc e v}
  let G : Graph (α × Bool) α := G₀.induce W
  have hG_link : ∀ e x y, G.IsLink e x y ↔ G₀.IsLink e x y := fun e x y ↦
    ⟨fun h ↦ ((Graph.induce_isLink ..).mp h).1, fun h ↦
      (Graph.induce_isLink ..).mpr ⟨h, ⟨h.left_mem, e, h.inc_left⟩, ⟨h.right_mem, e, h.inc_right⟩⟩⟩
  have hEG_eq : E(G) = E(G₀) := by
    ext e; simp only [Graph.edge_mem_iff_exists_isLink, hG_link]
  have hEG_del : E(G) = M.E \ {e₀} := by
    rw [hEG_eq, ← Graph.cycleMatroid_ground, ← hG₀, delete_ground]
  have hEfin : E(G).Finite := by rw [hEG_del]; exact M.ground_finite.sdiff
  have _ : Finite E(G) := hEfin.to_subtype
  have hVfin : V(G).Finite := by
    have hsub : V(G) ⊆ ⋃ e ∈ E(G), {v : α × Bool | G.Inc e v} := by
      intro v hv; rw [Graph.vertexSet_induce] at hv
      obtain ⟨e, w, hvw⟩ := hv.2
      have hGinc : G.Inc e v := ⟨w, (hG_link e v w).mpr hvw⟩
      exact Set.mem_biUnion hGinc.edge_mem hGinc
    refine (hEfin.biUnion fun e he ↦ ?_).subset hsub
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
    exact (Set.toFinite ({a, b} : Set (α × Bool))).subset fun v hv ↦ hv.eq_or_eq_of_isLink hab
  have _ : Finite V(G) := hVfin.to_subtype
  have hnoiso : ∀ v ∈ V(G), ∃ e, G.Inc e v := by
    intro v hv; rw [Graph.vertexSet_induce] at hv
    obtain ⟨e, w, hvw⟩ := hv.2; exact ⟨e, w, (hG_link e v w).mpr hvw⟩
  have hG_cyc : G.cycleMatroid = M ＼ {e₀} := by
    have _ : Finite E(G₀) := by rw [← hEG_eq]; infer_instance
    rw [hG₀, cycleMatroid_eq_vectorMatroid_zmod_two G, cycleMatroid_eq_vectorMatroid_zmod_two G₀,
      hEG_eq]
    refine vectorMatroid_eq_of_eqOn fun e he ↦ ?_
    obtain ⟨a, b, hab⟩ := G₀.exists_isLink_of_mem_edgeSet he
    ext v; rw [graphIncVec_of_isLink ((hG_link e a b).mpr hab), graphIncVec_of_isLink hab]
  obtain ⟨z₀, hz₀_mem, hz₀_e₀⟩ := exists_mem_binaryCycleSpace_eq_one hbin h3 hng he₀
  have hEG_sub : E(G) ⊆ M.E := by rw [hEG_del]; exact sdiff_subset
  have he₀_not_EG : e₀ ∉ E(G) := by rw [hEG_del]; simp
  let _ : Fintype E(G) := hEfin.fintype
  let _ : Fintype V(G) := hVfin.fintype
  let _ : Fintype M.E := M.ground_finite.fintype
  let S : Set (α × Bool) :=
    {v ∈ V(G) | ∑ e : E(G), z₀ ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v = 1}
  have hSsub : S ⊆ V(G) := fun _ h ↦ h.1
  have hS_ind : ∀ v : α × Bool,
      (∑ e : E(G), z₀ ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v) =
          if v ∈ S then 1 else 0 := by
    intro v
    by_cases hvV : v ∈ V(G)
    · by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceIte]; exact hvS.2
      · simp only [hvS, ↓reduceIte]
        have hne1 : ∑ e : E(G), z₀ ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v ≠ 1 :=
          fun h ↦ hvS ⟨hvV, h⟩
        generalize ∑ e : E(G), z₀ ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v = c at hne1 ⊢
        revert c hne1; decide
    · have hvS : v ∉ S := fun h ↦ hvV h.1
      simp only [hvS, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet e.property
      rw [graphIncVec_of_isLink hab]
      have hva : v ≠ a := fun h ↦ hvV (h ▸ hab.left_mem)
      have hvb : v ≠ b := fun h ↦ hvV (h ▸ hab.right_mem)
      simp [hva, hvb]
  have hSeven : Even S.ncard := by
    have hsum0 : ∑ v : V(G), (if v.val ∈ S then (1 : ZMod 2) else 0) = 0 := by
      have h1 : ∑ v : V(G), (if v.val ∈ S then (1 : ZMod 2) else 0) =
          ∑ v : V(G), ∑ e : E(G), z₀ ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v.val :=
        Finset.sum_congr rfl fun v _ ↦ (hS_ind v.val).symm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [← Finset.mul_sum, graphIncVec_sum_over_verts (G := G) e.val, mul_zero]
    have hcard_cast : (S.ncard : ZMod 2) = 0 := by
      rw [← hsum0, Set.ncard_eq_toFinset_card S (hVfin.subset hSsub),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact Finset.card_bij (fun v hv ↦ ⟨v, hSsub ((Set.Finite.mem_toFinset _).mp hv)⟩)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Set.Finite.mem_toFinset _).mp hv⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v hv ↦ ⟨v.val, (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hv).2,
          Subtype.ext rfl⟩)
    rw [ZMod.natCast_eq_zero_iff] at hcard_cast
    obtain ⟨k, hk⟩ := hcard_cast; exact ⟨k, by omega⟩
  have hcyc_iff : ∀ z : M.E → ZMod 2, z ∈ M.binaryCycleSpace ↔
      ∀ v : α × Bool, z ⟨e₀, he₀⟩ * graftVec G S none v +
        ∑ e : E(G), z ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v = 0 := by
    have hdel_sub : (M ＼ {e₀}).E ⊆ M.E := by rw [delete_ground]; exact sdiff_subset
    have hzero_case : ∀ z : M.E → ZMod 2, z ⟨e₀, he₀⟩ = 0 →
        (z ∈ M.binaryCycleSpace ↔
          ∀ v : α × Bool, ∑ e : E(G), z ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v =
              0) := by
      intro z hz0
      let w : (M ＼ {e₀}).E → ZMod 2 := fun e ↦ z ⟨e.val, hdel_sub e.property⟩
      have hw_ext : (fun e : M.E ↦ if h : e.val ∈ (M ＼ {e₀}).E then w ⟨e.val, h⟩ else 0) = z := by
        ext e; by_cases h : e.val ∈ (M ＼ {e₀}).E
        · simp only [h, ↓reduceDIte, w]
        · have heq : e = ⟨e₀, he₀⟩ := Subtype.ext (by
            rw [delete_ground] at h; by_contra hne'; exact h ⟨e.property, hne'⟩)
          simp only [h, ↓reduceDIte]; rw [heq, hz0]
      have h1 : z ∈ M.binaryCycleSpace ↔ w ∈ (M ＼ {e₀}).binaryCycleSpace := by
        rw [mem_delete_binaryCycleSpace_iff hbin {e₀}, hw_ext]
      rw [h1]
      have hGfinE : G.cycleMatroid.E.Finite := by rw [Graph.cycleMatroid_ground]; exact hEfin
      let _ : Fintype G.cycleMatroid.E := hGfinE.fintype
      let wG : G.cycleMatroid.E → ZMod 2 := fun e ↦
        z ⟨e.val, hEG_sub ((Graph.cycleMatroid_ground G) ▸ e.property)⟩
      have h2 : w ∈ (M ＼ {e₀}).binaryCycleSpace ↔ wG ∈ G.cycleMatroid.binaryCycleSpace := by
        have hEq_fun : ∀ (N₁ N₂ : Matroid α) (hN : N₁ = N₂) (f₁ : N₁.E → ZMod 2)
            (f₂ : N₂.E → ZMod 2), (∀ x : N₁.E, f₁ x = f₂ ⟨x.val, hN ▸ x.property⟩) →
            (f₁ ∈ N₁.binaryCycleSpace ↔ f₂ ∈ N₂.binaryCycleSpace) := by
          rintro N _ rfl f₁ f₂ hf; rw [show f₁ = f₂ from funext hf]
        exact hEq_fun _ _ hG_cyc.symm w wG fun _ ↦ rfl
      rw [h2, mem_cycleMatroid_binaryCycleSpace_iff G]
      refine forall_congr' fun v ↦ ?_
      have hsum_eq : ∑ e : G.cycleMatroid.E, wG e * graphIncVec G e.val v =
          ∑ e : E(G), z ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v :=
        Finset.sum_bij (fun e _ ↦ ⟨e.val, (Graph.cycleMatroid_ground G) ▸ e.property⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun e _ ↦ ⟨⟨e.val, (Graph.cycleMatroid_ground G).symm ▸ e.property⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_eq]
    intro z
    by_cases hz0 : z ⟨e₀, he₀⟩ = 0
    · rw [hzero_case z hz0, hz0]; simp
    · have hz1 : z ⟨e₀, he₀⟩ = 1 := by
        generalize z ⟨e₀, he₀⟩ = c at hz0 ⊢; revert c hz0; decide
      have hadd0 : (z + z₀) ⟨e₀, he₀⟩ = 0 := by
        simp only [Pi.add_apply, hz1, hz₀_e₀]; decide
      have hiff_add : z ∈ M.binaryCycleSpace ↔ z + z₀ ∈ M.binaryCycleSpace :=
        ⟨fun hz ↦ M.binaryCycleSpace.add_mem hz hz₀_mem, fun hzz ↦ by
          have : z = (z + z₀) + z₀ := by
            ext x; simp only [Pi.add_apply]; generalize z x = a; generalize z₀ x = b
            revert a b; decide
          rw [this]; exact M.binaryCycleSpace.add_mem hzz hz₀_mem⟩
      rw [hiff_add, hzero_case (z + z₀) hadd0]
      refine forall_congr' fun v ↦ ?_
      have hadd_sum : ∑ e : E(G), (z + z₀) ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v =
          (∑ e : E(G), z ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v) +
          (∑ e : E(G), z₀ ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply, add_mul]
      rw [hadd_sum, hS_ind v, hz1, one_mul, graftVec_none, add_comm]
      by_cases hvS : v ∈ S <;> simp only [hvS, ↓reduceIte]
  let φ : α → Option α := fun x ↦ if x = e₀ then none else some x
  have hsum_split : ∀ (z : M.E → ZMod 2) (v : α × Bool),
      ∑ x : M.E, z x * graftVec G S (φ x.val) v =
        z ⟨e₀, he₀⟩ * graftVec G S none v +
          ∑ e : E(G), z ⟨e.val, hEG_sub e.property⟩ * graphIncVec G e.val v := fun z v ↦ by
    let e0sub : M.E := ⟨e₀, he₀⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0sub)]
    congr 1
    · simp [e0sub, φ]
    · exact Finset.sum_bij (fun x hx ↦ ⟨x.val, by
          rw [hEG_del]; exact ⟨x.property, fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun e _ ↦ ⟨⟨e.val, hEG_sub e.property⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ he₀_not_EG
              ((Subtype.mk.inj h) ▸ e.property), Finset.mem_univ _⟩,
          Subtype.ext rfl⟩)
        (fun x hx ↦ by
          have hne : x.val ≠ e₀ := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
          simp [φ, hne, graftVec_some])
  have hM_vec : M = vectorMatroid (ZMod 2) (fun x ↦ graftVec G S (φ x)) M.E :=
    eq_vectorMatroid_of_cycleSpace hbin (fun x ↦ graftVec G S (φ x)) fun z ↦ by
      rw [hcyc_iff z]; exact forall_congr' fun v ↦ by rw [hsum_split z v]
  let eM : M.E ≃ (graftMatroid G S).E :=
    { toFun := fun x ↦
        if hx : x.val = e₀ then ⟨none, mem_insert _ _⟩
        else ⟨some x.val, mem_insert_of_mem _ (mem_image_of_mem _
            (by rw [hEG_del]; exact ⟨x.property, hx⟩))⟩
      invFun := fun y ↦ match y with
        | ⟨none, _⟩ => ⟨e₀, he₀⟩
        | ⟨some e, he⟩ => ⟨e, hEG_sub (by simpa using he)⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        by_cases hxe : x = e₀
        · subst hxe; simp
        · simp [hxe]
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases y with _ | e
        · simp
        · have heG : e ∈ E(G) := by simpa using hy
          have hne : e ≠ e₀ := fun h ↦ he₀_not_EG (h ▸ heG)
          simp [hne] }
  have hM_iso : M.IsIso (graftMatroid G S) := by
    conv_lhs => rw [hM_vec]
    rw [graftMatroid_def]
    refine vectorMatroid_isIso_of_equiv eM LinearMap.id LinearMap.ker_id fun x ↦ ?_
    by_cases hxe : x.val = e₀
    · simp [φ, eM, hxe]
    · simp [φ, eM, hxe]
  have hS4 : 4 ≤ S.ncard := by
    by_contra hlt
    have h02 : S.ncard = 0 ∨ S.ncard = 2 := by obtain ⟨k, hk⟩ := hSeven; omega
    have hgr_pair : ∀ u w : α × Bool,
        (∀ v, graftVec G S none v = (if v = u then 1 else 0) + (if v = w then 1 else 0)) →
        M.IsGraphic := fun u w huw ↦ by
      let G' := addSingleEdge G e₀ he₀_not_EG u w
      have hE' : E(G') = M.E := by
        change insert e₀ E(G) = M.E; rw [hEG_del]; ext x
        by_cases hx : x = e₀ <;> simp [hx, he₀]
      have _ : Finite E(G') := by rw [hE']; exact M.ground_finite.to_subtype
      refine ⟨G', ?_⟩
      rw [hM_vec, cycleMatroid_eq_vectorMatroid_zmod_two G', hE']
      refine vectorMatroid_eq_of_eqOn fun x hx ↦ ?_
      by_cases hxe : x = e₀
      · subst hxe
        have hlink0 : G'.IsLink x u w := Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        ext v; simp only [φ, ↓reduceIte, huw v, graphIncVec_of_isLink hlink0]
        by_cases hvu : v = u <;> by_cases hvw : v = w <;> simp only [hvu, hvw, ↓reduceIte]
      · have heG : x ∈ E(G) := by rw [hEG_del]; exact ⟨hx, hxe⟩
        obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet heG
        have hab' : G'.IsLink x a b := Or.inl hab
        ext v; simp only [φ, hxe, ↓reduceIte, graftVec_some]
        rw [graphIncVec_of_isLink hab', graphIncVec_of_isLink hab]
    rcases h02 with h0 | h2
    · have hSemp : S = ∅ := (Set.ncard_eq_zero (hVfin.subset hSsub)).mp h0
      refine hng (hgr_pair (e₀, false) (e₀, false) fun v ↦ ?_)
      rw [graftVec_none, hSemp]; simp only [notMem_empty, ↓reduceIte]
      by_cases hv : v = (e₀, false)
      · simp only [hv, ↓reduceIte]; decide
      · simp [hv]
    · obtain ⟨u, w, huw, hSeq⟩ := Set.ncard_eq_two.mp h2
      refine hng (hgr_pair u w fun v ↦ ?_)
      rw [graftVec_none, hSeq]
      by_cases hvu : v = u
      · simp [hvu, huw]
      · by_cases hvw : v = w
        · simp [hvw, huw.symm]
        · simp [hvu, hvw]
  exact ⟨G, inferInstance, inferInstance, S, hnoiso, hG_cyc, hSsub, hSeven, hS4, hM_iso⟩

end GraftRepresentation

end Matroid
