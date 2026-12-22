module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.Combinatorics.AbstractCubeComplex.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

/-!
# Links, 5-Largeness, and Separation Conditions on Abstract Cube Complexes

This module develops vertex links, combinatorial cube links, the canonical simplicial isomorphism
between a cube link and an iterated vertex link, local and global `5`-largeness, and separation
conditions (`NoIsolatedCorners`, `NoDisconnectingCubes`).

## Main declarations

- **Links**: `PreAbstractSimplicialComplex.linkActive`,
  `AbstractCubeComplex.vertexLink`, `AbstractCubeComplex.cubeLink`,
  `AbstractCubeComplex.cubeVertexLinkSimplex`,
  `AbstractCubeComplex.cubeLinkIsoVertexLink`.
- **Curvature & separation predicates**: `AbstractCubeComplex.IsLocallyFiveLarge`,
  `AbstractCubeComplex.IsFiveLarge`, `AbstractCubeComplex.NoIsolatedCorners`,
  `AbstractCubeComplex.NoDisconnectingCubes`.

## References

* Jean-Francois Lafont, Barry Minemyer, Gangotryi Sorcar, Matthew Stover, Joseph Wells, *High
  dimensional hyperbolic Coxeter groups that virtually fiber*, arXiv:2502.12906 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open PaperLib (SquareComplex)

namespace PreAbstractSimplicialComplex

/-- The active-vertex restriction of `K.link σ`, containing only vertices belonging to at least
one singleton face of `K.link σ`. -/
@[expose] def linkActive {α : Type*} [DecidableEq α] (K : PreAbstractSimplicialComplex α)
    (σ : Finset α) : AbstractSimplicialComplex { w : α // ({w} : Finset α) ∈ K.link σ } where
  faces := { τ | τ.image Subtype.val ∈ K.link σ }
  isRelLowerSet_faces := fun {_} hτ ↦
    ⟨Finset.image_nonempty.mp ((K.link σ).isRelLowerSet_faces hτ).1, fun _ hsub hne ↦
      ((K.link σ).isRelLowerSet_faces hτ).2 (Finset.image_subset_image hsub) (hne.image _)⟩
  singleton_mem w := by simpa using w.property

lemma linkActive_def {α : Type*} [DecidableEq α] (K : PreAbstractSimplicialComplex α)
    (σ : Finset α) : (K.linkActive σ).faces = { τ | τ.image Subtype.val ∈ K.link σ } := rfl

@[simp, grind =] lemma mem_linkActive_iff {α : Type*} [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {σ : Finset α}
    {τ : Finset { w : α // ({w} : Finset α) ∈ K.link σ }} :
    τ ∈ K.linkActive σ ↔ τ.image Subtype.val ∈ K.link σ := Iff.rfl

end PreAbstractSimplicialComplex

namespace AbstractCubeComplex

section LinksAndConditions
variable {V : Type*}

/-- Vertex link `lk(v, X)` as an abstract simplicial complex on the neighbors of `v` in
`X.oneSkeleton`. -/
@[expose] def vertexLink (X : AbstractCubeComplex V) (v : V) :
    AbstractSimplicialComplex { w : V // X.oneSkeleton.Adj v w } where
  faces := { τ | τ.Nonempty ∧ ∃ σ ∈ X, v ∈ σ ∧ ∀ w ∈ τ, w.val ∈ σ }
  isRelLowerSet_faces := fun {_} ⟨hne, σ, hσ, hv, hw⟩ ↦
    ⟨hne, fun _ hsub hne' ↦ ⟨hne', σ, hσ, hv, fun u hu ↦ hw u (hsub hu)⟩⟩
  singleton_mem w := by
    classical
    obtain ⟨_, hvw⟩ := oneSkeleton_adj.mp w.property
    exact ⟨Finset.singleton_nonempty w, {v, w.val}, hvw, by simp, fun u hu ↦ by
      simp only [Finset.mem_singleton] at hu; subst hu; simp⟩

@[simp, grind =] lemma mem_vertexLink_iff [DecidableEq V] {X : AbstractCubeComplex V} {v : V}
    {τ : Finset { w : V // X.oneSkeleton.Adj v w }} :
    τ ∈ X.vertexLink v ↔ τ.Nonempty ∧ ∃ σ ∈ X, insert v (τ.image Subtype.val) ⊆ σ := by
  change (τ.Nonempty ∧ ∃ σ ∈ X, v ∈ σ ∧ ∀ w ∈ τ, w.val ∈ σ) ↔ _
  simp only [Finset.insert_subset_iff, Finset.image_subset_iff]

/-- Combinatorial link `lk(σ, X)` of a cube `σ ∈ X`, whose vertices are cubes `τ ∈ X` containing
`σ` as a codimension-one face and whose simplices are nonempty collections lying in a common
larger cube. -/
@[expose] def cubeLink (X : AbstractCubeComplex V) (σ : { s : Finset V // s ∈ X }) :
    AbstractSimplicialComplex
      { τ : { s : Finset V // s ∈ X } // σ.val ⊂ τ.val ∧
          X.cubeDim τ.val = X.cubeDim σ.val + 1 } where
  faces := { S | S.Nonempty ∧ ∃ ρ ∈ X, ∀ τ ∈ S, τ.val.val ⊆ ρ }
  isRelLowerSet_faces := fun {_} ⟨hne, ρ, hρ, hsub⟩ ↦
    ⟨hne, fun _ hle hne' ↦ ⟨hne', ρ, hρ, fun τ hτ ↦ hsub τ (hle hτ)⟩⟩
  singleton_mem τ := ⟨Finset.singleton_nonempty τ, τ.val.val, τ.val.property, fun u hu ↦ by
    simp only [Finset.mem_singleton] at hu; subst hu; exact Finset.Subset.rfl⟩

@[simp, grind =] lemma mem_cubeLink_iff {X : AbstractCubeComplex V}
    {σ : { s : Finset V // s ∈ X }}
    {S : Finset { τ : { s : Finset V // s ∈ X } //
      σ.val ⊂ τ.val ∧ X.cubeDim τ.val = X.cubeDim σ.val + 1 }} :
    S ∈ X.cubeLink σ ↔ S.Nonempty ∧ ∃ ρ ∈ X, ∀ τ ∈ S, τ.val.val ⊆ ρ := Iff.rfl

/-- The simplex in `X.vertexLink v` associated to a cube `σ ∈ X` containing `v` (empty when
`σ = {v}`). -/
@[expose] def cubeVertexLinkSimplex {X : AbstractCubeComplex V} (σ : { s : Finset V // s ∈ X })
    (v : V) : Finset { w : V // X.oneSkeleton.Adj v w } := by
  classical exact σ.val.subtype (X.oneSkeleton.Adj v)

@[simp] lemma mem_cubeVertexLinkSimplex_iff {X : AbstractCubeComplex V}
    (σ : { s : Finset V // s ∈ X }) (v : V)
    {w : { w : V // X.oneSkeleton.Adj v w }} :
    w ∈ X.cubeVertexLinkSimplex σ v ↔ w.val ∈ σ.val := by
  classical change w ∈ σ.val.subtype (X.oneSkeleton.Adj v) ↔ w.val ∈ σ.val; simp

private lemma exists_unique_codimOne_cube_of_link [DecidableEq V] {X : AbstractCubeComplex V}
    {σ : { s : Finset V // s ∈ X }} {v : V} (hv : v ∈ σ.val)
    {w : { w : V // X.oneSkeleton.Adj v w }}
    (hw : ({w} : Finset _) ∈
      PreAbstractSimplicialComplex.link (X.vertexLink v).toPreAbstractSimplicialComplex
        (X.cubeVertexLinkSimplex σ v)) :
    ∃! τ : { τ : { s : Finset V // s ∈ X } //
      σ.val ⊂ τ.val ∧ X.cubeDim τ.val = X.cubeDim σ.val + 1 }, w.val ∈ τ.val.val := by
  obtain ⟨_, hdis, _, ρ, hρ, hvρ, hall⟩ := PreAbstractSimplicialComplex.mem_link_nonempty.mp hw
  have hw_not_mem : w.val ∉ σ.val := fun hws ↦
    (Finset.disjoint_singleton_left.mp hdis) ((mem_cubeVertexLinkSimplex_iff σ v).mpr hws)
  have hσρ : σ.val ⊆ ρ := cube_subset_of_adj_mem σ.property hρ hv hvρ fun u hu hadj ↦
    hall ⟨u, hadj⟩ (Finset.mem_union_right _ ((mem_cubeVertexLinkSimplex_iff σ v).mpr hu))
  have hwρ : w.val ∈ ρ := hall w (Finset.mem_union_left _ (Finset.mem_singleton_self w))
  obtain ⟨e, he⟩ := exists_coordEquiv hρ
  obtain ⟨fσ, hfσ⟩ := (he σ.val hσρ).mp σ.property
  obtain ⟨i₀, hi₀⟩ := (adj_in_cube_iff he hvρ hwρ).mp w.property
  have hv_mem : ∀ i, ∀ b ∈ fσ i, e ⟨v, hvρ⟩ i = b :=
    (by change v ∈ (σ.val : Set V) at hv; rwa [hfσ] at hv :
      v ∈ { x | ∃ hx : x ∈ ρ, ∀ i, ∀ b ∈ fσ i, e ⟨x, hx⟩ i = b }).choose_spec
  have hfi₀_ne : fσ i₀ ≠ none := fun hnone ↦ hw_not_mem <| by
    change w.val ∈ (σ.val : Set V); rw [hfσ]
    refine ⟨hwρ, fun j b hb ↦ ?_⟩
    by_cases hj : j = i₀
    · subst hj; simp [hnone] at hb
    · rw [hi₀, SquareComplex.flipBit_apply_ne _ hj]; exact hv_mem j b hb
  let fτ : Fin (X.cubeDim ρ) → Option Bool := fun j ↦ if j = i₀ then none else fσ j
  obtain ⟨τ, hτρ, hτ, hτmem⟩ := subcube_mem_of_subset he fτ
  have hστ_sub : σ.val ⊆ τ := fun x hx ↦ (hτmem x).mpr ⟨hσρ hx, fun j b hb ↦ by
    have hx' : x ∈ (σ.val : Set V) := hx; rw [hfσ] at hx'
    by_cases hj : j = i₀
    · simp [fτ, hj] at hb
    · simp only [fτ, ite_eq_right hj] at hb; exact hx'.choose_spec j b hb⟩
  have hwτ : w.val ∈ τ := (hτmem w.val).mpr ⟨hwρ, fun j b hb ↦ by
    by_cases hj : j = i₀
    · simp [fτ, hj] at hb
    · simp only [fτ, ite_eq_right hj] at hb
      rw [hi₀, SquareComplex.flipBit_apply_ne _ hj]; exact hv_mem j b hb⟩
  have hdim_eq : X.cubeDim τ = X.cubeDim σ.val + 1 := by
    rw [cubeDim_subcube_eq_count_none hτ hτρ (Set.ext hτmem),
      cubeDim_subcube_eq_count_none σ.property hσρ hfσ]
    have hsp : (Finset.univ.filter fun j ↦ fτ j = none) =
        insert i₀ (Finset.univ.filter fun j ↦ fσ j = none) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, fτ]
      by_cases hj : j = i₀ <;> simp [hj, hfi₀_ne]
    rw [hsp, Finset.card_insert_of_notMem (by simp [hfi₀_ne])]
  refine ⟨⟨⟨τ, hτ⟩, ⟨hστ_sub, fun hsub ↦ hw_not_mem (hsub hwτ)⟩, hdim_eq⟩, hwτ, ?_⟩
  rintro ⟨⟨τ', hτ'⟩, hστ', hdim'⟩ hwτ'
  dsimp only at hστ' hdim'
  have hinter := X.inter_mem hτ hτ' ⟨v, Finset.mem_inter.mpr ⟨hστ_sub hv, hστ'.1 hv⟩⟩
  have hlt := cubeDim_lt_of_ssubset σ.property hinter ⟨Finset.subset_inter hστ_sub hστ'.1,
    fun hsub ↦ hw_not_mem (hsub (Finset.mem_inter.mpr ⟨hwτ, hwτ'⟩))⟩
  have hle1 := cubeDim_le_of_subset hinter hτ Finset.inter_subset_left
  have hle2 := cubeDim_le_of_subset hinter hτ' Finset.inter_subset_right
  have heq1 : τ ∩ τ' = τ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (by rw [card_eq_two_pow_cubeDim hinter, card_eq_two_pow_cubeDim hτ]
        exact Nat.pow_le_pow_right (by decide) (by omega))
  have heq2 : τ ∩ τ' = τ' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (by rw [card_eq_two_pow_cubeDim hinter, card_eq_two_pow_cubeDim hτ']
        exact Nat.pow_le_pow_right (by decide) (by omega))
  exact Subtype.ext (Subtype.ext (heq2.symm.trans heq1))

private lemma exists_unique_adj_in_codimOne_cube {X : AbstractCubeComplex V}
    {σ : { s : Finset V // s ∈ X }} {v : V} (hv : v ∈ σ.val)
    (τ : { τ : { s : Finset V // s ∈ X } // σ.val ⊂ τ.val ∧
        X.cubeDim τ.val = X.cubeDim σ.val + 1 }) :
    ∃! w : { w : V // X.oneSkeleton.Adj v w }, w.val ∈ τ.val.val ∧ w.val ∉ σ.val := by
  classical
  obtain ⟨e, he⟩ := exists_coordEquiv τ.val.property
  obtain ⟨fσ, hfσ⟩ := (he σ.val τ.property.1.subset).mp σ.property
  have hcnt := cubeDim_subcube_eq_count_none σ.property τ.property.1.subset hfσ
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (X.cubeDim τ.val.val), fσ i₀ ≠ none := by
    by_contra hall; push Not at hall
    have hcard : (Finset.univ.filter fun i ↦ fσ i = none).card = X.cubeDim τ.val.val := by
        simp [hall]
    omega
  let y := SquareComplex.flipBit (e ⟨v, τ.property.1.subset hv⟩) i₀
  let w : V := (e.symm y).val
  have hwτ : w ∈ τ.val.val := (e.symm y).property
  have hv_mem : ∀ i, ∀ b ∈ fσ i, e ⟨v, τ.property.1.subset hv⟩ i = b :=
    (by change v ∈ (σ.val : Set V) at hv; rwa [hfσ] at hv :
      v ∈ { x | ∃ hx : x ∈ τ.val.val, ∀ i, ∀ b ∈ fσ i, e ⟨x, hx⟩ i = b }).choose_spec
  have hw_not : w ∉ σ.val := fun hws ↦ by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi₀
    have h1 := hv_mem i₀ b hb
    have hwin : w ∈ (σ.val : Set V) := hws; rw [hfσ] at hwin
    have h2 := hwin.choose_spec i₀ b hb
    have h3 : e ⟨w, hwτ⟩ i₀ = !(e ⟨v, τ.property.1.subset hv⟩ i₀) := by simp [w, y]
    rw [h3, h1] at h2; cases b <;> simp at h2
  refine ⟨⟨w, (adj_in_cube_iff he (τ.property.1.subset hv) hwτ).mpr ⟨i₀, by simp [w, y]⟩⟩,
    ⟨hwτ, hw_not⟩, ?_⟩
  rintro ⟨w', hw'_adj⟩ ⟨hw'τ, hw'not⟩
  obtain ⟨j, hj⟩ := (adj_in_cube_iff he (τ.property.1.subset hv) hw'τ).mp hw'_adj
  have hji : j = i₀ := by
    by_contra hne
    have hfσj : fσ j ≠ none := fun hfj ↦ hw'not <| by
      change w' ∈ (σ.val : Set V); rw [hfσ]
      refine ⟨hw'τ, fun k b hb ↦ ?_⟩
      by_cases hkj : k = j
      · subst hkj; simp [hfj] at hb
      · rw [hj, SquareComplex.flipBit_apply_ne _ hkj]; exact hv_mem k b hb
    have hc := Finset.card_le_card (show (Finset.univ.filter fun k ↦ fσ k = none) ⊆
        Finset.univ \ {i₀, j} from fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or]
      exact ⟨fun hki ↦ hi₀ (hki ▸ hk), fun hkj ↦ hfσj (hkj ▸ hk)⟩)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair (Ne.symm hne)] at hc
    omega
  subst hji
  have hew : e ⟨w, hwτ⟩ = y := e.apply_symm_apply y
  exact Subtype.ext (congrArg (Subtype.val : τ.val.val → V) (e.injective (hj.trans hew.symm)))

/-- **Cube-link to iterated-vertex-link isomorphism**: for any cube `σ ∈ X` and vertex `v ∈ σ`,
the combinatorial link `lk(σ, X)` is simplicially isomorphic to the link in `lk(v, X)` of the
simplex corresponding to `σ`. -/
def cubeLinkIsoVertexLink [DecidableEq V] {X : AbstractCubeComplex V}
    {σ : { s : Finset V // s ∈ X }} {v : V} (hv : v ∈ σ.val) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      (X.cubeLink σ).toPreAbstractSimplicialComplex
      ((X.vertexLink v).toPreAbstractSimplicialComplex.linkActive
        (X.cubeVertexLinkSimplex σ v)).toPreAbstractSimplicialComplex := by
  let toW (τ : { τ : { s : Finset V // s ∈ X } //
      σ.val ⊂ τ.val ∧
          X.cubeDim τ.val = X.cubeDim σ.val + 1 }) : { w : V // X.oneSkeleton.Adj v w } :=
    (exists_unique_adj_in_codimOne_cube hv τ).choose
  have htoW (τ) : (toW τ).val ∈ τ.val.val ∧ (toW τ).val ∉ σ.val :=
    (exists_unique_adj_in_codimOne_cube hv τ).choose_spec.1
  have htoW_link (τ) : ({toW τ} : Finset _) ∈
      PreAbstractSimplicialComplex.link (X.vertexLink v).toPreAbstractSimplicialComplex
        (X.cubeVertexLinkSimplex σ v) := by
    refine PreAbstractSimplicialComplex.mem_link_nonempty.mpr
      ⟨Finset.singleton_nonempty _, Finset.disjoint_singleton_left.mpr (by simp [(htoW τ).2]),
        Finset.insert_nonempty _ _, τ.val.val, τ.val.property, τ.property.1.subset hv, fun u hu ↦
            ?_⟩
    simp only [Finset.singleton_union, Finset.mem_insert, mem_cubeVertexLinkSimplex_iff] at hu
    exact hu.elim (fun h ↦ h ▸ (htoW τ).1) (fun h ↦ τ.property.1.subset h)
  let inv : { w : { w : V // X.oneSkeleton.Adj v w } //
      ({w} : Finset _) ∈ PreAbstractSimplicialComplex.link
        (X.vertexLink v).toPreAbstractSimplicialComplex (X.cubeVertexLinkSimplex σ v) } →
      { τ : { s : Finset V // s ∈ X } //
        σ.val ⊂ τ.val ∧ X.cubeDim τ.val = X.cubeDim σ.val + 1 } :=
    fun w ↦ (exists_unique_codimOne_cube_of_link hv w.property).choose
  let eqv :
      { τ : { s : Finset V // s ∈ X } // σ.val ⊂ τ.val ∧ X.cubeDim τ.val = X.cubeDim σ.val + 1 } ≃
      { w : { w : V // X.oneSkeleton.Adj v w } //
        ({w} : Finset _) ∈ PreAbstractSimplicialComplex.link
          (X.vertexLink v).toPreAbstractSimplicialComplex (X.cubeVertexLinkSimplex σ v) } :=
    { toFun := fun τ ↦ ⟨toW τ, htoW_link τ⟩
      invFun := inv
      left_inv := fun τ ↦
        ((exists_unique_codimOne_cube_of_link hv (htoW_link τ)).choose_spec.2 τ (htoW τ).1).symm
      right_inv := fun w ↦ Subtype.ext
        (((exists_unique_adj_in_codimOne_cube hv (inv w)).choose_spec.2 w.val
          ⟨(exists_unique_codimOne_cube_of_link hv w.property).choose_spec.1, fun hmem ↦
            Finset.disjoint_singleton_left.mp
              (PreAbstractSimplicialComplex.mem_link_nonempty.mp w.property).2.1
              ((mem_cubeVertexLinkSimplex_iff σ v).mpr hmem)⟩).symm) }
  refine { toEquiv := eqv, map_mem_iff' := fun S ↦ ?_ }
  simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_linkActive_iff, PreAbstractSimplicialComplex.mem_link_nonempty,
    mem_cubeLink_iff, Finset.map_eq_image, Finset.image_image, Finset.image_nonempty, eqv]
  constructor
  · rintro ⟨hSne, _, _, ρ, hρ, hvρ, hall⟩
    refine ⟨hSne, ρ, hρ, fun τ hτ ↦ ?_⟩
    have hσρ : σ.val ⊆ ρ := cube_subset_of_adj_mem σ.property hρ hv hvρ fun u hu hadj ↦
      hall ⟨u, hadj⟩ (Finset.mem_union_right _ ((mem_cubeVertexLinkSimplex_iff σ v).mpr hu))
    have hwρ := hall (toW τ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hτ))
    have hinter := X.inter_mem τ.val.property hρ ⟨v, Finset.mem_inter.mpr ⟨τ.property.1.subset hv,
        hvρ⟩⟩
    have hlt := cubeDim_lt_of_ssubset σ.property hinter ⟨Finset.subset_inter τ.property.1.subset
        hσρ,
      fun hsub ↦ (htoW τ).2 (hsub (Finset.mem_inter.mpr ⟨(htoW τ).1, hwρ⟩))⟩
    have hle := cubeDim_le_of_subset hinter τ.val.property Finset.inter_subset_left
    have heq : τ.val.val ∩ ρ = τ.val.val := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [card_eq_two_pow_cubeDim hinter, card_eq_two_pow_cubeDim τ.val.property]
          exact Nat.pow_le_pow_right (by decide) (by omega))
    exact heq ▸ Finset.inter_subset_right
  · rintro ⟨hSne, ρ, hρ, hall⟩
    have ⟨τ₀, hτ₀⟩ := hSne
    have hσρ : σ.val ⊆ ρ := τ₀.property.1.subset.trans (hall τ₀ hτ₀)
    refine ⟨hSne, Finset.disjoint_left.mpr fun w hw hws ↦ ?_, Finset.Nonempty.mono
      Finset.subset_union_left (hSne.image _), ρ, hρ, hσρ hv, fun u hu ↦ ?_⟩
    · obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hw
      exact (htoW τ).2 ((mem_cubeVertexLinkSimplex_iff σ v).mp hws)
    · rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hu; exact hall τ hτ (htoW τ).1
      · exact hσρ ((mem_cubeVertexLinkSimplex_iff σ v).mp hu)

/-- `X` is *locally 5-large* if every vertex link `X.vertexLink v` is flag-no-square. -/
def IsLocallyFiveLarge (X : AbstractCubeComplex V) : Prop :=
  ∀ v : V, (X.vertexLink v).IsFlagNoSquare

@[simp, grind =] lemma isLocallyFiveLarge_iff {X : AbstractCubeComplex V} :
    X.IsLocallyFiveLarge ↔ ∀ v : V, (X.vertexLink v).IsFlagNoSquare := Iff.rfl

/-- `X` is *5-large* if it is locally 5-large and the realization of the cubical $2$-ball around
every vertex is contractible. -/
def IsFiveLarge (X : AbstractCubeComplex V) : Prop :=
  X.IsLocallyFiveLarge ∧
    ∀ v : V, ContractibleSpace (X.cubicalBall 2 v).barycentricSubdivision.Realization

@[simp, grind =] lemma isFiveLarge_iff {X : AbstractCubeComplex V} :
    X.IsFiveLarge ↔ X.IsLocallyFiveLarge ∧
      ∀ v : V, ContractibleSpace (X.cubicalBall 2 v).barycentricSubdivision.Realization := Iff.rfl

/-- `X` has *no isolated corners* if every vertex `v` of any cube `σ ∈ X` has a `1`-skeleton
neighbor outside `σ`. -/
def NoIsolatedCorners (X : AbstractCubeComplex V) : Prop :=
  ∀ σ ∈ X, ∀ v ∈ σ, ∃ w : V, X.oneSkeleton.Adj v w ∧ w ∉ σ

@[simp, grind =] lemma noIsolatedCorners_iff {X : AbstractCubeComplex V} :
    X.NoIsolatedCorners ↔ ∀ σ ∈ X, ∀ v ∈ σ, ∃ w : V, X.oneSkeleton.Adj v w ∧ w ∉ σ := Iff.rfl

/-- `X` has *no disconnecting cubes* if removing the vertices of any cube `σ ∈ X` leaves a
connected induced subgraph of `X.oneSkeleton`. -/
def NoDisconnectingCubes (X : AbstractCubeComplex V) : Prop :=
  ∀ σ ∈ X, (X.oneSkeleton.induce { v : V | v ∉ σ }).Connected

@[simp, grind =] lemma noDisconnectingCubes_iff {X : AbstractCubeComplex V} :
    X.NoDisconnectingCubes ↔ ∀ σ ∈ X, (X.oneSkeleton.induce { v : V | v ∉ σ }).Connected :=
  Iff.rfl

/-- If `V` is nonempty and `X` has no isolated corners and no disconnecting cubes, then
`X.oneSkeleton` is automatically connected (via the singleton cube `{v₀}`). -/
theorem connected_oneSkeleton_of_noIsolatedCorners_noDisconnectingCubes [Nonempty V]
    {X : AbstractCubeComplex V} (hnic : X.NoIsolatedCorners) (hndc : X.NoDisconnectingCubes) :
    X.oneSkeleton.Connected := by
  classical
  let v₀ : V := Classical.arbitrary V
  have hv₀ : ({v₀} : Finset V) ∈ X := X.singleton_mem v₀
  have hconn := (noDisconnectingCubes_iff.mp hndc) {v₀} hv₀
  obtain ⟨w₀, hvw₀, hw₀_not⟩ :=
    (noIsolatedCorners_iff.mp hnic) {v₀} hv₀ v₀ (Finset.mem_singleton_self v₀)
  have hreach₀ : ∀ u : V, X.oneSkeleton.Reachable v₀ u := fun u ↦ by
    by_cases hu : u = v₀
    · subst hu; exact SimpleGraph.Reachable.refl v₀
    · have hu_not : u ∉ ({v₀} : Finset V) := by simpa [Finset.mem_singleton] using hu
      obtain ⟨p⟩ := hconn.preconnected ⟨w₀, hw₀_not⟩ ⟨u, hu_not⟩
      exact (SimpleGraph.Adj.reachable hvw₀).trans
        (p.map (SimpleGraph.Embedding.induce _).toHom).reachable
  exact ⟨fun u v ↦ (hreach₀ u).symm.trans (hreach₀ v)⟩

/-- If `V` is nonempty and `X` has no isolated corners and no disconnecting cubes, then
`X.cubicalAdjGraph` is automatically connected. -/
theorem connected_cubicalAdjGraph_of_noIsolatedCorners_noDisconnectingCubes [Nonempty V]
    {X : AbstractCubeComplex V} (hnic : X.NoIsolatedCorners) (hndc : X.NoDisconnectingCubes) :
    X.cubicalAdjGraph.Connected := by
  classical
  have hconn := connected_oneSkeleton_of_noIsolatedCorners_noDisconnectingCubes hnic hndc
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected u v
  exact ⟨p.map
    { toFun := id
      map_rel' := fun {a b} hab ↦ by
        rw [AbstractCubeComplex.oneSkeleton_adj] at hab
        exact cubicalAdjGraph_adj.mpr ⟨hab.1, ⟨{a, b}, hab.2, by simp, by simp⟩⟩ }⟩

end LinksAndConditions

end AbstractCubeComplex
