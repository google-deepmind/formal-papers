/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.FromEvenPrism
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Degrees in an even prism on nine vertices

Let `H` be a graph on nine vertices spanned by an even prism. Each of its three paths has length
two. This file shows that for every set `W` of eight vertices, at most four vertices have degree
three in `H` restricted to `W`, and every vertex has degree at least four in the complement of `H`
restricted to `W`. These bounds rule out the remaining orientations of a nine-vertex even prism.

## Main results

* `induce_degree_bounds_of_nine_vertex_evenPrism`: the degree bounds

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private def ninePrismAdj (p q : Fin 3 × Fin 3) : Prop :=
  if p.1 = q.1 then ((p.2 : ℕ) + 1 = (q.2 : ℕ) ∨ (q.2 : ℕ) + 1 = (p.2 : ℕ))
  else (((p.2 : ℕ) = 0 ∧ (q.2 : ℕ) = 0) ∨ ((p.2 : ℕ) = 2 ∧ (q.2 : ℕ) = 2))

private instance : DecidableRel ninePrismAdj := fun p q => by
  unfold ninePrismAdj
  infer_instance

private def ninePrism : SimpleGraph (Fin 3 × Fin 3) where
  Adj := ninePrismAdj
  symm := by
    refine ⟨?_⟩
    intro p q h
    unfold ninePrismAdj at h ⊢
    split_ifs at h ⊢ with h1 h2
    · omega
    · exact absurd h1.symm h2
    · tauto
    · tauto
  loopless := ⟨by decide⟩

private instance : DecidableRel ninePrism.Adj := inferInstanceAs (DecidableRel ninePrismAdj)

/-- Vertex degree does not depend on the `Fintype` instance chosen for the neighbour set. -/
private lemma degree_congr_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree _ G v inst₁ = @SimpleGraph.degree _ G v inst₂ := by
  calc
    @SimpleGraph.degree _ G v inst₁ = @Fintype.card (G.neighborSet v) inst₁ :=
      (@SimpleGraph.card_neighborSet_eq_degree _ G v inst₁).symm
    _ = @Fintype.card (G.neighborSet v) inst₂ :=
      @Fintype.card_congr _ _ inst₁ inst₂ (Equiv.refl _)
    _ = @SimpleGraph.degree _ G v inst₂ :=
      @SimpleGraph.card_neighborSet_eq_degree _ G v inst₂

/-- A graph isomorphism preserves vertex degrees with respect to `Fintype.ofFinite`. -/
private lemma degree_map_of_iso {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (u : V) :
    @SimpleGraph.degree _ G₂ (e u) (Fintype.ofFinite _) =
      @SimpleGraph.degree _ G₁ u (Fintype.ofFinite _) := by
  calc
    @SimpleGraph.degree _ G₂ (e u) (Fintype.ofFinite _) =
        @Fintype.card (G₂.neighborSet (e u)) (Fintype.ofFinite _) :=
      (@SimpleGraph.card_neighborSet_eq_degree _ G₂ (e u) (Fintype.ofFinite _)).symm
    _ = @Fintype.card (G₁.neighborSet u) (Fintype.ofFinite _) :=
      @Fintype.card_congr _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) (e.mapNeighborSet u).symm
    _ = @SimpleGraph.degree _ G₁ u (Fintype.ofFinite _) :=
      @SimpleGraph.card_neighborSet_eq_degree _ G₁ u (Fintype.ofFinite _)

/-- Degree bounds on every eight-vertex induced subgraph of the concrete nine-vertex prism. -/
private theorem ninePrismBounds (U : Set (Fin 3 × Fin 3)) (hU : U.ncard = 8) :
    ({w : U |
      letI : Fintype (((ninePrism : SimpleGraph (Fin 3 × Fin 3)).induce U).neighborSet w) :=
        Fintype.ofFinite _
      ((ninePrism : SimpleGraph (Fin 3 × Fin 3)).induce U).degree w = 3}).ncard ≤ 4 ∧
    ∀ w : U,
      letI : Fintype ((((ninePrism : SimpleGraph (Fin 3 × Fin 3))ᶜ).induce U).neighborSet w) :=
        Fintype.ofFinite _
      4 ≤ (((ninePrism : SimpleGraph (Fin 3 × Fin 3))ᶜ).induce U).degree w := by
  classical
  have hcomp : Uᶜ.ncard = 1 := by
    rw [Set.ncard_compl, hU, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcomp
  have hUeq : U = {x : Fin 3 × Fin 3 | x ≠ z} := by
    ext x
    have hx := Set.ext_iff.mp (congrArg (fun S : Set (Fin 3 × Fin 3) => Sᶜ) hz) x
    simp only [compl_compl, Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    exact hx
  cases hUeq
  let : Fintype {x : Fin 3 × Fin 3 | x ≠ z} :=
    Fintype.ofFinset (Finset.univ.erase z) fun x ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq]
  let J : SimpleGraph {x : Fin 3 × Fin 3 | x ≠ z} :=
    (ninePrism : SimpleGraph (Fin 3 × Fin 3)).induce {x : Fin 3 × Fin 3 | x ≠ z}
  let F : Finset {x : Fin 3 × Fin 3 | x ≠ z} := Finset.univ.filter fun q =>
    (J.neighborFinset q).card = 3
  have hF : F.card ≤ 4 := by
    rcases z with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  have hFset :
      ({w : {x : Fin 3 × Fin 3 | x ≠ z} |
        letI : Fintype (J.neighborSet w) := Fintype.ofFinite _
        J.degree w = 3}) = ↑F := by
    ext w
    let F' : Fintype (J.neighborSet w) := inferInstance
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [degree_congr_fintype J w (Fintype.ofFinite _) F',
      ← @SimpleGraph.card_neighborFinset_eq_degree _ J w F']
  constructor
  · rw [hFset, Set.ncard_coe_finset]
    exact hF
  · intro w
    let JC : SimpleGraph {x : Fin 3 × Fin 3 | x ≠ z} :=
      ((ninePrism : SimpleGraph (Fin 3 × Fin 3))ᶜ).induce {x : Fin 3 × Fin 3 | x ≠ z}
    let K : Finset {x : Fin 3 × Fin 3 | x ≠ z} := Finset.univ.filter fun q =>
      4 ≤ (JC.neighborFinset q).card
    have hK : K = Finset.univ := by
      rcases z with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> decide
    let F' : Fintype (JC.neighborSet w) := inferInstance
    have hmem : w ∈ K := hK ▸ Finset.mem_univ w
    have hneigh : 4 ≤ (@SimpleGraph.neighborFinset _ JC w F').card :=
      (Finset.mem_filter.mp hmem).2
    rw [degree_congr_fintype JC w (Fintype.ofFinite _) F',
      ← @SimpleGraph.card_neighborFinset_eq_degree _ JC w F']
    exact hneigh

/-- Each rung of an even prism spanning a nine-vertex graph has length three. -/
private lemma rung_length_eq_three_of_nine_vertex_evenPrism
    {V : Type*} [Finite V] (H : SimpleGraph V) (hcard : Nat.card V = 9)
    (a b : Fin 3 → V) (R : Fin 3 → List V)
    (heven : IsEvenPrism H a b (R 0) (R 1) (R 2))
    (hcover : {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2} = Set.univ) :
    ∀ i : Fin 3, (R i).length = 3 := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hform, hev0, hev1, hev2⟩ := heven
  have hpath : ∀ i : Fin 3, IsPathFrom H (R i) (a i) (b i) := fun i ↦ formPrism_path hform i
  have hnodup : ∀ i : Fin 3, (R i).Nodup := fun i ↦ by
    obtain ⟨⟨_, hn, _⟩, _⟩ := hpath i
    exact hn
  have hge3 : ∀ i : Fin 3, 3 ≤ (R i).length := by
    intro i
    have h2 := FormPrism.two_le_length hform i
    have hE : Even (pathLength (R i)) := by
      fin_cases i
      exacts [hev0, hev1, hev2]
    rw [pathLength.eq_1, Nat.even_iff] at hE
    omega
  have hnodupL : (R 0 ++ R 1 ++ R 2).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnodup 0, hnodup 1, ?_⟩, hnodup 2, ?_⟩
    · intro x hx y hy hxy
      exact formPrism_disjoint hform (i := 0) (j := 1) (by decide) x hx (hxy ▸ hy)
    · intro x hx y hy hxy
      rcases List.mem_append.mp hx with hx' | hx'
      · exact formPrism_disjoint hform (i := 0) (j := 2) (by decide) x hx' (hxy ▸ hy)
      · exact formPrism_disjoint hform (i := 1) (j := 2) (by decide) x hx' (hxy ▸ hy)
  have hmemL : ∀ v : V, v ∈ R 0 ++ R 1 ++ R 2 := by
    intro v
    have hmem : v ∈ {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2} :=
      hcover.symm ▸ Set.mem_univ v
    rcases hmem with (hm | hm) | hm
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))
    · exact List.mem_append.mpr (Or.inr hm)
  have hlenL : (R 0 ++ R 1 ++ R 2).length = 9 := by
    have hu : (R 0 ++ R 1 ++ R 2).toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (hmemL v)
    have hc := List.toFinset_card_of_nodup hnodupL
    rw [hu, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard] at hc
    omega
  simp only [List.length_append] at hlenL
  have h0 := hge3 0
  have h1 := hge3 1
  have h2 := hge3 2
  intro i
  fin_cases i
  · exact (by omega : (R 0).length = 3)
  · exact (by omega : (R 1).length = 3)
  · exact (by omega : (R 2).length = 3)

/-- A nine-vertex graph spanned by an even prism is isomorphic to the concrete `ninePrism`. -/
private noncomputable def isoNinePrismOfEvenPrism
    {V : Type*} [Finite V] (H : SimpleGraph V) (hcard : Nat.card V = 9)
    (a b : Fin 3 → V) (R : Fin 3 → List V)
    (heven : IsEvenPrism H a b (R 0) (R 1) (R 2))
    (hcover : {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2} = Set.univ) :
    ninePrism ≃g H := by
  classical
  have hform := heven.1
  have hpath : ∀ i : Fin 3, IsPathFrom H (R i) (a i) (b i) := fun i ↦ formPrism_path hform i
  have hlen3 : ∀ i : Fin 3, (R i).length = 3 :=
    rung_length_eq_three_of_nine_vertex_evenPrism H hcard a b R heven hcover
  have hcov : ∀ v : V, ∃ i : Fin 3, v ∈ R i := by
    intro v
    have hmem : v ∈ {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2} :=
      hcover.symm ▸ Set.mem_univ v
    rcases hmem with (hm | hm) | hm
    exacts [⟨0, hm⟩, ⟨1, hm⟩, ⟨2, hm⟩]
  let w : Fin 3 × Fin 3 → V := fun p ↦ (R p.1)[(p.2 : ℕ)]'(by rw [hlen3]; exact p.2.isLt)
  have hend0 : ∀ i : Fin 3, (R i)[(0 : ℕ)]'(by rw [hlen3]; omega) = a i := fun i ↦
    getElem_zero_of_head? (hpath i).2.1 _
  have hend2 : ∀ i : Fin 3, (R i)[(2 : ℕ)]'(by rw [hlen3]; omega) = b i := by
    intro i
    have ht := getElem_last_of_getLast? (hpath i).2.2 (by rw [hlen3]; omega)
    have hl : (R i).length - 1 = 2 := by rw [hlen3]
    simpa only [hl] using ht
  have hinj : Function.Injective w := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hkl
    by_cases hij : i = j
    · subst hij
      have hkl' : (k : ℕ) = (l : ℕ) := by
        by_contra hne
        exact path_ne_of_ne_index (hpath i).1 _ _ hne hkl
      exact Prod.ext rfl (Fin.ext hkl')
    · exfalso
      dsimp only [w] at hkl
      have hmi : (R i)[(k : ℕ)]'(by rw [hlen3]; exact k.isLt) ∈ R i := List.getElem_mem _
      have hmj : (R j)[(l : ℕ)]'(by rw [hlen3]; exact l.isLt) ∈ R j := List.getElem_mem _
      exact formPrism_disjoint hform (Ne.symm hij) _ hmj (hkl ▸ hmi)
  have hsurj : Function.Surjective w := by
    intro v
    obtain ⟨i, hi⟩ := hcov v
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hi
    exact ⟨(i, ⟨k, by rw [← hlen3 i]; exact hk⟩), hkv⟩
  have hA : ∀ (m n : Fin 3),
      ((R m)[(n : ℕ)]'(by rw [hlen3]; exact n.isLt) = a m) ↔ (n : ℕ) = 0 := by
    intro m n
    constructor
    · intro hn
      by_contra hne
      exact path_ne_of_ne_index (hpath m).1 _ _ hne (hn.trans (hend0 m).symm)
    · intro hn
      rw [← hend0 m]
      congr 1
  have hB : ∀ (m n : Fin 3),
      ((R m)[(n : ℕ)]'(by rw [hlen3]; exact n.isLt) = b m) ↔ (n : ℕ) = 2 := by
    intro m n
    constructor
    · intro hn
      by_contra hne
      exact path_ne_of_ne_index (hpath m).1 _ _ hne (hn.trans (hend2 m).symm)
    · intro hn
      rw [← hend2 m]
      congr 1
  have hadj : ∀ p q : Fin 3 × Fin 3, H.Adj (w p) (w q) ↔ ninePrismAdj p q := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    dsimp only [w, ninePrismAdj]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact (hpath i).1.adj_iff _ _
    · rw [ite_eq_right hij,
        formPrism_cross hform hij _ (List.getElem_mem _) _ (List.getElem_mem _),
        hA i k, hA j l, hB i k, hB j l]
  exact ⟨Equiv.ofBijective w ⟨hinj, hsurj⟩, fun {p q} ↦ hadj p q⟩

/-- Transfer the eight-vertex induced degree bounds along a graph isomorphism. -/
private lemma induce_degree_bounds_of_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    (hbounds : ∀ U : Set V₁, U.ncard = 8 →
      ({u : U |
        letI : Fintype ((G₁.induce U).neighborSet u) := Fintype.ofFinite _
        (G₁.induce U).degree u = 3}).ncard ≤ 4 ∧
      ∀ u : U,
        letI : Fintype (((G₁ᶜ).induce U).neighborSet u) := Fintype.ofFinite _
        4 ≤ ((G₁ᶜ).induce U).degree u)
    (W : Set V₂) (hW : W.ncard = 8) :
    ({w : W |
      letI : Fintype ((G₂.induce W).neighborSet w) := Fintype.ofFinite _
      (G₂.induce W).degree w = 3}).ncard ≤ 4 ∧
    ∀ w : W,
      letI : Fintype (((G₂ᶜ).induce W).neighborSet w) := Fintype.ofFinite _
      4 ≤ ((G₂ᶜ).induce W).degree w := by
  classical
  let U : Set V₁ := e ⁻¹' W
  have hBij : Set.BijOn (e : V₁ → V₂) U W :=
    ⟨fun _ hx ↦ hx, e.toEquiv.injective.injOn, fun y hy ↦
      ⟨e.symm y, by simp only [U, Set.mem_preimage, e.apply_symm_apply]; exact hy,
        e.apply_symm_apply y⟩⟩
  obtain ⟨hS, hLower⟩ := hbounds U (hBij.ncard_eq.trans hW)
  let eW : G₁.induce U ≃g G₂.induce W :=
    { toEquiv := hBij.equiv e
      map_rel_iff' := fun {x y} ↦ e.map_rel_iff }
  have hSbij : Set.BijOn eW
      {u : U |
        letI : Fintype ((G₁.induce U).neighborSet u) := Fintype.ofFinite _
        (G₁.induce U).degree u = 3}
      {v : W |
        letI : Fintype ((G₂.induce W).neighborSet v) := Fintype.ofFinite _
        (G₂.induce W).degree v = 3} := by
    refine ⟨?_, eW.toEquiv.injective.injOn, ?_⟩
    · intro u hu
      simp only [Set.mem_ofPred_eq] at hu ⊢
      rw [degree_map_of_iso eW u]
      exact hu
    · intro v hv
      refine ⟨eW.symm v, ?_, eW.apply_symm_apply v⟩
      simp only [Set.mem_ofPred_eq] at hv ⊢
      have hh := degree_map_of_iso eW (eW.symm v)
      rw [eW.apply_symm_apply] at hh
      exact hh.symm.trans hv
  let eC : G₁ᶜ ≃g G₂ᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv, e.injective.ne_iff,
          e.map_rel_iff] }
  let eCW : (G₁ᶜ).induce U ≃g (G₂ᶜ).induce W :=
    { toEquiv := hBij.equiv eC
      map_rel_iff' := fun {x y} ↦ eC.map_rel_iff }
  constructor
  · rw [← hSbij.ncard_eq]
    exact hS
  · intro v
    have hh := degree_map_of_iso eCW (eCW.symm v)
    rw [eCW.apply_symm_apply] at hh
    rw [hh]
    exact hLower (eCW.symm v)

/-- Let `H` be a graph on nine vertices whose vertices are covered by the three paths of an even
prism. For every set `W` of eight vertices, at most four vertices of `W` have degree three in `H`
restricted to `W`, and every vertex of `W` has degree at least four in the complement of `H`
restricted to `W`. -/
theorem induce_degree_bounds_of_nine_vertex_evenPrism
    {V : Type*} [Finite V]
    (H : SimpleGraph V)
    (hcard : Nat.card V = 9)
    (hprism : ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V),
      IsEvenPrism H a b P₁ P₂ P₃ ∧
        {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ P₃} = Set.univ) :
    ∀ W : Set V, W.ncard = 8 →
      ({w : W |
        letI : Fintype ((H.induce W).neighborSet w) := Fintype.ofFinite _
        (H.induce W).degree w = 3}).ncard ≤ 4 ∧
      ∀ w : W,
        letI : Fintype (((Hᶜ).induce W).neighborSet w) :=
            Fintype.ofFinite _
        4 ≤ ((Hᶜ).induce W).degree w := by
  obtain ⟨a, b, P₁, P₂, P₃, heven, hcover⟩ := hprism
  exact induce_degree_bounds_of_iso
    (isoNinePrismOfEvenPrism H hcard a b ![P₁, P₂, P₃] heven hcover) ninePrismBounds

end PaperLib.PerfectGraph
