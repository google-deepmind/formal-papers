module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Fin.SuccPred

/-!
# Lovász's Replication Lemma

This module formalizes Lovász's single-vertex true-twin replication lemma and general clique
replication theorem for Berge-perfect simple graphs on arbitrary and finite vertex types under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Single-vertex true-twin extension (`def:sg_wp_replication`)**:
   - `SimpleGraph.addTrueTwin`: attaches a new vertex `none` to `Option V` adjacent to `some v₀`
     and to every neighbor of `v₀` in `G`, with `addTrueTwin_def`, `@[simp, grind =]` adjacency
     lemmas, decidable adjacency `SimpleGraph.instDecidableRelAddTrueTwin`, and
     `SimpleGraph.isTrueTwin_addTrueTwin`.
2. **Lovász's replication lemma (`thm:sg_wp_replication`)**:
   - `SimpleGraph.IsPerfect.addTrueTwin`: attaching a true twin preserves Berge perfection on
     arbitrary vertex types `V : Type*`.
   - `SimpleGraph.cliqueReplication`: replaces each vertex `v : V` by a clique of size `w v` on
     `(v : V) × Fin (w v)`, together with `SimpleGraph.cliqueReplication_indepNum_le`
     (`(G.cliqueReplication w).indepNum ≤ G.indepNum`), `SimpleGraph.IsPerfect.cliqueReplication`
     (on finite vertex types), and `SimpleGraph.isPerfect_cliqueReplication` (preservation of
     Berge perfection under arbitrary nonnegative vertex weights `w : V → ℕ` on arbitrary,
     possibly infinite vertex types `V : Type*`).
3. **Concrete perfection witnesses (`prop:sg_wp_replication_witnesses`)**:
   - `SimpleGraph.isPerfect_addTrueTwin_cycleGraph_four`: true-twin extension of `cycleGraph 4` is
     perfect.
   - `SimpleGraph.cliqueReplication_top` and `SimpleGraph.isPerfect_cliqueReplication_top`: clique
     replication of any complete graph `⊤` is complete and perfect on arbitrary vertex types.

## Main declarations

- `SimpleGraph.addTrueTwin`, `SimpleGraph.isTrueTwin_addTrueTwin`,
  `SimpleGraph.IsPerfect.addTrueTwin`
- `SimpleGraph.cliqueReplication`, `SimpleGraph.cliqueReplication_indepNum_le`,
  `SimpleGraph.IsPerfect.cliqueReplication`, `SimpleGraph.isPerfect_cliqueReplication`
- `SimpleGraph.isPerfect_addTrueTwin_cycleGraph_four`, `SimpleGraph.cliqueReplication_top`,
  `SimpleGraph.isPerfect_cliqueReplication_top`

## References

- L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972),
  253–267. DOI: `10.1016/0012-365x(72)90006-4`.
- L. Lovász, *A characterization of perfect graphs*, J. Combin. Theory Ser. B 13 (1972),
  95–98. DOI: `10.1016/0095-8956(72)90045-7`.
* Veronica Phan, *Quasiperfect graph*, arXiv:2208.14894 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section AddTrueTwin

variable {V : Type*}

/-- Single-vertex true-twin extension of a simple graph `G` at `v₀ : V` on `Option V`, where
`none` is adjacent to `some v₀` and to all neighbors of `some v₀` in `G`. -/
@[expose]
def addTrueTwin (G : SimpleGraph V) (v₀ : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some u, some v => G.Adj u v
    | none, some v => v = v₀ ∨ G.Adj v₀ v
    | some u, none => u = v₀ ∨ G.Adj v₀ u
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact G.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (_ | v) h
    · exact h
    · exact G.irrefl h⟩

/-- Definitional expansion of `SimpleGraph.addTrueTwin`. -/
lemma addTrueTwin_def (G : SimpleGraph V) (v₀ : V) :
    G.addTrueTwin v₀ =
      { Adj := fun x y ↦ match x, y with
          | some u, some v => G.Adj u v
          | none, some v => v = v₀ ∨ G.Adj v₀ v
          | some u, none => u = v₀ ∨ G.Adj v₀ u
          | none, none => False
        symm := ⟨by
          rintro (_ | u) (_ | v) h
          · exact h
          · exact h
          · exact h
          · exact G.symm.symm _ _ h⟩
        loopless := ⟨by
          rintro (_ | v) h
          · exact h
          · exact G.irrefl h⟩ } := rfl

/-- Adjacency between two original vertices `some u` and `some v` in `G.addTrueTwin v₀`. -/
@[simp, grind =]
theorem addTrueTwin_adj_some_some {G : SimpleGraph V} {v₀ u v : V} :
    (G.addTrueTwin v₀).Adj (some u) (some v) ↔ G.Adj u v :=
  Iff.rfl

/-- Adjacency between `none` and `some v` in `G.addTrueTwin v₀`. -/
@[simp, grind =]
theorem addTrueTwin_adj_none_some {G : SimpleGraph V} {v₀ v : V} :
    (G.addTrueTwin v₀).Adj none (some v) ↔ v = v₀ ∨ G.Adj v₀ v :=
  Iff.rfl

/-- Adjacency between `some u` and `none` in `G.addTrueTwin v₀`. -/
@[simp, grind =]
theorem addTrueTwin_adj_some_none {G : SimpleGraph V} {v₀ u : V} :
    (G.addTrueTwin v₀).Adj (some u) none ↔ u = v₀ ∨ G.Adj v₀ u :=
  Iff.rfl

/-- Non-adjacency of `none` with itself in `G.addTrueTwin v₀`. -/
@[grind =]
theorem addTrueTwin_adj_none_none {G : SimpleGraph V} {v₀ : V} :
    (G.addTrueTwin v₀).Adj none none ↔ False :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.addTrueTwin`. -/
instance instDecidableRelAddTrueTwin [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) : DecidableRel (G.addTrueTwin v₀).Adj
  | some u, some v => inferInstanceAs (Decidable (G.Adj u v))
  | none, some v => inferInstanceAs (Decidable (v = v₀ ∨ G.Adj v₀ v))
  | some u, none => inferInstanceAs (Decidable (u = v₀ ∨ G.Adj v₀ u))
  | none, none => inferInstanceAs (Decidable False)

/-- In `G.addTrueTwin v₀`, the added vertex `none` and `some v₀` form a true-twin pair. -/
theorem isTrueTwin_addTrueTwin (G : SimpleGraph V) (v₀ : V) :
    (G.addTrueTwin v₀).IsTrueTwin none (some v₀) := by
  refine ⟨by simp, fun w hwn hwv ↦ ?_⟩
  rcases w with _ | w
  · exact (hwn rfl).elim
  · have hwv' : w ≠ v₀ := fun h ↦ hwv (congrArg some h)
    simp [hwv']

end AddTrueTwin

section ReplicationPerfection

private lemma induced_chromaticNumber_eq_cliqueNum {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsPerfect) : H.chromaticNumber = H.cliqueNum := by
  rw [← chromaticNumber_congr (induceUnivIso (G := H)),
    ← cliqueNum_congr (induceUnivIso (G := H))]
  exact hH (Set.toFinite Set.univ)

private def induceAddTrueTwinIsoOfNotMem {V : Type*} (G : SimpleGraph V) (v₀ : V)
    {S : Set (Option V)} (hnone : none ∉ S) :
    (G.addTrueTwin v₀).induce S ≃g G.induce {v : V | some v ∈ S} where
  toFun
    | ⟨none, hx⟩ => (hnone hx).elim
    | ⟨some v, hx⟩ => ⟨v, hx⟩
  invFun v := ⟨some v.val, v.property⟩
  left_inv
    | ⟨none, hx⟩ => (hnone hx).elim
    | ⟨some _, _⟩ => rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    cases x with
    | none => exact (hnone hx).elim
    | some u =>
      cases y with
      | none => exact (hnone hy).elim
      | some v => exact Iff.rfl

private noncomputable def induceAddTrueTwinIsoOfNotMemTarget {V : Type*} (G : SimpleGraph V)
    (v₀ : V) {S : Set (Option V)} (hnone : none ∈ S) (hv₀ : some v₀ ∉ S) :
    (G.addTrueTwin v₀).induce S ≃g G.induce (insert v₀ {v : V | some v ∈ S}) := by
  classical
  refine
    { toFun := fun
        | ⟨none, _⟩ => ⟨v₀, Set.mem_insert v₀ _⟩
        | ⟨some v, hv⟩ => ⟨v, Set.mem_insert_of_mem v₀ hv⟩
      invFun := fun ⟨v, hv⟩ ↦
        if h : v = v₀ then ⟨none, hnone⟩
        else ⟨some v, (Set.mem_insert_iff.mp hv).resolve_left h⟩
      left_inv := fun
        | ⟨none, _⟩ => by simp
        | ⟨some v, hv⟩ => by
          have hne : v ≠ v₀ := fun h ↦ hv₀ (h ▸ hv)
          simp [hne]
      right_inv := fun ⟨v, hv⟩ ↦ by
        by_cases h : v = v₀
        · subst h; simp
        · simp [h]
      map_rel_iff' := fun {x y} ↦ ?_ }
  rcases x with ⟨_ | u, hu⟩ <;> rcases y with ⟨_ | v, hv⟩
  · simp
  · have hne : v ≠ v₀ := fun h ↦ hv₀ (h ▸ hv)
    simp [hne]
  · have hne : u ≠ v₀ := fun h ↦ hv₀ (h ▸ hu)
    simp [hne, G.adj_comm]
  · simp

private lemma map_isNClique_induceAddTrueTwin {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {S : Set (Option V)} {k : ℕ} {K : Finset {v : V | some v ∈ S}}
    (hK : (G.induce {v : V | some v ∈ S}).IsNClique k K) :
    ∃ K' : Finset S, ((G.addTrueTwin v₀).induce S).IsNClique k K' := by
  let f : {v : V | some v ∈ S} ↪ S :=
    ⟨fun u ↦ ⟨some u.val, u.property⟩, fun _ _ h ↦ Subtype.ext (Option.some.inj
        (congrArg Subtype.val h))⟩
  refine ⟨K.map f, ?_, by simp [hK.card_eq]⟩
  rw [Finset.coe_map]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
  change G.Adj u.val v.val
  exact hK.isClique hu hv (fun h ↦ hne (congrArg f h))

private lemma isPerfect_induceAddTrueTwin_of_mem_clique {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {S : Set (Option V)} (hS : S.Finite) (hnone : none ∈ S) (hv₀ : some v₀ ∈ S) {m : ℕ}
    (hc : (G.induce {v : V | some v ∈ S}).Coloring (Fin (m + 1)))
    (K : Finset {v : V | some v ∈ S})
    (hK : (G.induce {v : V | some v ∈ S}).IsNClique (m + 1) K) (hv₀K : ⟨v₀, hv₀⟩ ∈ K) :
    ((G.addTrueTwin v₀).induce S).chromaticNumber =
      ((G.addTrueTwin v₀).induce S).cliqueNum := by
  classical
  let H := (G.addTrueTwin v₀).induce S
  have : Finite S := hS.to_subtype
  let f : {v : V | some v ∈ S} ↪ S :=
    ⟨fun u ↦ ⟨some u.val, u.property⟩, fun _ _ h ↦ Subtype.ext (Option.some.inj
        (congrArg Subtype.val h))⟩
  let K' : Finset S := K.map f
  have hK'cl : H.IsClique (K' : Set S) := by
    rw [Finset.coe_map]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    change G.Adj u.val v.val
    exact hK.isClique hu hv (fun h ↦ hne (congrArg f h))
  have hnotmem : ⟨none, hnone⟩ ∉ K' := by
    intro hmem
    obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hmem
    have hval : some u.val = (none : Option V) := congrArg Subtype.val hu
    simp at hval
  let K'' : Finset S := insert ⟨none, hnone⟩ K'
  have hK''_clique : H.IsClique (K'' : Set S) := by
    rw [Finset.coe_insert, isClique_insert]
    refine ⟨hK'cl, fun x hx _ ↦ ?_⟩
    obtain ⟨u, huK, rfl⟩ := Finset.mem_map.mp hx
    change (G.addTrueTwin v₀).Adj none (some u.val)
    by_cases huv₀ : u = ⟨v₀, hv₀⟩
    · subst huv₀; simp
    · exact Or.inr (hK.isClique hv₀K huK (Ne.symm huv₀))
  have hclique_le : m + 2 ≤ H.cliqueNum := by
    have hcard : K''.card = m + 2 := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, hK.card_eq]
    exact hcard ▸ hK''_clique.card_le_cliqueNum
  let c' : H.Coloring (Fin (m + 2)) := Coloring.mk
    (fun
      | ⟨none, _⟩ => Fin.last (m + 1)
      | ⟨some v, hv⟩ => (hc ⟨v, hv⟩).castSucc)
    (fun {x y} hxy ↦ by
      rcases x with ⟨_ | u, hu⟩ <;> rcases y with ⟨_ | v, hv⟩
      · exact (H.irrefl hxy).elim
      · exact (Fin.castSucc_ne_last (hc ⟨v, hv⟩)).symm
      · exact Fin.castSucc_ne_last (hc ⟨u, hu⟩)
      · exact (Fin.castSucc_injective (m + 1)).ne (hc.valid hxy))
  have hcol_le : H.chromaticNumber ≤ ((m + 2 : ℕ) : ℕ∞) := ⟨c'⟩ |> Colorable.chromaticNumber_le
  exact le_antisymm (hcol_le.trans (Nat.cast_le.mpr hclique_le)) H.cliqueNum_le_chromaticNumber

private lemma isPerfect_induceAddTrueTwin_of_not_mem_clique {V : Type*} {G : SimpleGraph V}
    (hG : G.IsPerfect) {v₀ : V} {S : Set (Option V)} (hS : S.Finite)
    (hv₀ : some v₀ ∈ S) {m : ℕ}
    (hclique : (G.induce {v : V | some v ∈ S}).cliqueNum = m + 1)
    (hc : (G.induce {v : V | some v ∈ S}).Coloring (Fin (m + 1)))
    (hnoK : ¬ ∃ K : Finset {v : V | some v ∈ S},
      (G.induce {v : V | some v ∈ S}).IsNClique (m + 1) K ∧ ⟨v₀, hv₀⟩ ∈ K) :
    ((G.addTrueTwin v₀).induce S).chromaticNumber =
      ((G.addTrueTwin v₀).induce S).cliqueNum := by
  classical
  let U₀ : Set V := {v : V | some v ∈ S}
  let H₀ := G.induce U₀
  let H := (G.addTrueTwin v₀).induce S
  have : Finite U₀ := (hS.preimage (Option.some_injective (α := V)).injOn).to_subtype
  have : Finite S := hS.to_subtype
  let u₀ : U₀ := ⟨v₀, hv₀⟩
  let a₀ : Fin (m + 1) := hc u₀
  let C₀ : Set U₀ := {u : U₀ | hc u = a₀}
  let U₁ : Set U₀ := (C₀ \ {u₀})ᶜ
  let H₁ := H₀.induce U₁
  have hclique₁ : H₁.cliqueNum ≤ m := by
    by_contra! hlt
    obtain ⟨K₁, hK₁⟩ := H₁.exists_isNClique_cliqueNum
    have hcard₁ : K₁.card = H₁.cliqueNum := hK₁.card_eq
    obtain ⟨K₁', hK₁'sub, hK₁'card⟩ := Finset.exists_subset_card_eq (by omega : m + 1 ≤ K₁.card)
    have hK₁'cl : H₁.IsClique (K₁' : Set U₁) :=
      fun _ hx _ hy hne ↦ hK₁.isClique (hK₁'sub hx) (hK₁'sub hy) hne
    let K₀ : Finset U₀ := K₁'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hK₀cl : H₀.IsNClique (m + 1) K₀ := by
      refine ⟨?_, by simp [K₀, hK₁'card]⟩
      rw [Finset.coe_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact hK₁'cl hx hy (fun h ↦ hne (congrArg Subtype.val h))
    have hu₀_not : u₀ ∉ K₀ := fun h ↦ hnoK ⟨K₀, hK₀cl, h⟩
    have hsub : K₀.image hc ⊆ Finset.univ.erase a₀ := by
      intro a ha
      obtain ⟨u, huK₀, rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp huK₀
      exact x.property ⟨heq, fun hmem ↦ hu₀_not ((Set.mem_singleton_iff.mp hmem) ▸ huK₀)⟩
    have hinj : Set.InjOn hc (K₀ : Set U₀) := fun x hx y hy hxy ↦ by
      by_contra hne
      exact hc.valid (hK₀cl.isClique hx hy hne) hxy
    have hcard_le : m + 1 ≤ (Finset.univ.erase a₀ : Finset (Fin (m + 1))).card := by
      calc m + 1 = K₀.card := hK₀cl.card_eq.symm
        _ = (K₀.image hc).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.erase a₀ : Finset (Fin (m + 1))).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
      at hcard_le
    omega
  have hperf₁ : H₁.chromaticNumber = H₁.cliqueNum :=
    induced_chromaticNumber_eq_cliqueNum ((hG.induce U₀).induce U₁)
  obtain ⟨c₁⟩ := chromaticNumber_le_iff_colorable.mp (hperf₁.le.trans (Nat.cast_le.mpr hclique₁))
  have hu₀U₁ : u₀ ∈ U₁ := fun hmem ↦ hmem.2 (Set.mem_singleton u₀)
  let c' : H.Coloring (Fin (m + 1)) := Coloring.mk
    (fun
      | ⟨none, _⟩ => a₀.succAbove (c₁ ⟨u₀, hu₀U₁⟩)
      | ⟨some v, hv⟩ =>
        if hC : (⟨v, hv⟩ : U₀) ∈ C₀ then a₀
        else a₀.succAbove (c₁ ⟨⟨v, hv⟩, fun hmem ↦ hC hmem.1⟩))
    (fun {x y} hxy ↦ by
      rcases x with ⟨_ | u, hu⟩ <;> rcases y with ⟨_ | v, hv⟩
      · exact (H.irrefl hxy).elim
      · by_cases hC : (⟨v, hv⟩ : U₀) ∈ C₀
        · simp only [hC, ↓reduceDIte]
          exact Fin.succAbove_ne a₀ _
        · simp only [hC, ↓reduceDIte]
          have huv₀ : v ≠ v₀ := fun h ↦ hC (show hc ⟨v, hv⟩ = a₀ by
            have : (⟨v, hv⟩ : U₀) = u₀ := Subtype.ext h
            rw [this])
          have hadj : H₁.Adj ⟨u₀, hu₀U₁⟩ ⟨⟨v, hv⟩, fun hmem ↦ hC hmem.1⟩ :=
            (hxy : v = v₀ ∨ G.Adj v₀ v).resolve_left huv₀
          exact Fin.succAbove_right_injective.ne (c₁.valid hadj)
      · by_cases hC : (⟨u, hu⟩ : U₀) ∈ C₀
        · simp only [hC, ↓reduceDIte]
          exact (Fin.succAbove_ne a₀ _).symm
        · simp only [hC, ↓reduceDIte]
          have huv₀ : u ≠ v₀ := fun h ↦ hC (show hc ⟨u, hu⟩ = a₀ by
            have : (⟨u, hu⟩ : U₀) = u₀ := Subtype.ext h
            rw [this])
          have hadj : H₁.Adj ⟨⟨u, hu⟩, fun hmem ↦ hC hmem.1⟩ ⟨u₀, hu₀U₁⟩ :=
            ((hxy : u = v₀ ∨ G.Adj v₀ u).resolve_left huv₀).symm
          exact Fin.succAbove_right_injective.ne (c₁.valid hadj)
      · by_cases huC : (⟨u, hu⟩ : U₀) ∈ C₀ <;> by_cases hvC : (⟨v, hv⟩ : U₀) ∈ C₀
        · simp only [huC, hvC, ↓reduceDIte]
          exact absurd ((huC : hc ⟨u, hu⟩ = a₀).trans (hvC : hc ⟨v, hv⟩ = a₀).symm)
            (hc.valid hxy)
        · simp only [huC, hvC, ↓reduceDIte]
          exact (Fin.succAbove_ne a₀ _).symm
        · simp only [huC, hvC, ↓reduceDIte]
          exact Fin.succAbove_ne a₀ _
        · simp only [huC, hvC, ↓reduceDIte]
          exact Fin.succAbove_right_injective.ne (c₁.valid hxy))
  obtain ⟨K₀, hK₀⟩ := H₀.exists_isNClique_cliqueNum
  rw [hclique] at hK₀
  obtain ⟨K', hK'⟩ := map_isNClique_induceAddTrueTwin (v₀ := v₀) hK₀
  have hcol_le : H.chromaticNumber ≤ ((m + 1 : ℕ) : ℕ∞) := ⟨c'⟩ |> Colorable.chromaticNumber_le
  have hclique_le : ((m + 1 : ℕ) : ℕ∞) ≤ H.cliqueNum :=
    Nat.cast_le.mpr (hK'.card_eq ▸ hK'.isClique.card_le_cliqueNum)
  exact le_antisymm (hcol_le.trans hclique_le) H.cliqueNum_le_chromaticNumber

/-- **Lovász's Single-Vertex Replication Lemma**: attaching a true twin `none` to any vertex `v₀`
of a Berge-perfect simple graph `G` yields a Berge-perfect simple graph `G.addTrueTwin v₀`. -/
theorem IsPerfect.addTrueTwin {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect) (v₀ : V) :
    (G.addTrueTwin v₀).IsPerfect := by
  classical
  intro S hS
  by_cases hnone : none ∉ S
  · let e := induceAddTrueTwinIsoOfNotMem G v₀ hnone
    rw [chromaticNumber_congr e, cliqueNum_congr e]
    exact hG (hS.preimage (Option.some_injective (α := V)).injOn)
  · rw [not_not] at hnone
    by_cases hv₀ : some v₀ ∉ S
    · let e := induceAddTrueTwinIsoOfNotMemTarget G v₀ hnone hv₀
      rw [chromaticNumber_congr e, cliqueNum_congr e]
      exact hG ((hS.preimage (Option.some_injective (α := V)).injOn).insert v₀)
    · rw [not_not] at hv₀
      let U₀ : Set V := {v : V | some v ∈ S}
      let H₀ := G.induce U₀
      have hU₀fin : U₀.Finite := hS.preimage (Option.some_injective (α := V)).injOn
      have : Finite U₀ := hU₀fin.to_subtype
      have : Nonempty U₀ := ⟨⟨v₀, hv₀⟩⟩
      obtain ⟨m, hm⟩ : ∃ m, H₀.cliqueNum = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero H₀.cliqueNum_ne_zero_of_finite
      have hperf₀ : H₀.chromaticNumber = ((m + 1 : ℕ) : ℕ∞) := by
        rw [induced_chromaticNumber_eq_cliqueNum (hG.induce U₀), hm]
      obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hperf₀.le
      by_cases hK : ∃ K : Finset U₀, H₀.IsNClique (m + 1) K ∧ ⟨v₀, hv₀⟩ ∈ K
      · obtain ⟨K, hKcl, hv₀K⟩ := hK
        exact isPerfect_induceAddTrueTwin_of_mem_clique hS hnone hv₀ c K hKcl hv₀K
      · exact isPerfect_induceAddTrueTwin_of_not_mem_clique hG hS hv₀ hm c hK

end ReplicationPerfection

section CliqueReplication

variable {V : Type*}

/-- Clique replication (vertex blowup) of a simple graph `G` with nonnegative vertex weights
`w : V → ℕ`, replacing each vertex `v : V` by a clique of size `w v`. -/
@[expose]
def cliqueReplication (G : SimpleGraph V) (w : V → ℕ) :
    SimpleGraph ((v : V) × Fin (w v)) where
  Adj p q := (p.1 = q.1 ∧ p.2.val ≠ q.2.val) ∨ G.Adj p.1 q.1
  symm := ⟨by
    rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ (⟨rfl, hne⟩ | hadj)
    · exact Or.inl ⟨rfl, hne.symm⟩
    · exact Or.inr (G.symm.symm _ _ hadj)⟩
  loopless := ⟨by
    rintro ⟨v, i⟩ (⟨_, hne⟩ | hadj)
    · exact hne rfl
    · exact G.irrefl hadj⟩

/-- Definitional expansion of `SimpleGraph.cliqueReplication`. -/
lemma cliqueReplication_def (G : SimpleGraph V) (w : V → ℕ) :
    G.cliqueReplication w =
      { Adj := fun p q ↦ (p.1 = q.1 ∧ p.2.val ≠ q.2.val) ∨ G.Adj p.1 q.1
        symm := ⟨by
          rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ (⟨rfl, hne⟩ | hadj)
          · exact Or.inl ⟨rfl, hne.symm⟩
          · exact Or.inr (G.symm.symm _ _ hadj)⟩
        loopless := ⟨by
          rintro ⟨v, i⟩ (⟨_, hne⟩ | hadj)
          · exact hne rfl
          · exact G.irrefl hadj⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.cliqueReplication`. -/
@[simp, grind =]
theorem cliqueReplication_adj {G : SimpleGraph V} {w : V → ℕ} {p q : (v : V) × Fin (w v)} :
    (G.cliqueReplication w).Adj p q ↔ (p.1 = q.1 ∧ p.2.val ≠ q.2.val) ∨ G.Adj p.1 q.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.cliqueReplication`. -/
instance instDecidableRelCliqueReplication [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) : DecidableRel (G.cliqueReplication w).Adj :=
  fun p q ↦ inferInstanceAs (Decidable ((p.1 = q.1 ∧ p.2.val ≠ q.2.val) ∨ G.Adj p.1 q.1))

/-- Clique replication does not increase the independence number of a finite simple graph. -/
theorem cliqueReplication_indepNum_le [Finite V] (G : SimpleGraph V) (w : V → ℕ) :
    (G.cliqueReplication w).indepNum ≤ G.indepNum := by
  classical
  obtain ⟨I, hI⟩ := (G.cliqueReplication w).exists_isNIndepSet_indepNum
  have hinj : Set.InjOn Sigma.fst (I : Set ((v : V) × Fin (w v))) := by
    rintro ⟨v₁, i₁⟩ hp ⟨v₂, i₂⟩ hq (rfl : v₁ = v₂)
    by_contra hne
    have hval : i₁.val ≠ i₂.val := fun h ↦ hne (congrArg (Sigma.mk v₁) (Fin.ext h))
    exact hI.isIndepSet hp hq hne (Or.inl ⟨rfl, hval⟩)
  have hind : G.IsIndepSet ((I.image Sigma.fst : Finset V) : Set V) := by
    rw [Finset.coe_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne hadj
    exact hI.isIndepSet hp hq (fun h ↦ hne (congrArg Sigma.fst h)) (Or.inr hadj)
  calc (G.cliqueReplication w).indepNum
      = I.card := hI.card_eq.symm
    _ = (I.image Sigma.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ G.indepNum := hind.card_le_indepNum

private def cliqueReplicationIsoInduceOfLeOne (G : SimpleGraph V) (w : V → ℕ)
    (hw : ∀ v : V, w v ≤ 1) :
    G.cliqueReplication w ≃g G.induce {v : V | w v = 1} where
  toFun
    | ⟨v, i⟩ => ⟨v, Nat.le_antisymm (hw v) (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  invFun v := ⟨v.val, ⟨0, by rw [v.property]; exact zero_lt_one⟩⟩
  left_inv
    | ⟨v, i⟩ => by
      have h0 : i.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le i.isLt (hw v))
      exact congrArg (Sigma.mk v) (Fin.ext h0.symm)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩
    have hi₁ : i₁.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le i₁.isLt (hw v₁))
    have hi₂ : i₂.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le i₂.isLt (hw v₂))
    simp [hi₁, hi₂]

private noncomputable def cliqueReplicationSuccIsoAddTrueTwin [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℕ) (v₀ : V) (m : ℕ) (hm : 0 < m) (hwv₀ : w v₀ = m + 1) :
    G.cliqueReplication w ≃g
      (G.cliqueReplication (Function.update w v₀ m)).addTrueTwin
        ⟨v₀, ⟨0, by rw [Function.update_self]; exact hm⟩⟩ := by
  have hw_self : Function.update w v₀ m v₀ = m := Function.update_self v₀ m w
  have hw_ne : ∀ {v : V}, v ≠ v₀ → Function.update w v₀ m v = w v :=
    fun hv ↦ Function.update_of_ne hv m w
  have hw_le : ∀ v : V, Function.update w v₀ m v ≤ w v := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; rw [hw_self, hwv₀]; exact Nat.le_succ m
    · rw [hw_ne hv]
  refine
    { toFun := fun ⟨v, i⟩ ↦
        if hv : v = v₀ then
          if hi : i.val = m then none
          else some ⟨v₀, ⟨i.val, by
            have h1 : i.val < m + 1 := by subst hv; rw [← hwv₀]; exact i.isLt
            rw [hw_self]
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hi⟩⟩
        else
          some ⟨v, ⟨i.val, by rw [hw_ne hv]; exact i.isLt⟩⟩
      invFun := fun
        | none => ⟨v₀, ⟨m, by rw [hwv₀]; exact Nat.lt_succ_self m⟩⟩
        | some ⟨v, i⟩ => ⟨v, ⟨i.val, Nat.lt_of_lt_of_le i.isLt (hw_le v)⟩⟩
      left_inv := fun ⟨v, i⟩ ↦ by
        by_cases hv : v = v₀
        · subst hv
          by_cases hi : i.val = m
          · simp only [↓reduceDIte, hi]
            exact congrArg (Sigma.mk v) (Fin.ext hi.symm)
          · simp only [↓reduceDIte, hi]
        · simp only [hv, ↓reduceDIte]
      right_inv := fun
        | none => by simp
        | some ⟨v, i⟩ => by
          by_cases hv : v = v₀
          · subst hv
            have hne : i.val ≠ m := Nat.ne_of_lt (i.isLt.trans_eq hw_self)
            simp [hne]
          · simp [hv]
      map_rel_iff' := fun {p q} ↦ ?_ }
  rcases p with ⟨v₁, i₁⟩
  rcases q with ⟨v₂, i₂⟩
  by_cases hv₁ : v₁ = v₀ <;> by_cases hv₂ : v₂ = v₀
  · subst hv₁ hv₂
    by_cases hi₁ : i₁.val = m <;> by_cases hi₂ : i₂.val = m
    · simp [hi₁, hi₂]
    · simp [hi₁, hi₂, Ne.symm hi₂]
      by_cases h0 : i₂.val = 0 <;> simp [h0, Ne.symm]
    · simp [hi₁, hi₂]
      by_cases h0 : i₁.val = 0 <;> simp [h0, Ne.symm]
    · simp [hi₁, hi₂]
  · subst hv₁
    by_cases hi₁ : i₁.val = m
    · simp [hi₁, hv₂, Ne.symm hv₂]
    · simp [hi₁, hv₂]
  · subst hv₂
    by_cases hi₂ : i₂.val = m
    · simp [hv₁, Ne.symm hv₁, hi₂, G.adj_comm]
    · simp [hv₁, hi₂]
  · simp [hv₁, hv₂]

/-- **General Clique Replication Theorem**: if `G` is a finite Berge-perfect simple graph and
`w : V → ℕ` is any weight function, then `G.cliqueReplication w` is Berge-perfect. -/
theorem IsPerfect.cliqueReplication [Finite V] {G : SimpleGraph V} (hG : G.IsPerfect)
    (w : V → ℕ) : (G.cliqueReplication w).IsPerfect := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices h : ∀ n : ℕ, ∀ w : V → ℕ, (∑ v : V, (w v - 1)) = n →
      (G.cliqueReplication w).IsPerfect from h (∑ v : V, (w v - 1)) w rfl
  intro n
  induction n with
  | zero =>
    intro w hsum
    have hw : ∀ v : V, w v ≤ 1 := by
      intro v
      have hv0 : w v - 1 = 0 :=
        Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
      omega
    exact (Iso.isPerfect_iff (cliqueReplicationIsoInduceOfLeOne G w hw)).mpr
      (hG.induce {v : V | w v = 1})
  | succ k ih =>
    intro w hsum
    have hex : ∃ v₀ : V, 2 ≤ w v₀ := by
      by_contra! hle
      have h0 : (∑ v : V, (w v - 1)) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by have := hle v; omega
      omega
    obtain ⟨v₀, hv₀⟩ := hex
    let m : ℕ := w v₀ - 1
    have hm : 0 < m := by omega
    have hwv₀ : w v₀ = m + 1 := by omega
    let w' : V → ℕ := Function.update w v₀ m
    have hsum' : (∑ v : V, (w' v - 1)) = k := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun v ↦ w v - 1) (Finset.mem_univ v₀)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun v ↦ w' v - 1) (Finset.mem_univ v₀)).symm
      have hrest : (∑ v ∈ Finset.univ.erase v₀, (w' v - 1)) =
          ∑ v ∈ Finset.univ.erase v₀, (w v - 1) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [w', Finset.ne_of_mem_erase hv]
      have hw'v₀ : w' v₀ - 1 = m - 1 := by simp [w']
      omega
    have hw' : (G.cliqueReplication w').IsPerfect := ih w' hsum'
    have htwin := hw'.addTrueTwin ⟨v₀, ⟨0, by simpa [w'] using hm⟩⟩
    exact (Iso.isPerfect_iff
      (cliqueReplicationSuccIsoAddTrueTwin G w v₀ m hm hwv₀)).mpr htwin

/-- **General Clique Replication Theorem (arbitrary vertex types)**: if `G` is a Berge-perfect
simple graph on an arbitrary (possibly infinite) vertex type `V` and `w : V → ℕ` is any weight
function, then `G.cliqueReplication w` is Berge-perfect. -/
theorem isPerfect_cliqueReplication {G : SimpleGraph V} (hG : G.IsPerfect) (w : V → ℕ) :
    (G.cliqueReplication w).IsPerfect := by
  classical
  intro S hS
  have : Finite S := hS.to_subtype
  let T : Set V := Sigma.fst '' S
  have hT : T.Finite := hS.image Sigma.fst
  have : Finite T := hT.to_subtype
  let H := G.induce T
  let wT : T → ℕ := fun t ↦ w t.val
  let toT : S → (t : T) × Fin (wT t) := fun p ↦ ⟨⟨p.val.1, ⟨p.val, p.property, rfl⟩⟩, p.val.2⟩
  have htoT_inj : Function.Injective toT := fun ⟨⟨u₁, i₁⟩, _⟩ ⟨⟨u₂, i₂⟩, _⟩ heq ↦ by
    have hu : u₁ = u₂ := congrArg (fun q : (t : T) × Fin (wT t) ↦ q.1.val) heq
    subst hu
    have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
    subst hi
    rfl
  let emb : (G.cliqueReplication w).induce S ↪g H.cliqueReplication wT :=
    { toFun := toT
      inj' := htoT_inj
      map_rel_iff' := fun {p q} ↦ by
        change (H.cliqueReplication wT).Adj (toT p) (toT q) ↔
          ((G.cliqueReplication w).induce S).Adj p q
        simp [toT, H, cliqueReplication_adj, Subtype.ext_iff] }
  have hT_perf : (H.cliqueReplication wT).IsPerfect := (hG.induce T).cliqueReplication wT
  exact induced_chromaticNumber_eq_cliqueNum (emb.isPerfect hT_perf)

end CliqueReplication

section Witnesses

/-- Adding a true twin to `cycleGraph 4` preserves Berge perfection, giving a non-chordal
perfect graph. -/
theorem isPerfect_addTrueTwin_cycleGraph_four : ((cycleGraph 4).addTrueTwin 0).IsPerfect :=
  isPerfect_cycleGraph_four.addTrueTwin 0

/-- Clique replication of the complete graph `⊤` on an arbitrary vertex type equals the complete
graph on the replicated vertex type. -/
@[simp]
theorem cliqueReplication_top {V : Type*} (w : V → ℕ) :
    (⊤ : SimpleGraph V).cliqueReplication w = ⊤ := by
  ext ⟨v₁, i₁⟩ ⟨v₂, i₂⟩
  simp only [cliqueReplication_adj, top_adj, ne_eq, Sigma.mk.inj_iff]
  by_cases hv : v₁ = v₂
  · subst hv; simp [Fin.ext_iff]
  · simp [hv]

/-- Clique replication of the complete graph `⊤` on any (possibly infinite) vertex type `V` is
Berge-perfect. -/
theorem isPerfect_cliqueReplication_top {V : Type*} (w : V → ℕ) :
    ((⊤ : SimpleGraph V).cliqueReplication w).IsPerfect := by
  rw [cliqueReplication_top]
  exact isChordal_top.isPerfect

end Witnesses

end SimpleGraph
