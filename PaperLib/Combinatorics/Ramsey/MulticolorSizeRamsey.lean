module

public import PaperLib.Combinatorics.Ramsey.SizeRamsey

/-!
# Multicolor Size Ramsey Numbers and Edge-Minimal Host Graphs

This module develops multicolor size Ramsey numbers, multicolor restricted size Ramsey numbers, and
edge-minimal multicolor Ramsey host graphs on top of `SimpleGraph.IsEdgeRamsey`,
`SimpleGraph.edgeRamseyNumber`, and `SimpleGraph.sizeRamseyNumber₂`:

1. **Multicolor size Ramsey numbers and edge-minimal hosts**: `SimpleGraph.sizeRamseyNumber`,
   `SimpleGraph.restrictedSizeRamseyNumber`, and `SimpleGraph.IsEdgeMinimalRamsey`.
2. **Attainment, thresholds, invariance, and bounds**: attainment on `Fin N`, threshold
   equivalences, `r̂(H) ≤ r*(H) ≤ (edgeRamseyNumber H).choose 2`, monotonicity under `⊑`,
   invariance under target isomorphisms and palette reindexing, and consistency with the two-color
   size Ramsey number `SimpleGraph.sizeRamseyNumber₂`.
3. **Edge-minimal spanning subgraphs and exact `P₃` evaluations**: existence of edge-minimal
   spanning subgraphs inside any finite multicolor edge-Ramsey host graph, the exact two-color
   evaluation `r̂(P₃, P₃) = 3`, edge-minimality of `K₃` for `(P₃, P₃)`, and non-minimality of
   `P₃` for `(P₃, P₃)`.

## Main declarations

- `SimpleGraph.sizeRamseyNumber`, `SimpleGraph.sizeRamseyNumber_def`: multicolor size Ramsey
  number `r̂(H)` and its definitional unfolding.
- `SimpleGraph.restrictedSizeRamseyNumber`, `SimpleGraph.restrictedSizeRamseyNumber_def`:
  multicolor restricted size Ramsey number `r*(H)` and its definitional unfolding.
- `SimpleGraph.IsEdgeMinimalRamsey`, `SimpleGraph.isEdgeMinimalRamsey_def`,
  `SimpleGraph.isEdgeMinimalRamsey_iff`: edge-minimal multicolor Ramsey host predicate.
- `SimpleGraph.exists_isEdgeRamsey_ncard_edgeSet_eq_sizeRamseyNumber`,
  `SimpleGraph.exists_isEdgeRamsey_card_edgeFinset_eq_sizeRamseyNumber`,
  `SimpleGraph.exists_isEdgeRamsey_ncard_edgeSet_eq_restrictedSizeRamseyNumber`,
  `SimpleGraph.sizeRamseyNumber_le_ncard_edgeSet`,
  `SimpleGraph.sizeRamseyNumber_le_card_edgeFinset`, `SimpleGraph.sizeRamseyNumber_le_iff`,
  `SimpleGraph.le_sizeRamseyNumber_iff`,
  `SimpleGraph.le_sizeRamseyNumber_of_forall_card_edgeFinset`,
  `SimpleGraph.sizeRamseyNumber_le_restrictedSizeRamseyNumber`,
  `SimpleGraph.restrictedSizeRamseyNumber_le_choose`, `SimpleGraph.sizeRamseyNumber_le_choose`:
  attainment, threshold characterizations, and binomial upper bounds.
- `SimpleGraph.sizeRamseyNumber_mono`, `SimpleGraph.sizeRamseyNumber_congr`,
  `SimpleGraph.sizeRamseyNumber_comp_equiv`,
  `SimpleGraph.sizeRamseyNumber_fin_two_eq_sizeRamseyNumber₂`: monotonicity, isomorphism and
  palette invariance, and two-color bridge.
- `SimpleGraph.exists_isEdgeMinimalRamsey_le`: existence of edge-minimal spanning subgraphs.
- `SimpleGraph.sizeRamseyNumber_fin_two_pathGraph_three`,
  `SimpleGraph.isEdgeMinimalRamsey_top_fin_three_pathGraph_three`,
  `SimpleGraph.not_isEdgeMinimalRamsey_pathGraph_three`: exact `P₃` evaluation and
  edge-minimality characterizations on `Fin 3`.

## References

* Csongor Beke, Anqi Li, Julian Sahasrabudhe, *The multicolour size Ramsey number of a path*,
  arXiv:2511.16656 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

universe u

/-! ### 1. Multicolor Size Ramsey Numbers and Edge-Minimal Host Predicates -/

section Defs

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

private lemma Iso.ncard_edgeSet_eq {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : G.edgeSet.ncard = G'.edgeSet.ncard := by
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr e.mapEdgeSet

/-- The multicolor size Ramsey number `r̂(H)`: the minimum edge count of a finite graph
`F : SimpleGraph (Fin N)` satisfying `F.IsEdgeRamsey H`. -/
noncomputable def sizeRamseyNumber {κ : Type*} {W : κ → Type*}
    (H : ∀ i, SimpleGraph (W i)) : ℕ :=
  sInf {m : ℕ | ∃ (N : ℕ) (F : SimpleGraph (Fin N)), F.IsEdgeRamsey H ∧ F.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.sizeRamseyNumber`. -/
lemma sizeRamseyNumber_def {κ : Type*} {W : κ → Type*} (H : ∀ i, SimpleGraph (W i)) :
    sizeRamseyNumber H =
      sInf {m : ℕ | ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
        F.IsEdgeRamsey H ∧ F.edgeSet.ncard = m} := by rfl

/-- The multicolor restricted size Ramsey number `r*(H)`: the minimum edge count of a graph
`F : SimpleGraph (Fin (edgeRamseyNumber H))` satisfying `F.IsEdgeRamsey H`. -/
noncomputable def restrictedSizeRamseyNumber {κ : Type*} {W : κ → Type*}
    (H : ∀ i, SimpleGraph (W i)) : ℕ :=
  sInf {m : ℕ | ∃ F : SimpleGraph (Fin (edgeRamseyNumber H)),
    F.IsEdgeRamsey H ∧ F.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.restrictedSizeRamseyNumber`. -/
lemma restrictedSizeRamseyNumber_def {κ : Type*} {W : κ → Type*}
    (H : ∀ i, SimpleGraph (W i)) :
    restrictedSizeRamseyNumber H =
      sInf {m : ℕ | ∃ F : SimpleGraph (Fin (edgeRamseyNumber H)),
        F.IsEdgeRamsey H ∧ F.edgeSet.ncard = m} := by rfl

/-- A simple graph `G` is edge-minimal multicolor Ramsey for `H` if `G` satisfies
`G.IsEdgeRamsey H` and no proper spanning subgraph `G' < G` satisfies `G'.IsEdgeRamsey H`. -/
def IsEdgeMinimalRamsey {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) : Prop :=
  G.IsEdgeRamsey H ∧ ∀ G' < G, ¬ G'.IsEdgeRamsey H

/-- Definitional unfolding of `SimpleGraph.IsEdgeMinimalRamsey`. -/
lemma isEdgeMinimalRamsey_def {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) :
    G.IsEdgeMinimalRamsey H = (G.IsEdgeRamsey H ∧ ∀ G' < G, ¬ G'.IsEdgeRamsey H) := by rfl

/-- Characterization of `SimpleGraph.IsEdgeMinimalRamsey`. -/
lemma isEdgeMinimalRamsey_iff {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} :
    G.IsEdgeMinimalRamsey H ↔ G.IsEdgeRamsey H ∧ ∀ G' < G, ¬ G'.IsEdgeRamsey H := by rfl

end Defs

/-! ### 2. Attainment, Thresholds, Bounds, Invariance, and Two-Color Bridge -/

section BoundsAndInvariance

/-- Attainment of `SimpleGraph.sizeRamseyNumber` on `Fin N` via `Set.ncard`. -/
theorem exists_isEdgeRamsey_ncard_edgeSet_eq_sizeRamseyNumber {κ : Type*} [Finite κ]
    {W : κ → Type*} [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsEdgeRamsey H ∧ F.edgeSet.ncard = sizeRamseyNumber H := by
  rw [sizeRamseyNumber_def]
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsEdgeRamsey H ∧ F.edgeSet.ncard = m})
    ⟨_, edgeRamseyNumber H, ⊤, isEdgeRamsey_top_edgeRamseyNumber H, rfl⟩

/-- Attainment of `SimpleGraph.sizeRamseyNumber` stated with `Finset.card` of `edgeFinset`. -/
theorem exists_isEdgeRamsey_card_edgeFinset_eq_sizeRamseyNumber {κ : Type*} [Finite κ]
    {W : κ → Type*} [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsEdgeRamsey H ∧ ∀ [DecidableRel F.Adj], #F.edgeFinset = sizeRamseyNumber H := by
  obtain ⟨N, F, hF, hcard⟩ := exists_isEdgeRamsey_ncard_edgeSet_eq_sizeRamseyNumber H
  exact ⟨N, F, hF, (ncard_edgeSet_eq_card_edgeFinset F).symm.trans hcard⟩

/-- Attainment of `SimpleGraph.restrictedSizeRamseyNumber` via `Set.ncard`. -/
theorem exists_isEdgeRamsey_ncard_edgeSet_eq_restrictedSizeRamseyNumber {κ : Type*} [Finite κ]
    {W : κ → Type*} [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    ∃ F : SimpleGraph (Fin (edgeRamseyNumber H)),
      F.IsEdgeRamsey H ∧ F.edgeSet.ncard = restrictedSizeRamseyNumber H := by
  rw [restrictedSizeRamseyNumber_def]
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ F : SimpleGraph (Fin (edgeRamseyNumber H)),
      F.IsEdgeRamsey H ∧ F.edgeSet.ncard = m})
    ⟨_, ⊤, isEdgeRamsey_top_edgeRamseyNumber H, rfl⟩

/-- Upper bound for `SimpleGraph.sizeRamseyNumber` from any finite edge-Ramsey host graph `F`. -/
theorem sizeRamseyNumber_le_ncard_edgeSet {V κ : Type*} [Finite V] {W : κ → Type*}
    {F : SimpleGraph V} {H : ∀ i, SimpleGraph (W i)} (hF : F.IsEdgeRamsey H) :
    sizeRamseyNumber H ≤ F.edgeSet.ncard := by
  cases nonempty_fintype V
  let e : F ≃g F.overFin rfl := F.overFinIso rfl
  rw [sizeRamseyNumber_def]
  exact Nat.sInf_le
    ⟨Fintype.card V, F.overFin rfl, e.isEdgeRamsey_iff.mp hF, e.ncard_edgeSet_eq.symm⟩

/-- Upper bound for `SimpleGraph.sizeRamseyNumber` in terms of `#F.edgeFinset`. -/
theorem sizeRamseyNumber_le_card_edgeFinset {V κ : Type*} [Fintype V] {W : κ → Type*}
    {F : SimpleGraph V} [DecidableRel F.Adj] {H : ∀ i, SimpleGraph (W i)}
    (hF : F.IsEdgeRamsey H) :
    sizeRamseyNumber H ≤ #F.edgeFinset :=
  ncard_edgeSet_eq_card_edgeFinset F ▸ sizeRamseyNumber_le_ncard_edgeSet hF

/-- Upper threshold characterization of `SimpleGraph.sizeRamseyNumber` for finite palettes and
finite target graphs. -/
theorem sizeRamseyNumber_le_iff {κ : Type*} [Finite κ] {W : κ → Type*} [∀ i, Finite (W i)]
    {H : ∀ i, SimpleGraph (W i)} {m : ℕ} :
    sizeRamseyNumber H ≤ m ↔
      ∃ (N : ℕ) (F : SimpleGraph (Fin N)), F.IsEdgeRamsey H ∧ F.edgeSet.ncard ≤ m := by
  refine ⟨fun hle ↦ ?_, fun ⟨_, _, hF, hle⟩ ↦ (sizeRamseyNumber_le_ncard_edgeSet hF).trans hle⟩
  obtain ⟨N, F, hF, hcard⟩ := exists_isEdgeRamsey_ncard_edgeSet_eq_sizeRamseyNumber H
  exact ⟨N, F, hF, hcard ▸ hle⟩

/-- Lower threshold characterization of `SimpleGraph.sizeRamseyNumber` for finite palettes and
finite target graphs. -/
theorem le_sizeRamseyNumber_iff {κ : Type*} [Finite κ] {W : κ → Type*} [∀ i, Finite (W i)]
    {H : ∀ i, SimpleGraph (W i)} {m : ℕ} :
    m ≤ sizeRamseyNumber H ↔
      ∀ (N : ℕ) (F : SimpleGraph (Fin N)), F.IsEdgeRamsey H → m ≤ F.edgeSet.ncard := by
  refine ⟨fun hm _ _ hF ↦ hm.trans (sizeRamseyNumber_le_ncard_edgeSet hF), fun h ↦ ?_⟩
  obtain ⟨N, F, hF, hcard⟩ := exists_isEdgeRamsey_ncard_edgeSet_eq_sizeRamseyNumber H
  exact hcard ▸ h N F hF

/-- Convenience lower-bound criterion for `SimpleGraph.sizeRamseyNumber` via `#F.edgeFinset`. -/
theorem le_sizeRamseyNumber_of_forall_card_edgeFinset {κ : Type*} [Finite κ] {W : κ → Type*}
    [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)} {m : ℕ}
    (h : ∀ (N : ℕ) (F : SimpleGraph (Fin N)) [DecidableRel F.Adj],
      F.IsEdgeRamsey H → m ≤ #F.edgeFinset) :
    m ≤ sizeRamseyNumber H := by
  refine le_sizeRamseyNumber_iff.mpr fun N F hF ↦ ?_
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset]
  exact h N F hF

/-- The unrestricted multicolor size Ramsey number is at most the restricted multicolor size
Ramsey number. -/
theorem sizeRamseyNumber_le_restrictedSizeRamseyNumber {κ : Type*} [Finite κ] {W : κ → Type*}
    [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    sizeRamseyNumber H ≤ restrictedSizeRamseyNumber H := by
  obtain ⟨_, hF, hcard⟩ := exists_isEdgeRamsey_ncard_edgeSet_eq_restrictedSizeRamseyNumber H
  exact hcard ▸ sizeRamseyNumber_le_ncard_edgeSet hF

/-- Universal binomial upper bound for `SimpleGraph.restrictedSizeRamseyNumber`. -/
theorem restrictedSizeRamseyNumber_le_choose {κ : Type*} [Finite κ] {W : κ → Type*}
    [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    restrictedSizeRamseyNumber H ≤ (edgeRamseyNumber H).choose 2 := by
  classical
  rw [restrictedSizeRamseyNumber_def]
  refine Nat.sInf_le ⟨⊤, isEdgeRamsey_top_edgeRamseyNumber H, ?_⟩
  rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Universal binomial upper bound for `SimpleGraph.sizeRamseyNumber`. -/
theorem sizeRamseyNumber_le_choose {κ : Type*} [Finite κ] {W : κ → Type*} [∀ i, Finite (W i)]
    (H : ∀ i, SimpleGraph (W i)) :
    sizeRamseyNumber H ≤ (edgeRamseyNumber H).choose 2 :=
  (sizeRamseyNumber_le_restrictedSizeRamseyNumber H).trans (restrictedSizeRamseyNumber_le_choose H)

/-- Monotonicity of `SimpleGraph.sizeRamseyNumber` in the target graph family under `⊑`. -/
theorem sizeRamseyNumber_mono {κ : Type*} [Finite κ] {W W' : κ → Type*} [∀ i, Finite (W i)]
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (hH : ∀ i, H' i ⊑ H i) :
    sizeRamseyNumber H' ≤ sizeRamseyNumber H := by
  obtain ⟨_, _, hF, hcard⟩ := exists_isEdgeRamsey_ncard_edgeSet_eq_sizeRamseyNumber H
  exact hcard ▸ sizeRamseyNumber_le_ncard_edgeSet (hF.mono_target hH)

/-- Invariance of `SimpleGraph.sizeRamseyNumber` under componentwise target graph
isomorphisms. -/
theorem sizeRamseyNumber_congr {κ : Type*} {W W' : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (e : ∀ i, H i ≃g H' i) :
    sizeRamseyNumber H = sizeRamseyNumber H' := by
  rw [sizeRamseyNumber_def, sizeRamseyNumber_def]
  congr 1; ext m; simp_rw [isEdgeRamsey_iff_of_target_iso e]

private lemma isContained_congr_idx {κ : Type*} {W : κ → Type*} {H : ∀ i, SimpleGraph (W i)}
    {i j : κ} (h : i = j) : H i ⊑ H j := by
  subst h; exact IsContained.refl _

private lemma isEdgeRamsey_comp_equiv_iff {V κ κ' : Type*} {W : κ → Type*}
    {F : SimpleGraph V} (e : κ' ≃ κ) (H : ∀ i, SimpleGraph (W i)) :
    F.IsEdgeRamsey (fun j ↦ H (e j)) ↔ F.IsEdgeRamsey H := by
  rw [isEdgeRamsey_iff, isEdgeRamsey_iff]
  refine ⟨fun h C ↦ ?_, fun h C ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h (C.compRight e.symm)
    have hlg : (C.compRight e.symm).labelGraph j = C.labelGraph (e j) := by
      simpa using C.labelGraph_compRight_of_injective e.symm.injective (e j)
    exact ⟨e j, hlg ▸ hj⟩
  · obtain ⟨i, hi⟩ := h (C.compRight e)
    have hlg : (C.compRight e).labelGraph i = C.labelGraph (e.symm i) := by
      simpa using C.labelGraph_compRight_of_injective e.injective (e.symm i)
    exact ⟨e.symm i, (isContained_congr_idx (e.apply_symm_apply i)).trans (hlg ▸ hi)⟩

/-- Invariance of `SimpleGraph.sizeRamseyNumber` under reindexing the color palette along an
equivalence `e : κ' ≃ κ`. -/
theorem sizeRamseyNumber_comp_equiv {κ κ' : Type*} {W : κ → Type*} (e : κ' ≃ κ)
    (H : ∀ i, SimpleGraph (W i)) :
    sizeRamseyNumber (fun j ↦ H (e j)) = sizeRamseyNumber H := by
  rw [sizeRamseyNumber_def, sizeRamseyNumber_def]
  congr 1; ext m; simp_rw [isEdgeRamsey_comp_equiv_iff e H]

/-- Consistency between `SimpleGraph.sizeRamseyNumber` over `Fin 2` via `Fin.cases` and
`SimpleGraph.sizeRamseyNumber₂` for target vertex types in a common universe. -/
theorem sizeRamseyNumber_fin_two_eq_sizeRamseyNumber₂ {W₀ W₁ : Type u}
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    sizeRamseyNumber (W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁))
      (Fin.cases H₀ (fun _ ↦ H₁)) = sizeRamseyNumber₂ H₀ H₁ := by
  rw [sizeRamseyNumber_def, sizeRamseyNumber₂_def]
  congr 1; ext m; simp_rw [isEdgeRamsey_fin_two_iff]

end BoundsAndInvariance

/-! ### 3. Edge-Minimal Spanning Subgraphs and Concrete Witnesses -/

section EdgeMinimalAndWitnesses

/-- Every finite multicolor edge-Ramsey host graph `G` contains an edge-minimal spanning subgraph
`G' ≤ G` that is still edge-Ramsey for `H`. -/
theorem exists_isEdgeMinimalRamsey_le {V κ : Type*} [Finite V] {W : κ → Type*}
    {G : SimpleGraph V} {H : ∀ i, SimpleGraph (W i)} (hG : G.IsEdgeRamsey H) :
    ∃ G' ≤ G, G'.IsEdgeMinimalRamsey H := by
  classical
  cases nonempty_fintype V
  suffices haux : ∀ n : ℕ, ∀ G : SimpleGraph V, #G.edgeFinset = n →
      G.IsEdgeRamsey H → ∃ G' ≤ G, G'.IsEdgeMinimalRamsey H from haux _ G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hn hG
    by_cases hmin : ∀ G' < G, ¬ G'.IsEdgeRamsey H
    · exact ⟨G, le_rfl, isEdgeMinimalRamsey_iff.mpr ⟨hG, hmin⟩⟩
    · push Not at hmin
      obtain ⟨G₁, hlt, hR₁⟩ := hmin
      have hssub : G₁.edgeFinset ⊂ G.edgeFinset := Finset.ssubset_iff_subset_ne.mpr
        ⟨edgeFinset_mono hlt.le, fun heq ↦ hlt.ne (edgeFinset_inj.mp heq)⟩
      obtain ⟨G', hle, hmin'⟩ := ih #G₁.edgeFinset (hn ▸ Finset.card_lt_card hssub) G₁ rfl hR₁
      exact ⟨G', hle.trans hlt.le, hmin'⟩

private lemma not_pathGraph_three_isContained_of_card_edgeFinset_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : #G.edgeFinset ≤ 1) :
    ¬ (pathGraph 3 ⊑ G) := by
  classical
  rintro ⟨f⟩
  have h01 : s(f 0, f 1) ∈ G.edgeFinset :=
    mem_edgeFinset.mpr (f.toHom.map_adj (by decide : (pathGraph 3).Adj 0 1))
  have h12 : s(f 1, f 2) ∈ G.edgeFinset :=
    mem_edgeFinset.mpr (f.toHom.map_adj (by decide : (pathGraph 3).Adj 1 2))
  have hne : s(f 0, f 1) ≠ s(f 1, f 2) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h01', _⟩ | ⟨h02', _⟩
    · exact (by decide : (0 : Fin 3) ≠ 1) (f.injective h01')
    · exact (by decide : (0 : Fin 3) ≠ 2) (f.injective h02')
  have hcard : 2 ≤ #G.edgeFinset :=
    (Finset.card_pair hne).symm.trans_le
      (Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨h01, Finset.singleton_subset_iff.mpr h12⟩))
  omega

private lemma not_isEdgeRamsey_pathGraph_three_of_card_edgeFinset_le_two {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : #F.edgeFinset ≤ 2) :
    ¬ F.IsEdgeRamsey (fun _ : Fin 2 ↦ pathGraph 3) := by
  classical
  rw [isEdgeRamsey_iff]
  intro hR
  by_cases hne : F.edgeFinset.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    let C : F.EdgeLabeling (Fin 2) := fun e ↦ if e.val = e₀ then 0 else 1
    obtain ⟨i, hi⟩ := hR C
    fin_cases i
    · have hsub : (C.labelGraph 0).edgeFinset ⊆ {e₀} := by
        intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.inductionOn with | mk u v =>
        obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj u v).mp he
        change (if s(u, v) = e₀ then (0 : Fin 2) else 1) = 0 at hC
        split_ifs at hC with hEq
        · exact Finset.mem_singleton.mpr hEq
        · exact (one_ne_zero hC).elim
      have hle : #(C.labelGraph 0).edgeFinset ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_singleton e₀)
      exact not_pathGraph_three_isContained_of_card_edgeFinset_le_one hle hi
    · have hsub : (C.labelGraph 1).edgeFinset ⊆ F.edgeFinset.erase e₀ := by
        intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.inductionOn with | mk u v =>
        obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj u v).mp he
        change (if s(u, v) = e₀ then (0 : Fin 2) else 1) = 1 at hC
        split_ifs at hC with hEq
        · exact (zero_ne_one hC).elim
        · exact Finset.mem_erase.mpr ⟨hEq, mem_edgeFinset.mpr hadj⟩
      have hle : #(C.labelGraph 1).edgeFinset ≤ 1 := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_of_mem he₀
        omega
      exact not_pathGraph_three_isContained_of_card_edgeFinset_le_one hle hi
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    let C : F.EdgeLabeling (Fin 2) := fun _ ↦ 0
    obtain ⟨i, hi⟩ := hR C
    have hsub : (C.labelGraph i).edgeFinset ⊆ F.edgeFinset := edgeFinset_mono C.labelGraph_le
    have hle : #(C.labelGraph i).edgeFinset ≤ 1 := by
      have h1 := Finset.card_le_card hsub
      rw [hne, Finset.card_empty] at h1
      omega
    exact not_pathGraph_three_isContained_of_card_edgeFinset_le_one hle hi

/-- Exact two-color size Ramsey evaluation for the `3`-vertex path:
`sizeRamseyNumber (fun _ : Fin 2 ↦ pathGraph 3) = 3`. -/
theorem sizeRamseyNumber_fin_two_pathGraph_three :
    sizeRamseyNumber (fun _ : Fin 2 ↦ pathGraph 3) = 3 := by
  apply le_antisymm
  · have h := sizeRamseyNumber_le_card_edgeFinset isEdgeRamsey_top_fin_three_pathGraph_three
    rwa [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h
  · refine le_sizeRamseyNumber_of_forall_card_edgeFinset fun N F _ hF ↦ ?_
    by_contra! hlt
    exact not_isEdgeRamsey_pathGraph_three_of_card_edgeFinset_le_two (by omega) hF

/-- `K₃` is edge-minimal two-color Ramsey for two copies of `pathGraph 3`. -/
theorem isEdgeMinimalRamsey_top_fin_three_pathGraph_three :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeMinimalRamsey (fun _ : Fin 2 ↦ pathGraph 3) := by
  classical
  refine isEdgeMinimalRamsey_iff.mpr
    ⟨isEdgeRamsey_top_fin_three_pathGraph_three, fun G' hlt ↦ ?_⟩
  have hssub : G'.edgeFinset ⊂ (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨edgeFinset_mono hlt.le, fun heq ↦ hlt.ne (edgeFinset_inj.mp heq)⟩
  have hlt_card : #G'.edgeFinset < #(⊤ : SimpleGraph (Fin 3)).edgeFinset :=
    Finset.card_lt_card hssub
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hlt_card
  norm_num at hlt_card
  exact not_isEdgeRamsey_pathGraph_three_of_card_edgeFinset_le_two (by omega)

/-- `pathGraph 3` is not edge-minimal two-color Ramsey for two copies of `pathGraph 3`. -/
theorem not_isEdgeMinimalRamsey_pathGraph_three :
    ¬ (pathGraph 3).IsEdgeMinimalRamsey (fun _ : Fin 2 ↦ pathGraph 3) :=
  fun h ↦ not_isEdgeRamsey_pathGraph_three (isEdgeMinimalRamsey_iff.mp h).1

end EdgeMinimalAndWitnesses

end SimpleGraph
