module

public import PaperLib.Combinatorics.Hypergraph.Multipartite
import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Weak Saturation of Uniform Hypergraphs: Closures, Tensor Products, and Link Bounds

This module develops **weak `H`-saturation** on finite `q`-uniform hypergraphs
(`TauCeti.UniformHypergraph`):

1. **Processes and closure**: `WeakSaturatingList`, `IsWeaklySaturatedIn`, deduplication,
   `WeakReachable`, and indexed chains (`isWeaklySaturatedIn_iff_indexed`).
2. **Weak saturation number**: `wsatNumber`, attainment, lower/upper equivalences,
   empty-pattern exactness, and `min_card_edges_sub_one_le_wsatNumber`.
3. **Closure, functoriality, and simple graphs**: `trans`, `mono_sub`, `union`,
   `of_pattern_covered`, `mapEmb`, `mapEquiv`, `congr_iso`, `wsatNumber_eq_of_iso`, and
   `SimpleGraph.toUniformHypergraph` characterizations.
4. **Tensor products**: `IsWeaklySaturatedIn.tensorProd_complete` and
   `wsatNumber_tensorProd_complete_le` for properly `q`-colorable patterns.
5. **Link recursion and Faudree's bound**: `wsatNumber_complete_one_le`,
   `wsatNumber_complete_succ_le`, and `wsatNumber_complete_two_le_of_minPosCodegree*`.
6. **Witnesses**: explicit evaluations and separations on `Fin 2`, `Fin 3`, and `Fin 4`.

## Main declarations

- `TauCeti.UniformHypergraph.WeakSaturatingList`, `IsWeaklySaturatedIn`, `WeakReachable`,
  `isWeaklySaturatedIn_of_weakSaturatingList`, `weakReachable_iff_isWeaklySaturatedIn`,
  `isWeaklySaturatedIn_iff_indexed`
- `TauCeti.UniformHypergraph.wsatNumber`, `exists_isWeaklySaturatedIn_card_eq_wsatNumber`,
  `le_wsatNumber_iff`, `wsatNumber_of_edges_empty`
- `TauCeti.UniformHypergraph.IsWeaklySaturatedIn.trans`, `IsWeaklySaturatedIn.mono_sub`,
  `IsWeaklySaturatedIn.union`, `wsatNumber_union_le`,
  `IsWeaklySaturatedIn.of_pattern_covered`, `wsatNumber_le_of_pattern_covered`,
  `IsWeaklySaturatedIn.mapEquiv`, `IsWeaklySaturatedIn.congr_iso`, `wsatNumber_eq_of_iso`
- `SimpleGraph.toUniformHypergraph_top`, `SimpleGraph.toUniformHypergraph_bot`,
  `SimpleGraph.isEmbed_toUniformHypergraph_iff`, `SimpleGraph.embeds_toUniformHypergraph_iff`,
  `SimpleGraph.isInducedEmbed_toUniformHypergraph_iff`
- `TauCeti.UniformHypergraph.IsWeaklySaturatedIn.tensorProd_complete`,
  `TauCeti.UniformHypergraph.wsatNumber_tensorProd_complete_le`
- `TauCeti.UniformHypergraph.wsatNumber_complete_one_le`,
  `TauCeti.UniformHypergraph.wsatNumber_complete_succ_le`,
  `TauCeti.UniformHypergraph.wsatNumber_complete_two_le_of_minPosCodegree_of_le`,
  `TauCeti.UniformHypergraph.wsatNumber_complete_two_le_of_minPosCodegree`
- `TauCeti.UniformHypergraph.exists_weakSaturation_witnesses`

## References

* Denys Bulavka, Martin Tancer, Mykhaylo Tyomkyn, *Weak Saturation of Multipartite Hypergraphs*,
  arXiv:2109.03703 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Weak Saturation Processes, Equivalences, and Inductive Closure -/

section WeakSaturationCore

private def addEdge {q : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph q V) (e : Finset V) (he : #e = q) : UniformHypergraph q V where
  edges := insert e G.edges
  edge_card e' he' := (mem_insert.mp he').elim (· ▸ he) (G.edge_card e')

private lemma addEdge_edges_eq {q : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph q V) (e : Finset V) (he : #e = q) :
    (addEdge G e he).edges = insert e G.edges := rfl

private lemma addEdge_eq_self_of_mem {q : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph q V} {e : Finset V} (he : #e = q) (hmem : e ∈ G.edges) :
    addEdge G e he = G :=
  UniformHypergraph.ext (insert_eq_of_mem hmem)

private lemma addEdge_mono {q : ℕ} {V : Type*} [DecidableEq V]
    {G₁ G₂ : UniformHypergraph q V} (h : G₁.edges ⊆ G₂.edges) {e : Finset V} (he : #e = q) :
    (addEdge G₁ e he).edges ⊆ (addEdge G₂ e he).edges :=
  insert_subset_insert e h

section CommonVars

variable {q : ℕ} {V W : Type*} [DecidableEq V]

/-- Recursive validity of a weak `H`-saturation edge sequence starting from `G`: `nil` is always
valid, and `cons e seq` requires `#e = q`, an embedding of `H` into `insert e G.edges` sending some
hyperedge of `H` to `e`, and validity of the tail `seq` from `insert e G.edges`. -/
def WeakSaturatingList (H : UniformHypergraph q W) :
    UniformHypergraph q V → List (Finset V) → Prop
  | _, [] => True
  | G, e :: seq =>
      ∃ he : #e = q,
        (∃ f : W → V,
          H.IsEmbed ⟨insert e G.edges, fun f' hf' ↦
            (mem_insert.mp hf').elim (· ▸ he) (G.edge_card f')⟩ f ∧
          ∃ e₀ ∈ H.edges, e₀.image f = e) ∧
        WeakSaturatingList H
          ⟨insert e G.edges, fun f' hf' ↦
            (mem_insert.mp hf').elim (· ▸ he) (G.edge_card f')⟩ seq

/-- The empty edge sequence is always weakly saturating. -/
@[simp]
lemma weakSaturatingList_nil (H : UniformHypergraph q W) (G : UniformHypergraph q V) :
    WeakSaturatingList H G [] := trivial

/-- Recursive unfolding of `WeakSaturatingList` on `e :: seq`. -/
lemma weakSaturatingList_cons_iff {H : UniformHypergraph q W} {G : UniformHypergraph q V}
    {e : Finset V} {seq : List (Finset V)} :
    WeakSaturatingList H G (e :: seq) ↔
      ∃ he : #e = q,
        (∃ f : W → V,
          H.IsEmbed ⟨insert e G.edges, fun f' hf' ↦
            (mem_insert.mp hf').elim (· ▸ he) (G.edge_card f')⟩ f ∧
          ∃ e₀ ∈ H.edges, e₀.image f = e) ∧
        WeakSaturatingList H
          ⟨insert e G.edges, fun f' hf' ↦
            (mem_insert.mp hf').elim (· ▸ he) (G.edge_card f')⟩ seq :=
  Iff.rfl

/-- Every edge appearing in a weakly saturating list has cardinality `q`. -/
lemma WeakSaturatingList.edge_card {H : UniformHypergraph q W} {G : UniformHypergraph q V}
    {seq : List (Finset V)} (h : WeakSaturatingList H G seq) {e : Finset V} (he : e ∈ seq) :
    #e = q := by
  induction seq generalizing G with
  | nil => simp at he
  | cons x xs ih =>
    rcases weakSaturatingList_cons_iff.mp h with ⟨hx, _, htail⟩
    exact (List.mem_cons.mp he).elim (· ▸ hx) (ih htail)

/-- Monotonicity of `WeakSaturatingList` under increasing initial edge sets. -/
theorem WeakSaturatingList.mono_edges {H : UniformHypergraph q W}
    {G₁ G₂ : UniformHypergraph q V} (hG : G₁.edges ⊆ G₂.edges) {seq : List (Finset V)}
    (h : WeakSaturatingList H G₁ seq) : WeakSaturatingList H G₂ seq := by
  induction seq generalizing G₁ G₂ with
  | nil => exact weakSaturatingList_nil H G₂
  | cons e seq ih =>
    rcases weakSaturatingList_cons_iff.mp h with ⟨he, ⟨f, hf, e₀, he₀, hfe⟩, htail⟩
    rw [weakSaturatingList_cons_iff]
    refine ⟨he, ⟨f, ?_, e₀, he₀, hfe⟩, ih (addEdge_mono hG he) htail⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    exact isEmbed_iff.mpr ⟨hinj, hhom.mono_right (addEdge_mono hG he)⟩

/-- Concatenating weakly saturating lists when the second list starts from any hypergraph
containing `G.edges ∪ seq₁.toFinset`. -/
theorem WeakSaturatingList.append {H : UniformHypergraph q W} {G : UniformHypergraph q V}
    {seq₁ seq₂ : List (Finset V)} (h₁ : WeakSaturatingList H G seq₁)
    (h₂ : ∀ G' : UniformHypergraph q V,
      G.edges ∪ seq₁.toFinset ⊆ G'.edges → WeakSaturatingList H G' seq₂) :
    WeakSaturatingList H G (seq₁ ++ seq₂) := by
  induction seq₁ generalizing G with
  | nil => exact h₂ G (by simp)
  | cons e seq₁ ih =>
    rcases weakSaturatingList_cons_iff.mp h₁ with ⟨he, hstep, htail⟩
    rw [List.cons_append, weakSaturatingList_cons_iff]
    refine ⟨he, hstep, ih htail fun G' hsub ↦ h₂ G' ?_⟩
    simpa [List.toFinset_cons, insert_union, union_insert] using hsub

/-- If every edge in `L` can be added directly on top of `G`, then `L` is a `WeakSaturatingList`
starting from `G`. -/
theorem weakSaturatingList_of_forall_canAdd {H : UniformHypergraph q W}
    {G : UniformHypergraph q V} {L : List (Finset V)}
    (hL : ∀ e ∈ L, ∃ he : #e = q, ∃ f : W → V,
      H.IsEmbed ⟨insert e G.edges, fun f' hf' ↦
        (mem_insert.mp hf').elim (· ▸ he) (G.edge_card f')⟩ f ∧
      ∃ e₀ ∈ H.edges, e₀.image f = e) :
    WeakSaturatingList H G L := by
  have hgen : ∀ (G' : UniformHypergraph q V), G.edges ⊆ G'.edges →
      WeakSaturatingList H G' L := by
    intro G' hsub
    induction L generalizing G' with
    | nil => exact weakSaturatingList_nil H G'
    | cons e L ih =>
      rcases hL e (by simp) with ⟨he, f, hf, e₀, he₀, hfe⟩
      rw [weakSaturatingList_cons_iff]
      refine ⟨he, ⟨f, ?_, e₀, he₀, hfe⟩, ih (fun x hx ↦ hL x (by simp [hx])) _ ?_⟩
      · rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
        exact isEmbed_iff.mpr ⟨hinj, hhom.mono_right (addEdge_mono hsub he)⟩
      · exact hsub.trans (subset_insert e G'.edges)
  exact hgen G Subset.rfl

/-- `G` **weakly `H`-saturates** to `F` (`F.IsWeaklySaturatedIn G H`) if `G.edges ⊆ F.edges` and
the missing edges `F.edges \ G.edges` can be ordered as a duplicate-free `WeakSaturatingList`
starting from `G`. -/
def IsWeaklySaturatedIn (F G : UniformHypergraph q V) (H : UniformHypergraph q W) : Prop :=
  G.edges ⊆ F.edges ∧
    ∃ seq : List (Finset V),
      seq.Nodup ∧ seq.toFinset = F.edges \ G.edges ∧ WeakSaturatingList H G seq

/-- Definitional unfolding of `F.IsWeaklySaturatedIn G H`. -/
lemma isWeaklySaturatedIn_def (F G : UniformHypergraph q V) (H : UniformHypergraph q W) :
    F.IsWeaklySaturatedIn G H =
      (G.edges ⊆ F.edges ∧
        ∃ seq : List (Finset V),
          seq.Nodup ∧ seq.toFinset = F.edges \ G.edges ∧ WeakSaturatingList H G seq) :=
  rfl

/-- Characterization of `F.IsWeaklySaturatedIn G H`. -/
lemma isWeaklySaturatedIn_iff {F G : UniformHypergraph q V} {H : UniformHypergraph q W} :
    F.IsWeaklySaturatedIn G H ↔
      G.edges ⊆ F.edges ∧
        ∃ seq : List (Finset V),
          seq.Nodup ∧ seq.toFinset = F.edges \ G.edges ∧ WeakSaturatingList H G seq :=
  Iff.rfl

/-- If `F.IsWeaklySaturatedIn G H`, then `G.edges ⊆ F.edges`. -/
lemma IsWeaklySaturatedIn.edges_subset {F G : UniformHypergraph q V} {H : UniformHypergraph q W}
    (h : F.IsWeaklySaturatedIn G H) : G.edges ⊆ F.edges :=
  h.1

/-- Every `q`-uniform hypergraph weakly `H`-saturates to itself. -/
theorem isWeaklySaturatedIn_self (F : UniformHypergraph q V) (H : UniformHypergraph q W) :
    F.IsWeaklySaturatedIn F H :=
  ⟨Subset.rfl, [], List.nodup_nil, by simp, weakSaturatingList_nil H F⟩

end CommonVars

private def dedupSaturatingList {q : ℕ} {V : Type*} [DecidableEq V] :
    UniformHypergraph q V → List (Finset V) → List (Finset V)
  | _, [] => []
  | G, e :: L =>
      if he : #e = q then
        if e ∈ G.edges then dedupSaturatingList G L
        else e :: dedupSaturatingList (addEdge G e he) L
      else []

private lemma notMem_of_mem_dedupSaturatingList {q : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph q V) (L : List (Finset V)) {x : Finset V}
    (hx : x ∈ dedupSaturatingList G L) : x ∉ G.edges := by
  induction L generalizing G with
  | nil => simp [dedupSaturatingList] at hx
  | cons e L ih =>
    dsimp [dedupSaturatingList] at hx
    split_ifs at hx with he hmem
    · exact ih G hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hmem
      · exact fun hG ↦ ih (addEdge G e he) hx' (mem_insert_of_mem hG)
    · simp at hx

private lemma nodup_dedupSaturatingList {q : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph q V) (L : List (Finset V)) :
    (dedupSaturatingList G L).Nodup := by
  induction L generalizing G with
  | nil => simp [dedupSaturatingList]
  | cons e L ih =>
    dsimp [dedupSaturatingList]
    split_ifs with he hmem
    · exact ih G
    · exact List.nodup_cons.mpr ⟨fun ht ↦
        notMem_of_mem_dedupSaturatingList (addEdge G e he) L ht (mem_insert_self e G.edges),
        ih (addEdge G e he)⟩
    · exact List.nodup_nil

private lemma toFinset_dedupSaturatingList {q : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph q V) (L : List (Finset V)) (hL : ∀ e ∈ L, #e = q) :
    (dedupSaturatingList G L).toFinset = L.toFinset \ G.edges := by
  induction L generalizing G with
  | nil => simp [dedupSaturatingList]
  | cons e L ih =>
    have he : #e = q := hL e (by simp)
    have hL' : ∀ x ∈ L, #x = q := fun x hx ↦ hL x (by simp [hx])
    dsimp [dedupSaturatingList]
    split_ifs with hmem
    · rw [ih G hL', List.toFinset_cons]
      ext x; simp only [mem_sdiff, mem_insert]
      exact ⟨fun ⟨hxL, hxG⟩ ↦ ⟨Or.inr hxL, hxG⟩,
        fun ⟨hx, hxG⟩ ↦ ⟨hx.elim (fun h ↦ absurd (h ▸ hmem) hxG) id, hxG⟩⟩
    · rw [List.toFinset_cons, ih (addEdge G e he) hL', List.toFinset_cons, addEdge_edges_eq]
      ext x; simp only [mem_insert, mem_sdiff]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨hxL, hx_ins⟩)
        · exact ⟨Or.inl rfl, hmem⟩
        · exact ⟨Or.inr hxL, fun hxG ↦ hx_ins (Or.inr hxG)⟩
      · rintro ⟨rfl | hxL, hxG⟩
        · exact Or.inl rfl
        · by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨hxL, fun h ↦ h.elim hxe hxG⟩

private lemma weakSaturatingList_dedupSaturatingList {q : ℕ} {V W : Type*} [DecidableEq V]
    {H : UniformHypergraph q W} {G : UniformHypergraph q V} {L : List (Finset V)}
    (hL : WeakSaturatingList H G L) :
    WeakSaturatingList H G (dedupSaturatingList G L) := by
  induction L generalizing G with
  | nil => exact weakSaturatingList_nil H G
  | cons e L ih =>
    rcases weakSaturatingList_cons_iff.mp hL with ⟨he, hstep, htail⟩
    dsimp [dedupSaturatingList]
    split_ifs with hmem
    · exact ih (addEdge_eq_self_of_mem he hmem ▸ htail)
    · exact weakSaturatingList_cons_iff.mpr ⟨he, hstep, ih htail⟩

private lemma toFinset_tail_eq_sdiff_insert {q : ℕ} {V : Type*} [DecidableEq V]
    {G F : UniformHypergraph q V} {e : Finset V} (he : #e = q) {tail : List (Finset V)}
    (hnot : e ∉ tail) (htoFin : (e :: tail).toFinset = F.edges \ G.edges) :
    tail.toFinset = F.edges \ (addEdge G e he).edges := by
  ext x; rw [addEdge_edges_eq, mem_sdiff]
  constructor
  · intro hx
    have hmem : x ∈ (e :: tail).toFinset := by
      rw [List.toFinset_cons]; exact mem_insert_of_mem hx
    rw [htoFin, mem_sdiff] at hmem
    exact ⟨hmem.1, fun hins ↦
      (mem_insert.mp hins).elim (fun h ↦ hnot (h ▸ List.mem_toFinset.mp hx)) hmem.2⟩
  · rintro ⟨hxF, hxins⟩
    have hx_in : x ∈ (e :: tail).toFinset := by
      rw [htoFin]; exact mem_sdiff.mpr ⟨hxF, fun hxG ↦ hxins (mem_insert_of_mem hxG)⟩
    rw [List.toFinset_cons, mem_insert] at hx_in
    exact hx_in.resolve_left fun hxe ↦ hxins (hxe ▸ mem_insert_self e G.edges)

section CommonVars2

variable {q : ℕ} {V W : Type*} [DecidableEq V]

/-- **Deduplication lemma**: a weakly saturating list `L` whose edges all lie in `F.edges` and
cover `F.edges \ G.edges` witnesses `F.IsWeaklySaturatedIn G H`, even if `L` contains repeated
edges or edges already present in `G.edges`. -/
theorem isWeaklySaturatedIn_of_weakSaturatingList {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} (hGF : G.edges ⊆ F.edges) {L : List (Finset V)}
    (hLF : ∀ e ∈ L, e ∈ F.edges) (hcov : F.edges \ G.edges ⊆ L.toFinset)
    (hL : WeakSaturatingList H G L) :
    F.IsWeaklySaturatedIn G H := by
  refine ⟨hGF, dedupSaturatingList G L, nodup_dedupSaturatingList G L, ?_,
    weakSaturatingList_dedupSaturatingList hL⟩
  rw [toFinset_dedupSaturatingList G L fun e he ↦ hL.edge_card he]
  refine Subset.antisymm ?_ ?_
  · intro e he
    rcases mem_sdiff.mp he with ⟨heL, heG⟩
    exact mem_sdiff.mpr ⟨hLF e (List.mem_toFinset.mp heL), heG⟩
  · intro e he
    rcases mem_sdiff.mp he with ⟨heF, heG⟩
    exact mem_sdiff.mpr ⟨hcov (mem_sdiff.mpr ⟨heF, heG⟩), heG⟩

/-- Inductive weak-saturation reachability closure `WeakReachable H G F`: `G` can be transformed
into `F` by a finite sequence of single `q`-edge insertions, each creating an embedded copy of `H`
containing the inserted edge. -/
inductive WeakReachable (H : UniformHypergraph q W) :
    UniformHypergraph q V → UniformHypergraph q V → Prop
  | refl (G : UniformHypergraph q V) : WeakReachable H G G
  | step {G F : UniformHypergraph q V} (e : Finset V) (he : #e = q)
      (hcopy : ∃ f : W → V,
        H.IsEmbed ⟨insert e G.edges, fun f' hf' ↦
          (mem_insert.mp hf').elim (· ▸ he) (G.edge_card f')⟩ f ∧
        ∃ e₀ ∈ H.edges, e₀.image f = e)
      (htail : WeakReachable H ⟨insert e G.edges, fun f' hf' ↦
        (mem_insert.mp hf').elim (· ▸ he) (G.edge_card f')⟩ F) :
      WeakReachable H G F

/-- Transitivity of `WeakReachable`. -/
theorem WeakReachable.trans {H : UniformHypergraph q W} {G M F : UniformHypergraph q V}
    (h₁ : WeakReachable H G M) (h₂ : WeakReachable H M F) : WeakReachable H G F := by
  induction h₁ with
  | refl _ => exact h₂
  | step e he hcopy _ ih => exact WeakReachable.step e he hcopy (ih h₂)

/-- Equivalence between the inductive closure `WeakReachable H G F` and
`F.IsWeaklySaturatedIn G H`. -/
theorem weakReachable_iff_isWeaklySaturatedIn {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} :
    WeakReachable H G F ↔ F.IsWeaklySaturatedIn G H := by
  constructor
  · intro h
    induction h with
    | refl G => exact isWeaklySaturatedIn_self G H
    | @step G' F' e he hcopy _ ih =>
      rcases ih with ⟨hsub, L, _, hLto, hLws⟩
      refine isWeaklySaturatedIn_of_weakSaturatingList ((subset_insert e G'.edges).trans hsub)
        ?_ ?_ (weakSaturatingList_cons_iff.mpr ⟨he, hcopy, hLws⟩)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxL
        · exact hsub (mem_insert_self x G'.edges)
        · exact (mem_sdiff.mp (hLto ▸ List.mem_toFinset.mpr hxL)).1
      · intro x hx
        rcases mem_sdiff.mp hx with ⟨hxF, hxG'⟩
        rw [List.toFinset_cons, mem_insert]
        by_cases hxe : x = e
        · exact Or.inl hxe
        · right; rw [hLto]
          exact mem_sdiff.mpr ⟨hxF, fun hmem ↦ (mem_insert.mp hmem).elim hxe hxG'⟩
  · rintro ⟨hGF, seq, hnodup, htoFin, hseq⟩
    induction seq generalizing G with
    | nil =>
      have hFG : F.edges ⊆ G.edges := sdiff_eq_empty_iff_subset.mp (by simpa using htoFin.symm)
      exact UniformHypergraph.ext (Subset.antisymm hGF hFG) ▸ WeakReachable.refl G
    | cons e tail ih =>
      rcases weakSaturatingList_cons_iff.mp hseq with ⟨he, hcopy, htail⟩
      have hnodup' := List.nodup_cons.mp hnodup
      have he_in : e ∈ F.edges \ G.edges := by
        rw [← htoFin, List.toFinset_cons]; exact mem_insert_self e _
      have hsub' : (addEdge G e he).edges ⊆ F.edges :=
        insert_subset (mem_sdiff.mp he_in).1 hGF
      exact WeakReachable.step e he hcopy
        (ih hsub' hnodup'.2 (toFinset_tail_eq_sdiff_insert he hnodup'.1 htoFin) htail)

/-- Equivalence `F.IsWeaklySaturatedIn G H ↔ WeakReachable H G F`. -/
theorem isWeaklySaturatedIn_iff_weakReachable {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} :
    F.IsWeaklySaturatedIn G H ↔ WeakReachable H G F :=
  weakReachable_iff_isWeaklySaturatedIn.symm

private lemma indexed_of_weakSaturatingList {H : UniformHypergraph q W}
    {G F : UniformHypergraph q V} {seq : List (Finset V)}
    (hGF : G.edges ⊆ F.edges) (hnodup : seq.Nodup) (htoFin : seq.toFinset = F.edges \ G.edges)
    (hseq : WeakSaturatingList H G seq) :
    ∃ (m : ℕ) (e : Fin m → Finset V) (Gseq : Fin (m + 1) → UniformHypergraph q V),
      Gseq 0 = G ∧ Gseq (Fin.last m) = F ∧
      (∀ i : Fin m, e i ∉ (Gseq i.castSucc).edges ∧
        #(e i) = q ∧ (Gseq i.succ).edges = insert (e i) (Gseq i.castSucc).edges ∧
        ∃ f : W → V, H.IsEmbed (Gseq i.succ) f ∧ ∃ e₀ ∈ H.edges, e₀.image f = e i) := by
  induction seq generalizing G with
  | nil =>
    have hFG : F.edges ⊆ G.edges := sdiff_eq_empty_iff_subset.mp (by simpa using htoFin.symm)
    exact ⟨0, Fin.elim0, fun _ ↦ G, rfl, UniformHypergraph.ext (Subset.antisymm hGF hFG),
      fun i ↦ Fin.elim0 i⟩
  | cons x xs ih =>
    rcases weakSaturatingList_cons_iff.mp hseq with ⟨hx, hstep, htail⟩
    have hnodup' := List.nodup_cons.mp hnodup
    have hx_in : x ∈ F.edges \ G.edges := by
      rw [← htoFin, List.toFinset_cons]; exact mem_insert_self x _
    have hsub₁ : (addEdge G x hx).edges ⊆ F.edges := insert_subset (mem_sdiff.mp hx_in).1 hGF
    obtain ⟨m, e', Gseq', h0', hlast', hstep'⟩ :=
      ih hsub₁ hnodup'.2 (toFinset_tail_eq_sdiff_insert hx hnodup'.1 htoFin) htail
    refine ⟨m + 1, Fin.cases x e', Fin.cases G Gseq', rfl,
      by simpa [← Fin.succ_last] using hlast', fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero =>
      refine ⟨(mem_sdiff.mp hx_in).2, hx, ?_, ?_⟩
      · change (Gseq' 0).edges = insert x G.edges
        rw [h0', addEdge_edges_eq]
      · rcases hstep with ⟨f, hf, e₀, he₀, hfe₀⟩
        exact ⟨f, by change H.IsEmbed (Gseq' 0) f; rw [h0']; exact hf, e₀, he₀, hfe₀⟩
    | succ j => simpa [Fin.castSucc_succ] using hstep' j

private lemma isWeaklySaturatedIn_of_indexed {H : UniformHypergraph q W} (m : ℕ)
    {F G : UniformHypergraph q V} (e : Fin m → Finset V)
    (Gseq : Fin (m + 1) → UniformHypergraph q V)
    (h0 : Gseq 0 = G) (hlast : Gseq (Fin.last m) = F)
    (hstep : ∀ i : Fin m, e i ∉ (Gseq i.castSucc).edges ∧
      #(e i) = q ∧ (Gseq i.succ).edges = insert (e i) (Gseq i.castSucc).edges ∧
      ∃ f : W → V, H.IsEmbed (Gseq i.succ) f ∧ ∃ e₀ ∈ H.edges, e₀.image f = e i) :
    F.IsWeaklySaturatedIn G H := by
  induction m generalizing G with
  | zero => exact (h0.symm.trans hlast) ▸ isWeaklySaturatedIn_self G H
  | succ m ih =>
    rcases hstep 0 with ⟨_, he₀, hisucc₀, f, hf, e₀, he₀H, hfe₀⟩
    have hG₁ : Gseq (0 : Fin (m + 1)).succ =
        ⟨insert (e 0) G.edges, fun f' hf' ↦
          (mem_insert.mp hf').elim (· ▸ he₀) (G.edge_card f')⟩ := by
      apply UniformHypergraph.ext
      rw [hisucc₀, Fin.castSucc_zero, h0]
    have htail := ih (fun i : Fin m ↦ e i.succ) (fun k : Fin (m + 1) ↦ Gseq k.succ) rfl
      (by simpa [Fin.succ_last] using hlast)
      (fun i ↦ by simpa [Fin.castSucc_succ] using hstep i.succ)
    have hreach := weakReachable_iff_isWeaklySaturatedIn.mpr htail
    rw [hG₁] at hreach
    exact weakReachable_iff_isWeaklySaturatedIn.mp
      (WeakReachable.step (e 0) he₀ ⟨f, hG₁ ▸ hf, e₀, he₀H, hfe₀⟩ hreach)

/-- **Indexed-chain characterization** of weak saturation: `F.IsWeaklySaturatedIn G H` holds if
and only if there is a finite strictly growing chain `G = G_0 ⊂ G_1 ⊂ ⋯ ⊂ G_m = F` adding one new
`q`-edge `e_i ∉ G_i` at each step creating an embedded copy of `H` covering `e_i`. -/
theorem isWeaklySaturatedIn_iff_indexed {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} :
    F.IsWeaklySaturatedIn G H ↔
      ∃ (m : ℕ) (e : Fin m → Finset V) (Gseq : Fin (m + 1) → UniformHypergraph q V),
        Gseq 0 = G ∧ Gseq (Fin.last m) = F ∧
        (∀ i : Fin m, e i ∉ (Gseq i.castSucc).edges ∧
          #(e i) = q ∧ (Gseq i.succ).edges = insert (e i) (Gseq i.castSucc).edges ∧
          ∃ f : W → V, H.IsEmbed (Gseq i.succ) f ∧ ∃ e₀ ∈ H.edges, e₀.image f = e i) :=
  ⟨fun ⟨hGF, _, hnodup, htoFin, hseq⟩ ↦ indexed_of_weakSaturatingList hGF hnodup htoFin hseq,
   fun ⟨m, e, Gseq, h0, hlast, hstep⟩ ↦ isWeaklySaturatedIn_of_indexed m e Gseq h0 hlast hstep⟩

end CommonVars2

end WeakSaturationCore

/-! ### 2. Weak Saturation Number and Extremal Characterization -/

section WsatNumber

variable {q : ℕ} {V W : Type*} [DecidableEq V]

/-- The **weak saturation number** `wsat(F, H)` of a `q`-uniform hypergraph `F` with respect to
a pattern `H`: the minimum number of edges `#G.edges` of a subhypergraph `G` of `F` that weakly
`H`-saturates to `F`. -/
noncomputable def wsatNumber (F : UniformHypergraph q V) (H : UniformHypergraph q W) : ℕ :=
  sInf {m : ℕ | ∃ G : UniformHypergraph q V, F.IsWeaklySaturatedIn G H ∧ #G.edges = m}

/-- Definitional unfolding of `F.wsatNumber H`. -/
lemma wsatNumber_def (F : UniformHypergraph q V) (H : UniformHypergraph q W) :
    F.wsatNumber H =
      sInf {m : ℕ | ∃ G : UniformHypergraph q V, F.IsWeaklySaturatedIn G H ∧ #G.edges = m} :=
  rfl

/-- Any weakly `H`-saturating subhypergraph `G` of `F` upper-bounds `F.wsatNumber H`. -/
theorem wsatNumber_le_of_isWeaklySaturatedIn {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} (h : F.IsWeaklySaturatedIn G H) :
    F.wsatNumber H ≤ #G.edges :=
  Nat.sInf_le ⟨G, h, rfl⟩

/-- `F.wsatNumber H` never exceeds `#F.edges`. -/
theorem wsatNumber_le_card_edges (F : UniformHypergraph q V) (H : UniformHypergraph q W) :
    F.wsatNumber H ≤ #F.edges :=
  wsatNumber_le_of_isWeaklySaturatedIn (isWeaklySaturatedIn_self F H)

/-- Attainment of `F.wsatNumber H`: there exists a subhypergraph `G` weakly `H`-saturating to `F`
with `#G.edges = F.wsatNumber H`. -/
theorem exists_isWeaklySaturatedIn_card_eq_wsatNumber (F : UniformHypergraph q V)
    (H : UniformHypergraph q W) :
    ∃ G : UniformHypergraph q V, F.IsWeaklySaturatedIn G H ∧ #G.edges = F.wsatNumber H :=
  Nat.sInf_mem (s := {m : ℕ | ∃ G : UniformHypergraph q V,
    F.IsWeaklySaturatedIn G H ∧ #G.edges = m}) ⟨#F.edges, F, isWeaklySaturatedIn_self F H, rfl⟩

/-- Universal characterization of lower bounds on `F.wsatNumber H`. -/
theorem le_wsatNumber_iff {F : UniformHypergraph q V} {H : UniformHypergraph q W} {m : ℕ} :
    m ≤ F.wsatNumber H ↔
      ∀ G : UniformHypergraph q V, F.IsWeaklySaturatedIn G H → m ≤ #G.edges := by
  refine ⟨fun hm G hG ↦ hm.trans (wsatNumber_le_of_isWeaklySaturatedIn hG), fun h ↦ ?_⟩
  obtain ⟨G, hG, hcard⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber F H
  exact hcard ▸ h G hG

/-- Existential characterization of upper bounds on `F.wsatNumber H`. -/
theorem wsatNumber_le_iff {F : UniformHypergraph q V} {H : UniformHypergraph q W} {m : ℕ} :
    F.wsatNumber H ≤ m ↔
      ∃ G : UniformHypergraph q V, F.IsWeaklySaturatedIn G H ∧ #G.edges ≤ m := by
  refine ⟨fun h ↦ ?_, fun ⟨G, hG, hm⟩ ↦ (wsatNumber_le_of_isWeaklySaturatedIn hG).trans hm⟩
  obtain ⟨G, hG, hcard⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber F H
  exact ⟨G, hG, hcard.trans_le h⟩

/-- When the pattern `H` has no edges, no new edges can be added, so only `G = F` weakly
`H`-saturates to `F`. -/
theorem isWeaklySaturatedIn_of_edges_empty {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} (hH : H.edges = ∅) :
    F.IsWeaklySaturatedIn G H ↔ G = F := by
  refine ⟨?_, fun h ↦ h ▸ isWeaklySaturatedIn_self F H⟩
  rintro ⟨hGF, seq, _, htoFin, hseq⟩
  cases seq with
  | nil =>
    have hFG : F.edges ⊆ G.edges := sdiff_eq_empty_iff_subset.mp (by simpa using htoFin.symm)
    exact UniformHypergraph.ext (Subset.antisymm hGF hFG)
  | cons e tail =>
    rcases weakSaturatingList_cons_iff.mp hseq with ⟨_, ⟨_, _, e₀, he₀, _⟩, _⟩
    exact absurd (hH ▸ he₀) (notMem_empty e₀)

/-- When the pattern `H` has no edges, `F.wsatNumber H = #F.edges`. -/
theorem wsatNumber_of_edges_empty (F : UniformHypergraph q V) {H : UniformHypergraph q W}
    (hH : H.edges = ∅) :
    F.wsatNumber H = #F.edges := by
  obtain ⟨G, hG, hcard⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber F H
  rw [← hcard, (isWeaklySaturatedIn_of_edges_empty hH).mp hG]

/-- Any proper weakly `H`-saturating subhypergraph `G` of `F` has at least `#H.edges - 1`
edges, because adding its first missing edge creates an injective copy of `H`. -/
theorem card_edges_sub_one_le_of_isWeaklySaturatedIn {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} (h : F.IsWeaklySaturatedIn G H) (hne : G ≠ F) :
    #H.edges - 1 ≤ #G.edges := by
  rcases h with ⟨hGF, seq, _, htoFin, hseq⟩
  cases seq with
  | nil =>
    have hFG : F.edges ⊆ G.edges := sdiff_eq_empty_iff_subset.mp (by simpa using htoFin.symm)
    exact absurd (UniformHypergraph.ext (Subset.antisymm hGF hFG)) hne
  | cons e tail =>
    rcases weakSaturatingList_cons_iff.mp hseq with ⟨_he, ⟨f, hf, _⟩, _⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have hle : #H.edges ≤ #(insert e G.edges) := by
      refine card_le_card_of_injOn (fun e' ↦ e'.image f) (fun e' he' ↦ hhom.image_mem he') ?_
      intro e₁ he₁ e₂ he₂ hEq
      dsimp only at hEq
      ext w
      constructor <;> intro hw
      · rcases mem_image.mp (hEq ▸ mem_image_of_mem f hw) with ⟨w', hw', hwEq⟩
        exact hinj hwEq ▸ hw'
      · rcases mem_image.mp (hEq.symm ▸ mem_image_of_mem f hw) with ⟨w', hw', hwEq⟩
        exact hinj hwEq ▸ hw'
    have hins : #(insert e G.edges) ≤ #G.edges + 1 := (card_insert_le e G.edges).trans (by omega)
    omega

/-- Trivial first-step lower bound: `min #F.edges (#H.edges - 1) ≤ F.wsatNumber H`. -/
theorem min_card_edges_sub_one_le_wsatNumber (F : UniformHypergraph q V)
    (H : UniformHypergraph q W) :
    min #F.edges (#H.edges - 1) ≤ F.wsatNumber H := by
  rw [le_wsatNumber_iff]
  intro G hG
  by_cases hEq : G = F
  · subst hEq; exact min_le_left _ _
  · exact (min_le_right _ _).trans (card_edges_sub_one_le_of_isWeaklySaturatedIn hG hEq)

end WsatNumber

/-! ### 3. Closure, Functoriality, and Simple-Graph Bridge -/

section ClosureAndFunctoriality

variable {q : ℕ} {V V' W W' : Type*} [DecidableEq V] [DecidableEq V']

/-- Transitivity of `IsWeaklySaturatedIn`: if `F` weakly `H`-saturates from `G` and `G` weakly
`H`-saturates from `K`, then `F` weakly `H`-saturates from `K`. -/
theorem IsWeaklySaturatedIn.trans {F G K : UniformHypergraph q V} {H : UniformHypergraph q W}
    (hFG : F.IsWeaklySaturatedIn G H) (hGK : G.IsWeaklySaturatedIn K H) :
    F.IsWeaklySaturatedIn K H :=
  weakReachable_iff_isWeaklySaturatedIn.mp
    ((weakReachable_iff_isWeaklySaturatedIn.mpr hGK).trans
      (weakReachable_iff_isWeaklySaturatedIn.mpr hFG))

/-- Monotonicity with respect to enlarging the initial subhypergraph inside `F`. -/
theorem IsWeaklySaturatedIn.mono_sub {F G G' : UniformHypergraph q V} {H : UniformHypergraph q W}
    (h : F.IsWeaklySaturatedIn G H) (hGG' : G.edges ⊆ G'.edges) (hG'F : G'.edges ⊆ F.edges) :
    F.IsWeaklySaturatedIn G' H := by
  rcases h with ⟨_, seq, _, htoFin, hseq⟩
  refine isWeaklySaturatedIn_of_weakSaturatingList hG'F ?_ ?_ (hseq.mono_edges hGG')
  · intro e he
    exact (mem_sdiff.mp (htoFin ▸ List.mem_toFinset.mpr he)).1
  · intro e he
    rcases mem_sdiff.mp he with ⟨heF, heG'⟩
    rw [htoFin]
    exact mem_sdiff.mpr ⟨heF, fun heG ↦ heG' (hGG' heG)⟩

/-- Weak saturation is preserved under edgewise unions of host and starting hypergraphs. -/
theorem IsWeaklySaturatedIn.union {F₁ F₂ G₁ G₂ : UniformHypergraph q V}
    {H : UniformHypergraph q W} (h₁ : F₁.IsWeaklySaturatedIn G₁ H)
    (h₂ : F₂.IsWeaklySaturatedIn G₂ H) :
    IsWeaklySaturatedIn
      ⟨F₁.edges ∪ F₂.edges, fun e he ↦
        (mem_union.mp he).elim (F₁.edge_card e) (F₂.edge_card e)⟩
      ⟨G₁.edges ∪ G₂.edges, fun e he ↦
        (mem_union.mp he).elim (G₁.edge_card e) (G₂.edge_card e)⟩ H := by
  rcases h₁ with ⟨hGF₁, seq₁, _, htoFin₁, hseq₁⟩
  rcases h₂ with ⟨hGF₂, seq₂, _, htoFin₂, hseq₂⟩
  let GU : UniformHypergraph q V :=
    ⟨G₁.edges ∪ G₂.edges, fun e he ↦ (mem_union.mp he).elim (G₁.edge_card e) (G₂.edge_card e)⟩
  have hseq₁' : WeakSaturatingList H GU seq₁ := hseq₁.mono_edges subset_union_left
  have hseq := hseq₁'.append fun G' hG' ↦ hseq₂.mono_edges
    ((subset_union_right : G₂.edges ⊆ GU.edges).trans (subset_union_left.trans hG'))
  refine isWeaklySaturatedIn_of_weakSaturatingList (union_subset_union hGF₁ hGF₂) ?_ ?_ hseq
  · intro e he
    rcases List.mem_append.mp he with he₁ | he₂
    · exact mem_union_left _ (mem_sdiff.mp (htoFin₁ ▸ List.mem_toFinset.mpr he₁)).1
    · exact mem_union_right _ (mem_sdiff.mp (htoFin₂ ▸ List.mem_toFinset.mpr he₂)).1
  · intro e he
    rw [List.toFinset_append, mem_union]
    rcases mem_sdiff.mp he with ⟨heFU, heGU⟩
    rcases mem_union.mp heFU with heF₁ | heF₂
    · exact Or.inl (htoFin₁.symm ▸ mem_sdiff.mpr ⟨heF₁, fun h ↦ heGU (mem_union_left _ h)⟩)
    · exact Or.inr (htoFin₂.symm ▸ mem_sdiff.mpr ⟨heF₂, fun h ↦ heGU (mem_union_right _ h)⟩)

/-- Subadditivity of `wsatNumber` under hypergraph union. -/
theorem wsatNumber_union_le (F₁ F₂ : UniformHypergraph q V) (H : UniformHypergraph q W) :
    wsatNumber ⟨F₁.edges ∪ F₂.edges, fun e he ↦
      (mem_union.mp he).elim (F₁.edge_card e) (F₂.edge_card e)⟩ H ≤
      F₁.wsatNumber H + F₂.wsatNumber H := by
  obtain ⟨G₁, hG₁, hc₁⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber F₁ H
  obtain ⟨G₂, hG₂, hc₂⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber F₂ H
  calc wsatNumber ⟨F₁.edges ∪ F₂.edges, _⟩ H
      ≤ #(G₁.edges ∪ G₂.edges) := wsatNumber_le_of_isWeaklySaturatedIn (hG₁.union hG₂)
    _ ≤ #G₁.edges + #G₂.edges := card_union_le G₁.edges G₂.edges
    _ = F₁.wsatNumber H + F₂.wsatNumber H := by rw [hc₁, hc₂]

private theorem weakSaturatingList_of_pattern_covered [DecidableEq W'] {H : UniformHypergraph q W}
    {H' : UniformHypergraph q W'}
    (hcov : ∀ e' ∈ H'.edges, ∃ g : W → W', H.IsEmbed H' g ∧ ∃ e₀ ∈ H.edges, e₀.image g = e')
    {G : UniformHypergraph q V} {seq : List (Finset V)} (hseq : WeakSaturatingList H' G seq) :
    WeakSaturatingList H G seq := by
  induction seq generalizing G with
  | nil => exact weakSaturatingList_nil H G
  | cons e tail ih =>
    rcases weakSaturatingList_cons_iff.mp hseq with ⟨he, ⟨f, hf, e', he', hfe'⟩, htail⟩
    obtain ⟨g, hg, e₀, he₀, hge₀⟩ := hcov e' he'
    rw [weakSaturatingList_cons_iff]
    exact ⟨he, ⟨f ∘ g, hf.comp hg, e₀, he₀, by rw [← image_image, hge₀, hfe']⟩, ih htail⟩

/-- Pattern-covering monotonicity of `IsWeaklySaturatedIn`. -/
theorem IsWeaklySaturatedIn.of_pattern_covered [DecidableEq W'] {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} {H' : UniformHypergraph q W'}
    (h : F.IsWeaklySaturatedIn G H')
    (hcov : ∀ e' ∈ H'.edges, ∃ g : W → W', H.IsEmbed H' g ∧ ∃ e₀ ∈ H.edges, e₀.image g = e') :
    F.IsWeaklySaturatedIn G H := by
  rcases h with ⟨hGF, seq, hnodup, htoFin, hseq⟩
  exact ⟨hGF, seq, hnodup, htoFin, weakSaturatingList_of_pattern_covered hcov hseq⟩

/-- Pattern-covering monotonicity of `wsatNumber`: if every edge of `H'` lies in some embedded
copy of `H` in `H'`, then `F.wsatNumber H ≤ F.wsatNumber H'`. -/
theorem wsatNumber_le_of_pattern_covered [DecidableEq W'] (F : UniformHypergraph q V)
    {H : UniformHypergraph q W} {H' : UniformHypergraph q W'}
    (hcov : ∀ e' ∈ H'.edges, ∃ g : W → W', H.IsEmbed H' g ∧ ∃ e₀ ∈ H.edges, e₀.image g = e') :
    F.wsatNumber H ≤ F.wsatNumber H' := by
  obtain ⟨G, hG, hcard⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber F H'
  exact hcard ▸ wsatNumber_le_of_isWeaklySaturatedIn (hG.of_pattern_covered hcov)

private lemma weakSaturatingList_mapEmb {H : UniformHypergraph q W} (ι : V ↪ V')
    {G : UniformHypergraph q V} {seq : List (Finset V)} (hseq : WeakSaturatingList H G seq) :
    WeakSaturatingList H
      ⟨G.edges.map (Finset.mapEmbedding ι).toEmbedding, fun e he ↦ by
        rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩; simpa using G.edge_card e₀ he₀⟩
      (seq.map fun e ↦ e.map ι) := by
  induction seq generalizing G with
  | nil => exact weakSaturatingList_nil H _
  | cons e tail ih =>
    rcases weakSaturatingList_cons_iff.mp hseq with ⟨he, ⟨f, hf, e₀, he₀, hfe⟩, htail⟩
    rw [List.map_cons, weakSaturatingList_cons_iff]
    have hcard : #(e.map ι) = q := by simpa using he
    let M : UniformHypergraph q V' :=
      ⟨(insert e G.edges).map (Finset.mapEmbedding ι).toEmbedding, fun f' hf' ↦ by
        rcases mem_map.mp hf' with ⟨e₁, he₁, rfl⟩
        simpa using (mem_insert.mp he₁).elim (· ▸ he) (G.edge_card e₁)⟩
    have hins_eq : (⟨insert (e.map ι) (G.edges.map (Finset.mapEmbedding ι).toEmbedding),
        fun f' hf' ↦ (mem_insert.mp hf').elim (· ▸ hcard) fun hf'' ↦ by
          rcases mem_map.mp hf'' with ⟨e₁, he₁, rfl⟩; simpa using G.edge_card e₁ he₁⟩ :
        UniformHypergraph q V') = M := by
      apply UniformHypergraph.ext; ext x; simp [M, Finset.map_insert]
    have hfM : H.IsEmbed M (ι ∘ f) := by
      rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
      refine isEmbed_iff.mpr ⟨ι.injective.comp hinj, isHom_iff.mpr fun e₁ he₁ ↦ ?_⟩
      rw [← image_image, ← map_eq_image]
      exact mem_map.mpr ⟨e₁.image f, hhom.image_mem he₁, rfl⟩
    refine ⟨hcard, ⟨ι ∘ f, hins_eq ▸ hfM, e₀, he₀,
      by rw [← image_image, hfe, ← map_eq_image]⟩, ?_⟩
    rw [hins_eq]; exact ih htail

/-- Pushforward of weak saturation along a vertex embedding `ι : V ↪ V'`. -/
theorem IsWeaklySaturatedIn.mapEmb {F G : UniformHypergraph q V} {H : UniformHypergraph q W}
    (h : F.IsWeaklySaturatedIn G H) (ι : V ↪ V') :
    IsWeaklySaturatedIn
      ⟨F.edges.map (Finset.mapEmbedding ι).toEmbedding, fun e he ↦ by
        rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩; simpa using F.edge_card e₀ he₀⟩
      ⟨G.edges.map (Finset.mapEmbedding ι).toEmbedding, fun e he ↦ by
        rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩; simpa using G.edge_card e₀ he₀⟩ H := by
  rcases h with ⟨hGF, seq, hnodup, htoFin, hseq⟩
  refine ⟨map_subset_map.mpr hGF, seq.map fun e ↦ e.map ι,
    hnodup.map (Finset.mapEmbedding ι).injective, ?_, weakSaturatingList_mapEmb ι hseq⟩
  ext e
  simp only [List.mem_toFinset, List.mem_map, mem_sdiff, mem_map]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    rw [← List.mem_toFinset, htoFin, mem_sdiff] at he₀
    exact ⟨⟨e₀, he₀.1, rfl⟩, fun ⟨e₁, he₁, hEq⟩ ↦
      he₀.2 ((Finset.mapEmbedding ι).injective hEq ▸ he₁)⟩
  · rintro ⟨⟨e₀, he₀F, rfl⟩, hnot⟩
    refine ⟨e₀, List.mem_toFinset.mp ?_, rfl⟩
    exact htoFin ▸ mem_sdiff.mpr ⟨he₀F, fun h ↦ hnot ⟨e₀, h, rfl⟩⟩

/-- Transport of weak saturation along a vertex bijection `φ : V ≃ V'`. -/
theorem IsWeaklySaturatedIn.mapEquiv {F G : UniformHypergraph q V} {H : UniformHypergraph q W}
    (h : F.IsWeaklySaturatedIn G H) (φ : V ≃ V') :
    (F.mapEquiv φ).IsWeaklySaturatedIn (G.mapEquiv φ) H := by
  simpa [mapEquiv_def] using h.mapEmb φ.toEmbedding

/-- Bijection invariance of weak saturation on the host hypergraph. -/
theorem IsWeaklySaturatedIn.mapEquiv_iff {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} (φ : V ≃ V') :
    (F.mapEquiv φ).IsWeaklySaturatedIn (G.mapEquiv φ) H ↔ F.IsWeaklySaturatedIn G H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv φ⟩
  simpa [mapEquiv_trans] using h.mapEquiv φ.symm

/-- Transport of weak saturation along a pattern isomorphism `ψ : H.Iso H'`. -/
theorem IsWeaklySaturatedIn.congr_pattern_iso {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} {H' : UniformHypergraph q W'}
    (h : F.IsWeaklySaturatedIn G H) (ψ : H.Iso H') :
    F.IsWeaklySaturatedIn G H' := by
  classical
  refine h.of_pattern_covered fun e he ↦
    ⟨ψ.symm, ψ.symm.isInducedEmbed.isEmbed, e.map ψ.toEquiv.toEmbedding,
      ψ.map_mem_edges_iff.mpr he, ?_⟩
  ext w
  simp only [mem_image, mem_map, Equiv.coe_toEmbedding]
  have hsymm : ∀ u : W, ψ.symm (ψ.toEquiv u) = u := fun u ↦ by
    rw [← Iso.coe_toEquiv, Iso.symm_toEquiv]; exact ψ.toEquiv.symm_apply_apply u
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hEq⟩ ↦ ((hsymm u).symm.trans hEq) ▸ hu,
    fun hw ↦ ⟨ψ.toEquiv w, ⟨w, hw, rfl⟩, hsymm w⟩⟩

/-- Congruence of weak saturation under host and pattern isomorphisms. -/
theorem IsWeaklySaturatedIn.congr_iso {F G : UniformHypergraph q V}
    {F' : UniformHypergraph q V'} {H : UniformHypergraph q W} {H' : UniformHypergraph q W'}
    (h : F.IsWeaklySaturatedIn G H) (φ : F.Iso F') (ψ : H.Iso H') :
    F'.IsWeaklySaturatedIn (G.mapEquiv φ.toEquiv) H' := by
  have h' := (h.mapEquiv φ.toEquiv).congr_pattern_iso ψ
  rwa [φ.mapEquiv_eq] at h'

/-- Isomorphism invariance of `IsWeaklySaturatedIn`. -/
theorem IsWeaklySaturatedIn.congr_iso_iff {F G : UniformHypergraph q V}
    {F' : UniformHypergraph q V'} {H : UniformHypergraph q W} {H' : UniformHypergraph q W'}
    (φ : F.Iso F') (ψ : H.Iso H') :
    F.IsWeaklySaturatedIn G H ↔ F'.IsWeaklySaturatedIn (G.mapEquiv φ.toEquiv) H' := by
  refine ⟨fun h ↦ h.congr_iso φ ψ, fun h ↦ ?_⟩
  simpa [mapEquiv_trans] using h.congr_iso φ.symm ψ.symm

/-- **Isomorphism invariance of `wsatNumber`**: isomorphic hosts and isomorphic patterns have equal
weak saturation numbers. -/
theorem wsatNumber_eq_of_iso {F : UniformHypergraph q V} {F' : UniformHypergraph q V'}
    {H : UniformHypergraph q W} {H' : UniformHypergraph q W'}
    (φ : F.Iso F') (ψ : H.Iso H') :
    F.wsatNumber H = F'.wsatNumber H' := by
  refine le_antisymm ?_ ?_
  · obtain ⟨G', hG', hcard'⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber F' H'
    have hle := wsatNumber_le_of_isWeaklySaturatedIn (hG'.congr_iso φ.symm ψ.symm)
    rwa [card_edges_mapEquiv, hcard'] at hle
  · obtain ⟨G, hG, hcard⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber F H
    have hle := wsatNumber_le_of_isWeaklySaturatedIn (hG.congr_iso φ ψ)
    rwa [card_edges_mapEquiv, hcard] at hle

end ClosureAndFunctoriality

end TauCeti.UniformHypergraph

namespace SimpleGraph

open Finset TauCeti.UniformHypergraph

/-- The `2`-uniform hypergraph of the complete simple graph `⊤` is `complete 2 V`. -/
theorem toUniformHypergraph_top (V : Type*) [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).toUniformHypergraph = complete 2 V := by
  ext e
  rw [SimpleGraph.mem_toUniformHypergraph_edges, mem_edges_complete, SimpleGraph.isNClique_iff,
    SimpleGraph.isClique_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨fun u _ v _ hne ↦ hne, hc⟩⟩

/-- The `2`-uniform hypergraph of the empty simple graph `⊥` is `empty 2 V`. -/
theorem toUniformHypergraph_bot (V : Type*) [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).toUniformHypergraph = empty 2 V := by
  ext e
  rw [SimpleGraph.mem_toUniformHypergraph_edges, edges_empty, iff_false_right (notMem_empty e)]
  intro ⟨hclique, hcard⟩
  rcases card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
  exact (hclique (by simp) (by simp) huv : (⊥ : SimpleGraph V).Adj u v)

/-- A map `f : U → V` embeds `F.toUniformHypergraph` into `G.toUniformHypergraph` iff `f` is an
injective graph homomorphism (an adjacency-preserving copy). -/
theorem isEmbed_toUniformHypergraph_iff {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {F : SimpleGraph U} {G : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel G.Adj] {f : U → V} :
    F.toUniformHypergraph.IsEmbed G.toUniformHypergraph f ↔
      Function.Injective f ∧ ∀ a b, F.Adj a b → G.Adj (f a) (f b) := by
  rw [isEmbed_iff, SimpleGraph.isHom_toUniformHypergraph_iff]

/-- `F.toUniformHypergraph` embeds into `G.toUniformHypergraph` iff there exists an injective
adjacency-preserving map `f : U → V`. -/
theorem embeds_toUniformHypergraph_iff {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (F : SimpleGraph U) (G : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel G.Adj] :
    F.toUniformHypergraph.Embeds G.toUniformHypergraph ↔
      ∃ f : U → V, Function.Injective f ∧ ∀ a b, F.Adj a b → G.Adj (f a) (f b) := by
  rw [embeds_iff]; simp only [SimpleGraph.isEmbed_toUniformHypergraph_iff]

/-- A map `f : U → V` is an induced embedding of `F.toUniformHypergraph` into
`G.toUniformHypergraph` iff `f` is an induced simple-graph embedding. -/
theorem isInducedEmbed_toUniformHypergraph_iff {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {F : SimpleGraph U} {G : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel G.Adj] {f : U → V} :
    F.toUniformHypergraph.IsInducedEmbed G.toUniformHypergraph f ↔
      Function.Injective f ∧ ∀ a b, F.Adj a b ↔ G.Adj (f a) (f b) := by
  rw [isInducedEmbed_iff]
  refine and_congr_right fun hinj ↦ ⟨fun hiff a b ↦ ?_, fun hiff e he ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; simp
    · have h1 := hiff (card_pair hab)
      rwa [image_insert, image_singleton, SimpleGraph.insert_mem_toUniformHypergraph_edges,
        SimpleGraph.insert_mem_toUniformHypergraph_edges] at h1
  · rcases card_eq_two.mp he with ⟨a, b, _, rfl⟩
    rw [image_insert, image_singleton, SimpleGraph.insert_mem_toUniformHypergraph_edges,
      SimpleGraph.insert_mem_toUniformHypergraph_edges]
    exact hiff a b

end SimpleGraph

namespace TauCeti.UniformHypergraph

/-! ### 4. Tensor Product Weak Saturation -/

section TensorProdSaturation

variable {q : ℕ} {V W : Type*} [DecidableEq V]

private lemma weakSaturatingList_tensorProd_step {G : UniformHypergraph q V}
    {H : UniformHypergraph q W} {e : Finset V} (he : #e = q)
    (hstep : ∃ f : W → V, H.IsEmbed (addEdge G e he) f ∧ ∃ e₀ ∈ H.edges, e₀.image f = e)
    (hc : ∃ c : W → Fin q, H.IsHom (complete q (Fin q)) c) :
    ((addEdge G e he).tensorProd (complete q (Fin q))).IsWeaklySaturatedIn
      (G.tensorProd (complete q (Fin q))) H := by
  classical
  rcases hstep with ⟨f, hf, e₀, he₀, hfe₀⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  rcases hc with ⟨c, hc⟩
  let Gp := G.tensorProd (complete q (Fin q))
  let Gp' := (addEdge G e he).tensorProd (complete q (Fin q))
  have hsub : Gp.edges ⊆ Gp'.edges :=
    edges_tensorProd_mono (subset_insert e G.edges) Subset.rfl
  let L : List (Finset (V × Fin q)) := (Gp'.edges \ Gp.edges).toList
  have hL : ∀ s ∈ L, ∃ hs : #s = q, ∃ g : W → V × Fin q,
      H.IsEmbed ⟨insert s Gp.edges, fun f' hf' ↦
        (mem_insert.mp hf').elim (· ▸ hs) (Gp.edge_card f')⟩ g ∧
      ∃ e₁ ∈ H.edges, e₁.image g = s := by
    intro s hsL
    rcases mem_sdiff.mp (Finset.mem_toList.mp hsL) with ⟨hs_Gp', hs_not_Gp⟩
    rcases mem_edges_tensorProd_iff.mp hs_Gp' with ⟨hscard, hsfst, hssnd⟩
    have hsfst_eq : s.image Prod.fst = e := by
      rw [addEdge_edges_eq, mem_insert] at hsfst
      exact hsfst.resolve_right fun hG ↦
        hs_not_Gp (mem_edges_tensorProd_iff.mpr ⟨hscard, hG, hssnd⟩)
    have he₀card : #e₀ = q := H.edge_card e₀ he₀
    have hcinj : Set.InjOn c (e₀ : Set W) := hc.injOn he₀
    let φc : e₀ ≃ Fin q := Equiv.ofBijective (fun w : e₀ ↦ c w.val)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun w₁ w₂ hEq ↦ Subtype.ext (hcinj w₁.property w₂.property hEq), by simp [he₀card]⟩)
    have hsnd_inj : Set.InjOn Prod.snd (s : Set (V × Fin q)) :=
      injOn_of_card_image_eq (by rw [mem_edges_complete.mp hssnd, hscard])
    have hex_pair : ∀ u ∈ e, ∃ i : Fin q, (u, i) ∈ s := fun u hu ↦ by
      rcases mem_image.mp (hsfst_eq.symm ▸ hu) with ⟨⟨u', i⟩, hp, hEq⟩
      dsimp only at hEq; subst hEq; exact ⟨i, hp⟩
    let σ : e → Fin q := fun u ↦ (hex_pair u.val u.property).choose
    have hσ_mem : ∀ u : e, (u.val, σ u) ∈ s := fun u ↦ (hex_pair u.val u.property).choose_spec
    have hσ_inj : Function.Injective σ := fun u₁ u₂ hEq ↦ Subtype.ext
      (Prod.mk.inj (hsnd_inj (hσ_mem u₁) (hσ_mem u₂) hEq)).1
    let fw : e₀ → e := fun w ↦ ⟨f w.val, hfe₀ ▸ mem_image_of_mem f w.property⟩
    have hfw_inj : Function.Injective fw := fun _ _ h ↦ Subtype.ext (hfinj (congrArg Subtype.val h))
    let π : Fin q → Fin q := fun j ↦ σ (fw (φc.symm j))
    have hπ_inj : Function.Injective π := hσ_inj.comp (hfw_inj.comp φc.symm.injective)
    let g : W → V × Fin q := fun w ↦ (f w, π (c w))
    have hginj : Function.Injective g := fun _ _ hEq ↦ hfinj (Prod.mk.inj hEq).1
    have hg_e₀ : e₀.image g = s := by
      refine eq_of_subset_of_card_le (fun p hp ↦ ?_)
        (by rw [card_image_of_injective e₀ hginj, he₀card, hscard])
      rcases mem_image.mp hp with ⟨w, hw, rfl⟩
      have hcw : φc.symm (c w) = ⟨w, hw⟩ := φc.symm_apply_apply ⟨w, hw⟩
      change (f w, σ (fw (φc.symm (c w)))) ∈ s
      rw [hcw]; exact hσ_mem ⟨f w, hfe₀ ▸ mem_image_of_mem f hw⟩
    refine ⟨hscard, g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e₁ he₁ ↦ ?_⟩, e₀, he₀, hg_e₀⟩
    by_cases he₁_eq : e₁ = e₀
    · rw [he₁_eq, hg_e₀]; exact mem_insert_self s Gp.edges
    · have hf_e₁ : e₁.image f ∈ G.edges := by
        have hmem := hfhom.image_mem he₁
        rw [addEdge_edges_eq, mem_insert] at hmem
        refine hmem.resolve_left fun hEq ↦ he₁_eq (eq_of_subset_of_card_le (fun w hw ↦ ?_)
          (by rw [H.edge_card e₁ he₁, he₀card]))
        have hw' : f w ∈ e₀.image f := by rw [hfe₀, ← hEq]; exact mem_image_of_mem f hw
        rcases mem_image.mp hw' with ⟨w', hw', hwEq⟩
        exact hfinj hwEq ▸ hw'
      refine mem_insert_of_mem (mem_edges_tensorProd_iff.mpr ⟨?_, ?_, ?_⟩)
      · rw [card_image_of_injective e₁ hginj, H.edge_card e₁ he₁]
      · simpa [image_image, g, Function.comp_def] using hf_e₁
      · have hcard_c : #(e₁.image c) = q := mem_edges_complete.mp (hc.image_mem he₁)
        have hcard_π : #(e₁.image fun x ↦ π (c x)) = q := by
          rw [← Function.comp_def, ← image_image, card_image_of_injective _ hπ_inj, hcard_c]
        rw [mem_edges_complete]
        simpa [image_image, g, Function.comp_def] using hcard_π
  refine isWeaklySaturatedIn_of_weakSaturatingList hsub
    (fun s hs ↦ (mem_sdiff.mp (Finset.mem_toList.mp hs)).1)
    (fun s hs ↦ List.mem_toFinset.mpr (Finset.mem_toList.mpr hs))
    (weakSaturatingList_of_forall_canAdd hL)

/-- **Tensor product weak saturation**: if `F` weakly `H`-saturates from `G` and `H` admits a
proper `q`-coloring (`∃ c : W → Fin q, H.IsHom (complete q (Fin q)) c`), then
`F.tensorProd (complete q (Fin q))` weakly `H`-saturates from
`G.tensorProd (complete q (Fin q))`. -/
theorem IsWeaklySaturatedIn.tensorProd_complete {F G : UniformHypergraph q V}
    {H : UniformHypergraph q W} (hFG : F.IsWeaklySaturatedIn G H)
    (hc : ∃ c : W → Fin q, H.IsHom (complete q (Fin q)) c) :
    (F.tensorProd (complete q (Fin q))).IsWeaklySaturatedIn
      (G.tensorProd (complete q (Fin q))) H := by
  have hreach := weakReachable_iff_isWeaklySaturatedIn.mpr hFG
  clear hFG
  induction hreach with
  | refl G => exact isWeaklySaturatedIn_self _ H
  | step e he hcopy _ ih => exact ih.trans (weakSaturatingList_tensorProd_step he hcopy hc)

/-- **Tensor product weak saturation bound**: if `H` is properly `q`-colorable, then
`wsat(F × K_q^q, H) ≤ q! * wsat(F, H)`. -/
theorem wsatNumber_tensorProd_complete_le (F : UniformHypergraph q V) (H : UniformHypergraph q W)
    (hc : ∃ c : W → Fin q, H.IsHom (complete q (Fin q)) c) :
    (F.tensorProd (complete q (Fin q))).wsatNumber H ≤ q.factorial * F.wsatNumber H := by
  obtain ⟨G, hG, hcard⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber F H
  calc (F.tensorProd (complete q (Fin q))).wsatNumber H
      ≤ #(G.tensorProd (complete q (Fin q))).edges :=
        wsatNumber_le_of_isWeaklySaturatedIn (hG.tensorProd_complete hc)
    _ = q.factorial * #G.edges * #(complete q (Fin q)).edges := card_edges_tensorProd G _
    _ = q.factorial * #G.edges * (q.choose q) := by rw [card_edges_complete, Fintype.card_fin]
    _ = q.factorial * F.wsatNumber H := by rw [Nat.choose_self, mul_one, hcard]

end TensorProdSaturation

/-! ### 5. Link Recursion and Faudree's 2-Uniform Upper Bound -/

section LinkAndFaudree

/-- For a nonempty `1`-uniform hypergraph `H` on a finite vertex set `W` of size at most `n`,
`wsat(K_n^1, H) ≤ #H.edges - 1`. -/
theorem wsatNumber_complete_one_le {W : Type*} [Fintype W]
    (H : UniformHypergraph 1 W) (hH : H.edges.Nonempty) {n : ℕ} (hn : Fintype.card W ≤ n) :
    (complete 1 (Fin n)).wsatNumber H ≤ #H.edges - 1 := by
  classical
  let supp : Finset W := univ.filter fun w : W ↦ ({w} : Finset W) ∈ H.edges
  have hbij_supp : #supp = #H.edges := by
    refine card_bij (fun w _ ↦ ({w} : Finset W)) (fun _ hw ↦ (mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ singleton_injective h) fun e he ↦ ?_
    rcases card_eq_one.mp (H.edge_card e he) with ⟨w, rfl⟩
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, he⟩, rfl⟩
  have hH_pos : 1 ≤ #H.edges := hH.card_pos
  have hH_le_W : #H.edges ≤ Fintype.card W := hbij_supp ▸ card_le_univ supp
  obtain ⟨S₀, _, hS₀⟩ := exists_subset_card_eq
    (show #H.edges - 1 ≤ #(univ : Finset (Fin n)) by rw [card_univ, Fintype.card_fin]; omega)
  let G₀ : UniformHypergraph 1 (Fin n) :=
    ⟨S₀.image (fun x ↦ ({x} : Finset (Fin n))), fun e he ↦ by
      rcases mem_image.mp he with ⟨x, _, rfl⟩; exact card_singleton x⟩
  have hG₀_card : #G₀.edges = #H.edges - 1 :=
    (card_image_of_injective S₀ singleton_injective).trans hS₀
  let L : List (Finset (Fin n)) := ((complete 1 (Fin n)).edges \ G₀.edges).toList
  have hL : ∀ s ∈ L, ∃ hs : #s = 1, ∃ f : W → Fin n,
      H.IsEmbed ⟨insert s G₀.edges, fun f' hf' ↦
        (mem_insert.mp hf').elim (· ▸ hs) (G₀.edge_card f')⟩ f ∧
      ∃ e₀ ∈ H.edges, e₀.image f = s := by
    intro s hsL
    rcases mem_sdiff.mp (Finset.mem_toList.mp hsL) with ⟨hs_comp, hs_not⟩
    have hs_card : #s = 1 := mem_edges_complete.mp hs_comp
    rcases card_eq_one.mp hs_card with ⟨y, rfl⟩
    have hy_not : y ∉ S₀ := fun hy ↦ hs_not (mem_image_of_mem _ hy)
    let T : Finset (Fin n) := insert y S₀
    have hT_card : #T = #H.edges := by rw [card_insert_of_notMem hy_not, hS₀]; omega
    have hcard_compl_le : #(univ \ supp) ≤ #(univ \ T) := by
      rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
        card_univ, card_univ, Fintype.card_fin, hbij_supp, hT_card]
      omega
    obtain ⟨U, hU_sub, hU_card⟩ := exists_subset_card_eq hcard_compl_le
    let φ₁ : supp ≃ T :=
      (supp.equivFinOfCardEq hbij_supp).trans (T.equivFinOfCardEq hT_card).symm
    let φ₂ : (univ \ supp : Finset W) ≃ U :=
      ((univ \ supp).equivFinOfCardEq rfl).trans (U.equivFinOfCardEq hU_card).symm
    let f : W → Fin n := fun w ↦
      if hw : w ∈ supp then (φ₁ ⟨w, hw⟩).val
      else (φ₂ ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩).val
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ hEq
      by_cases h₁ : w₁ ∈ supp <;> by_cases h₂ : w₂ ∈ supp
      · simp only [f, h₁, ↓reduceDIte, h₂] at hEq
        exact congrArg Subtype.val (φ₁.injective (Subtype.ext hEq))
      · exfalso; simp only [f, h₁, ↓reduceDIte, h₂] at hEq
        exact (mem_sdiff.mp (hU_sub (φ₂ _).property)).2 (hEq ▸ (φ₁ ⟨w₁, h₁⟩).property)
      · exfalso; simp only [f, h₁, ↓reduceDIte, h₂] at hEq
        exact (mem_sdiff.mp (hU_sub (φ₂ _).property)).2 (hEq.symm ▸ (φ₁ ⟨w₂, h₂⟩).property)
      · simp only [f, h₁, ↓reduceDIte, h₂] at hEq
        exact congrArg Subtype.val (φ₂.injective (Subtype.ext hEq))
    have hf_hom : H.IsHom ⟨insert ({y} : Finset (Fin n)) G₀.edges, fun f' hf' ↦
        (mem_insert.mp hf').elim (· ▸ hs_card) (G₀.edge_card f')⟩ f := by
      rw [isHom_iff]
      intro e he
      rcases card_eq_one.mp (H.edge_card e he) with ⟨w, rfl⟩
      have hw : w ∈ supp := mem_filter.mpr ⟨mem_univ w, he⟩
      have hmemT : f w ∈ T := by simp [f, hw]
      rw [image_singleton, mem_insert]
      exact (mem_insert.mp hmemT).elim (fun h ↦ Or.inl (by rw [h]))
        fun hx ↦ Or.inr (mem_image_of_mem _ hx)
    let w₀ : supp := φ₁.symm ⟨y, mem_insert_self y S₀⟩
    have hw₀_img : ({w₀.val} : Finset W).image f = {y} := by
      have hfw₀ : f w₀.val = y := by
        simp only [f, w₀.property, ↓reduceDIte]
        exact congrArg Subtype.val (φ₁.apply_symm_apply ⟨y, mem_insert_self y S₀⟩)
      rw [image_singleton, hfw₀]
    exact ⟨hs_card, f, isEmbed_iff.mpr ⟨hf_inj, hf_hom⟩, {w₀.val},
      (mem_filter.mp w₀.property).2, hw₀_img⟩
  have hws := isWeaklySaturatedIn_of_weakSaturatingList
    (fun e he ↦ mem_edges_complete.mpr (G₀.edge_card e he))
    (fun s hs ↦ (mem_sdiff.mp (Finset.mem_toList.mp hs)).1)
    (fun s hs ↦ List.mem_toFinset.mpr (Finset.mem_toList.mpr hs))
    (weakSaturatingList_of_forall_canAdd hL)
  exact hG₀_card ▸ wsatNumber_le_of_isWeaklySaturatedIn hws

private def baseHypergraph (q n : ℕ) : UniformHypergraph (q + 1) (Fin (n + 1)) :=
  ⟨(complete (q + 1) (Fin n)).edges.map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding,
    fun e he ↦ by
      rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩
      simpa using (complete (q + 1) (Fin n)).edge_card e₀ he₀⟩

private lemma last_notMem_map_castSuccEmb {n : ℕ} (s : Finset (Fin n)) :
    Fin.last n ∉ s.map Fin.castSuccEmb := fun hmem ↦ by
  rcases mem_map.mp hmem with ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx

private lemma map_castSuccEmb_preimage {n : ℕ} {s : Finset (Fin (n + 1))}
    (hnot : Fin.last n ∉ s) :
    (s.preimage Fin.castSucc fun _ _ _ _ h ↦ Fin.castSucc_injective n h).map
      Fin.castSuccEmb = s := by
  ext x; rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact Finset.mem_preimage.mp hy
  · intro hx
    cases x using Fin.lastCases with
    | last => exact absurd hx hnot
    | cast y => exact ⟨y, Finset.mem_preimage.mpr hx, rfl⟩

private def coneHypergraph {q n : ℕ} (M : UniformHypergraph q (Fin n)) :
    UniformHypergraph (q + 1) (Fin (n + 1)) :=
  ⟨(baseHypergraph q n).edges ∪ M.edges.image fun e ↦ insert (Fin.last n) (e.map Fin.castSuccEmb),
    fun e he ↦ by
      rcases mem_union.mp he with hbase | hcone
      · exact (baseHypergraph q n).edge_card e hbase
      · rcases mem_image.mp hcone with ⟨e₀, he₀, rfl⟩
        rw [card_insert_of_notMem (last_notMem_map_castSuccEmb e₀), card_map, M.edge_card e₀ he₀]⟩

private lemma weakSaturatingList_cone_lift {q n : ℕ} {W : Type*} [DecidableEq W]
    {H : UniformHypergraph (q + 1) W} {v₀ : W}
    {L : UniformHypergraph q (Fin n)} {seq : List (Finset (Fin n))}
    (hseq : WeakSaturatingList (H.linkHypergraphSubtype v₀) L seq) :
    WeakSaturatingList H (coneHypergraph L)
      (seq.map fun e ↦ insert (Fin.last n) (e.map Fin.castSuccEmb)) := by
  induction seq generalizing L with
  | nil => exact weakSaturatingList_nil H (coneHypergraph L)
  | cons e tail ih =>
    rcases weakSaturatingList_cons_iff.mp hseq with ⟨he, ⟨f', hf', e₀', he₀', hfe'⟩, htail⟩
    rcases isEmbed_iff.mp hf' with ⟨hf'_inj, hf'_hom⟩
    let eHat : Finset (Fin (n + 1)) := insert (Fin.last n) (e.map Fin.castSuccEmb)
    have heHat : #eHat = q + 1 := by
      rw [card_insert_of_notMem (last_notMem_map_castSuccEmb e), card_map, he]
    let f : W → Fin (n + 1) := fun w ↦
      if hw : w = v₀ then Fin.last n else Fin.castSucc (f' ⟨w, hw⟩)
    have hfinj : Function.Injective f := by
      intro w₁ w₂ hEq
      by_cases h₁ : w₁ = v₀ <;> by_cases h₂ : w₂ = v₀ <;> simp only [f, h₁, ↓reduceDIte, h₂] at hEq
      · exact h₁.trans h₂.symm
      · exact absurd hEq.symm (Fin.castSucc_ne_last _)
      · exact absurd hEq (Fin.castSucc_ne_last _)
      · exact congrArg Subtype.val (hf'_inj (Fin.castSucc_injective n hEq))
    have hmap_eq : ∀ s : Finset {w : W // w ≠ v₀},
        (s.map (Function.Embedding.subtype _)).image f = (s.image f').map Fin.castSuccEmb := by
      intro s; ext x; rw [mem_image, mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases mem_map.mp hw with ⟨⟨w, hwne⟩, hws, rfl⟩
        exact ⟨f' ⟨w, hwne⟩, mem_image_of_mem f' hws, by simp [f, hwne]⟩
      · rintro ⟨y, hy, rfl⟩
        rcases mem_image.mp hy with ⟨⟨w, hwne⟩, hws, rfl⟩
        exact ⟨w, mem_map.mpr ⟨⟨w, hwne⟩, hws, rfl⟩, by simp [f, hwne]⟩
    let L' : UniformHypergraph q (Fin n) :=
      ⟨insert e L.edges, fun f'' hf'' ↦ (mem_insert.mp hf'').elim (· ▸ he) (L.edge_card f'')⟩
    have hcone_eq : (⟨insert eHat (coneHypergraph L).edges, fun f'' hf'' ↦
        (mem_insert.mp hf'').elim (· ▸ heHat) ((coneHypergraph L).edge_card f'')⟩ :
        UniformHypergraph (q + 1) (Fin (n + 1))) = coneHypergraph L' := by
      apply UniformHypergraph.ext; ext x
      simp only [coneHypergraph, L', eHat, mem_insert, mem_union, mem_image]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨e, Or.inl rfl, h1.symm⟩)
          (fun h1 ↦ h1.elim Or.inl fun ⟨a, ha, hx⟩ ↦ Or.inr ⟨a, Or.inr ha, hx⟩),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1))
          (fun ⟨a, ha, hx⟩ ↦ ha.elim (fun hae ↦ Or.inl (hae ▸ hx.symm))
            fun haL ↦ Or.inr (Or.inr ⟨a, haL, hx⟩))⟩
    have hf_hom : H.IsHom (coneHypergraph L') f := by
      rw [isHom_iff]; intro e₁ he₁
      by_cases hv₀ : v₀ ∈ e₁
      · let e₁' : Finset {w : W // w ≠ v₀} := e₁.subtype fun w : W ↦ w ≠ v₀
        have he₁_eq : insert v₀ (e₁'.map (Function.Embedding.subtype _)) = e₁ := by
          ext w
          simp only [e₁', mem_insert, mem_map, mem_subtype, Function.Embedding.coe_subtype,
            Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun h ↦ h.elim (· ▸ hv₀) (·.2),
            fun hw ↦ if hwv : w = v₀ then Or.inl hwv else Or.inr ⟨hwv, hw⟩⟩
        have himg₁' := hf'_hom.image_mem (mem_edges_linkHypergraphSubtype_iff.mpr (he₁_eq ▸ he₁))
        have himg_eq : e₁.image f = insert (Fin.last n) ((e₁'.image f').map Fin.castSuccEmb) := by
          rw [← he₁_eq, image_insert, hmap_eq]; simp [f]
        rw [himg_eq]
        exact mem_union_right _ (mem_image.mpr ⟨e₁'.image f', himg₁', rfl⟩)
      · let s : Finset (Fin n) := e₁.attach.image fun w ↦
          f' ⟨w.val, fun hEq ↦ hv₀ (hEq ▸ w.property)⟩
        have hs_map : s.map Fin.castSuccEmb = e₁.image f := by
          ext x; rw [mem_map, mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            rcases mem_image.mp hy with ⟨⟨w, hw⟩, _, rfl⟩
            have hne : w ≠ v₀ := fun h ↦ hv₀ (h ▸ hw)
            exact ⟨w, hw, by simp [f, hne]⟩
          · rintro ⟨w, hw, rfl⟩
            have hne : w ≠ v₀ := fun h ↦ hv₀ (h ▸ hw)
            exact ⟨f' ⟨w, hne⟩, mem_image.mpr ⟨⟨w, hw⟩, mem_attach _ _, rfl⟩, by simp [f, hne]⟩
        have hs_card : #s = q + 1 := by
          have := congrArg Finset.card hs_map
          rwa [card_map, card_image_of_injective e₁ hfinj, H.edge_card e₁ he₁] at this
        exact mem_union_left _ (mem_map.mpr ⟨s, mem_edges_complete.mpr hs_card, hs_map⟩)
    let e₀ : Finset W := insert v₀ (e₀'.map (Function.Embedding.subtype _))
    have he₀_img : e₀.image f = eHat := by
      rw [image_insert, hmap_eq, hfe']; simp [f, eHat]
    rw [List.map_cons, weakSaturatingList_cons_iff]
    refine ⟨heHat, ⟨f, hcone_eq ▸ isEmbed_iff.mpr ⟨hfinj, hf_hom⟩, e₀,
      mem_edges_linkHypergraphSubtype_iff.mp he₀', he₀_img⟩, ?_⟩
    rw [hcone_eq]; exact ih htail

/-- **Link recursion for complete host hypergraphs**: for every `q, n : ℕ` and vertex `v₀ : W` of
a `(q + 1)`-uniform hypergraph `H`,
`wsat(K_{n + 1}^{q + 1}, H) ≤ wsat(K_n^{q + 1}, H) + wsat(K_n^q, L'_H(v₀))`. -/
theorem wsatNumber_complete_succ_le {q : ℕ} (n : ℕ) {W : Type*} [DecidableEq W]
    (H : UniformHypergraph (q + 1) W) (v₀ : W) :
    (complete (q + 1) (Fin (n + 1))).wsatNumber H ≤
      (complete (q + 1) (Fin n)).wsatNumber H +
        (complete q (Fin n)).wsatNumber (H.linkHypergraphSubtype v₀) := by
  obtain ⟨G₀, hG₀, hcG₀⟩ :=
    exists_isWeaklySaturatedIn_card_eq_wsatNumber (complete (q + 1) (Fin n)) H
  obtain ⟨L₀, hL₀, hcL₀⟩ :=
    exists_isWeaklySaturatedIn_card_eq_wsatNumber (complete q (Fin n)) (H.linkHypergraphSubtype v₀)
  let G₀' : UniformHypergraph (q + 1) (Fin (n + 1)) :=
    ⟨G₀.edges.map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding, fun e he ↦ by
      rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩; simpa using G₀.edge_card e₀ he₀⟩
  let coneL₀ : UniformHypergraph (q + 1) (Fin (n + 1)) :=
    ⟨L₀.edges.image fun e ↦ insert (Fin.last n) (e.map Fin.castSuccEmb), fun e he ↦ by
      rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
      rw [card_insert_of_notMem (last_notMem_map_castSuccEmb e₀), card_map, L₀.edge_card e₀ he₀]⟩
  let G : UniformHypergraph (q + 1) (Fin (n + 1)) :=
    ⟨G₀'.edges ∪ coneL₀.edges, fun e he ↦
      (mem_union.mp he).elim (G₀'.edge_card e) (coneL₀.edge_card e)⟩
  have hphase1 : (coneHypergraph L₀).IsWeaklySaturatedIn G H :=
    (hG₀.mapEmb Fin.castSuccEmb).union (isWeaklySaturatedIn_self coneL₀ H)
  rcases hL₀ with ⟨_, seqL, _, hseqL_toFin, hseqL⟩
  have hmid_sub : (coneHypergraph L₀).edges ⊆ (complete (q + 1) (Fin (n + 1))).edges :=
    fun e he ↦ mem_edges_complete.mpr ((coneHypergraph L₀).edge_card e he)
  have hphase2 : (complete (q + 1) (Fin (n + 1))).IsWeaklySaturatedIn (coneHypergraph L₀) H := by
    refine isWeaklySaturatedIn_of_weakSaturatingList hmid_sub ?_ ?_
      (weakSaturatingList_cone_lift hseqL)
    · intro e he
      rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
      have he₀_card : #e₀ = q :=
        mem_edges_complete.mp (mem_sdiff.mp (hseqL_toFin ▸ List.mem_toFinset.mpr he₀)).1
      rw [mem_edges_complete, card_insert_of_notMem (last_notMem_map_castSuccEmb e₀),
        card_map, he₀_card]
    · intro e he
      rcases mem_sdiff.mp he with ⟨he_comp, he_mid⟩
      have he_card : #e = q + 1 := mem_edges_complete.mp he_comp
      by_cases hlast : Fin.last n ∈ e
      · let e₀ : Finset (Fin n) := (e.erase (Fin.last n)).preimage Fin.castSucc
          fun _ _ _ _ hEq ↦ Fin.castSucc_injective n hEq
        have he₀_map : e₀.map Fin.castSuccEmb = e.erase (Fin.last n) :=
          map_castSuccEmb_preimage (notMem_erase _ _)
        have he₀_card : #e₀ = q := by
          have := congrArg Finset.card he₀_map
          rwa [card_map, card_erase_of_mem hlast, he_card, Nat.add_sub_cancel] at this
        have he_eq : insert (Fin.last n) (e₀.map Fin.castSuccEmb) = e := by
          rw [he₀_map, insert_erase hlast]
        have he₀_not : e₀ ∉ L₀.edges := fun hmem ↦
          he_mid (mem_union_right _ (mem_image.mpr ⟨e₀, hmem, he_eq⟩))
        have he₀_seq : e₀ ∈ seqL := List.mem_toFinset.mp
          (hseqL_toFin ▸ mem_sdiff.mpr ⟨mem_edges_complete.mpr he₀_card, he₀_not⟩)
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨e₀, he₀_seq, he_eq⟩
      · exfalso
        let e₀ : Finset (Fin n) := e.preimage Fin.castSucc
          fun _ _ _ _ hEq ↦ Fin.castSucc_injective n hEq
        have he₀_map : e₀.map Fin.castSuccEmb = e := map_castSuccEmb_preimage hlast
        have he₀_card : #e₀ = q + 1 := by
          have := congrArg Finset.card he₀_map; rwa [card_map, he_card] at this
        exact he_mid (mem_union_left _ (mem_map.mpr ⟨e₀, mem_edges_complete.mpr he₀_card, he₀_map⟩))
  calc (complete (q + 1) (Fin (n + 1))).wsatNumber H
      ≤ #G.edges := wsatNumber_le_of_isWeaklySaturatedIn (hphase2.trans hphase1)
    _ ≤ #G₀'.edges + #coneL₀.edges := card_union_le G₀'.edges coneL₀.edges
    _ ≤ #G₀.edges + #L₀.edges := Nat.add_le_add (by simp [G₀']) card_image_le
    _ = (complete (q + 1) (Fin n)).wsatNumber H +
          (complete q (Fin n)).wsatNumber (H.linkHypergraphSubtype v₀) := by rw [hcG₀, hcL₀]

/-- **Faudree's 2-uniform upper bound (for `|W| - 1 ≤ n`)**: for any nonempty `2`-uniform
hypergraph `H` on finite `W` and any `n ≥ Fintype.card W - 1`,
`wsat(K_n^2, H) ≤ (δ*(H) - 1) * (n - (|W| - 1)) + (|W| - 1).choose 2`. -/
theorem wsatNumber_complete_two_le_of_minPosCodegree_of_pred_le {W : Type*} [Fintype W]
    [DecidableEq W] (H : UniformHypergraph 2 W) (hH : H.edges.Nonempty) {n : ℕ}
    (hn : Fintype.card W - 1 ≤ n) :
    (complete 2 (Fin n)).wsatNumber H ≤
      (H.minPosCodegree - 1) * (n - (Fintype.card W - 1)) + (Fintype.card W - 1).choose 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_degree_eq_minPosCodegree_two hH
  have hdeg_pos : 0 < H.degree v₀ := hv₀.symm ▸ minPosCodegree_pos_iff.mpr hH
  have hL_ne : (H.linkHypergraphSubtype v₀).edges.Nonempty := by
    rw [← card_pos, card_edges_linkHypergraphSubtype]; exact hdeg_pos
  have hL_card : #(H.linkHypergraphSubtype v₀).edges = H.minPosCodegree := by
    rw [card_edges_linkHypergraphSubtype, hv₀]
  have hWsub_card : Fintype.card {w : W // w ≠ v₀} = Fintype.card W - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hn
  clear hn; subst ht; rw [Nat.add_sub_cancel_left]
  induction t with
  | zero =>
    rw [Nat.add_zero, mul_zero, zero_add]
    exact (wsatNumber_le_card_edges _ _).trans (by rw [card_edges_complete, Fintype.card_fin])
  | succ t ih =>
    have hlink : (complete 1 (Fin (Fintype.card W - 1 + t))).wsatNumber
        (H.linkHypergraphSubtype v₀) ≤ H.minPosCodegree - 1 := by
      have hle := wsatNumber_complete_one_le (H.linkHypergraphSubtype v₀) hL_ne
        (n := Fintype.card W - 1 + t) (by rw [hWsub_card]; exact Nat.le_add_right _ _)
      rwa [hL_card] at hle
    calc (complete 2 (Fin (Fintype.card W - 1 + (t + 1)))).wsatNumber H
        = (complete 2 (Fin ((Fintype.card W - 1 + t) + 1))).wsatNumber H := by rw [Nat.add_assoc]
      _ ≤ (complete 2 (Fin (Fintype.card W - 1 + t))).wsatNumber H +
            (complete 1 (Fin (Fintype.card W - 1 + t))).wsatNumber (H.linkHypergraphSubtype v₀) :=
          wsatNumber_complete_succ_le (Fintype.card W - 1 + t) H v₀
      _ ≤ ((H.minPosCodegree - 1) * t + (Fintype.card W - 1).choose 2) +
            (H.minPosCodegree - 1) := Nat.add_le_add ih hlink
      _ = (H.minPosCodegree - 1) * (t + 1) + (Fintype.card W - 1).choose 2 := by ring

/-- **Faudree's 2-uniform upper bound (for `|W| ≤ n`)**: for any nonempty `2`-uniform hypergraph
`H` on finite `W` and any `n ≥ Fintype.card W`,
`wsat(K_n^2, H) ≤ (δ*(H) - 1) * (n - (|W| - 1)) + (|W| - 1).choose 2`. -/
theorem wsatNumber_complete_two_le_of_minPosCodegree_of_le {W : Type*} [Fintype W]
    [DecidableEq W] (H : UniformHypergraph 2 W) (hH : H.edges.Nonempty) {n : ℕ}
    (hn : Fintype.card W ≤ n) :
    (complete 2 (Fin n)).wsatNumber H ≤
      (H.minPosCodegree - 1) * (n - (Fintype.card W - 1)) + (Fintype.card W - 1).choose 2 :=
  wsatNumber_complete_two_le_of_minPosCodegree_of_pred_le H hH ((Nat.sub_le _ 1).trans hn)

/-- **Unconditional Faudree upper bound**: for any nonempty `2`-uniform hypergraph `H` on finite
`W` and every `n : ℕ`, `wsat(K_n^2, H) ≤ (δ*(H) - 1) * n + (|W|).choose 2`. -/
theorem wsatNumber_complete_two_le_of_minPosCodegree {W : Type*} [Fintype W] [DecidableEq W]
    (H : UniformHypergraph 2 W) (hH : H.edges.Nonempty) (n : ℕ) :
    (complete 2 (Fin n)).wsatNumber H ≤
      (H.minPosCodegree - 1) * n + (Fintype.card W).choose 2 := by
  by_cases hn : Fintype.card W - 1 ≤ n
  · exact (wsatNumber_complete_two_le_of_minPosCodegree_of_pred_le H hH hn).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        (Nat.choose_le_choose 2 (Nat.sub_le _ 1)))
  · refine (wsatNumber_le_card_edges _ _).trans ?_
    rw [card_edges_complete, Fintype.card_fin]
    exact (Nat.choose_le_choose 2 (by omega)).trans (Nat.le_add_left _ _)

end LinkAndFaudree

/-! ### 6. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- The `2`-edge path `{{0, 1}, {1, 2}}` on `Fin 3`. -/
def path2Fin3 : UniformHypergraph 2 (Fin 3) :=
  ⟨{{0, 1}, {1, 2}}, fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> decide⟩

/-- The hyperedge finset of `path2Fin3` is `{{0, 1}, {1, 2}}`. -/
@[simp] lemma edges_path2Fin3 : path2Fin3.edges = {{0, 1}, {1, 2}} := rfl

/-- The `3`-edge spanning star `{{0, 1}, {0, 2}, {0, 3}}` on `Fin 4`. -/
def starFin4 : UniformHypergraph 2 (Fin 4) :=
  ⟨{{0, 1}, {0, 2}, {0, 3}}, fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide⟩

/-- The hyperedge finset of `starFin4` is `{{0, 1}, {0, 2}, {0, 3}}`. -/
@[simp] lemma edges_starFin4 : starFin4.edges = {{0, 1}, {0, 2}, {0, 3}} := rfl

/-- Non-vacuity and separation witnesses on `Fin 2`, `Fin 3`, and `Fin 4`:
1. `path2Fin3` weakly `K_3`-saturates `K_3`, whereas the `1`-edge graph `singleEdgeFin3` does not;
2. `(complete 2 (Fin 3)).wsatNumber (complete 2 (Fin 3)) = 2`, separated from
   `(complete 2 (Fin 3)).wsatNumber (empty 2 (Fin 3)) = 3` and
   `(complete 2 (Fin 3)).wsatNumber path2Fin3 = 1`;
3. `path2Fin3` is `2`-colorable, giving tensor-product saturation on `Fin 3 × Fin 2`;
4. `starFin4` weakly `K_3`-saturates `K_4`, witnessing `(complete 2 (Fin 4)).wsatNumber
   (complete 2 (Fin 3)) ≤ 3`. -/
theorem exists_weakSaturation_witnesses :
    (complete 2 (Fin 3)).IsWeaklySaturatedIn path2Fin3 (complete 2 (Fin 3)) ∧
      ¬ (complete 2 (Fin 3)).IsWeaklySaturatedIn singleEdgeFin3 (complete 2 (Fin 3)) ∧
      (complete 2 (Fin 3)).wsatNumber (complete 2 (Fin 3)) = 2 ∧
      (complete 2 (Fin 3)).wsatNumber (empty 2 (Fin 3)) = 3 ∧
      (complete 2 (Fin 3)).wsatNumber path2Fin3 = 1 ∧
      ((complete 2 (Fin 3)).tensorProd (complete 2 (Fin 2))).IsWeaklySaturatedIn
        (singleEdgeFin3.tensorProd (complete 2 (Fin 2))) path2Fin3 ∧
      ((complete 2 (Fin 3)).tensorProd (complete 2 (Fin 2))).wsatNumber path2Fin3 ≤ 2 ∧
      (complete 2 (Fin 4)).IsWeaklySaturatedIn starFin4 (complete 2 (Fin 3)) ∧
      (complete 2 (Fin 4)).wsatNumber (complete 2 (Fin 3)) ≤ 3 := by
  have hcomp3_edges : (complete 2 (Fin 3)).edges = {{0, 1}, {0, 2}, {1, 2}} := by
    ext e; rw [mem_edges_complete]; revert e; decide
  have hcard_c : #(complete 2 (Fin 3)).edges = 3 := by rw [card_edges_complete]; decide
  have hcard_p : #path2Fin3.edges = 2 := by rw [edges_path2Fin3]; decide
  have hcard_s : #singleEdgeFin3.edges = 1 := by rw [edges_singleEdgeFin3]; decide
  have hpath_ws : (complete 2 (Fin 3)).IsWeaklySaturatedIn path2Fin3 (complete 2 (Fin 3)) := by
    refine ⟨fun e he ↦ by rw [mem_edges_complete]; exact path2Fin3.edge_card e he, [{0, 2}],
      by simp, by ext e; rw [hcomp3_edges, edges_path2Fin3]; revert e; decide, ?_⟩
    rw [weakSaturatingList_cons_iff]
    refine ⟨by decide, ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ ?_⟩,
      {0, 2}, mem_edges_complete.mpr (by decide), by simp⟩, weakSaturatingList_nil _ _⟩
    rcases mem_insert.mp (hcomp3_edges ▸ he) with rfl | h1
    · simp [edges_path2Fin3]
    · rcases mem_insert.mp h1 with rfl | h2
      · simp
      · rw [mem_singleton.mp h2]; simp [edges_path2Fin3]
  have hsingle_not :
      ¬ (complete 2 (Fin 3)).IsWeaklySaturatedIn singleEdgeFin3 (complete 2 (Fin 3)) := by
    intro h
    have hne : singleEdgeFin3 ≠ complete 2 (Fin 3) := fun hEq ↦ by
      have hmem : ({0, 2} : Finset (Fin 3)) ∈ singleEdgeFin3.edges := by
        rw [hEq, mem_edges_complete]; decide
      rw [edges_singleEdgeFin3, mem_singleton] at hmem
      exact (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1}) hmem
    have hlb := card_edges_sub_one_le_of_isWeaklySaturatedIn h hne
    omega
  have hwsat_k3 : (complete 2 (Fin 3)).wsatNumber (complete 2 (Fin 3)) = 2 := by
    have hle := wsatNumber_le_of_isWeaklySaturatedIn hpath_ws
    have hlb := min_card_edges_sub_one_le_wsatNumber (complete 2 (Fin 3)) (complete 2 (Fin 3))
    omega
  have hwsat_empty : (complete 2 (Fin 3)).wsatNumber (empty 2 (Fin 3)) = 3 := by
    rw [wsatNumber_of_edges_empty _ edges_empty, card_edges_complete]; decide
  have hsingle_path : (complete 2 (Fin 3)).IsWeaklySaturatedIn singleEdgeFin3 path2Fin3 := by
    refine ⟨fun e he ↦ by rw [mem_edges_complete]; exact singleEdgeFin3.edge_card e he,
      [{1, 2}, {0, 2}], by decide,
      by ext e; rw [hcomp3_edges, edges_singleEdgeFin3]; revert e; decide, ?_⟩
    rw [weakSaturatingList_cons_iff]
    refine ⟨by decide, ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ ?_⟩,
      {1, 2}, by simp [edges_path2Fin3], by simp⟩, ?_⟩
    · rw [edges_path2Fin3, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> simp [edges_singleEdgeFin3]
    · rw [weakSaturatingList_cons_iff]
      let g : Fin 3 → Fin 3 := ![2, 0, 1]
      refine ⟨by decide, ⟨g, isEmbed_iff.mpr ⟨by decide, isHom_iff.mpr fun e he ↦ ?_⟩,
        {0, 1}, by simp [edges_path2Fin3], by decide⟩, weakSaturatingList_nil _ _⟩
      rw [edges_path2Fin3, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · rw [show ({0, 1} : Finset (Fin 3)).image g = {0, 2} by decide]; exact mem_insert_self _ _
      · rw [show ({1, 2} : Finset (Fin 3)).image g = {0, 1} by decide]
        exact mem_insert_of_mem (mem_insert_of_mem (by rw [edges_singleEdgeFin3]; decide))
  have hwsat_path : (complete 2 (Fin 3)).wsatNumber path2Fin3 = 1 := by
    have hle := wsatNumber_le_of_isWeaklySaturatedIn hsingle_path
    have hlb := min_card_edges_sub_one_le_wsatNumber (complete 2 (Fin 3)) path2Fin3
    omega
  have hc_path : ∃ c : Fin 3 → Fin 2, path2Fin3.IsHom (complete 2 (Fin 2)) c := by
    refine ⟨![0, 1, 0], isHom_iff.mpr fun e he ↦ ?_⟩
    rw [edges_path2Fin3, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> (rw [mem_edges_complete]; decide)
  have htp := hsingle_path.tensorProd_complete hc_path
  have htp_le : ((complete 2 (Fin 3)).tensorProd (complete 2 (Fin 2))).wsatNumber path2Fin3 ≤ 2 :=
    (wsatNumber_tensorProd_complete_le _ _ hc_path).trans (by rw [hwsat_path]; decide)
  have hstar_ws : (complete 2 (Fin 4)).IsWeaklySaturatedIn starFin4 (complete 2 (Fin 3)) := by
    refine isWeaklySaturatedIn_of_weakSaturatingList
      (fun e he ↦ by rw [mem_edges_complete]; exact starFin4.edge_card e he) ?_ ?_
      (weakSaturatingList_of_forall_canAdd (L := [{1, 2}, {1, 3}, {2, 3}]) ?_)
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> (rw [mem_edges_complete]; decide)
    · intro e he; rw [mem_sdiff, mem_edges_complete, edges_starFin4] at he; revert e he; decide
    · intro e he
      have hadd_star : ∀ (a b : Fin 4), a ≠ 0 → b ≠ 0 → a ≠ b →
          ∃ ha : #({a, b} : Finset (Fin 4)) = 2, ∃ f : Fin 3 → Fin 4,
            (complete 2 (Fin 3)).IsEmbed ⟨insert {a, b} starFin4.edges, fun f' hf' ↦
              (mem_insert.mp hf').elim (· ▸ ha) (starFin4.edge_card f')⟩ f ∧
            ∃ e₀ ∈ (complete 2 (Fin 3)).edges, e₀.image f = {a, b} := by
        intro a b ha0 hb0 hab
        let f : Fin 3 → Fin 4 := ![0, a, b]
        have hfinj : Function.Injective f := by
          intro i j hEq
          fin_cases i <;> fin_cases j <;> first
            | rfl
            | exact absurd (by simpa [f] using hEq) ha0.symm
            | exact absurd (by simpa [f] using hEq) hb0.symm
            | exact absurd (by simpa [f] using hEq) ha0
            | exact absurd (by simpa [f] using hEq) hb0
            | exact absurd (by simpa [f] using hEq) hab
            | exact absurd (by simpa [f] using hEq) hab.symm
        refine ⟨card_pair hab, f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e' he' ↦ ?_⟩,
          {1, 2}, mem_edges_complete.mpr (by decide), by simp [f]⟩
        rcases mem_insert.mp (hcomp3_edges ▸ he') with rfl | h1
        · rw [show ({0, 1} : Finset (Fin 3)).image f = {0, a} by simp [f]]
          exact mem_insert_of_mem (by fin_cases a <;> simp_all [edges_starFin4])
        · rcases mem_insert.mp h1 with rfl | h2
          · rw [show ({0, 2} : Finset (Fin 3)).image f = {0, b} by simp [f]]
            exact mem_insert_of_mem (by fin_cases b <;> simp_all [edges_starFin4])
          · rw [mem_singleton.mp h2, show ({1, 2} : Finset (Fin 3)).image f = {a, b} by simp [f]]
            exact mem_insert_self _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact hadd_star _ _ (by decide) (by decide) (by decide)
  have hstar_le : (complete 2 (Fin 4)).wsatNumber (complete 2 (Fin 3)) ≤ 3 :=
    (wsatNumber_le_of_isWeaklySaturatedIn hstar_ws).trans (by rw [edges_starFin4]; decide)
  exact ⟨hpath_ws, hsingle_not, hwsat_k3, hwsat_empty, hwsat_path, htp, htp_le, hstar_ws, hstar_le⟩

end Witnesses

end TauCeti.UniformHypergraph
