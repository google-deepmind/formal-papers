module

public import PaperLib.Combinatorics.SimpleGraph.ErdosFaberLovasz.Basic
public import PaperLib.Combinatorics.SimpleGraph.ErdosFaberLovasz.CliqueDecomposition

import Mathlib.Data.Set.Card

/-!
# Correspondence Between $\mathbb{EFL}_n$ Graphs and Clique-Decompositions

This module establishes the duality between linear $n$-clique families `(G, Q)` in $\mathbb{EFL}_n$
and clique-decompositions `(H, 𝒟)` of $n$-vertex simple graphs, together with structural properties
and small-order verifications for `SimpleGraph.IsLinearNCliqueFamily`:

1. **Structural properties, exact extension, and small orders**: finiteness bound $|V| \le n^2$,
   empty-graph characterization $n = 0 \iff V = \emptyset$, maximality of defining cliques,
   colorability equivalence $\chi(G) = n \iff \text{Colorable } n$, exact coloring extension
   `SimpleGraph.IsLinearNCliqueFamily.exists_coloring_eqOn_sharedVertices` preserving a given
   shared-vertex coloring and restricting bijectively to every clique $Q_i$, the sparse shared-set
   bound $|\mathcal{V}| \le n \implies \chi(G) = n$, and unconditional verification of
   `ErdosFaberLovaszFor 0` and `ErdosFaberLovaszFor 3`.
2. **Forward construction $(G, Q) \mapsto (H, \mathcal{D})$ (`familyIntersectionGraph`,
   `sharedIncidenceDecomp`)**: assigning to a linear $n$-clique family `Q : Fin n → Finset V` the
   intersection graph `H` on `Fin n` and the clique-decomposition `𝒟` of shared-vertex incidence
   sets, proving `G.induce (sharedVertices Q) ≃g cliqueDecompIntersectionGraph 𝒟`, colorability
   equivalence, and equivalence between `HasSharedMultiplicityTwo Q` and `∀ d ∈ 𝒟, d.card = 2`.
3. **Backward construction and round-trip recovery $(H, \mathcal{D}) \mapsto (G, Q)$
   (`CliqueDecompEFLVertex`, `cliqueDecompEFLClique`, `cliqueDecompEFLGraph`)**: building a linear
   $n$-clique presentation from any finite clique-decomposition `(H, 𝒟)`, proving
   `cliqueDecompIntersectionGraph 𝒟 ≃g G.induce (sharedVertices Q)`, exact round-trip recovery on
   `Fin n`, and clique-preserving isomorphism from any `(G₀, Q₀)` to its reconstruction.
4. **Araujo-Pardo–Vázquez-Ávila reformulation**: equivalence between `ErdosFaberLovaszFor n`,
   $n$-colorability of all $n$-vertex clique-decompositions `(H, 𝒟)`, and $n$-colorability of all
   clique-decompositions `(⊤, 𝒟)` of $K_n$, and likewise for `ErdosFaberLovaszConjecture`.

## Main declarations

- `SimpleGraph.IsLinearNCliqueFamily.natCard_le_sq`,
  `SimpleGraph.IsLinearNCliqueFamily.eq_zero_iff_isEmpty`,
  `SimpleGraph.IsLinearNCliqueFamily.maximal_isClique`,
  `SimpleGraph.IsLinearNCliqueFamily.chromaticNumber_eq_iff_colorable`,
  `SimpleGraph.IsLinearNCliqueFamily.exists_coloring_eqOn_sharedVertices`,
  `SimpleGraph.IsLinearNCliqueFamily.chromaticNumber_eq_of_ncard_sharedVertices_le`,
  `SimpleGraph.erdosFaberLovaszFor_zero`, `SimpleGraph.erdosFaberLovaszFor_three`.
- `SimpleGraph.familyIntersectionGraph`, `SimpleGraph.familyIntersectionGraph_def`,
  `SimpleGraph.familyIntersectionGraph_adj`, `SimpleGraph.sharedIncidenceDecomp`,
  `SimpleGraph.sharedIncidenceDecomp_def`, `SimpleGraph.mem_sharedIncidenceDecomp`,
  `SimpleGraph.IsLinearNCliqueFamily.isEdgeDisjointCliqueDecomp_sharedIncidenceDecomp`,
  `SimpleGraph.IsLinearNCliqueFamily.induceSharedVerticesIso`,
  `SimpleGraph.IsLinearNCliqueFamily.colorable_induce_sharedVertices_iff_cliqueDecomp`,
  `SimpleGraph.IsLinearNCliqueFamily.chromaticNumber_eq_iff_colorable_sharedIncidenceDecomp`,
  `SimpleGraph.hasSharedMultiplicityTwo_iff_forall_mem_sharedIncidenceDecomp_card_eq_two`,
  `SimpleGraph.IsLinearNCliqueFamily.hasSharedMultiplicityTwo_iff_sharedIncidenceDecomp_eq_single`.
- `SimpleGraph.CliqueDecompEFLVertex`, `SimpleGraph.cliqueDecompEFLClique`,
  `SimpleGraph.cliqueDecompEFLGraph`, `SimpleGraph.cliqueDecompEFLCliques`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.isLinearNCliqueFamily_cliqueDecompEFLGraph`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.isEFLGraph_cliqueDecompEFLGraph`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.sharedVertices_cliqueDecompEFLCliques`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.intersectionGraphIsoInduceShared`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.familyIntersectionGraph_cliqueDecompEFLCliques`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.sharedIncidenceDecomp_cliqueDecompEFLCliques`,
  `SimpleGraph.IsLinearNCliqueFamily.exists_iso_cliqueDecompEFLGraph`.
- `SimpleGraph.erdosFaberLovaszFor_iff_forall_cliqueDecomp`,
  `SimpleGraph.erdosFaberLovaszFor_iff_forall_top_cliqueDecomp`,
  `SimpleGraph.erdosFaberLovaszConjecture_iff_forall_top_cliqueDecomp`.

## References

* John Baptist Gauci, Jean Paul Zerafa, *The Erd\H{o}s--Faber--Lov\'{a}sz Conjecture revisited*,
  arXiv:2103.00875 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Elementary Properties, Exact Coloring Extension, and Small Orders -/

section BasicExtensions

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}

/-- The vertex set of any graph admitting a linear `n`-clique family has cardinality at most
`n ^ 2`. -/
theorem IsLinearNCliqueFamily.natCard_le_sq (hQ : G.IsLinearNCliqueFamily Q) :
    Nat.card V ≤ n ^ 2 := by
  classical
  have : Finite V := hQ.finite_vertices
  have : Fintype V := Fintype.ofFinite V
  have huniv : (Finset.univ : Finset V) = Finset.univ.biUnion Q := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    exact hQ.cover v
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv]
  calc (Finset.univ.biUnion Q).card
      ≤ ∑ i : Fin n, (Q i).card := Finset.card_biUnion_le
    _ = ∑ _ : Fin n, n := Finset.sum_congr rfl fun i _ ↦ hQ.card_eq i
    _ = n ^ 2 := by simp [sq]

/-- A graph admitting a linear `n`-clique family has `n = 0` iff its vertex type is empty. -/
theorem IsLinearNCliqueFamily.eq_zero_iff_isEmpty (hQ : G.IsLinearNCliqueFamily Q) :
    n = 0 ↔ IsEmpty V := by
  constructor
  · rintro rfl
    exact ⟨fun v ↦ (hQ.cover v).elim fun i _ ↦ i.elim0⟩
  · intro hemp
    by_contra hne
    have hpos : 0 < n := Nat.pos_of_ne_zero hne
    have hcard : (Q ⟨0, hpos⟩).card = n := hQ.card_eq ⟨0, hpos⟩
    obtain ⟨v, _⟩ := Finset.card_pos.mp (hcard ▸ hpos)
    exact hemp.false v

/-- Every defining clique `Q i` in a linear `n`-clique family is a maximal clique of `G`. -/
theorem IsLinearNCliqueFamily.maximal_isClique (hQ : G.IsLinearNCliqueFamily Q)
    (i : Fin n) {w : V} (hw : w ∉ Q i) : ∃ u ∈ Q i, ¬ G.Adj w u := by
  by_contra hall
  push Not at hall
  have hex : ∀ u ∈ Q i, ∃ j : Fin n, j ≠ i ∧ u ∈ Q j ∧ w ∈ Q j := by
    intro u hu
    obtain ⟨_, j, hwj, huj⟩ := (hQ.adj_iff w u).mp (hall u hu)
    have hji : j ≠ i := fun h ↦ hw (h ▸ hwj)
    exact ⟨j, hji, huj, hwj⟩
  classical
  let f : Q i → Finset.univ.erase i := fun u ↦
    ⟨(hex u.val u.property).choose, Finset.mem_erase.mpr ⟨(hex u.val u.property).choose_spec.1,
        Finset.mem_univ _⟩⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    have hjeq : (hex u₁.val u₁.property).choose = (hex u₂.val u₂.property).choose :=
      congrArg Subtype.val heq
    have hne := (hex u₁.val u₁.property).choose_spec.1
    have hu₁ := (hex u₁.val u₁.property).choose_spec.2.1
    have hu₂ : u₂.val ∈ Q (hex u₁.val u₁.property).choose :=
        hjeq ▸ (hex u₂.val u₂.property).choose_spec.2.1
    exact Subtype.ext (hQ.inter_subsingleton hne ⟨hu₁, u₁.property⟩ ⟨hu₂, u₂.property⟩)
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin, hQ.card_eq i] at hle
  have := i.isLt
  omega

/-- For `1 ≤ n`, a graph with a linear `n`-clique family satisfies `G.chromaticNumber = n` iff `G`
is `n`-colorable. -/
theorem IsLinearNCliqueFamily.chromaticNumber_eq_iff_colorable (hQ : G.IsLinearNCliqueFamily Q)
    (hn : 1 ≤ n) : G.chromaticNumber = n ↔ G.Colorable n :=
  ⟨fun h ↦ chromaticNumber_le_iff_colorable.mp h.le,
    fun h ↦ le_antisymm h.chromaticNumber_le (hQ.le_chromaticNumber hn)⟩

/-- **Exact extension of shared-vertex colorings**: given `1 ≤ n`, any finite palette `α` of
cardinality `n`, and a proper coloring `c₀` of `G.induce (sharedVertices Q)` with palette `α`, there
exists a proper coloring `c : G.Coloring α` extending `c₀` (`c v = c₀ v` on `sharedVertices Q`)
whose restriction to each defining clique `Q i` is a bijection `(Q i : Set V) → Set.univ`. -/
theorem IsLinearNCliqueFamily.exists_coloring_eqOn_sharedVertices
    (hQ : G.IsLinearNCliqueFamily Q) {α : Type*} [Fintype α] (hα : Fintype.card α = n)
    (c₀ : (G.induce (sharedVertices Q)).Coloring α) :
    ∃ c : G.Coloring α,
      (∀ v : sharedVertices Q, c v.val = c₀ v) ∧
      ∀ i : Fin n, Set.BijOn c (Q i : Set V) Set.univ := by
  classical
  let Si : Fin n → Finset V := fun i ↦ (Q i).filter (fun v ↦ v ∈ sharedVertices Q)
  let Ui : Fin n → Finset V := fun i ↦ (Q i).filter (fun v ↦ v ∈ unsharedVertices Q)
  let usedColors : Fin n → Finset α :=
    fun i ↦ (Si i).attach.image fun v ↦ c₀ ⟨v.val, (Finset.mem_filter.mp v.property).2⟩
  let unusedColors : Fin n → Finset α := fun i ↦ (usedColors i)ᶜ
  have hc₀_inj : ∀ i : Fin n,
      Function.Injective (fun v : Si i ↦ c₀ ⟨v.val, (Finset.mem_filter.mp v.property).2⟩) := by
    intro i u v huv
    by_contra hne
    have hadj : (G.induce (sharedVertices Q)).Adj
        ⟨u.val, (Finset.mem_filter.mp u.property).2⟩ ⟨v.val, (Finset.mem_filter.mp v.property).2⟩ :=
      hQ.isClique i (Finset.mem_filter.mp u.property).1 (Finset.mem_filter.mp v.property).1
        (fun h ↦ hne (Subtype.ext h))
    exact c₀.valid hadj huv
  have hcard_used : ∀ i : Fin n, (usedColors i).card = (Si i).card := fun i ↦ by
    dsimp only [usedColors]
    rw [Finset.card_image_of_injective _ (hc₀_inj i), Finset.card_attach]
  have hcard_part : ∀ i : Fin n, (Si i).card + (Ui i).card = n := fun i ↦ by
    have h := Finset.card_filter_add_card_filter_not (s := Q i) (p := fun v ↦ v ∈ sharedVertices Q)
    simpa only [Si, Ui, unsharedVertices_def, Set.mem_compl_iff, hQ.card_eq i] using h
  have hcard_unused : ∀ i : Fin n, Fintype.card (Ui i) = Fintype.card (unusedColors i) := by
    intro i
    dsimp only [unusedColors]
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, hα, hcard_used i]
    have := hcard_part i
    omega
  let φ : ∀ i : Fin n, Ui i ≃ unusedColors i := fun i ↦ Fintype.equivOfCardEq (hcard_unused i)
  have hne_alpha : ∀ i : Fin n, Nonempty α := fun i ↦
    Fintype.card_pos_iff.mp (hα ▸ Fin.pos i)
  let colFun : ∀ i : Fin n, V → α := fun i v ↦
    if hv : v ∈ Ui i then (φ i ⟨v, hv⟩).val else (hne_alpha i).some
  have hcolFun_mem : ∀ {i : Fin n} {v : V} (hv : v ∈ Ui i),
      colFun i v ∈ unusedColors i := fun {i v} hv ↦ by
    simp only [colFun, hv, ↓reduceDIte]
    exact (φ i ⟨v, hv⟩).property
  let idxOf : ∀ {v : V}, v ∈ unsharedVertices Q → Fin n :=
    fun hv ↦ (hQ.existsUnique_mem_of_mem_unsharedVertices hv).exists.choose
  have idxOf_mem : ∀ {v : V} (hv : v ∈ unsharedVertices Q), v ∈ Ui (idxOf hv) := fun hv ↦
    Finset.mem_filter.mpr ⟨(hQ.existsUnique_mem_of_mem_unsharedVertices hv).exists.choose_spec, hv⟩
  let col : V → α := fun v ↦
    if hv : v ∈ sharedVertices Q then c₀ ⟨v, hv⟩ else colFun (idxOf hv) v
  have hcross : ∀ {x y : V} (hx : x ∈ sharedVertices Q) (hy : y ∉ sharedVertices Q),
      G.Adj x y → c₀ ⟨x, hx⟩ ≠ colFun (idxOf hy) y := by
    intro x y hx hy hxy h_eq
    have hyU : y ∈ unsharedVertices Q := hy
    let i := idxOf hyU
    have hyi : y ∈ Q i := (Finset.mem_filter.mp (idxOf_mem hyU)).1
    have hxi : x ∈ Q i := by
      by_contra hnot
      exact hQ.not_adj_of_mem_unsharedVertices_of_ne_index hyU hyi hnot hxy.symm
    have hx_used : c₀ ⟨x, hx⟩ ∈ usedColors i :=
      Finset.mem_image.mpr ⟨⟨x, Finset.mem_filter.mpr ⟨hxi, hx⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hy_unused : colFun i y ∈ unusedColors i := hcolFun_mem (idxOf_mem hyU)
    have hmem_unused : c₀ ⟨x, hx⟩ ∈ unusedColors i := h_eq ▸ hy_unused
    exact (Finset.mem_compl.mp hmem_unused) hx_used
  have hvalid : ∀ {u v : V}, G.Adj u v → col u ≠ col v := by
    intro u v hadj
    by_cases hu : u ∈ sharedVertices Q <;> by_cases hv : v ∈ sharedVertices Q
    · simp only [col, hu, hv, ↓reduceDIte]
      exact c₀.valid hadj
    · simp only [col, hu, hv, ↓reduceDIte]
      exact hcross hu hv hadj
    · simp only [col, hu, hv, ↓reduceDIte]
      exact (hcross hv hu hadj.symm).symm
    · simp only [col, hu, hv, ↓reduceDIte]
      have huU : u ∈ unsharedVertices Q := hu
      have hvU : v ∈ unsharedVertices Q := hv
      have hui : u ∈ Q (idxOf huU) := (Finset.mem_filter.mp (idxOf_mem huU)).1
      have hvi : v ∈ Q (idxOf huU) := by
        by_contra hnot
        exact hQ.not_adj_of_mem_unsharedVertices_of_ne_index huU hui hnot hadj
      have hidx : idxOf huU = idxOf hvU := by
        obtain ⟨k, _, huniq⟩ := hQ.existsUnique_mem_of_mem_unsharedVertices hvU
        exact (huniq _ hvi).trans (huniq _ (Finset.mem_filter.mp (idxOf_mem hvU)).1).symm
      have hmem_u : u ∈ Ui (idxOf huU) := idxOf_mem huU
      have hmem_v : v ∈ Ui (idxOf huU) := Finset.mem_filter.mpr ⟨hvi, hvU⟩
      intro h_eq
      rw [← hidx] at h_eq
      simp only [colFun, hmem_u, hmem_v, ↓reduceDIte] at h_eq
      exact G.ne_of_adj hadj (congrArg Subtype.val ((φ (idxOf huU)).injective (Subtype.ext h_eq)))
  let c : G.Coloring α := Coloring.mk col (fun hadj ↦ hvalid hadj)
  refine ⟨c, fun v ↦ ?_, fun i ↦ ?_⟩
  · change col v.val = c₀ v
    simp only [col, v.property, ↓reduceDIte]
  · have hinj : Set.InjOn c (Q i : Set V) := by
      intro u hu v hv huv
      by_contra hne
      exact c.valid (hQ.isClique i hu hv hne) huv
    have hmaps : Set.MapsTo c (Q i : Set V) Set.univ := fun _ _ ↦ Set.mem_univ _
    have hsurj : Set.SurjOn c (Q i : Set V) Set.univ := by
      have hcard_img : (Finset.image c (Q i)).card = (Finset.univ : Finset α).card := by
        rw [Finset.card_image_of_injOn hinj, hQ.card_eq i, Finset.card_univ, hα]
      have himg : Finset.image c (Q i) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Finset.card_univ] using hcard_img)
      intro a _
      have ha : a ∈ Finset.image c (Q i) := himg ▸ Finset.mem_univ a
      obtain ⟨v, hv, hcv⟩ := Finset.mem_image.mp ha
      exact ⟨v, hv, hcv⟩
    exact ⟨hmaps, hinj, hsurj⟩

/-- If `1 ≤ n` and the shared vertex set of a linear `n`-clique family `Q` has cardinality at most
`n`, then `G.chromaticNumber = n`. -/
theorem IsLinearNCliqueFamily.chromaticNumber_eq_of_ncard_sharedVertices_le
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n) (hle : (sharedVertices Q).ncard ≤ n) :
    G.chromaticNumber = n := by
  have hfin : Finite V := hQ.finite_vertices
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (sharedVertices Q) := Fintype.ofFinite _
  have hcard : Fintype.card (sharedVertices Q) ≤ n := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let f : sharedVertices Q → Fin n := fun v ↦
    ⟨(Fintype.equivFin (sharedVertices Q) v).val,
      lt_of_lt_of_le (Fintype.equivFin (sharedVertices Q) v).isLt hcard⟩
  have hf : Function.Injective f := fun u v heq ↦
    (Fintype.equivFin (sharedVertices Q)).injective
      (Fin.ext (congrArg (fun x : Fin n ↦ x.val) heq))
  have hcol : (G.induce (sharedVertices Q)).Colorable n :=
    ⟨Coloring.mk f fun hadj heq ↦ G.ne_of_adj hadj (congrArg Subtype.val (hf heq))⟩
  exact hQ.chromaticNumber_eq_of_colorable_induce_sharedVertices hn hcol

/-- The degenerate `n = 0` case of the Erdős–Faber–Lovász statement holds unconditionally. -/
theorem erdosFaberLovaszFor_zero : ErdosFaberLovaszFor 0 := by
  rw [erdosFaberLovaszFor_def]
  intro V G hG
  obtain ⟨Q, hQ⟩ := (isEFLGraph_iff G 0).mp hG
  have : IsEmpty V := (hQ.eq_zero_iff_isEmpty).mp rfl
  have hcol : G.Colorable 0 := ⟨Coloring.mk isEmptyElim (fun {u} _ ↦ isEmptyElim u)⟩
  exact le_antisymm hcol.chromaticNumber_le bot_le

/-- The `n = 3` case of the Erdős–Faber–Lovász conjecture holds unconditionally. -/
theorem erdosFaberLovaszFor_three : ErdosFaberLovaszFor 3 := by
  rw [erdosFaberLovaszFor_def]
  intro V G hG
  obtain ⟨Q, hQ⟩ := (isEFLGraph_iff G 3).mp hG
  refine hQ.chromaticNumber_eq_of_ncard_sharedVertices_le (by decide) ?_
  calc (sharedVertices Q).ncard ≤ Nat.choose 3 2 := hQ.ncard_sharedVertices_le_choose_two
    _ = 3 := by decide

end BasicExtensions

/-! ### 2. Forward Construction `(G, Q) ↦ (H, 𝒟)` -/

section ForwardConstruction

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- The family-intersection graph `H(Q)` on an index type `ι`: distinct indices `i ≠ j` are
adjacent iff `Q i` and `Q j` share a vertex. -/
@[expose] def familyIntersectionGraph {ι : Type*} (Q : ι → Finset V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ((Q i : Set V) ∩ (Q j : Set V)).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.familyIntersectionGraph`. -/
lemma familyIntersectionGraph_def {ι : Type*} (Q : ι → Finset V) :
    familyIntersectionGraph Q =
      { Adj := fun i j : ι ↦ i ≠ j ∧ ((Q i : Set V) ∩ (Q j : Set V)).Nonempty
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Set.inter_comm] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.familyIntersectionGraph`. -/
@[simp, grind =]
theorem familyIntersectionGraph_adj {ι : Type*} (Q : ι → Finset V) (i j : ι) :
    (familyIntersectionGraph Q).Adj i j ↔ i ≠ j ∧ ((Q i : Set V) ∩ (Q j : Set V)).Nonempty :=
  Iff.rfl

/-- The clique-decomposition `𝒟(G, Q)` on `Fin n` formed by all shared-vertex clique-incidence
sets `cliqueIndices Q v` (`v ∈ sharedVertices Q`). -/
noncomputable def sharedIncidenceDecomp (Q : Fin n → Finset V) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter
    (fun d : Finset (Fin n) ↦ ∃ v : V, v ∈ sharedVertices Q ∧ cliqueIndices Q v = d)

/-- Definitional expansion of `SimpleGraph.sharedIncidenceDecomp`. -/
lemma sharedIncidenceDecomp_def (Q : Fin n → Finset V) :
    sharedIncidenceDecomp Q =
      (by
        classical
        exact Finset.univ.filter
          (fun d : Finset (Fin n) ↦ ∃ v : V, v ∈ sharedVertices Q ∧ cliqueIndices Q v = d)) := by
  rfl

/-- Membership characterization of `SimpleGraph.sharedIncidenceDecomp`. -/
@[simp, grind =]
theorem mem_sharedIncidenceDecomp {Q : Fin n → Finset V} {d : Finset (Fin n)} :
    d ∈ sharedIncidenceDecomp Q ↔ ∃ v ∈ sharedVertices Q, cliqueIndices Q v = d := by
  classical
  simp [sharedIncidenceDecomp]

/-- For a linear `n`-clique family `Q`, `(familyIntersectionGraph Q, sharedIncidenceDecomp Q)` is
an edge-disjoint clique-decomposition. -/
theorem IsLinearNCliqueFamily.isEdgeDisjointCliqueDecomp_sharedIncidenceDecomp
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) :
    (familyIntersectionGraph Q).IsEdgeDisjointCliqueDecomp (sharedIncidenceDecomp Q) := by
  rw [isEdgeDisjointCliqueDecomp_def]
  refine ⟨fun d hd ↦ ?_, fun d₁ h₁ d₂ h₂ hne ↦ ?_, fun {i j} hij ↦ ?_⟩
  · obtain ⟨v, hvS, rfl⟩ := mem_sharedIncidenceDecomp.mp hd
    refine ⟨fun i hi j hj hij ↦ ?_, mem_sharedVertices_iff_two_le_card_cliqueIndices.mp hvS⟩
    rw [Finset.mem_coe, mem_cliqueIndices] at hi hj
    exact ⟨hij, v, hi, hj⟩
  · obtain ⟨v₁, _, rfl⟩ := mem_sharedIncidenceDecomp.mp h₁
    obtain ⟨v₂, _, rfl⟩ := mem_sharedIncidenceDecomp.mp h₂
    rw [Finset.card_le_one]
    intro i hi j hj
    rw [Finset.mem_inter, mem_cliqueIndices, mem_cliqueIndices] at hi hj
    by_contra hij
    have hv : v₁ = v₂ := hQ.inter_subsingleton hij ⟨hi.1, hj.1⟩ ⟨hi.2, hj.2⟩
    exact hne (congrArg (cliqueIndices Q) hv)
  · obtain ⟨hij_ne, v, hvi, hvj⟩ := hij
    have hvS : v ∈ sharedVertices Q := ⟨i, j, hij_ne, hvi, hvj⟩
    exact ⟨cliqueIndices Q v, mem_sharedIncidenceDecomp.mpr ⟨v, hvS, rfl⟩,
      mem_cliqueIndices.mpr hvi, mem_cliqueIndices.mpr hvj⟩

/-- Canonical graph isomorphism `G.induce (sharedVertices Q) ≃g cliqueDecompIntersectionGraph
(sharedIncidenceDecomp Q)` sending each shared vertex `v` to `cliqueIndices Q v`. -/
noncomputable def IsLinearNCliqueFamily.induceSharedVerticesIso
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) :
    G.induce (sharedVertices Q) ≃g cliqueDecompIntersectionGraph (sharedIncidenceDecomp Q) :=
  let toDecomp : sharedVertices Q → ↥(sharedIncidenceDecomp Q) :=
    fun v ↦ ⟨cliqueIndices Q v.val, mem_sharedIncidenceDecomp.mpr ⟨v.val, v.property, rfl⟩⟩
  have h_inj : Function.Injective toDecomp := by
    intro u v heq
    have hval : cliqueIndices Q u.val = cliqueIndices Q v.val := congrArg Subtype.val heq
    obtain ⟨i, hi, j, hj, hij⟩ :=
      Finset.one_lt_card.mp (lt_of_lt_of_le (by decide)
        (mem_sharedVertices_iff_two_le_card_cliqueIndices.mp u.property))
    have hiu : u.val ∈ Q i := mem_cliqueIndices.mp hi
    have hju : u.val ∈ Q j := mem_cliqueIndices.mp hj
    have hiv : v.val ∈ Q i := mem_cliqueIndices.mp (hval ▸ hi)
    have hjv : v.val ∈ Q j := mem_cliqueIndices.mp (hval ▸ hj)
    exact Subtype.ext (hQ.inter_subsingleton hij ⟨hiu, hju⟩ ⟨hiv, hjv⟩)
  have h_surj : Function.Surjective toDecomp := by
    rintro ⟨d, hd⟩
    obtain ⟨v, hvS, rfl⟩ := mem_sharedIncidenceDecomp.mp hd
    exact ⟨⟨v, hvS⟩, rfl⟩
  { toEquiv := Equiv.ofBijective toDecomp ⟨h_inj, h_surj⟩
    map_rel_iff' := by
      intro u v
      change (cliqueDecompIntersectionGraph (sharedIncidenceDecomp Q)).Adj
          (toDecomp u) (toDecomp v) ↔
        (G.induce (sharedVertices Q)).Adj u v
      rw [cliqueDecompIntersectionGraph_adj, comap_adj, Function.Embedding.coe_subtype,
        hQ.adj_iff]
      refine and_congr (h_inj.ne_iff.trans Subtype.coe_ne_coe.symm) ?_
      simp only [Set.Nonempty, Set.mem_inter_iff, Finset.mem_coe, toDecomp, mem_cliqueIndices] }

/-- Evaluation of `SimpleGraph.IsLinearNCliqueFamily.induceSharedVerticesIso`. -/
@[simp]
theorem IsLinearNCliqueFamily.induceSharedVerticesIso_apply
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) (v : sharedVertices Q) :
    (hQ.induceSharedVerticesIso v).val = cliqueIndices Q v.val := by
  rfl

/-- For any `k : ℕ`, `G.induce (sharedVertices Q)` is `k`-colorable iff
`cliqueDecompIntersectionGraph (sharedIncidenceDecomp Q)` is `k`-colorable. -/
theorem IsLinearNCliqueFamily.colorable_induce_sharedVertices_iff_cliqueDecomp
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) (k : ℕ) :
    (G.induce (sharedVertices Q)).Colorable k ↔
      (cliqueDecompIntersectionGraph (sharedIncidenceDecomp Q)).Colorable k :=
  ⟨fun h ↦ h.of_hom hQ.induceSharedVerticesIso.symm.toHom,
    fun h ↦ h.of_hom hQ.induceSharedVerticesIso.toHom⟩

/-- For `1 ≤ n`, `G.chromaticNumber = n` iff the forward clique-decomposition
`sharedIncidenceDecomp Q` is `n`-colorable. -/
theorem IsLinearNCliqueFamily.chromaticNumber_eq_iff_colorable_sharedIncidenceDecomp
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n) :
    G.chromaticNumber = n ↔
      (cliqueDecompIntersectionGraph (sharedIncidenceDecomp Q)).Colorable n := by
  rw [hQ.chromaticNumber_eq_iff_colorable_induce_sharedVertices hn,
    hQ.colorable_induce_sharedVertices_iff_cliqueDecomp]

/-- `Q` has shared multiplicity `2` iff every clique in `sharedIncidenceDecomp Q` has cardinality
`2`. -/
theorem hasSharedMultiplicityTwo_iff_forall_mem_sharedIncidenceDecomp_card_eq_two
    (Q : Fin n → Finset V) :
    HasSharedMultiplicityTwo Q ↔ ∀ d ∈ sharedIncidenceDecomp Q, d.card = 2 := by
  simp only [hasSharedMultiplicityTwo_def, mem_sharedIncidenceDecomp]
  exact ⟨fun h d ⟨v, hvS, hveq⟩ ↦ hveq ▸ h v hvS,
    fun h v hvS ↦ h (cliqueIndices Q v) ⟨v, hvS, rfl⟩⟩

/-- For a linear `n`-clique family `Q`, `HasSharedMultiplicityTwo Q` holds iff
`sharedIncidenceDecomp Q = (familyIntersectionGraph Q).singleEdgeCliqueDecomp`. -/
theorem IsLinearNCliqueFamily.hasSharedMultiplicityTwo_iff_sharedIncidenceDecomp_eq_single
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) :
    HasSharedMultiplicityTwo Q ↔
      sharedIncidenceDecomp Q =
        (by classical exact (familyIntersectionGraph Q).singleEdgeCliqueDecomp) := by
  classical
  rw [hasSharedMultiplicityTwo_iff_forall_mem_sharedIncidenceDecomp_card_eq_two]
  have h𝒟 := hQ.isEdgeDisjointCliqueDecomp_sharedIncidenceDecomp
  exact h𝒟.all_card_eq_two_iff_eq_singleEdgeCliqueDecomp

end ForwardConstruction

/-! ### 3. Backward Construction `(H, 𝒟) ↦ (G, Q)` and Round-Trip Recovery -/

section BackwardConstruction

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Vertex type of the backward EFL graph `cliqueDecompEFLGraph 𝒟`: shared vertices `Sum.inl d`
(`d ∈ 𝒟`) together with private vertices `Sum.inr ⟨w, r⟩` for `w : W` and
`r : Fin (Fintype.card W - (cliqueDecompAtVertex 𝒟 w).card)`. -/
abbrev CliqueDecompEFLVertex (𝒟 : Finset (Finset W)) : Type _ :=
  ↥𝒟 ⊕ Σ w : W, Fin (Fintype.card W - (cliqueDecompAtVertex 𝒟 w).card)

/-- The defining clique at vertex `w : W` in `CliqueDecompEFLVertex 𝒟`. -/
noncomputable def cliqueDecompEFLClique (𝒟 : Finset (Finset W)) (w : W) :
    Finset (CliqueDecompEFLVertex 𝒟) := by
  classical
  exact ((cliqueDecompAtVertex 𝒟 w).attach.map
    ⟨fun d ↦ Sum.inl ⟨d.val, (mem_cliqueDecompAtVertex.mp d.property).1⟩, fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))⟩) ∪
    (Finset.univ.image fun r : Fin (Fintype.card W - (cliqueDecompAtVertex 𝒟 w).card) ↦
      Sum.inr ⟨w, r⟩)

/-- Membership of a shared vertex `Sum.inl d` in `cliqueDecompEFLClique 𝒟 w`. -/
@[simp, grind =]
theorem mem_cliqueDecompEFLClique_inl {𝒟 : Finset (Finset W)} {w : W} {d : ↥𝒟} :
    Sum.inl d ∈ cliqueDecompEFLClique 𝒟 w ↔ w ∈ d.val := by
  classical
  simp only [cliqueDecompEFLClique, Finset.mem_union, Finset.mem_map, Finset.mem_attach,
    true_and, Subtype.exists, mem_cliqueDecompAtVertex, Finset.mem_image, Finset.mem_univ,
    reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro ⟨a, ⟨_, hwa⟩, ha⟩
    have ha' : a = d.val := congrArg Subtype.val (Sum.inl.inj ha)
    exact ha' ▸ hwa
  · intro hw
    exact ⟨d.val, ⟨d.property, hw⟩, rfl⟩

/-- Membership of a private vertex `Sum.inr ⟨u, r⟩` in `cliqueDecompEFLClique 𝒟 w`. -/
@[simp, grind =]
theorem mem_cliqueDecompEFLClique_inr {𝒟 : Finset (Finset W)} {w u : W}
    {r : Fin (Fintype.card W - (cliqueDecompAtVertex 𝒟 u).card)} :
    Sum.inr ⟨u, r⟩ ∈ cliqueDecompEFLClique 𝒟 w ↔ u = w := by
  classical
  simp only [cliqueDecompEFLClique, Finset.mem_union, Finset.mem_map, Finset.mem_attach,
    true_and, reduceCtorEq, exists_false, false_or, Finset.mem_image, Finset.mem_univ,
    Sum.inr.injEq, Sigma.mk.injEq]
  constructor
  · rintro ⟨r', hu, _⟩
    exact hu.symm
  · rintro rfl
    exact ⟨r, rfl, heq_of_eq rfl⟩

/-- The simple graph `G(H, 𝒟)` on `CliqueDecompEFLVertex 𝒟` obtained by taking the clique union
of `cliqueDecompEFLClique 𝒟 w` over `w : W`. -/
def cliqueDecompEFLGraph (𝒟 : Finset (Finset W)) : SimpleGraph (CliqueDecompEFLVertex 𝒟) where
  Adj x y := x ≠ y ∧ ∃ w : W, x ∈ cliqueDecompEFLClique 𝒟 w ∧ y ∈ cliqueDecompEFLClique 𝒟 w
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The `Fin n`-indexed family of defining cliques of `cliqueDecompEFLGraph 𝒟` induced by a
bijection `e : Fin n ≃ W`. -/
noncomputable def cliqueDecompEFLCliques {n : ℕ} (𝒟 : Finset (Finset W)) (e : Fin n ≃ W)
    (i : Fin n) : Finset (CliqueDecompEFLVertex 𝒟) :=
  cliqueDecompEFLClique 𝒟 (e i)

/-- Cardinality of `cliqueDecompEFLClique 𝒟 w` equals `Fintype.card W` whenever
`H.IsEdgeDisjointCliqueDecomp 𝒟`. -/
theorem IsEdgeDisjointCliqueDecomp.card_cliqueDecompEFLClique {H : SimpleGraph W}
    {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (w : W) :
    (cliqueDecompEFLClique 𝒟 w).card = Fintype.card W := by
  classical
  have hdisj : Disjoint
      ((cliqueDecompAtVertex 𝒟 w).attach.map
        ⟨fun d ↦ Sum.inl ⟨d.val, (mem_cliqueDecompAtVertex.mp d.property).1⟩, fun _ _ h ↦
          Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))⟩)
      (Finset.univ.image fun r : Fin (Fintype.card W - (cliqueDecompAtVertex 𝒟 w).card) ↦
        (Sum.inr ⟨w, r⟩ : CliqueDecompEFLVertex 𝒟)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx₂
    cases h
  have hinj_inr : Function.Injective
      (fun r : Fin (Fintype.card W - (cliqueDecompAtVertex 𝒟 w).card) ↦
        (Sum.inr ⟨w, r⟩ : CliqueDecompEFLVertex 𝒟)) := by
    intro r₁ r₂ h
    have hsig := Sum.inr.inj h
    exact eq_of_heq (Sigma.mk.inj hsig).2
  have hle_deg : #(cliqueDecompAtVertex 𝒟 w) ≤ H.degree w :=
    h𝒟.card_cliqueDecompAtVertex_le_degree w
  have hdeg_lt : H.degree w < Fintype.card W := H.degree_lt_card_verts w
  rw [cliqueDecompEFLClique, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_attach, Finset.card_image_of_injective _ hinj_inr, Finset.card_fin]
  omega

/-- For any clique-decomposition `(H, 𝒟)` on `W` and bijection `e : Fin n ≃ W`,
`cliqueDecompEFLCliques 𝒟 e` is a linear `n`-clique family for `cliqueDecompEFLGraph 𝒟`. -/
theorem IsEdgeDisjointCliqueDecomp.isLinearNCliqueFamily_cliqueDecompEFLGraph {n : ℕ}
    {H : SimpleGraph W} {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟)
    (e : Fin n ≃ W) :
    (cliqueDecompEFLGraph 𝒟).IsLinearNCliqueFamily (cliqueDecompEFLCliques 𝒟 e) := by
  have hcardW : Fintype.card W = n := by simpa using Fintype.card_congr e.symm
  refine ⟨?_, ?_, fun i ↦ (h𝒟.card_cliqueDecompEFLClique (e i)).trans hcardW, ?_⟩
  · rintro (d | ⟨w, r⟩)
    · have h2 : 1 < d.val.card := by have := h𝒟.two_le_card d.property; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < d.val.card)
      exact ⟨e.symm w, by simp [cliqueDecompEFLCliques, hw]⟩
    · exact ⟨e.symm w, by simp [cliqueDecompEFLCliques]⟩
  · intro x y
    change (x ≠ y ∧ ∃ w : W, x ∈ cliqueDecompEFLClique 𝒟 w ∧ y ∈ cliqueDecompEFLClique 𝒟 w) ↔
      x ≠ y ∧ ∃ i : Fin n,
        x ∈ cliqueDecompEFLCliques 𝒟 e i ∧ y ∈ cliqueDecompEFLCliques 𝒟 e i
    refine and_congr_right fun _ ↦
      ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa [cliqueDecompEFLCliques] using hw⟩,
        fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩⟩
  · intro i j hij x hx y hy
    rw [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe] at hx hy
    have hene : e i ≠ e j := e.injective.ne hij
    rcases x with d₁ | ⟨w₁, r₁⟩ <;> rcases y with d₂ | ⟨w₂, r₂⟩
    · simp only [cliqueDecompEFLCliques, mem_cliqueDecompEFLClique_inl] at hx hy
      by_contra hne
      have hdne : d₁.val ≠ d₂.val := fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
      have hle := h𝒟.card_inter_le_one d₁.property d₂.property hdne
      have hsub : ({e i, e j} : Finset W) ⊆ d₁.val ∩ d₂.val := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_inter.mpr ⟨hx.1, hy.1⟩
        · rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_inter.mpr ⟨hx.2, hy.2⟩
      have h2 : 2 ≤ #(d₁.val ∩ d₂.val) := (Finset.card_pair hene).symm ▸ Finset.card_le_card hsub
      omega
    · simp only [cliqueDecompEFLCliques, mem_cliqueDecompEFLClique_inr] at hy
      exact False.elim (hene (hy.1.symm.trans hy.2))
    · simp only [cliqueDecompEFLCliques, mem_cliqueDecompEFLClique_inr] at hx
      exact False.elim (hene (hx.1.symm.trans hx.2))
    · simp only [cliqueDecompEFLCliques, mem_cliqueDecompEFLClique_inr] at hx
      exact False.elim (hene (hx.1.symm.trans hx.2))

/-- The graph `cliqueDecompEFLGraph 𝒟` belongs to `IsEFLGraph (Fintype.card W)`. -/
theorem IsEdgeDisjointCliqueDecomp.isEFLGraph_cliqueDecompEFLGraph
    {H : SimpleGraph W} {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) :
    (cliqueDecompEFLGraph 𝒟).IsEFLGraph (Fintype.card W) :=
  (isEFLGraph_iff _ _).mpr ⟨cliqueDecompEFLCliques 𝒟 (Fintype.equivFin W).symm,
    h𝒟.isLinearNCliqueFamily_cliqueDecompEFLGraph (Fintype.equivFin W).symm⟩

/-- The shared vertices of `cliqueDecompEFLCliques 𝒟 e` are precisely `Set.range Sum.inl`. -/
theorem IsEdgeDisjointCliqueDecomp.sharedVertices_cliqueDecompEFLCliques {n : ℕ}
    {H : SimpleGraph W} {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟)
    (e : Fin n ≃ W) :
    sharedVertices (cliqueDecompEFLCliques 𝒟 e) = Set.range Sum.inl := by
  ext v
  rcases v with d | ⟨w, r⟩
  · constructor
    · intro _; exact ⟨d, rfl⟩
    · intro _
      rw [mem_sharedVertices]
      have h2 : 1 < d.val.card := by have := h𝒟.two_le_card d.property; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
      exact ⟨e.symm u, e.symm v, e.symm.injective.ne huv,
        by simpa [cliqueDecompEFLCliques] using hu, by simpa [cliqueDecompEFLCliques] using hv⟩
  · simp only [mem_sharedVertices, cliqueDecompEFLCliques, mem_cliqueDecompEFLClique_inr,
      Set.mem_range, reduceCtorEq, exists_false, iff_false, not_exists, not_and]
    rintro i j hij rfl heq
    exact hij (e.injective heq)

/-- Canonical graph isomorphism `cliqueDecompIntersectionGraph 𝒟 ≃g`
`(cliqueDecompEFLGraph 𝒟).induce (sharedVertices (cliqueDecompEFLCliques 𝒟 e))`. -/
noncomputable def IsEdgeDisjointCliqueDecomp.intersectionGraphIsoInduceShared {n : ℕ}
    {H : SimpleGraph W} {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟)
    (e : Fin n ≃ W) :
    cliqueDecompIntersectionGraph 𝒟 ≃g
      (cliqueDecompEFLGraph 𝒟).induce (sharedVertices (cliqueDecompEFLCliques 𝒟 e)) :=
  have hmem : ∀ x : ↥(sharedVertices (cliqueDecompEFLCliques 𝒟 e)),
      ∃ d : ↥𝒟, Sum.inl d = x.val := fun x ↦
    (h𝒟.sharedVertices_cliqueDecompEFLCliques e).subset x.property
  { toFun := fun d ↦ ⟨Sum.inl d, (h𝒟.sharedVertices_cliqueDecompEFLCliques e) ▸ ⟨d, rfl⟩⟩
    invFun := fun x ↦ (hmem x).choose
    left_inv := fun d ↦ Sum.inl.inj (hmem
      ⟨Sum.inl d, (h𝒟.sharedVertices_cliqueDecompEFLCliques e) ▸ ⟨d, rfl⟩⟩).choose_spec
    right_inv := fun x ↦
      Subtype.ext (hmem x).choose_spec
    map_rel_iff' := by
      intro d₁ d₂
      change ((cliqueDecompEFLGraph 𝒟).induce (sharedVertices (cliqueDecompEFLCliques 𝒟 e))).Adj
          ⟨Sum.inl d₁, _⟩ ⟨Sum.inl d₂, _⟩ ↔
        (cliqueDecompIntersectionGraph 𝒟).Adj d₁ d₂
      rw [comap_adj, Function.Embedding.coe_subtype, cliqueDecompIntersectionGraph_adj]
      change (Sum.inl d₁ ≠ Sum.inl d₂ ∧ ∃ w : W,
          Sum.inl d₁ ∈ cliqueDecompEFLClique 𝒟 w ∧ Sum.inl d₂ ∈ cliqueDecompEFLClique 𝒟 w) ↔
        d₁ ≠ d₂ ∧ ((d₁.val : Set W) ∩ (d₂.val : Set W)).Nonempty
      refine and_congr Sum.inl_injective.ne_iff ?_
      simp only [mem_cliqueDecompEFLClique_inl, Set.Nonempty, Set.mem_inter_iff, Finset.mem_coe] }

/-- Evaluation of `SimpleGraph.IsEdgeDisjointCliqueDecomp.intersectionGraphIsoInduceShared`. -/
@[simp]
theorem IsEdgeDisjointCliqueDecomp.intersectionGraphIsoInduceShared_apply {n : ℕ}
    {H : SimpleGraph W} {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟)
    (e : Fin n ≃ W) (d : ↥𝒟) :
    (h𝒟.intersectionGraphIsoInduceShared e d).val = Sum.inl d := by
  rfl

/-- Round-trip graph recovery on `W = Fin n`: `familyIntersectionGraph` of the backward
construction equals `H`. -/
theorem IsEdgeDisjointCliqueDecomp.familyIntersectionGraph_cliqueDecompEFLCliques {n : ℕ}
    {H : SimpleGraph (Fin n)} {𝒟 : Finset (Finset (Fin n))}
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) :
    familyIntersectionGraph (cliqueDecompEFLCliques 𝒟 (Equiv.refl (Fin n))) = H := by
  ext i j
  rw [familyIntersectionGraph_adj]
  constructor
  · rintro ⟨hij, x, hxi, hxj⟩
    rcases x with d | ⟨w, r⟩
    · simp only [cliqueDecompEFLCliques, Equiv.refl_apply, Finset.mem_coe,
        mem_cliqueDecompEFLClique_inl] at hxi hxj
      exact h𝒟.isClique d.property hxi hxj hij
    · simp only [cliqueDecompEFLCliques, Equiv.refl_apply, Finset.mem_coe,
        mem_cliqueDecompEFLClique_inr] at hxi hxj
      exact False.elim (hij (hxi.symm.trans hxj))
  · intro hij
    obtain ⟨d, hd, hid, hjd⟩ := h𝒟.2.2 hij
    refine ⟨hij.ne, Sum.inl ⟨d, hd⟩, ?_, ?_⟩ <;>
      simpa [cliqueDecompEFLCliques, mem_cliqueDecompEFLClique_inl]

/-- Round-trip decomposition recovery on `W = Fin n`: `sharedIncidenceDecomp` of the backward
construction equals `𝒟`. -/
theorem IsEdgeDisjointCliqueDecomp.sharedIncidenceDecomp_cliqueDecompEFLCliques {n : ℕ}
    {H : SimpleGraph (Fin n)} {𝒟 : Finset (Finset (Fin n))}
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) :
    sharedIncidenceDecomp (cliqueDecompEFLCliques 𝒟 (Equiv.refl (Fin n))) = 𝒟 := by
  ext d
  rw [mem_sharedIncidenceDecomp]
  constructor
  · rintro ⟨x, hxS, rfl⟩
    rw [h𝒟.sharedVertices_cliqueDecompEFLCliques] at hxS
    obtain ⟨d₀, rfl⟩ := hxS
    have heq : cliqueIndices (cliqueDecompEFLCliques 𝒟 (Equiv.refl (Fin n))) (Sum.inl d₀) =
        d₀.val := by
      ext i
      simp [cliqueDecompEFLCliques]
    rw [heq]
    exact d₀.property
  · intro hd
    let x : CliqueDecompEFLVertex 𝒟 := Sum.inl ⟨d, hd⟩
    refine ⟨x, (h𝒟.sharedVertices_cliqueDecompEFLCliques _).symm ▸ ⟨⟨d, hd⟩, rfl⟩, ?_⟩
    ext i
    simp [x, cliqueDecompEFLCliques]

/-- **Round-trip isomorphism `(G₀, Q₀) ≃ (G(H, 𝒟), Q)`**: starting from any linear `n`-clique
presentation `(G₀, Q₀)` with forward image `(H, 𝒟) = (familyIntersectionGraph Q₀,
sharedIncidenceDecomp Q₀)`, `G₀` is isomorphic to `cliqueDecompEFLGraph 𝒟` by a graph isomorphism
mapping each `Q₀ i` onto `cliqueDecompEFLCliques 𝒟 (Equiv.refl (Fin n)) i`. -/
theorem IsLinearNCliqueFamily.exists_iso_cliqueDecompEFLGraph {V₀ : Type*} {G₀ : SimpleGraph V₀}
    {n : ℕ} {Q₀ : Fin n → Finset V₀} (hQ₀ : G₀.IsLinearNCliqueFamily Q₀) :
    ∃ ψ : G₀ ≃g cliqueDecompEFLGraph (sharedIncidenceDecomp Q₀),
      ∀ i : Fin n, (Q₀ i).map ψ.toEquiv.toEmbedding =
        cliqueDecompEFLCliques (sharedIncidenceDecomp Q₀) (Equiv.refl (Fin n)) i := by
  classical
  have hfin : Finite V₀ := hQ₀.finite_vertices
  have : Fintype V₀ := Fintype.ofFinite V₀
  let 𝒟 := sharedIncidenceDecomp Q₀
  let H := familyIntersectionGraph Q₀
  let e : Fin n ≃ Fin n := Equiv.refl (Fin n)
  let Q₁ := cliqueDecompEFLCliques 𝒟 e
  have h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟 := hQ₀.isEdgeDisjointCliqueDecomp_sharedIncidenceDecomp
  have hQ₁ : (cliqueDecompEFLGraph 𝒟).IsLinearNCliqueFamily Q₁ :=
    h𝒟.isLinearNCliqueFamily_cliqueDecompEFLGraph e
  let φ_sh : G₀.induce (sharedVertices Q₀) ≃g
      (cliqueDecompEFLGraph 𝒟).induce (sharedVertices Q₁) :=
    (hQ₀.induceSharedVerticesIso).trans
      (h𝒟.intersectionGraphIsoInduceShared e)
  have hφ_sh_mem : ∀ (v : sharedVertices Q₀) (i : Fin n),
      (φ_sh v).val ∈ Q₁ i ↔ v.val ∈ Q₀ i := by
    intro v i
    have hval : (φ_sh v).val =
        Sum.inl (hQ₀.induceSharedVerticesIso v) :=
      h𝒟.intersectionGraphIsoInduceShared_apply e _
    rw [hval]
    simp [Q₁, cliqueDecompEFLCliques, e]
  let Si₀ : Fin n → Finset V₀ := fun i ↦ (Q₀ i).filter (· ∈ sharedVertices Q₀)
  let Ui₀ : Fin n → Finset V₀ := fun i ↦ (Q₀ i).filter (· ∈ unsharedVertices Q₀)
  let Si₁ : Fin n → Finset (CliqueDecompEFLVertex 𝒟) :=
    fun i ↦ (Q₁ i).filter (· ∈ sharedVertices Q₁)
  let Ui₁ : Fin n → Finset (CliqueDecompEFLVertex 𝒟) :=
    fun i ↦ (Q₁ i).filter (· ∈ unsharedVertices Q₁)
  have hcard_sh : ∀ i : Fin n, (Si₀ i).card = (Si₁ i).card := by
    intro i
    refine Finset.card_bij (fun v hv ↦ (φ_sh ⟨v, (Finset.mem_filter.mp hv).2⟩).val) ?_ ?_ ?_
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨(hφ_sh_mem ⟨v, hv'.2⟩ i).mpr hv'.1,
        (φ_sh ⟨v, hv'.2⟩).property⟩
    · intro u hu v hv heq
      have hu2 := (Finset.mem_filter.mp hu).2
      have hv2 := (Finset.mem_filter.mp hv).2
      exact congrArg Subtype.val (φ_sh.injective (Subtype.ext heq))
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      let v := φ_sh.symm ⟨x, hx'.2⟩
      refine ⟨v.val, Finset.mem_filter.mpr ⟨(hφ_sh_mem v i).mp ?_, v.property⟩, ?_⟩
      · simpa [v] using hx'.1
      · exact congrArg Subtype.val (φ_sh.apply_symm_apply ⟨x, hx'.2⟩)
  have hcard_unsh : ∀ i : Fin n, Fintype.card (Ui₀ i) = Fintype.card (Ui₁ i) := by
    intro i
    have hp₀ :=
      Finset.card_filter_add_card_filter_not (s := Q₀ i) (p := fun v ↦ v ∈ sharedVertices Q₀)
    have hp₁ :=
      Finset.card_filter_add_card_filter_not (s := Q₁ i) (p := fun x ↦ x ∈ sharedVertices Q₁)
    rw [hQ₀.card_eq i] at hp₀
    rw [hQ₁.card_eq i] at hp₁
    rw [Fintype.card_coe, Fintype.card_coe]
    change ((Q₀ i).filter (· ∈ unsharedVertices Q₀)).card =
      ((Q₁ i).filter (· ∈ unsharedVertices Q₁)).card
    simp only [unsharedVertices_def, Set.mem_compl_iff]
    have hs := hcard_sh i
    change (Si₀ i).card + _ = n at hp₀
    change (Si₁ i).card + _ = n at hp₁
    omega
  let β : ∀ i : Fin n, Ui₀ i ≃ Ui₁ i := fun i ↦ Fintype.equivOfCardEq (hcard_unsh i)
  let idx₀ : ∀ {v : V₀}, v ∈ unsharedVertices Q₀ → Fin n :=
    fun hv ↦ (hQ₀.existsUnique_mem_of_mem_unsharedVertices hv).exists.choose
  have idx₀_mem : ∀ {v : V₀} (hv : v ∈ unsharedVertices Q₀), v ∈ Ui₀ (idx₀ hv) := fun hv ↦
    Finset.mem_filter.mpr ⟨(hQ₀.existsUnique_mem_of_mem_unsharedVertices hv).exists.choose_spec, hv⟩
  have idx₀_eq : ∀ {v : V₀} (hv : v ∈ unsharedVertices Q₀) {i : Fin n}, v ∈ Q₀ i → idx₀ hv = i :=
    fun {v} hv {i} hi ↦ (hQ₀.existsUnique_mem_of_mem_unsharedVertices hv).unique
      (Finset.mem_filter.mp (idx₀_mem hv)).1 hi
  let idx₁ : ∀ {x : CliqueDecompEFLVertex 𝒟}, x ∈ unsharedVertices Q₁ → Fin n :=
    fun hx ↦ (hQ₁.existsUnique_mem_of_mem_unsharedVertices hx).exists.choose
  have idx₁_mem : ∀ {x : CliqueDecompEFLVertex 𝒟} (hx : x ∈ unsharedVertices Q₁),
      x ∈ Ui₁ (idx₁ hx) := fun hx ↦
    Finset.mem_filter.mpr ⟨(hQ₁.existsUnique_mem_of_mem_unsharedVertices hx).exists.choose_spec, hx⟩
  have idx₁_eq : ∀ {x : CliqueDecompEFLVertex 𝒟} (hx : x ∈ unsharedVertices Q₁) {i : Fin n},
      x ∈ Q₁ i → idx₁ hx = i := fun {x} hx {i} hi ↦
    (hQ₁.existsUnique_mem_of_mem_unsharedVertices hx).unique
      (Finset.mem_filter.mp (idx₁_mem hx)).1 hi
  let ψFun : V₀ → CliqueDecompEFLVertex 𝒟 := fun v ↦
    if hv : v ∈ sharedVertices Q₀ then (φ_sh ⟨v, hv⟩).val else (β (idx₀ hv) ⟨v, idx₀_mem hv⟩).val
  let ψInv : CliqueDecompEFLVertex 𝒟 → V₀ := fun x ↦
    if hx : x ∈ sharedVertices Q₁ then (φ_sh.symm ⟨x, hx⟩).val
    else ((β (idx₁ hx)).symm ⟨x, idx₁_mem hx⟩).val
  have hψFun_sh_eq : ∀ {v : V₀} (hv : v ∈ sharedVertices Q₀), ψFun v = (φ_sh ⟨v, hv⟩).val :=
    fun {v} hv ↦ by dsimp only [ψFun]; split_ifs; rfl
  have hψFun_unsh_eq : ∀ {v : V₀} (hv : v ∉ sharedVertices Q₀),
      ψFun v = (β (idx₀ hv) ⟨v, idx₀_mem hv⟩).val := fun {v} hv ↦ by
    dsimp only [ψFun]; split_ifs; rfl
  have hψFun_unsh : ∀ {v : V₀} (hv : v ∉ sharedVertices Q₀),
      ψFun v ∈ unsharedVertices Q₁ := fun {v} hv ↦ by
    rw [hψFun_unsh_eq hv]
    exact (Finset.mem_filter.mp (β (idx₀ hv) ⟨v, idx₀_mem hv⟩).property).2
  have hψFun_idx₁ : ∀ {v : V₀} (hv : v ∉ sharedVertices Q₀),
      idx₁ (hψFun_unsh hv) = idx₀ hv := fun {v} hv ↦ by
    apply idx₁_eq (hψFun_unsh hv)
    rw [hψFun_unsh_eq hv]
    exact (Finset.mem_filter.mp (β (idx₀ hv) ⟨v, idx₀_mem hv⟩).property).1
  have hψInv_sh_eq : ∀ {x : CliqueDecompEFLVertex 𝒟} (hx : x ∈ sharedVertices Q₁),
      ψInv x = (φ_sh.symm ⟨x, hx⟩).val := fun {x} hx ↦ by
    dsimp only [ψInv]; split_ifs; rfl
  have hψInv_unsh_eq : ∀ {x : CliqueDecompEFLVertex 𝒟} (hx : x ∉ sharedVertices Q₁),
      ψInv x = ((β (idx₁ hx)).symm ⟨x, idx₁_mem hx⟩).val := fun {x} hx ↦ by
    dsimp only [ψInv]; split_ifs; rfl
  have hψInv_unsh : ∀ {x : CliqueDecompEFLVertex 𝒟} (hx : x ∉ sharedVertices Q₁),
      ψInv x ∈ unsharedVertices Q₀ := fun {x} hx ↦ by
    rw [hψInv_unsh_eq hx]
    exact (Finset.mem_filter.mp ((β (idx₁ hx)).symm ⟨x, idx₁_mem hx⟩).property).2
  have hψInv_idx₀ : ∀ {x : CliqueDecompEFLVertex 𝒟} (hx : x ∉ sharedVertices Q₁),
      idx₀ (hψInv_unsh hx) = idx₁ hx := fun {x} hx ↦ by
    apply idx₀_eq (hψInv_unsh hx)
    rw [hψInv_unsh_eq hx]
    exact (Finset.mem_filter.mp ((β (idx₁ hx)).symm ⟨x, idx₁_mem hx⟩).property).1
  have h_symm_val : ∀ {i j : Fin n} (hij : i = j) (x : Ui₁ i) (y : Ui₁ j),
      x.val = y.val → ((β i).symm x).val = ((β j).symm y).val := by
    rintro i _ rfl x y hxy
    exact congrArg (fun u ↦ ((β i).symm u).val) (Subtype.ext hxy)
  have h_apply_val : ∀ {i j : Fin n} (hij : i = j) (x : Ui₀ i) (y : Ui₀ j),
      x.val = y.val → (β i x).val = (β j y).val := by
    rintro i _ rfl x y hxy
    exact congrArg (fun u ↦ (β i u).val) (Subtype.ext hxy)
  have hleft : Function.LeftInverse ψInv ψFun := by
    intro v
    by_cases hv : v ∈ sharedVertices Q₀
    · have h1 := hψFun_sh_eq hv
      have hsh : ψFun v ∈ sharedVertices Q₁ := h1 ▸ (φ_sh ⟨v, hv⟩).property
      rw [hψInv_sh_eq hsh]
      have hs : (⟨ψFun v, hsh⟩ : sharedVertices Q₁) = φ_sh ⟨v, hv⟩ := Subtype.ext h1
      rw [hs]
      exact congrArg Subtype.val (φ_sh.symm_apply_apply ⟨v, hv⟩)
    · have h1 := hψFun_unsh_eq hv
      have hun := hψFun_unsh hv
      have hidx := hψFun_idx₁ hv
      rw [hψInv_unsh_eq hun]
      have heq := h_symm_val hidx ⟨_, idx₁_mem hun⟩ (β (idx₀ hv) ⟨v, idx₀_mem hv⟩) h1
      exact heq.trans (congrArg Subtype.val ((β (idx₀ hv)).symm_apply_apply ⟨v, idx₀_mem hv⟩))
  have hright : Function.RightInverse ψInv ψFun := by
    intro x
    by_cases hx : x ∈ sharedVertices Q₁
    · have h1 := hψInv_sh_eq hx
      have hsh : ψInv x ∈ sharedVertices Q₀ := h1 ▸ (φ_sh.symm ⟨x, hx⟩).property
      rw [hψFun_sh_eq hsh]
      have hs : (⟨ψInv x, hsh⟩ : sharedVertices Q₀) = φ_sh.symm ⟨x, hx⟩ := Subtype.ext h1
      rw [hs]
      exact congrArg Subtype.val (φ_sh.apply_symm_apply ⟨x, hx⟩)
    · have h1 := hψInv_unsh_eq hx
      have hun := hψInv_unsh hx
      have hidx := hψInv_idx₀ hx
      rw [hψFun_unsh_eq hun]
      have heq := h_apply_val hidx ⟨_, idx₀_mem hun⟩ ((β (idx₁ hx)).symm ⟨x, idx₁_mem hx⟩) h1
      exact heq.trans (congrArg Subtype.val ((β (idx₁ hx)).apply_symm_apply ⟨x, idx₁_mem hx⟩))
  let eqv : V₀ ≃ CliqueDecompEFLVertex 𝒟 := ⟨ψFun, ψInv, hleft, hright⟩
  have hmem_iff : ∀ (i : Fin n) (v : V₀), ψFun v ∈ Q₁ i ↔ v ∈ Q₀ i := by
    intro i v
    by_cases hv : v ∈ sharedVertices Q₀
    · rw [hψFun_sh_eq hv]
      exact hφ_sh_mem ⟨v, hv⟩ i
    · have hvU : v ∈ unsharedVertices Q₀ := hv
      rw [hψFun_unsh_eq hv]
      have hmem₁ := Finset.mem_filter.mp (β (idx₀ hvU) ⟨v, idx₀_mem hvU⟩).property
      constructor
      · intro hq1
        have heq_i : idx₀ hvU = i := (idx₁_eq hmem₁.2 hmem₁.1).symm.trans (idx₁_eq hmem₁.2 hq1)
        rw [← heq_i]
        exact (Finset.mem_filter.mp (idx₀_mem hvU)).1
      · intro hq0
        have heq_i : idx₀ hvU = i := idx₀_eq hvU hq0
        rw [← heq_i]
        exact hmem₁.1
  let iso : G₀ ≃g cliqueDecompEFLGraph 𝒟 :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro u v
        rw [hQ₁.adj_iff, hQ₀.adj_iff]
        refine and_congr eqv.injective.ne_iff (exists_congr fun i ↦ ?_)
        change ψFun u ∈ Q₁ i ∧ ψFun v ∈ Q₁ i ↔ u ∈ Q₀ i ∧ v ∈ Q₀ i
        rw [hmem_iff i u, hmem_iff i v] }
  refine ⟨iso, fun i ↦ ?_⟩
  ext x
  rw [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hmem_iff i v).mpr hv
  · intro hx
    refine ⟨ψInv x, (hmem_iff i (ψInv x)).mp ?_, hright x⟩
    change eqv (eqv.symm x) ∈ Q₁ i
    rw [eqv.apply_symm_apply x]
    exact hx

end BackwardConstruction

/-! ### 4. Araujo-Pardo–Vázquez-Ávila Reformulation -/

section AraujoPardoVazquezAvila

/-- For every fixed `n ≥ 1`, `ErdosFaberLovaszFor n` is equivalent to `n`-colorability of all
clique-decompositions `(H, 𝒟)` on `Fin n`. -/
theorem erdosFaberLovaszFor_iff_forall_cliqueDecomp {n : ℕ} (hn : 1 ≤ n) :
    ErdosFaberLovaszFor n ↔
      ∀ (H : SimpleGraph (Fin n)) (𝒟 : Finset (Finset (Fin n))),
        H.IsEdgeDisjointCliqueDecomp 𝒟 → (cliqueDecompIntersectionGraph 𝒟).Colorable n := by
  classical
  constructor
  · intro hEFL H 𝒟 h𝒟
    have hEFL_G : (cliqueDecompEFLGraph 𝒟).IsEFLGraph n :=
      (isEFLGraph_iff _ _).mpr ⟨cliqueDecompEFLCliques 𝒟 (Equiv.refl (Fin n)),
        h𝒟.isLinearNCliqueFamily_cliqueDecompEFLGraph (Equiv.refl (Fin n))⟩
    have hχ : (cliqueDecompEFLGraph 𝒟).chromaticNumber = n :=
      (erdosFaberLovaszFor_iff_universe n).mp hEFL (cliqueDecompEFLGraph 𝒟) hEFL_G
    have hcol_sh : ((cliqueDecompEFLGraph 𝒟).induce
        (sharedVertices (cliqueDecompEFLCliques 𝒟 (Equiv.refl (Fin n))))).Colorable n := by
      have hG : (cliqueDecompEFLGraph 𝒟).Colorable n :=
        chromaticNumber_le_iff_colorable.mp hχ.le
      exact hG.of_hom (Embedding.induce _).toHom
    exact hcol_sh.of_hom (h𝒟.intersectionGraphIsoInduceShared (Equiv.refl (Fin n))).toHom
  · intro hAll
    rw [erdosFaberLovaszFor_def]
    intro V G hG
    obtain ⟨Q, hQ⟩ := (isEFLGraph_iff G n).mp hG
    exact (hQ.chromaticNumber_eq_iff_colorable_sharedIncidenceDecomp hn).mpr
      (hAll (familyIntersectionGraph Q) (sharedIncidenceDecomp Q)
        hQ.isEdgeDisjointCliqueDecomp_sharedIncidenceDecomp)

/-- For every fixed `n ≥ 1`, `ErdosFaberLovaszFor n` is equivalent to `n`-colorability of all
clique-decompositions `(⊤, 𝒟)` of the complete graph `K_n`. -/
theorem erdosFaberLovaszFor_iff_forall_top_cliqueDecomp {n : ℕ} (hn : 1 ≤ n) :
    ErdosFaberLovaszFor n ↔
      ∀ (𝒟 : Finset (Finset (Fin n))),
        (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointCliqueDecomp 𝒟 →
          (cliqueDecompIntersectionGraph 𝒟).Colorable n := by
  rw [erdosFaberLovaszFor_iff_forall_cliqueDecomp hn]
  refine ⟨fun h 𝒟 h𝒟 ↦ h ⊤ 𝒟 h𝒟, fun h H 𝒟 h𝒟 ↦ ?_⟩
  classical
  exact IsEdgeDisjointCliqueDecomp.colorable_of_colorable_union_compl 𝒟 H
    (h _ h𝒟.union_compl_singleEdgeCliqueDecomp)

/-- **Araujo-Pardo–Vázquez-Ávila Reformulation**: the Erdős–Faber–Lovász conjecture holds iff for
every `n ≥ 1`, every clique-decomposition `(⊤, 𝒟)` of `K_n` is `n`-colorable. -/
theorem erdosFaberLovaszConjecture_iff_forall_top_cliqueDecomp :
    ErdosFaberLovaszConjecture ↔
      ∀ n : ℕ, 1 ≤ n → ∀ (𝒟 : Finset (Finset (Fin n))),
        (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointCliqueDecomp 𝒟 →
          (cliqueDecompIntersectionGraph 𝒟).Colorable n := by
  rw [erdosFaberLovaszConjecture_def]
  exact forall₂_congr fun n hn ↦ erdosFaberLovaszFor_iff_forall_top_cliqueDecomp hn

end AraujoPardoVazquezAvila

end SimpleGraph
