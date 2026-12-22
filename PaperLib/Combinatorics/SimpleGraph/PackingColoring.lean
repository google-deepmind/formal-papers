module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# `S`-Packing Colorings and the Packing Chromatic Number

This module develops the theory of $S$-packing colorings (`SimpleGraph.IsPackingColoring`,
`SimpleGraph.IsPackingColorable`) and the packing chromatic number $\chi_\rho(G)$
(`SimpleGraph.packingChromaticNumber`) on simple graphs `SimpleGraph V` over arbitrary vertex types
`V : Type*`, built directly on extended graph distances `SimpleGraph.edist` and $k$-independent sets
`SimpleGraph.IsDistIndepSet` (`PaperLib.Combinatorics.SimpleGraph.DistancePower`):

1. **`S`-packing colorings and `S`-packing colorability**:
   for a list of distance bounds $S = [a_0, \dots, a_{k-1}]$, a vertex coloring
   $c : V \to \mathrm{Fin}\;k$ is an $S$-packing coloring if each color class $c^{-1}(i)$ is
   $a_i$-distance independent (`G.IsDistIndepSet S[i] (c ⁻¹' {i})`), equivalently every pair of
   distinct vertices $u \ne v$ with $c(u) = c(v)$ satisfies $\mathrm{edist}_G(u, v) > S[c(u)]$.
2. **Functoriality, monotonicity, and partition equivalence**:
   spanning-subgraph antitonicity, sequence monotonicity and prefix extension, bijective recoloring
   and graph-isomorphism invariance (`SimpleGraph.Iso.isPackingColorable_iff`), equivalence with
   partitions into $S[i]$-distance independent subsets, and specialization to proper $k$-colorings
   when $S = [1, \dots, 1]$.
3. **Packing chromatic number $\chi_\rho(G)$**:
   defined in $\mathbb{N}_\infty$ as the infimum of $n \in \mathbb{N}$ for which $G$ is
   $[1, 2, \dots, n]$-packing colorable, together with order characterizations, isomorphism
   invariance, subgraph monotonicity, extremal values on empty and edgeless graphs, and the upper
   bound $\chi_\rho(G) \le |V|$ on finite graphs.
4. **Concrete non-vacuity and sharpness witnesses**:
   exact evaluations on path graphs `SimpleGraph.pathGraph 3` ($\chi_\rho(P_3) = 2$) and
   `SimpleGraph.pathGraph 4` ($\chi_\rho(P_4) = 3$, $[1, 2, 2]$-packing colorable, not
   $[1, 2]$-packing colorable).

## Main declarations

* **Definitions and characterizations**: `SimpleGraph.IsPackingColoring`,
  `SimpleGraph.isPackingColoring_def`, `SimpleGraph.isPackingColoring_iff`,
  `SimpleGraph.isPackingColoring_iff_edist`, `SimpleGraph.isPackingColoring_iff_dist`,
  `SimpleGraph.IsPackingColorable`, `SimpleGraph.isPackingColorable_def`,
  `SimpleGraph.isPackingColorable_iff`, `SimpleGraph.isPackingColorable_iff_exists_partition`.
* **Functoriality and monotonicity**: `SimpleGraph.IsPackingColoring.anti_graph`,
  `SimpleGraph.IsPackingColorable.anti_graph`, `SimpleGraph.IsPackingColoring.mono_seq`,
  `SimpleGraph.IsPackingColorable.mono_seq`, `SimpleGraph.IsPackingColorable.of_prefix`,
  `SimpleGraph.IsPackingColorable.append_right`, `SimpleGraph.IsPackingColoring.congr`,
  `SimpleGraph.Iso.isPackingColorable_iff`, `SimpleGraph.isPackingColorable_of_isEmpty`,
  `SimpleGraph.isPackingColorable_bot`, `SimpleGraph.isPackingColorable_replicate_one_iff`.
* **Packing chromatic number**: `SimpleGraph.packingChromaticNumber`,
  `SimpleGraph.packingChromaticNumber_def`, `SimpleGraph.packingChromaticNumber_le_iff`,
  `SimpleGraph.le_packingChromaticNumber_iff`, `SimpleGraph.packingChromaticNumber_congr`,
  `SimpleGraph.packingChromaticNumber_anti_graph`, `SimpleGraph.packingChromaticNumber_of_isEmpty`,
  `SimpleGraph.packingChromaticNumber_bot`, `SimpleGraph.packingChromaticNumber_le_card`.
* **Concrete witnesses**: `SimpleGraph.isPackingColorable_pathGraph_three_one_two`,
  `SimpleGraph.packingChromaticNumber_pathGraph_three`,
  `SimpleGraph.not_isPackingColorable_pathGraph_four_one_two`,
  `SimpleGraph.isPackingColorable_pathGraph_four_one_two_two`,
  `SimpleGraph.packingChromaticNumber_pathGraph_four`.

## References

* Maidoun Mortada, Olivier Togni, *Further Results and Questions on $S$-Packing Coloring of
  Subcubic Graphs*, arXiv:2407.07424 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. `S`-Packing Colorings and `S`-Packing Colorability -/

section Defs

variable {V W : Type*}

/-- For a list of distance thresholds `S : List ℕ`, a coloring `c : V → Fin S.length` of a simple
graph `G` is an *`S`-packing coloring* if for every color index `i : Fin S.length`, the color class
`c ⁻¹' {i}` is `S[i]`-distance independent in `G`. -/
def IsPackingColoring (G : SimpleGraph V) (S : List ℕ) (c : V → Fin S.length) : Prop :=
  ∀ i : Fin S.length, G.IsDistIndepSet S[i] (c ⁻¹' {i})

/-- Definitional unfolding of `SimpleGraph.IsPackingColoring`. -/
theorem isPackingColoring_def (G : SimpleGraph V) (S : List ℕ) (c : V → Fin S.length) :
    G.IsPackingColoring S c = ∀ i : Fin S.length, G.IsDistIndepSet S[i] (c ⁻¹' {i}) := rfl

/-- Color-class characterization of `SimpleGraph.IsPackingColoring`. -/
theorem isPackingColoring_iff {G : SimpleGraph V} {S : List ℕ} {c : V → Fin S.length} :
    G.IsPackingColoring S c ↔ ∀ i : Fin S.length, G.IsDistIndepSet S[i] (c ⁻¹' {i}) := Iff.rfl

/-- Extended-distance characterization of `SimpleGraph.IsPackingColoring`: distinct vertices
assigned the same color `c u = c v` lie at extended graph distance strictly greater than
`S[c u]`. -/
theorem isPackingColoring_iff_edist {G : SimpleGraph V} {S : List ℕ} {c : V → Fin S.length} :
    G.IsPackingColoring S c ↔
      ∀ ⦃u v : V⦄, u ≠ v → c u = c v → (S[c u] : ℕ∞) < G.edist u v := by
  refine ⟨fun h u v huv hcol ↦ ?_, fun h i ↦ isDistIndepSet_iff.mpr fun u hu v hv huv ↦ ?_⟩
  · exact isDistIndepSet_iff.mp (h (c u)) rfl hcol.symm huv
  · have hcu : c u = i := hu
    rw [← hcu]
    exact h huv (hcu.trans hv.symm)

/-- Natural-number distance characterization of `SimpleGraph.IsPackingColoring` on connected
graphs: distinct monochromatic vertices `u ≠ v` satisfy `S[c u] + 1 ≤ G.dist u v`. -/
theorem isPackingColoring_iff_dist {G : SimpleGraph V} (hconn : G.Connected) {S : List ℕ}
    {c : V → Fin S.length} :
    G.IsPackingColoring S c ↔
      ∀ ⦃u v : V⦄, u ≠ v → c u = c v → S[c u] + 1 ≤ G.dist u v := by
  rw [isPackingColoring_iff_edist]
  have hedist : ∀ u v : V, G.edist u v = G.dist u v := fun u v ↦ by
    obtain ⟨p⟩ := hconn u v
    have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) p.edist_le
    change G.edist u v = ↑(G.edist u v).toNat
    exact (ENat.natCast_toNat hne).symm
  refine ⟨fun h u v huv hcol ↦ ?_, fun h u v huv hcol ↦ ?_⟩
  · have hlt := h huv hcol
    rw [hedist] at hlt
    exact Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
  · rw [hedist]
    exact Nat.cast_lt.mpr (Nat.lt_of_succ_le (h huv hcol))

/-- A simple graph `G` is *`S`-packing colorable* if it admits an `S`-packing coloring
`c : V → Fin S.length`. -/
def IsPackingColorable (G : SimpleGraph V) (S : List ℕ) : Prop :=
  ∃ c : V → Fin S.length, G.IsPackingColoring S c

/-- Definitional unfolding of `SimpleGraph.IsPackingColorable`. -/
theorem isPackingColorable_def (G : SimpleGraph V) (S : List ℕ) :
    G.IsPackingColorable S = ∃ c : V → Fin S.length, G.IsPackingColoring S c := rfl

/-- Existential characterization of `SimpleGraph.IsPackingColorable`. -/
theorem isPackingColorable_iff {G : SimpleGraph V} {S : List ℕ} :
    G.IsPackingColorable S ↔ ∃ c : V → Fin S.length, G.IsPackingColoring S c := Iff.rfl

/-- Partition characterization of `SimpleGraph.IsPackingColorable`: `G` is `S`-packing colorable if
and only if `V` can be covered by pairwise disjoint subsets `P i` (`i : Fin S.length`) such that
each `P i` is `S[i]`-distance independent in `G`. -/
theorem isPackingColorable_iff_exists_partition {G : SimpleGraph V} {S : List ℕ} :
    G.IsPackingColorable S ↔
      ∃ P : Fin S.length → Set V,
        (∀ v : V, ∃ i, v ∈ P i) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (∀ i : Fin S.length, G.IsDistIndepSet S[i] (P i)) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ c ⁻¹' {i}, fun v ↦ ⟨c v, rfl⟩, ?_, hc⟩, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    exact hij (hvi.symm.trans hvj)
  · rintro ⟨P, hcov, hdisj, hind⟩
    classical
    let c : V → Fin S.length := fun v ↦ (hcov v).choose
    have hc_mem : ∀ v : V, v ∈ P (c v) := fun v ↦ (hcov v).choose_spec
    refine ⟨c, fun i ↦ (hind i).subset fun v (hv : c v = i) ↦ hv ▸ hc_mem v⟩

end Defs

/-! ### 2. Functoriality, Monotonicity, and Proper Coloring Specialization -/

section Functoriality

variable {V W : Type*}

/-- Spanning-subgraph antitonicity for `SimpleGraph.IsPackingColoring`: if `G ≤ H`, every
`S`-packing coloring of `H` is also an `S`-packing coloring of `G`. -/
theorem IsPackingColoring.anti_graph {G H : SimpleGraph V} (hGH : G ≤ H) {S : List ℕ}
    {c : V → Fin S.length} (hc : H.IsPackingColoring S c) : G.IsPackingColoring S c :=
  fun i ↦ (hc i).anti_graph hGH

/-- Spanning-subgraph antitonicity for `SimpleGraph.IsPackingColorable`. -/
theorem IsPackingColorable.anti_graph {G H : SimpleGraph V} (hGH : G ≤ H) {S : List ℕ}
    (hH : H.IsPackingColorable S) : G.IsPackingColorable S :=
  let ⟨c, hc⟩ := hH
  ⟨c, hc.anti_graph hGH⟩

/-- Monotonicity of `SimpleGraph.IsPackingColoring` in the distance-threshold sequence: lowering
entrywise thresholds preserves `S`-packing colorings. -/
theorem IsPackingColoring.mono_seq {G : SimpleGraph V} {S₁ S₂ : List ℕ}
    (hlen : S₁.length = S₂.length) (hle : ∀ (i : ℕ) (hi : i < S₁.length), S₁[i] ≤ S₂[i])
    {c : V → Fin S₂.length} (hc : G.IsPackingColoring S₂ c) :
    G.IsPackingColoring S₁ (fun v ↦ (c v).cast hlen.symm) := by
  intro i
  have hsub : (fun v ↦ (c v).cast hlen.symm) ⁻¹' {i} = c ⁻¹' {i.cast hlen} := by
    ext v; simp [Fin.ext_iff]
  rw [hsub]
  exact (hc (i.cast hlen)).anti (hle i.val i.isLt)

/-- Monotonicity of `SimpleGraph.IsPackingColorable` in the distance-threshold sequence. -/
theorem IsPackingColorable.mono_seq {G : SimpleGraph V} {S₁ S₂ : List ℕ}
    (hlen : S₁.length = S₂.length) (hle : ∀ (i : ℕ) (hi : i < S₁.length), S₁[i] ≤ S₂[i])
    (h : G.IsPackingColorable S₂) : G.IsPackingColorable S₁ :=
  let ⟨c, hc⟩ := h
  ⟨fun v ↦ (c v).cast hlen.symm, hc.mono_seq hlen hle⟩

/-- Appending additional colors to the right preserves `SimpleGraph.IsPackingColorable`. -/
theorem IsPackingColorable.append_right {G : SimpleGraph V} {S₁ : List ℕ} (S₂ : List ℕ)
    (h : G.IsPackingColorable S₁) : G.IsPackingColorable (S₁ ++ S₂) := by
  obtain ⟨c, hc⟩ := h
  let f : V → Fin (S₁ ++ S₂).length := fun v ↦
    ((c v).castAdd S₂.length).cast List.length_append.symm
  refine ⟨f, fun i ↦ ?_⟩
  by_cases hi : i.val < S₁.length
  · have hsub : f ⁻¹' {i} = c ⁻¹' {⟨i.val, hi⟩} := by
      ext v; simp [f, Fin.ext_iff]
    rw [hsub]
    have hget : (S₁ ++ S₂)[i.val] = S₁[i.val] := List.getElem_append_left hi
    simpa [hget] using hc ⟨i.val, hi⟩
  · have hemp : f ⁻¹' {i} = ∅ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hEq
      have hval : (c v).val = i.val := congrArg Fin.val hEq
      exact hi (hval ▸ (c v).isLt)
    rw [hemp]
    exact isDistIndepSet_empty G (S₁ ++ S₂)[i]

/-- Prefix monotonicity: if `S₁ <+: S₂` and `G` is `S₁`-packing colorable, then `G` is
`S₂`-packing colorable. -/
theorem IsPackingColorable.of_prefix {G : SimpleGraph V} {S₁ S₂ : List ℕ} (hpre : S₁ <+: S₂)
    (h : G.IsPackingColorable S₁) : G.IsPackingColorable S₂ := by
  obtain ⟨T, rfl⟩ := hpre
  exact h.append_right T

/-- Transport of an `S`-packing coloring along a graph isomorphism `e : G ≃g H`. -/
theorem IsPackingColoring.congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : List ℕ} {c : V → Fin S.length} (hc : G.IsPackingColoring S c) :
    H.IsPackingColoring S (fun w ↦ c (e.symm w)) := by
  rw [isPackingColoring_iff_edist] at hc ⊢
  intro u w huw hcol
  have huv : e.symm u ≠ e.symm w := fun h ↦ huw (e.symm.injective h)
  have hedist : G.edist (e.symm u) (e.symm w) = H.edist u w := by
    simp
  rw [← hedist]
  exact hc huv hcol

/-- Graph isomorphisms preserve `SimpleGraph.IsPackingColorable`. -/
theorem Iso.isPackingColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : List ℕ) : G.IsPackingColorable S ↔ H.IsPackingColorable S :=
  ⟨fun ⟨_, hc⟩ ↦ ⟨_, hc.congr e⟩, fun ⟨_, hc⟩ ↦ ⟨_, hc.congr e.symm⟩⟩

/-- Every simple graph on an empty vertex type is `S`-packing colorable for every `S`. -/
@[simp]
theorem isPackingColorable_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (S : List ℕ) :
    G.IsPackingColorable S :=
  ⟨isEmptyElim, fun i ↦ by
    have hemp : (isEmptyElim : V → Fin S.length) ⁻¹' {i} = ∅ := Set.eq_empty_of_isEmpty _
    rw [hemp]
    exact isDistIndepSet_empty G S[i]⟩

/-- For any nonempty sequence `S`, the edgeless graph `⊥` is `S`-packing colorable. -/
theorem isPackingColorable_bot {S : List ℕ} (hS : S ≠ []) :
    (⊥ : SimpleGraph V).IsPackingColorable S := by
  have hpos : 0 < S.length := List.length_pos_of_ne_nil hS
  exact ⟨fun _ ↦ ⟨0, hpos⟩, fun i ↦ isDistIndepSet_bot S[i] _⟩

/-- An `[1, ..., 1]`-packing coloring of length `k` is equivalent to a proper vertex coloring with
`Fin k` colors. -/
theorem isPackingColoring_replicate_one_iff {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin (List.replicate k 1).length} :
    G.IsPackingColoring (List.replicate k 1) c ↔
      ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [isPackingColoring_iff_edist]
  refine ⟨fun h u v hadj hcol ↦ ?_, fun h u v huv hcol ↦ ?_⟩
  · have hlt : (((List.replicate k 1)[(c u).val] : ℕ) : ℕ∞) < G.edist u v := h hadj.ne hcol
    rw [List.getElem_replicate, Nat.cast_one, edist_eq_one_iff_adj.mpr hadj] at hlt
    exact lt_irrefl 1 hlt
  · change (((List.replicate k 1)[(c u).val] : ℕ) : ℕ∞) < G.edist u v
    rw [List.getElem_replicate, Nat.cast_one]
    by_contra! hle
    rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
    · exact h hadj hcol
    · exact huv rfl

/-- `G` is `[1, ..., 1]`-packing colorable (with `k` ones) if and only if `G` is properly
`k`-colorable. -/
@[simp]
theorem isPackingColorable_replicate_one_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsPackingColorable (List.replicate k 1) ↔ G.Colorable k := by
  have hlen : (List.replicate k 1).length = k := List.length_replicate
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Coloring.mk (fun v ↦ (c v).cast hlen) fun hadj ↦ ?_⟩,
    fun ⟨C⟩ ↦ ⟨fun v ↦ (C v).cast hlen.symm, ?_⟩⟩
  · have hne : c _ ≠ c _ := SimpleGraph.isPackingColoring_replicate_one_iff.mp hc hadj
    exact fun hEq ↦ hne (Fin.cast_injective hlen hEq)
  · rw [SimpleGraph.isPackingColoring_replicate_one_iff]
    intro u v hadj hcol
    exact C.valid hadj (congrArg (Fin.cast hlen) hcol)

end Functoriality

/-! ### 3. The Packing Chromatic Number -/

section PackingChromaticNumber

variable {V W : Type*}

/-- The *packing chromatic number* $\chi_\rho(G) \in \mathbb{N}_\infty$ of a simple graph `G`,
defined as the infimum of $n \in \mathbb{N}$ such that `G` is `[1, 2, ..., n]`-packing
colorable. -/
noncomputable def packingChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ G.IsPackingColorable (List.range' 1 n)}

/-- Definitional unfolding of `SimpleGraph.packingChromaticNumber`. -/
theorem packingChromaticNumber_def (G : SimpleGraph V) :
    G.packingChromaticNumber =
      sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ G.IsPackingColorable (List.range' 1 n)} := rfl

/-- Upper-bound characterization of `SimpleGraph.packingChromaticNumber`:
`G.packingChromaticNumber ≤ n` if and only if `G` is `[1, 2, ..., n]`-packing colorable. -/
theorem packingChromaticNumber_le_iff {G : SimpleGraph V} {n : ℕ} :
    G.packingChromaticNumber ≤ n ↔ G.IsPackingColorable (List.range' 1 n) := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨n, rfl, h⟩⟩
  by_contra hnot
  have hge : ((n + 1 : ℕ) : ℕ∞) ≤ G.packingChromaticNumber := by
    rw [packingChromaticNumber_def]
    refine le_sInf ?_
    rintro k ⟨m, rfl, hm⟩
    have hnm : n + 1 ≤ m := by
      by_contra! hmn
      have hpre : List.range' 1 m <+: List.range' 1 n := by
        refine ⟨List.range' (1 + m) (n - m), ?_⟩
        have hadd : m + (n - m) = n := by omega
        conv_rhs => rw [← hadd]
        rw [← List.range'_append (s := 1) (m := m) (n := n - m) (step := 1)]
        simp
      exact hnot (hm.of_prefix hpre)
    exact Nat.cast_le.mpr hnm
  exact (Nat.cast_lt.mpr (Nat.lt_succ_self n)).not_ge (hge.trans h)

/-- Lower-bound characterization of `SimpleGraph.packingChromaticNumber`:
`n ≤ G.packingChromaticNumber` if and only if for every `m < n`, `G` is not
`[1, 2, ..., m]`-packing colorable. -/
theorem le_packingChromaticNumber_iff {G : SimpleGraph V} {n : ℕ} :
    (n : ℕ∞) ≤ G.packingChromaticNumber ↔
      ∀ m < n, ¬ G.IsPackingColorable (List.range' 1 m) := by
  refine ⟨fun h m hm hcol ↦ ?_, fun h ↦ ?_⟩
  · have hle : G.packingChromaticNumber ≤ m := packingChromaticNumber_le_iff.mpr hcol
    exact (Nat.cast_lt.mpr hm).not_ge (h.trans hle)
  · rw [packingChromaticNumber_def]
    refine le_sInf ?_
    rintro k ⟨m, rfl, hm⟩
    by_contra! hlt
    exact h m (Nat.cast_lt.mp hlt) hm

/-- Graph isomorphisms preserve `SimpleGraph.packingChromaticNumber`. -/
theorem packingChromaticNumber_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.packingChromaticNumber = H.packingChromaticNumber := by
  rw [packingChromaticNumber_def, packingChromaticNumber_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦ e.isPackingColorable_iff (List.range' 1 n)

/-- Spanning-subgraph monotonicity of `SimpleGraph.packingChromaticNumber`: `G ≤ H` implies
`G.packingChromaticNumber ≤ H.packingChromaticNumber`. -/
theorem packingChromaticNumber_anti_graph {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.packingChromaticNumber ≤ H.packingChromaticNumber := by
  rw [packingChromaticNumber_def, packingChromaticNumber_def]
  refine sInf_le_sInf ?_
  rintro k ⟨n, rfl, hn⟩
  exact ⟨n, rfl, hn.anti_graph hGH⟩

/-- On an empty vertex type, `G.packingChromaticNumber = 0`. -/
@[simp]
theorem packingChromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.packingChromaticNumber = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact sInf_le ⟨0, rfl, isPackingColorable_of_isEmpty G _⟩

/-- On a nonempty vertex type, the edgeless graph `⊥` has `packingChromaticNumber = 1`. -/
@[simp]
theorem packingChromaticNumber_bot [Nonempty V] :
    (⊥ : SimpleGraph V).packingChromaticNumber = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_one, packingChromaticNumber_le_iff]
    exact isPackingColorable_bot (by simp)
  · rw [← Nat.cast_one, le_packingChromaticNumber_iff]
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    rintro ⟨c, _⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    exact Fin.elim0 (c v)

/-- On a finite vertex type, `G.packingChromaticNumber ≤ Fintype.card V`. -/
theorem packingChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.packingChromaticNumber ≤ Fintype.card V := by
  rw [packingChromaticNumber_le_iff]
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hlen : (List.range' 1 (Fintype.card V)).length = Fintype.card V := List.length_range'
  refine ⟨fun v ↦ (e v).cast hlen.symm, fun i ↦ ?_⟩
  refine isDistIndepSet_iff.mpr fun u hu v hv huv ↦ False.elim (huv ?_)
  have hu' : (e u).cast hlen.symm = i := hu
  have hv' : (e v).cast hlen.symm = i := hv
  exact e.injective (Fin.cast_injective hlen.symm (hu'.trans hv'.symm))

end PackingChromaticNumber

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma dist_pathGraph_three_zero_two : (pathGraph 3).dist 0 2 = 2 := by
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have h12 : (pathGraph 3).Adj 1 2 := by decide
  have hle : (pathGraph 3).dist 0 2 ≤ 2 :=
    dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
  have hne0 : (pathGraph 3).dist 0 2 ≠ 0 := by
    rw [ne_eq, dist_eq_zero_iff_eq_or_not_reachable]
    push Not
    exact ⟨by decide, (Walk.cons h01 (Walk.cons h12 Walk.nil)).reachable⟩
  have hne1 : (pathGraph 3).dist 0 2 ≠ 1 := fun h1 ↦ by
    have hadj : (pathGraph 3).Adj 0 2 := dist_eq_one_iff_adj.mp h1
    revert hadj; decide
  omega

/-- Positive witness: `pathGraph 3` ($P_3$) is `[1, 2]`-packing colorable via
`0 ↦ 1, 1 ↦ 2, 2 ↦ 1`. -/
theorem isPackingColorable_pathGraph_three_one_two :
    (pathGraph 3).IsPackingColorable [1, 2] := by
  have hconn : (pathGraph 3).Connected :=
    Connected.mk fun u v ↦ preconnected_pathGraph 3 u v
  refine ⟨![0, 1, 0], (isPackingColoring_iff_dist hconn).mpr ?_⟩
  intro u v huv hcol
  fin_cases u <;> fin_cases v <;> simp at huv hcol
  · change 2 ≤ (pathGraph 3).dist 0 2
    rw [dist_pathGraph_three_zero_two]
  · change 2 ≤ (pathGraph 3).dist 2 0
    rw [dist_comm, dist_pathGraph_three_zero_two]

/-- Exact packing chromatic number of `pathGraph 3`: $\chi_\rho(P_3) = 2$. -/
theorem packingChromaticNumber_pathGraph_three :
    (pathGraph 3).packingChromaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · rw [show (2 : ℕ∞) = (2 : ℕ) from rfl, packingChromaticNumber_le_iff]
    exact isPackingColorable_pathGraph_three_one_two
  · rw [show (2 : ℕ∞) = (2 : ℕ) from rfl, le_packingChromaticNumber_iff]
    intro m hm hcol
    have hm1 : m ≤ 1 := by omega
    have h1 : (pathGraph 3).IsPackingColorable [1] :=
      hcol.of_prefix (by interval_cases m <;> decide)
    rw [show ([1] : List ℕ) = List.replicate 1 1 from rfl,
      isPackingColorable_replicate_one_iff, colorable_one_iff] at h1
    have hadj : (pathGraph 3).Adj 0 1 := by decide
    rw [h1] at hadj
    exact hadj

private lemma dist_pathGraph_four_adj {u v : Fin 4} (hadj : (pathGraph 4).Adj u v) :
    (pathGraph 4).dist u v ≤ 1 :=
  dist_le (Walk.cons hadj Walk.nil)

private lemma dist_pathGraph_four_two_step {u w v : Fin 4}
    (h1 : (pathGraph 4).Adj u w) (h2 : (pathGraph 4).Adj w v) :
    (pathGraph 4).dist u v ≤ 2 :=
  dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))

private lemma dist_pathGraph_four_three_step {u a b v : Fin 4}
    (h1 : (pathGraph 4).Adj u a) (h2 : (pathGraph 4).Adj a b) (h3 : (pathGraph 4).Adj b v) :
    (pathGraph 4).dist u v ≤ 3 :=
  dist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))

/-- Negative witness: `pathGraph 4` ($P_4$) is not `[1, 2]`-packing colorable. -/
theorem not_isPackingColorable_pathGraph_four_one_two :
    ¬ (pathGraph 4).IsPackingColorable [1, 2] := by
  have hconn : (pathGraph 4).Connected :=
    Connected.mk fun u v ↦ preconnected_pathGraph 4 u v
  rintro ⟨c, hc⟩
  rw [isPackingColoring_iff_dist hconn] at hc
  let c' : Fin 4 → Fin 2 := fun v ↦ (c v).cast rfl
  have hc' : ∀ ⦃u v : Fin 4⦄, u ≠ v → c' u = c' v → [1, 2][c' u] + 1 ≤ (pathGraph 4).dist u v :=
    fun u v huv hcol ↦ hc huv (Fin.cast_injective rfl hcol)
  have h01 : c' 0 ≠ c' 1 := fun h ↦ by
    have hd := hc' (by decide : (0 : Fin 4) ≠ 1) h
    have hd1 := dist_pathGraph_four_adj (by decide : (pathGraph 4).Adj 0 1)
    obtain ⟨v0, hv0⟩ : ∃ v0, c' 0 = v0 := ⟨_, rfl⟩
    fin_cases v0 <;> simp [hv0] at hd <;> omega
  have h12 : c' 1 ≠ c' 2 := fun h ↦ by
    have hd := hc' (by decide : (1 : Fin 4) ≠ 2) h
    have hd1 := dist_pathGraph_four_adj (by decide : (pathGraph 4).Adj 1 2)
    obtain ⟨v1, hv1⟩ : ∃ v1, c' 1 = v1 := ⟨_, rfl⟩
    fin_cases v1 <;> simp [hv1] at hd <;> omega
  have h23 : c' 2 ≠ c' 3 := fun h ↦ by
    have hd := hc' (by decide : (2 : Fin 4) ≠ 3) h
    have hd1 := dist_pathGraph_four_adj (by decide : (pathGraph 4).Adj 2 3)
    obtain ⟨v2, hv2⟩ : ∃ v2, c' 2 = v2 := ⟨_, rfl⟩
    fin_cases v2 <;> simp [hv2] at hd <;> omega
  have h02 : ¬ (c' 0 = 1 ∧ c' 2 = 1) := fun ⟨h0, h2⟩ ↦ by
    have hd := hc' (by decide : (0 : Fin 4) ≠ 2) (h0.trans h2.symm)
    have hd2 := dist_pathGraph_four_two_step (by decide : (pathGraph 4).Adj 0 1)
      (by decide : (pathGraph 4).Adj 1 2)
    simp [h0] at hd; omega
  have h13 : ¬ (c' 1 = 1 ∧ c' 3 = 1) := fun ⟨h1, h3⟩ ↦ by
    have hd := hc' (by decide : (1 : Fin 4) ≠ 3) (h1.trans h3.symm)
    have hd2 := dist_pathGraph_four_two_step (by decide : (pathGraph 4).Adj 1 2)
      (by decide : (pathGraph 4).Adj 2 3)
    simp [h1] at hd; omega
  have h03 : ¬ (c' 0 = 1 ∧ c' 3 = 1) := fun ⟨h0, h3⟩ ↦ by
    have hd := hc' (by decide : (0 : Fin 4) ≠ 3) (h0.trans h3.symm)
    have hd3 := dist_pathGraph_four_three_step (by decide : (pathGraph 4).Adj 0 1)
      (by decide : (pathGraph 4).Adj 1 2) (by decide : (pathGraph 4).Adj 2 3)
    simp [h0] at hd; omega
  obtain ⟨v0, hv0⟩ : ∃ v0, c' 0 = v0 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v1, c' 1 = v1 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v2, c' 2 = v2 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v3, c' 3 = v3 := ⟨_, rfl⟩
  fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;> fin_cases v3 <;> simp_all

private lemma dist_pathGraph_four_zero_two : (pathGraph 4).dist 0 2 = 2 := by
  refine le_antisymm (dist_pathGraph_four_two_step (by decide : (pathGraph 4).Adj 0 1)
    (by decide : (pathGraph 4).Adj 1 2)) ?_
  by_contra! hlt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · rw [Nat.lt_one_iff, dist_eq_zero_iff_eq_or_not_reachable] at h0
    rcases h0 with h | h
    · exact absurd h (by decide)
    · exact h (preconnected_pathGraph 4 0 2)
  · have hadj : (pathGraph 4).Adj 0 2 := dist_eq_one_iff_adj.mp h1
    revert hadj; decide

/-- Positive witness: `pathGraph 4` ($P_4$) is `[1, 2, 2]`-packing colorable. -/
theorem isPackingColorable_pathGraph_four_one_two_two :
    (pathGraph 4).IsPackingColorable [1, 2, 2] := by
  have hconn : (pathGraph 4).Connected :=
    Connected.mk fun u v ↦ preconnected_pathGraph 4 u v
  refine ⟨![0, 1, 0, 2], (isPackingColoring_iff_dist hconn).mpr ?_⟩
  intro u v huv hcol
  fin_cases u <;> fin_cases v <;> simp at huv hcol
  · change 2 ≤ (pathGraph 4).dist 0 2
    rw [dist_pathGraph_four_zero_two]
  · change 2 ≤ (pathGraph 4).dist 2 0
    rw [dist_comm, dist_pathGraph_four_zero_two]

/-- Exact packing chromatic number of `pathGraph 4`: $\chi_\rho(P_4) = 3$. -/
theorem packingChromaticNumber_pathGraph_four :
    (pathGraph 4).packingChromaticNumber = 3 := by
  refine le_antisymm ?_ ?_
  · rw [show (3 : ℕ∞) = (3 : ℕ) from rfl, packingChromaticNumber_le_iff]
    change (pathGraph 4).IsPackingColorable [1, 2, 3]
    have hconn : (pathGraph 4).Connected :=
      Connected.mk fun u v ↦ preconnected_pathGraph 4 u v
    refine ⟨![0, 1, 0, 2], (isPackingColoring_iff_dist hconn).mpr ?_⟩
    intro u v huv hcol
    fin_cases u <;> fin_cases v <;> simp at huv hcol
    · change 2 ≤ (pathGraph 4).dist 0 2
      rw [dist_pathGraph_four_zero_two]
    · change 2 ≤ (pathGraph 4).dist 2 0
      rw [dist_comm, dist_pathGraph_four_zero_two]
  · rw [show (3 : ℕ∞) = (3 : ℕ) from rfl, le_packingChromaticNumber_iff]
    intro m hm hcol
    have hm2 : m ≤ 2 := by omega
    have h12 : (pathGraph 4).IsPackingColorable [1, 2] :=
      hcol.of_prefix (by interval_cases m <;> decide)
    exact not_isPackingColorable_pathGraph_four_one_two h12

end Witnesses

end SimpleGraph
