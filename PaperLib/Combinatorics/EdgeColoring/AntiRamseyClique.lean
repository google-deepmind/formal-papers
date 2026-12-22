module

public import PaperLib.Combinatorics.EdgeColoring.ColorSaturation
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteEditDistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Anti-Ramsey Numbers and Edge-Plus-Color Thresholds for Rainbow Cliques

This module develops anti-Ramsey (rainbow) numbers and edge-plus-color sufficiency thresholds
for rainbow cliques in edge-labeled simple graphs, proved under standard Lean axioms:

1. **Anti-Ramsey / rainbow number (`SimpleGraph.rainbowNumber`)**:
   - `rainbowNumber G H`: the minimum number of colors `c` forcing every `ℕ`-edge-labeling of `G`
     with at least `c` colors to contain a rainbow copy of `H`, with `rainbowNumber_def`,
     `rainbowNumber_le_iff`, palette transfer `forall_hasRainbowSubgraph_of_rainbowNumber_le` to
     arbitrary color types via `hasRainbowSubgraph_iff_exists_nat`, upper bound
     `rainbowNumber_le_card_edgeFinset`, isomorphism invariance `rainbowNumber_congr_left`, and
     the vertex-addition recursion `rainbowNumber_top_fin_le_add_choose_sub`.
2. **Gallai $T_n$ construction and $K_3$ threshold (Li–Ning–Xu–Zhang 2014)**:
   - `gallaiColoring n`: the $(n - 1)$-edge-coloring of $K_n$ with $C(i, j) = \min(i, j)$, proved
     rainbow-$K_3$-free (`not_hasRainbowClique_three_gallaiColoring`) with `n - 1` colors
     (`card_colorFinset_gallaiColoring`).
   - `EdgeLabeling.hasRainbowClique_three_of_choose_le`: on any finite graph $G$ with $n \ge 1$
     vertices, $\binom{n + 1}{2} \le |E(G)| + |C(G)|$ forces a rainbow $K_3$.
   - `rainbowNumber_top_fin_three`: $\mathrm{AR}(K_n, K_3) = n$ for all $n \ge 3$.
3. **Turán rainbow coloring and Turán vertex-deletion identities**:
   - `turanRainbowColoring n k`: colors each edge of `turanGraph n (k - 2)` distinctly and all
     remaining pairs with one shared color; uses `turanNumber n (k - 2) + 1` colors
     (`card_colorFinset_turanRainbowColoring`) and avoids rainbow $K_k$
     (`not_hasRainbowClique_turanRainbowColoring`).
   - `turanNumber_succ_sub`, `two_mul_turanNumber_eq`, and `two_mul_turanNumber_succ_lt`.
4. **Edge-plus-color threshold for $K_k$ (Xu–Hu–Wang–Zhang 2016) and exact anti-Ramsey numbers
   (Montellano-Ballesteros & Neumann-Lara 2005)**:
   - `EdgeLabeling.hasRainbowClique_of_turanNumber_le`: for $4 \le k \le |V(G)|$,
     $\binom{n}{2} + t_{n, k - 2} + 2 \le |E(G)| + |C(G)|$ forces a rainbow $K_k$.
   - `rainbowNumber_top_fin_eq`: $\mathrm{AR}(K_n, K_k) = t_{n, k - 2} + 2$ for $4 \le k \le n$.
   - `EdgeLabeling.hasRainbowClique_of_rainbowNumber_le`: for $3 \le k \le |V(G)|$,
     $\binom{n}{2} + \mathrm{AR}(K_n, K_k) \le |E(G)| + |C(G)|$ forces a rainbow $K_k$.
   - Concrete witnesses on $K_4$ (`⊤ : SimpleGraph (Fin 4)`).

## References

- J. J. Montellano-Ballesteros and V. Neumann-Lara (2005), *An anti-Ramsey theorem on cliques*.
- B. Li, B. Ning, C. Xu, and S. Zhang (2014), *Rainbow triangles in edge-colored graphs*.
- C. Xu, X. Hu, W. Wang, and S. Zhang (2016), *Rainbow cliques in edge-colored graphs*.
* Jürgen Kritschgau, tahda queer, Cyrus Young, Wohua Zhou, *Note on vertex disjoint rainbow
  triangles in edge-colored graphs*, arXiv:2402.18053 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Anti-Ramsey / Rainbow Numbers -/

section RainbowNumber

variable {V V' W W' K : Type*}

/-- The anti-Ramsey (rainbow) number `rainbowNumber G H`: the minimum number of colors `c` such
that every `ℕ`-valued edge labeling of `G` using at least `c` colors contains a rainbow copy of
`H`. -/
noncomputable def rainbowNumber (G : SimpleGraph V) [Fintype G.edgeSet] (H : SimpleGraph W) : ℕ :=
  sInf {c : ℕ | ∀ (C : G.EdgeLabeling ℕ), c ≤ #C.colorFinset → C.HasRainbowSubgraph H}

/-- Definitional expansion of `SimpleGraph.rainbowNumber`. -/
lemma rainbowNumber_def (G : SimpleGraph V) [Fintype G.edgeSet] (H : SimpleGraph W) :
    rainbowNumber G H =
      sInf {c : ℕ | ∀ (C : G.EdgeLabeling ℕ), c ≤ #C.colorFinset → C.HasRainbowSubgraph H} :=
  rfl

private lemma card_edgeFinset_add_one_mem_rainbowSet (G : SimpleGraph V) [Fintype G.edgeSet]
    (H : SimpleGraph W) :
    #G.edgeFinset + 1 ∈
      {c : ℕ | ∀ (C : G.EdgeLabeling ℕ), c ≤ #C.colorFinset → C.HasRainbowSubgraph H} := by
  intro C hC
  have hle := C.card_colorFinset_le_card_edgeFinset
  omega

/-- Threshold characterization of `SimpleGraph.rainbowNumber`: `rainbowNumber G H ≤ m` iff every
`ℕ`-valued edge labeling of `G` using at least `m` colors contains a rainbow copy of `H`. -/
theorem rainbowNumber_le_iff {G : SimpleGraph V} [Fintype G.edgeSet] {H : SimpleGraph W}
    {m : ℕ} :
    rainbowNumber G H ≤ m ↔
      ∀ (C : G.EdgeLabeling ℕ), m ≤ #C.colorFinset → C.HasRainbowSubgraph H := by
  let S : Set ℕ :=
    {c : ℕ | ∀ (C : G.EdgeLabeling ℕ), c ≤ #C.colorFinset → C.HasRainbowSubgraph H}
  have hne : S.Nonempty := ⟨#G.edgeFinset + 1, card_edgeFinset_add_one_mem_rainbowSet G H⟩
  constructor
  · intro hm C hC
    exact Nat.sInf_mem hne C (hm.trans hC)
  · intro hm
    exact Nat.sInf_le hm

/-- Any graph `G` with finite edge set satisfies `rainbowNumber G H ≤ #G.edgeFinset + 1`. -/
theorem rainbowNumber_le_card_edgeFinset_add_one (G : SimpleGraph V) [Fintype G.edgeSet]
    (H : SimpleGraph W) : rainbowNumber G H ≤ #G.edgeFinset + 1 :=
  Nat.sInf_le (card_edgeFinset_add_one_mem_rainbowSet G H)

/-- Transfer of the `rainbowNumber` threshold to an arbitrary color palette `K` with
`[DecidableEq K]`. -/
theorem forall_hasRainbowSubgraph_of_rainbowNumber_le {G : SimpleGraph V} [Fintype G.edgeSet]
    {H : SimpleGraph W} [DecidableEq K] (C : G.EdgeLabeling K) {m : ℕ}
    (hm : rainbowNumber G H ≤ m) (hC : m ≤ #C.colorFinset) : C.HasRainbowSubgraph H := by
  obtain ⟨g, hinj, hcard, _⟩ := C.exists_compRight_nat
  refine (C.hasRainbowSubgraph_iff_exists_nat H).mpr ⟨g, hinj, hcard, ?_⟩
  exact rainbowNumber_le_iff.mp hm (C.compRight g) (hcard ▸ hC)

/-- A coloring `C` of `G` with no rainbow copy of `H` witnesses `#C.colorFinset + 1 ≤
rainbowNumber G H`. -/
theorem add_one_le_rainbowNumber_of_not_hasRainbowSubgraph {G : SimpleGraph V} [Fintype G.edgeSet]
    {H : SimpleGraph W} [DecidableEq K] {C : G.EdgeLabeling K}
    (hC : ¬ C.HasRainbowSubgraph H) : #C.colorFinset + 1 ≤ rainbowNumber G H := by
  by_contra hlt
  push Not at hlt
  have hle : rainbowNumber G H ≤ #C.colorFinset := by omega
  exact hC (forall_hasRainbowSubgraph_of_rainbowNumber_le C hle le_rfl)

/-- If `G` contains a copy of `H`, then `rainbowNumber G H ≤ #G.edgeFinset`. -/
theorem rainbowNumber_le_card_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    {H : SimpleGraph W} (hH : Nonempty (H.Copy G)) : rainbowNumber G H ≤ #G.edgeFinset := by
  rw [rainbowNumber_le_iff]
  intro C hC
  obtain ⟨f⟩ := hH
  have hcard : #(Finset.univ.image C) = #(Finset.univ : Finset G.edgeSet) := by
    rw [← EdgeLabeling.colorFinset_def, Finset.card_univ, ← edgeFinset_card]
    exact le_antisymm C.card_colorFinset_le_card_edgeFinset hC
  have hinj : Function.Injective C := by
    have hinjOn := Finset.card_image_iff.mp hcard
    intro e₁ e₂ he
    exact hinjOn (Finset.mem_univ e₁) (Finset.mem_univ e₂) he
  exact ⟨f, hinj.comp (Hom.mapEdgeSet.injective _ f.injective)⟩

/-- Monotonicity of `rainbowNumber` in the target subgraph `H₁ ≤ H₂`. -/
theorem rainbowNumber_mono_right (G : SimpleGraph V) [Fintype G.edgeSet] {H₁ H₂ : SimpleGraph W}
    (h : H₁ ≤ H₂) : rainbowNumber G H₁ ≤ rainbowNumber G H₂ := by
  rw [rainbowNumber_le_iff]
  intro C hC
  exact (forall_hasRainbowSubgraph_of_rainbowNumber_le C le_rfl hC).mono h

/-- Graph isomorphisms preserve `rainbowNumber`. -/
theorem rainbowNumber_congr_left {G : SimpleGraph V} {G' : SimpleGraph V'}
    [Fintype G.edgeSet] [Fintype G'.edgeSet] (e : G ≃g G') (H : SimpleGraph W) :
    rainbowNumber G H = rainbowNumber G' H := by
  classical
  refine le_antisymm ?_ ?_
  · rw [rainbowNumber_le_iff]
    intro C hC
    let C' : G'.EdgeLabeling ℕ := C.pullback e.symm.toHom
    have hcard : #C'.colorFinset = #C.colorFinset := by
      have h1 : C'.colorFinset ⊆ C.colorFinset := C.colorFinset_pullback_hom_subset e.symm.toHom
      have h2 : C.colorFinset ⊆ C'.colorFinset := by
        intro r hr
        obtain ⟨x, rfl⟩ := EdgeLabeling.mem_colorFinset_iff_exists.mp hr
        refine EdgeLabeling.mem_colorFinset_iff_exists.mpr ⟨e.toHom.mapEdgeSet x, ?_⟩
        change C (e.symm.toHom.mapEdgeSet (e.toHom.mapEdgeSet x)) = C x
        congr 1
        obtain ⟨y, hy⟩ := x
        induction y using Sym2.ind with | _ a b =>
        apply Subtype.ext
        simp [Hom.mapEdgeSet_coe]
      exact Finset.card_le_card h1 |>.antisymm (Finset.card_le_card h2)
    have hrb : C'.HasRainbowSubgraph H :=
      forall_hasRainbowSubgraph_of_rainbowNumber_le C' le_rfl (hcard.symm ▸ hC)
    exact hrb.pullback_of_injective e.symm.injective
  · rw [rainbowNumber_le_iff]
    intro C' hC'
    let C : G.EdgeLabeling ℕ := C'.pullback e.toHom
    have hcard : #C.colorFinset = #C'.colorFinset := by
      have h1 : C.colorFinset ⊆ C'.colorFinset := C'.colorFinset_pullback_hom_subset e.toHom
      have h2 : C'.colorFinset ⊆ C.colorFinset := by
        intro r hr
        obtain ⟨x, rfl⟩ := EdgeLabeling.mem_colorFinset_iff_exists.mp hr
        refine EdgeLabeling.mem_colorFinset_iff_exists.mpr ⟨e.symm.toHom.mapEdgeSet x, ?_⟩
        change C' (e.toHom.mapEdgeSet (e.symm.toHom.mapEdgeSet x)) = C' x
        congr 1
        obtain ⟨y, hy⟩ := x
        induction y using Sym2.ind with | _ a b =>
        apply Subtype.ext
        simp [Hom.mapEdgeSet_coe]
      exact Finset.card_le_card h1 |>.antisymm (Finset.card_le_card h2)
    have hrb : C.HasRainbowSubgraph H :=
      forall_hasRainbowSubgraph_of_rainbowNumber_le C le_rfl (hcard.symm ▸ hC')
    exact hrb.pullback_of_injective e.injective

/-- General subgraph-restriction inequality for `rainbowNumber` on complete graphs: for `m ≤ n`,
`rainbowNumber K_n H ≤ rainbowNumber K_m H + (n.choose 2 - m.choose 2)`. -/
theorem rainbowNumber_top_fin_le_add_choose_sub_of_le {m n : ℕ} (hmn : m ≤ n)
    (H : SimpleGraph W) :
    rainbowNumber (⊤ : SimpleGraph (Fin n)) H ≤
      rainbowNumber (⊤ : SimpleGraph (Fin m)) H + (n.choose 2 - m.choose 2) := by
  classical
  rw [rainbowNumber_le_iff]
  intro C hC
  let ι : (⊤ : SimpleGraph (Fin m)) →g (⊤ : SimpleGraph (Fin n)) :=
    { toFun := Fin.castLE hmn
      map_rel' := fun h ↦ by simpa [Fin.ext_iff] using h }
  let C' : (⊤ : SimpleGraph (Fin m)).EdgeLabeling ℕ := C.pullback ι
  have hinj_ι : Function.Injective ι := Fin.castLE_injective hmn
  have hinj_edge : Function.Injective ι.mapEdgeSet := Hom.mapEdgeSet.injective ι hinj_ι
  let E_in : Finset (⊤ : SimpleGraph (Fin n)).edgeSet := Finset.univ.image ι.mapEdgeSet
  let E_out : Finset (⊤ : SimpleGraph (Fin n)).edgeSet := Finset.univ \ E_in
  have hE_out_card : #E_out = n.choose 2 - m.choose 2 := by
    have hsub : E_in ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hinj_edge,
      Finset.card_univ, Finset.card_univ, ← edgeFinset_card, ← edgeFinset_card,
      card_edgeFinset_top_eq_card_choose_two, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin, Fintype.card_fin]
  have hsdiff_sub : C.colorFinset \ C'.colorFinset ⊆ E_out.image C := by
    intro r hr
    rw [Finset.mem_sdiff, EdgeLabeling.mem_colorFinset_iff_exists] at hr
    obtain ⟨⟨e, rfl⟩, hr'⟩ := hr
    refine Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, ?_⟩, rfl⟩
    intro he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact hr' (EdgeLabeling.mem_colorFinset_iff_exists.mpr ⟨e', rfl⟩)
  have hle_col : #C.colorFinset ≤ #C'.colorFinset + (n.choose 2 - m.choose 2) := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := C.colorFinset) (t := C'.colorFinset)
    have h2 : #(C.colorFinset \ C'.colorFinset) ≤ n.choose 2 - m.choose 2 := by
      calc #(C.colorFinset \ C'.colorFinset)
          ≤ #(E_out.image C) := Finset.card_le_card hsdiff_sub
        _ ≤ #E_out := Finset.card_image_le
        _ = n.choose 2 - m.choose 2 := hE_out_card
    omega
  have hrb : C'.HasRainbowSubgraph H :=
    forall_hasRainbowSubgraph_of_rainbowNumber_le C' le_rfl (by omega)
  exact hrb.pullback_of_injective hinj_ι

/-- Vertex-deletion upper bound on complete graphs: deleting `d` vertices from `K_n` satisfies
`rainbowNumber K_n H ≤ rainbowNumber K_{n - d} H + (n.choose 2 - (n - d).choose 2)`. -/
theorem rainbowNumber_top_fin_le_add_choose_sub (n d : ℕ) (H : SimpleGraph W) :
    rainbowNumber (⊤ : SimpleGraph (Fin n)) H ≤
      rainbowNumber (⊤ : SimpleGraph (Fin (n - d))) H + (n.choose 2 - (n - d).choose 2) :=
  rainbowNumber_top_fin_le_add_choose_sub_of_le (Nat.sub_le n d) H

end RainbowNumber

/-! ### 2. Gallai Construction and Rainbow Triangle Threshold -/

section GallaiAndK3

/-- Gallai's $(n - 1)$-edge-coloring $T_n$ of `⊤ : SimpleGraph (Fin n)`, assigning color
`min i j` to edge `{i, j}`. -/
def gallaiColoring (n : ℕ) : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Fin n) :=
  EdgeLabeling.mk (fun i j _ ↦ min i j) (fun _ _ _ ↦ min_comm _ _)

/-- Definitional expansion of `SimpleGraph.gallaiColoring`. -/
lemma gallaiColoring_def (n : ℕ) :
    gallaiColoring n = EdgeLabeling.mk (fun i j _ ↦ min i j) (fun _ _ _ ↦ min_comm _ _) := rfl

/-- Evaluation of `SimpleGraph.gallaiColoring` on distinct vertices `i ≠ j`. -/
@[simp, grind =]
lemma gallaiColoring_get (n : ℕ) (i j : Fin n) (h : i ≠ j) :
    (gallaiColoring n).get i j h = min i j := rfl

private lemma gallaiColoring_apply (n : ℕ) (i j : Fin n) (h : i ≠ j) :
    gallaiColoring n ⟨s(i, j), h⟩ = min i j := rfl

/-- Gallai's coloring `gallaiColoring n` contains no rainbow triangle `K_3`. -/
theorem not_hasRainbowClique_three_gallaiColoring (n : ℕ) :
    ¬ (gallaiColoring n).HasRainbowClique 3 := by
  rintro ⟨f, hf⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hcol01 : (gallaiColoring n).pullback f.toHom ⟨s(0, 1), h01⟩ = min (f 0) (f 1) := rfl
  have hcol02 : (gallaiColoring n).pullback f.toHom ⟨s(0, 2), h02⟩ = min (f 0) (f 2) := rfl
  have hcol12 : (gallaiColoring n).pullback f.toHom ⟨s(1, 2), h12⟩ = min (f 1) (f 2) := rfl
  rcases le_total (f 0) (f 1) with h01le | h10le
  · rcases le_total (f 0) (f 2) with h02le | h20le
    · have heq := @hf ⟨s(0, 1), h01⟩ ⟨s(0, 2), h02⟩
        (by rw [hcol01, hcol02, min_eq_left h01le, min_eq_left h02le])
      have hne : (s(0, 1) : Sym2 (Fin 3)) ≠ s(0, 2) := by decide
      exact hne (congrArg Subtype.val heq)
    · have h21le : f 2 ≤ f 1 := h20le.trans h01le
      have heq := @hf ⟨s(0, 2), h02⟩ ⟨s(1, 2), h12⟩
        (by rw [hcol02, hcol12, min_eq_right h20le, min_eq_right h21le])
      have hne : (s(0, 2) : Sym2 (Fin 3)) ≠ s(1, 2) := by decide
      exact hne (congrArg Subtype.val heq)
  · rcases le_total (f 1) (f 2) with h12le | h21le
    · have heq := @hf ⟨s(0, 1), h01⟩ ⟨s(1, 2), h12⟩
        (by rw [hcol01, hcol12, min_eq_right h10le, min_eq_left h12le])
      have hne : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2) := by decide
      exact hne (congrArg Subtype.val heq)
    · have h20le : f 2 ≤ f 0 := h21le.trans h10le
      have heq := @hf ⟨s(0, 2), h02⟩ ⟨s(1, 2), h12⟩
        (by rw [hcol02, hcol12, min_eq_right h20le, min_eq_right h21le])
      have hne : (s(0, 2) : Sym2 (Fin 3)) ≠ s(1, 2) := by decide
      exact hne (congrArg Subtype.val heq)

/-- For `1 ≤ n`, `gallaiColoring n` uses exactly `n - 1` distinct colors. -/
theorem card_colorFinset_gallaiColoring {n : ℕ} (hn : 1 ≤ n) :
    #(gallaiColoring n).colorFinset = n - 1 := by
  let topV : Fin n := ⟨n - 1, by omega⟩
  have hset : (gallaiColoring n).colorFinset = Finset.univ.erase topV := by
    ext r
    simp only [EdgeLabeling.mem_colorFinset_iff_exists, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      induction x using Sym2.ind with | _ a b =>
      have hab : a ≠ b := hx
      change gallaiColoring n ⟨s(a, b), hab⟩ ≠ topV
      rw [gallaiColoring_apply]
      intro hmin
      have h1 : n - 1 ≤ a.val := Fin.le_def.mp (hmin ▸ min_le_left a b)
      have h2 : n - 1 ≤ b.val := Fin.le_def.mp (hmin ▸ min_le_right a b)
      have ha : a.val = n - 1 := by omega
      have hb : b.val = n - 1 := by omega
      exact hab (Fin.ext (ha.trans hb.symm))
    · intro hne
      have hrlt : r.val < n - 1 := by
        have := Fin.val_ne_of_ne hne
        change r.val ≠ n - 1 at this
        omega
      let s : Fin n := ⟨r.val + 1, by omega⟩
      have hrs : r ≠ s := Fin.ne_of_val_ne (by simp [s])
      refine ⟨⟨s(r, s), hrs⟩, ?_⟩
      rw [gallaiColoring_apply, min_eq_left]
      exact Fin.mk_le_mk.mpr (by omega)
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ topV), Finset.card_fin]

private lemma card_edgeFinset_induce_compl_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(G.induce ({v}ᶜ : Set V)).edgeFinset + G.degree v = #G.edgeFinset := by
  rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
  exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)

private lemma exists_rainbow_k3_of_distinct_colors {V K : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling K} {v u₁ u₂ : V}
    (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂) (h₁₂ : G.Adj u₁ u₂)
    (hne₁₂ : C.get v u₁ h₁ ≠ C.get v u₂ h₂)
    (hne₁₃ : C.get v u₁ h₁ ≠ C.get u₁ u₂ h₁₂)
    (hne₂₃ : C.get v u₂ h₂ ≠ C.get u₁ u₂ h₁₂) :
    C.HasRainbowClique 3 := by
  let fFun : Fin 3 → V
    | 0 => v
    | 1 => u₁
    | 2 => u₂
  have hinj : Function.Injective fFun := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (G.ne_of_adj h₁ hab).elim
    · exact (G.ne_of_adj h₂ hab).elim
    · exact (G.ne_of_adj h₁ hab.symm).elim
    · rfl
    · exact (G.ne_of_adj h₁₂ hab).elim
    · exact (G.ne_of_adj h₂ hab.symm).elim
    · exact (G.ne_of_adj h₁₂ hab.symm).elim
    · rfl
  let fHom : (⊤ : SimpleGraph (Fin 3)) →g G :=
    { toFun := fFun
      map_rel' := fun {a b} hab ↦ by
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact h₁
        · exact h₂
        · exact h₁.symm
        · exact (hab rfl).elim
        · exact h₁₂
        · exact h₂.symm
        · exact h₁₂.symm
        · exact (hab rfl).elim }
  let fCopy := fHom.toCopy hinj
  refine ⟨fCopy, fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol ↦ ?_⟩
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have he₁' : a₁ ≠ b₁ := he₁
  have he₂' : a₂ ≠ b₂ := he₂
  have hmap : ∀ (a b : Fin 3) (h : a ≠ b),
      (C.pullback fCopy.toHom) ⟨s(a, b), h⟩ =
        C ⟨s(fFun a, fFun b), fHom.map_rel h⟩ := fun _ _ _ ↦ rfl
  have step : ∀ (a b : Fin 3) (h : a ≠ b),
      (C.pullback fCopy.toHom) ⟨s(a, b), h⟩ =
        if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then C.get v u₁ h₁
        else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then C.get v u₂ h₂
        else C.get u₁ u₂ h₁₂ := by
    intro a b h
    rw [hmap]
    fin_cases a <;> fin_cases b
    · exact (h rfl).elim
    · rfl
    · rfl
    · change C ⟨s(u₁, v), h₁.symm⟩ = C.get v u₁ h₁
      exact congrArg C (Subtype.ext Sym2.eq_swap)
    · exact (h rfl).elim
    · rfl
    · change C ⟨s(u₂, v), h₂.symm⟩ = C.get v u₂ h₂
      exact congrArg C (Subtype.ext Sym2.eq_swap)
    · change C ⟨s(u₂, u₁), h₁₂.symm⟩ = C.get u₁ u₂ h₁₂
      exact congrArg C (Subtype.ext Sym2.eq_swap)
    · exact (h rfl).elim
  change (C.pullback fCopy.toHom) ⟨s(a₁, b₁), he₁'⟩ =
    (C.pullback fCopy.toHom) ⟨s(a₂, b₂), he₂'⟩ at hcol
  rw [step a₁ b₁ he₁', step a₂ b₂ he₂'] at hcol
  apply Subtype.ext
  rw [Sym2.eq_iff]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp only [Fin.isValue, and_self, or_self, true_and, and_true, true_or, or_true] at hcol ⊢ <;>
    first
    | exact absurd rfl he₁'
    | exact absurd rfl he₂'
    | exact absurd hcol hne₁₂
    | exact absurd hcol.symm hne₁₂
    | exact absurd hcol hne₁₃
    | exact absurd hcol.symm hne₁₃
    | exact absurd hcol hne₂₃
    | exact absurd hcol.symm hne₂₃

private lemma hasRainbowClique_three_of_choose_le_aux {K : Type*} [DecidableEq K] :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
      (C : G.EdgeLabeling K),
      Fintype.card V = n → 0 < n →
      (n + 1).choose 2 ≤ #G.edgeFinset + #C.colorFinset → C.HasRainbowClique 3 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ C hcard hpos hle
    classical
    by_cases hn3 : n ≤ 2
    · have hG : #G.edgeFinset ≤ n.choose 2 := hcard ▸ G.card_edgeFinset_le_card_choose_two
      have hC : #C.colorFinset ≤ #G.edgeFinset := C.card_colorFinset_le_card_edgeFinset
      have hsmall : #G.edgeFinset + #C.colorFinset < (n + 1).choose 2 := by
        rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
        · have hc1 : (1 : ℕ).choose 2 = 0 := by decide
          have hc2 : (1 + 1 : ℕ).choose 2 = 1 := by decide
          omega
        · have hc2 : (2 : ℕ).choose 2 = 1 := by decide
          have hc3 : (2 + 1 : ℕ).choose 2 = 3 := by decide
          omega
      omega
    have hn_ge3 : 3 ≤ n := by omega
    by_contra hno3
    have hVne : (Finset.univ : Finset V).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ, hcard]
      exact hpos
    obtain ⟨v, _, hvmax⟩ :=
      Finset.exists_max_image Finset.univ (fun x ↦ C.saturatedColorCount {x}) hVne
    have hdel : ∃ w : V, G.degree w + C.saturatedColorCount {w} ≤ n := by
      by_cases hsv : C.saturatedColorCount {v} = 0
      · have hdeg : G.degree v < n := hcard ▸ G.degree_lt_card_verts v
        exact ⟨v, by omega⟩
      · have hsv_pos : 0 < C.saturatedColorCount {v} := Nat.pos_of_ne_zero hsv
        have hex : ∀ r ∈ C.saturatedColorFinset {v},
            ∃ u : V, ∃ h : G.Adj v u, C.get v u h = r := by
          intro r hr
          rw [EdgeLabeling.mem_saturatedColorFinset_iff,
            EdgeLabeling.mem_saturatedColors_iff] at hr
          obtain ⟨e, rfl⟩ := hr.1
          obtain ⟨x, hx, hxe⟩ := hr.2 e rfl
          rw [Set.mem_singleton_iff] at hx
          subst hx
          obtain ⟨y, hy⟩ := e
          induction y using Sym2.ind with | _ a b =>
          rw [Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · exact ⟨b, hy, rfl⟩
          · exact ⟨a, hy.symm, by simp [EdgeLabeling.get_eq, Sym2.eq_swap]⟩
        let uOf : K → V := fun r ↦
          if hr : r ∈ C.saturatedColorFinset {v} then Classical.choose (hex r hr) else v
        have huOf_spec : ∀ {r}, (hr : r ∈ C.saturatedColorFinset {v}) →
            ∃ h : G.Adj v (uOf r), C.get v (uOf r) h = r := by
          intro r hr
          dsimp only [uOf]
          split_ifs
          exact Classical.choose_spec (hex r hr)
        let Sv : Finset V := (C.saturatedColorFinset {v}).image uOf
        have hinj_uOf : Set.InjOn uOf (C.saturatedColorFinset {v} : Set K) := by
          intro r₁ hr₁ r₂ hr₂ heq
          obtain ⟨h₁, hc₁⟩ := huOf_spec (Finset.mem_coe.mp hr₁)
          obtain ⟨h₂, hc₂⟩ := huOf_spec (Finset.mem_coe.mp hr₂)
          have hsub : (⟨s(v, uOf r₁), h₁⟩ : G.edgeSet) = ⟨s(v, uOf r₂), h₂⟩ :=
            Subtype.ext (by simp [heq])
          rw [← hc₁, ← hc₂, EdgeLabeling.get_eq, EdgeLabeling.get_eq, hsub]
        have hSv_card : #Sv = C.saturatedColorCount {v} :=
          Finset.card_image_of_injOn hinj_uOf
        have hSv_indep : ∀ u₁ ∈ Sv, ∀ u₂ ∈ Sv, ¬ G.Adj u₁ u₂ := by
          intro u₁ hu₁ u₂ hu₂ hadj
          obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hu₁
          obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hu₂
          obtain ⟨h₁, hc₁⟩ := huOf_spec hr₁
          obtain ⟨h₂, hc₂⟩ := huOf_spec hr₂
          have hne_u : uOf r₁ ≠ uOf r₂ := G.ne_of_adj hadj
          have hne₁₂ : r₁ ≠ r₂ := fun h ↦ hne_u (congrArg uOf h)
          have hsat₁ := (EdgeLabeling.mem_saturatedColorFinset_iff.mp hr₁).2
          have hsat₂ := (EdgeLabeling.mem_saturatedColorFinset_iff.mp hr₂).2
          have hne₁₃ : r₁ ≠ C.get (uOf r₁) (uOf r₂) hadj := by
            intro h
            obtain ⟨w, hw, hwe⟩ := hsat₁ ⟨s(uOf r₁, uOf r₂), hadj⟩ h.symm
            rw [Set.mem_singleton_iff] at hw
            subst hw
            rcases Sym2.mem_iff.mp hwe with hvw | hvw
            · exact (G.ne_of_adj h₁ hvw).elim
            · exact (G.ne_of_adj h₂ hvw).elim
          have hne₂₃ : r₂ ≠ C.get (uOf r₁) (uOf r₂) hadj := by
            intro h
            obtain ⟨w, hw, hwe⟩ := hsat₂ ⟨s(uOf r₁, uOf r₂), hadj⟩ h.symm
            rw [Set.mem_singleton_iff] at hw
            subst hw
            rcases Sym2.mem_iff.mp hwe with hvw | hvw
            · exact (G.ne_of_adj h₁ hvw).elim
            · exact (G.ne_of_adj h₂ hvw).elim
          exact hno3 (exists_rainbow_k3_of_distinct_colors h₁ h₂ hadj
            (by rw [hc₁, hc₂]; exact hne₁₂) (by rwa [hc₁]) (by rwa [hc₂]))
        have hSv_ne : Sv.Nonempty := by
          rw [← Finset.card_pos, hSv_card]
          exact hsv_pos
        obtain ⟨u, huSv⟩ := hSv_ne
        have hsub : G.neighborFinset u ⊆ Finset.univ \ Sv := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxSv ↦ ?_⟩
          exact hSv_indep u huSv x hxSv ((G.mem_neighborFinset u x).mp hx)
        have hdeg_le : G.degree u ≤ n - #Sv := by
          calc G.degree u = #(G.neighborFinset u) := rfl
            _ ≤ #(Finset.univ \ Sv) := Finset.card_le_card hsub
            _ = n - #Sv := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ Sv), Finset.card_univ, hcard]
        have hsat_le : C.saturatedColorCount {u} ≤ C.saturatedColorCount {v} :=
          hvmax u (Finset.mem_univ u)
        have hSv_le_n : #Sv ≤ n := by
          rw [← hcard, ← Finset.card_univ]
          exact Finset.card_le_univ Sv
        exact ⟨u, by omega⟩
    obtain ⟨w, hw_le⟩ := hdel
    let V' := ({w}ᶜ : Set V)
    let G' := G.induce V'
    let C' := C.pullback (Embedding.induce V').toHom
    have hcard' : Fintype.card V' = n - 1 := by
      change Fintype.card ({w}ᶜ : Set V) = n - 1
      rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton,
        Finset.card_compl, Finset.card_singleton, hcard]
    have hEdge : #G'.edgeFinset + G.degree w = #G.edgeFinset := by
      convert card_edgeFinset_induce_compl_add_degree G w
    have hCol : #C.colorFinset = #C'.colorFinset + C.saturatedColorCount {w} := by
      convert C.card_colorFinset_eq_add_saturatedColorCount {w}
    have hchoose : (n + 1).choose 2 = ((n - 1) + 1).choose 2 + n := by
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, show n - 1 + 1 = n by omega, add_comm]
    have hle' : ((n - 1) + 1).choose 2 ≤ #G'.edgeFinset + #C'.colorFinset := by omega
    have hlt_n : n - 1 < n := by omega
    have hpos' : 0 < n - 1 := by omega
    have hrb' : C'.HasRainbowClique 3 := ih (n - 1) hlt_n C' hcard' hpos' hle'
    exact hno3 (hrb'.pullback_of_injective Subtype.val_injective)

/-- **Li–Ning–Xu–Zhang (2014), Theorem 1**: for any finite graph `G` with `0 < Fintype.card V`
and any edge labeling `C`, `(Fintype.card V + 1).choose 2 ≤ #G.edgeFinset + #C.colorFinset`
forces a rainbow `3`-clique (`K_3`). -/
theorem EdgeLabeling.hasRainbowClique_three_of_choose_le {V K : Type*} {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] [DecidableEq K] (C : G.EdgeLabeling K)
    (hpos : 0 < Fintype.card V)
    (hle : (Fintype.card V + 1).choose 2 ≤ #G.edgeFinset + #C.colorFinset) :
    C.HasRainbowClique 3 :=
  hasRainbowClique_three_of_choose_le_aux (Fintype.card V) C rfl hpos hle

/-- For `3 ≤ n`, the anti-Ramsey number of `K_3` in `K_n` is `n`. -/
theorem rainbowNumber_top_fin_three {n : ℕ} (hn : 3 ≤ n) :
    rainbowNumber (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin 3)) = n := by
  refine le_antisymm ?_ ?_
  · rw [rainbowNumber_le_iff]
    intro C hC
    have hpos : 0 < Fintype.card (Fin n) := by simp; omega
    have hEdge : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hchoose : (Fintype.card (Fin n) + 1).choose 2 = n.choose 2 + n := by
      rw [Fintype.card_fin, Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
    have hle : (Fintype.card (Fin n) + 1).choose 2 ≤
        #(⊤ : SimpleGraph (Fin n)).edgeFinset + #C.colorFinset := by
      rw [hchoose, hEdge]
      omega
    exact EdgeLabeling.hasRainbowClique_three_of_choose_le C hpos hle
  · have hno := not_hasRainbowClique_three_gallaiColoring n
    have hle := add_one_le_rainbowNumber_of_not_hasRainbowSubgraph hno
    rw [card_colorFinset_gallaiColoring (by omega : 1 ≤ n)] at hle
    omega

end GallaiAndK3

/-! ### 3. Turán Rainbow Coloring and Turán Number Identities -/

section TuranColoringAndIdentities

/-- The canonical Turán anti-Ramsey coloring of `⊤ : SimpleGraph (Fin n)` for `K_k`: every edge
of `turanGraph n (k - 2)` receives its own distinct color `some e`, while all non-edges share the
single color `none`. -/
def turanRainbowColoring (n k : ℕ) :
    (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Option (Sym2 (Fin n))) :=
  EdgeLabeling.mk
    (fun i j _ ↦ if (turanGraph n (k - 2)).Adj i j then some s(i, j) else none)
    (fun i j _ ↦ by simp only [(turanGraph n (k - 2)).adj_comm, Sym2.eq_swap])

/-- Definitional expansion of `SimpleGraph.turanRainbowColoring`. -/
lemma turanRainbowColoring_def (n k : ℕ) :
    turanRainbowColoring n k =
      EdgeLabeling.mk
        (fun i j _ ↦ if (turanGraph n (k - 2)).Adj i j then some s(i, j) else none)
        (fun i j _ ↦ by simp only [(turanGraph n (k - 2)).adj_comm, Sym2.eq_swap]) := rfl

/-- Evaluation of `SimpleGraph.turanRainbowColoring` on distinct vertices `i ≠ j`. -/
@[simp, grind =]
lemma turanRainbowColoring_get (n k : ℕ) (i j : Fin n) (h : i ≠ j) :
    (turanRainbowColoring n k).get i j h =
      if (turanGraph n (k - 2)).Adj i j then some s(i, j) else none := rfl

private lemma turanRainbowColoring_apply (n k : ℕ) (i j : Fin n) (h : i ≠ j) :
    turanRainbowColoring n k ⟨s(i, j), h⟩ =
      if (turanGraph n (k - 2)).Adj i j then some s(i, j) else none := rfl

/-- For `4 ≤ k`, `turanRainbowColoring n k` contains no rainbow `k`-clique. -/
theorem not_hasRainbowClique_turanRainbowColoring {n k : ℕ} (hk : 4 ≤ k) :
    ¬ (turanRainbowColoring n k).HasRainbowClique k := by
  rintro ⟨f, hf⟩
  let r := k - 2
  have hr_pos : 0 < r := by omega
  let g : Fin k → Fin r := fun x ↦ ⟨(f x).val % r, Nat.mod_lt _ hr_pos⟩
  have hlt1 : Fintype.card (Fin r) < Fintype.card (Fin k) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt1
  let S : Finset (Fin k) := Finset.univ.erase a
  have hlt2 : #(Finset.univ : Finset (Fin r)) < #S := by
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hcS, d, hdS, hcd, hgcd⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt2
      (fun x _ ↦ Finset.mem_univ (g x))
  have hca : c ≠ a := (Finset.mem_erase.mp hcS).1
  have hda : d ≠ a := (Finset.mem_erase.mp hdS).1
  have hmod_ab : ¬ (turanGraph n (k - 2)).Adj (f a) (f b) := by
    change ¬ (turanGraph n r).Adj (f a) (f b)
    rw [turanGraph_adj, not_ne_iff]
    exact congrArg Fin.val hgab
  have hmod_cd : ¬ (turanGraph n (k - 2)).Adj (f c) (f d) := by
    change ¬ (turanGraph n r).Adj (f c) (f d)
    rw [turanGraph_adj, not_ne_iff]
    exact congrArg Fin.val hgcd
  have hcol_ab : (turanRainbowColoring n k).pullback f.toHom ⟨s(a, b), hab⟩ = none := by
    change turanRainbowColoring n k ⟨s(f a, f b), f.injective.ne hab⟩ = none
    simp [turanRainbowColoring_apply, hmod_ab]
  have hcol_cd : (turanRainbowColoring n k).pullback f.toHom ⟨s(c, d), hcd⟩ = none := by
    change turanRainbowColoring n k ⟨s(f c, f d), f.injective.ne hcd⟩ = none
    simp [turanRainbowColoring_apply, hmod_cd]
  have heq := hf (hcol_ab.trans hcol_cd.symm)
  have hsym := congrArg Subtype.val heq
  change s(a, b) = s(c, d) at hsym
  have ha_mem : a ∈ s(c, d) := hsym ▸ Sym2.mem_mk_left a b
  rcases Sym2.mem_iff.mp ha_mem with rfl | rfl
  · exact hca rfl
  · exact hda rfl

/-- For `4 ≤ k ≤ n`, `turanRainbowColoring n k` uses `turanNumber n (k - 2) + 1` distinct colors. -/
theorem card_colorFinset_turanRainbowColoring {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) :
    #(turanRainbowColoring n k).colorFinset = turanNumber n (k - 2) + 1 := by
  have hset : (turanRainbowColoring n k).colorFinset =
      insert none ((turanGraph n (k - 2)).edgeFinset.image some) := by
    ext c
    simp only [EdgeLabeling.mem_colorFinset_iff_exists, Finset.mem_insert, Finset.mem_image,
      mem_edgeFinset]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      induction x using Sym2.ind with | _ i j =>
      have hij : i ≠ j := hx
      change (turanRainbowColoring n k ⟨s(i, j), hij⟩ = none ∨
        ∃ a ∈ (turanGraph n (k - 2)).edgeSet, some a = turanRainbowColoring n k ⟨s(i, j), hij⟩)
      rw [turanRainbowColoring_apply]
      split_ifs with hadj
      · exact Or.inr ⟨s(i, j), hadj, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · have hk2 : 0 < k - 2 ∧ k - 2 < n := by omega
        let i : Fin n := ⟨0, by omega⟩
        let j : Fin n := ⟨k - 2, hk2.2⟩
        have hij : i ≠ j := Fin.ne_of_val_ne (by simp [i, j]; omega)
        have hnadj : ¬ (turanGraph n (k - 2)).Adj i j := by
          rw [turanGraph_adj, not_ne_iff]
          simp [i, j]
        refine ⟨⟨s(i, j), hij⟩, ?_⟩
        simp [turanRainbowColoring_apply, hnadj]
      · induction x using Sym2.ind with | _ i j =>
        rw [mem_edgeSet] at hx
        have hij : i ≠ j := (turanGraph n (k - 2)).ne_of_adj hx
        refine ⟨⟨s(i, j), hij⟩, ?_⟩
        simp [turanRainbowColoring_apply, hx]
  rw [hset, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (Option.some_injective _)]
  simp

/-- Lower bound on the anti-Ramsey number of `K_k` in `K_n` (`4 ≤ k ≤ n`):
`turanNumber n (k - 2) + 2 ≤ rainbowNumber (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k))`. -/
theorem turanNumber_add_two_le_rainbowNumber {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) :
    turanNumber n (k - 2) + 2 ≤
      rainbowNumber (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k)) := by
  have hno : ¬ (turanRainbowColoring n k).HasRainbowSubgraph (⊤ : SimpleGraph (Fin k)) :=
    not_hasRainbowClique_turanRainbowColoring hk
  have hle := add_one_le_rainbowNumber_of_not_hasRainbowSubgraph hno
  rw [card_colorFinset_turanRainbowColoring hk hkn] at hle
  omega

/-- Subtracted vertex-deletion identity for Turán numbers:
`turanNumber (n + 1) r - turanNumber n r = n - n / r` for `0 < r`. -/
theorem turanNumber_succ_sub {n r : ℕ} (hr : 0 < r) :
    turanNumber (n + 1) r - turanNumber n r = n - n / r := by
  rw [turanNumber_succ n r hr, Nat.add_sub_cancel_left]

/-- Exact doubled formula for the Turán number:
`2 * turanNumber n r + (n / r) * (n + n % r) + n % r = n ^ 2`. -/
theorem two_mul_turanNumber_eq (n r : ℕ) :
    2 * turanNumber n r + (n / r) * (n + n % r) + n % r = n ^ 2 := by
  rcases r.eq_zero_or_pos with rfl | hr
  · have ht : turanNumber n 0 = n.choose 2 := by
      rw [turanNumber]
      convert card_edgeFinset_top_eq_card_choose_two (V := Fin n)
      · exact turanGraph_zero
      · simp
    rw [ht, Nat.div_zero, zero_mul, add_zero, Nat.mod_zero, Nat.choose_two_right,
      ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self n).two_dvd,
      Nat.mul_div_cancel_left _ zero_lt_two]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : 1 ≤ m + 1 := by omega
      zify [h1]
      ring
  · induction n with
    | zero =>
      have h0 : (turanGraph 0 r).edgeFinset = ∅ := by
        ext e
        induction e using Sym2.ind with | _ a _ => exact Fin.elim0 a
      simp [turanNumber, h0]
    | succ m ih =>
      rw [turanNumber_succ m r hr]
      let q := m / r
      let rem := m % r
      have hdiv_le : q ≤ m := Nat.div_le_self m r
      have hm_eq : m = r * q + rem := (Nat.div_add_mod m r).symm
      have hrem_lt : rem < r := Nat.mod_lt m hr
      by_cases hrem_top : rem + 1 = r
      · have hsucc_eq : m + 1 = r * (q + 1) := by
          rw [mul_add_one]
          omega
        have hdiv_succ : (m + 1) / r = q + 1 := by
          rw [hsucc_eq, Nat.mul_div_right _ hr]
        have hmod_succ : (m + 1) % r = 0 := by
          rw [hsucc_eq, Nat.mul_mod_right]
        rw [hdiv_succ, hmod_succ]
        change 2 * (turanNumber m r + (m - q)) + (q + 1) * (m + 1 + 0) + 0 = (m + 1) ^ 2
        have h2t : 2 * turanNumber m r + q * (m + rem) + rem = m ^ 2 := ih
        have hrem_topZ : (rem : ℤ) + 1 = r := by exact_mod_cast hrem_top
        have hm_eqZ : (m : ℤ) = r * q + rem := by exact_mod_cast hm_eq
        zify [hdiv_le] at h2t ⊢
        nlinarith [hrem_topZ, hm_eqZ]
      · have hrem_lt' : rem + 1 < r := by omega
        have hsucc_eq : m + 1 = r * q + (rem + 1) := by omega
        have hdiv_succ : (m + 1) / r = q := by
          rw [hsucc_eq, Nat.mul_add_div hr, Nat.div_eq_of_lt hrem_lt', add_zero]
        have hmod_succ : (m + 1) % r = rem + 1 := by
          rw [hsucc_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt']
        rw [hdiv_succ, hmod_succ]
        change 2 * (turanNumber m r + (m - q)) + q * (m + 1 + (rem + 1)) + (rem + 1) =
          (m + 1) ^ 2
        have h2t : 2 * turanNumber m r + q * (m + rem) + rem = m ^ 2 := ih
        have hm_eqZ : (m : ℤ) = r * q + rem := by exact_mod_cast hm_eq
        zify [hdiv_le] at h2t ⊢
        nlinarith [hm_eqZ]

/-- Remainder-weighted identity for Turán numbers:
`2 * r * turanNumber n r + (n % r) * (r - n % r) = (r - 1) * n ^ 2` for `0 < r`. -/
theorem two_mul_mul_turanNumber_add_mod_eq (n : ℕ) {r : ℕ} (hr : 0 < r) :
    2 * r * turanNumber n r + (n % r) * (r - n % r) = (r - 1) * n ^ 2 := by
  have h2 := two_mul_turanNumber_eq n r
  have hmod_le : n % r ≤ r := (Nat.mod_lt n hr).le
  have h1_le : 1 ≤ r := hr
  have hdiv : r * (n / r) + n % r = n := Nat.div_add_mod n r
  have hdivZ : (r : ℤ) * (n / r) + n % r = n := by exact_mod_cast hdiv
  zify [hmod_le, h1_le] at h2 ⊢
  nlinarith [hdivZ]

/-- Strict quadratic bound comparing `2 * turanNumber n (r + 1)` against
`n.choose 2 + turanNumber n r + 2` for `2 ≤ r` and `r + 2 ≤ n`. -/
theorem two_mul_turanNumber_succ_lt {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n) :
    2 * turanNumber n (r + 1) < n.choose 2 + turanNumber n r + 2 := by
  have hr_pos : 0 < r := by omega
  have hup : 2 * (r + 1) * turanNumber n (r + 1) ≤ r * n ^ 2 := by
    simpa [Nat.add_sub_cancel] using (mul_turanNumber_le (n := n) (r := r + 1))
  have hlow := two_mul_mul_turanNumber_add_mod_eq n hr_pos
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self n).two_dvd,
      Nat.mul_div_cancel_left _ zero_lt_two]
  obtain ⟨q, m, hqm, hm_lt, hq_eq, hm_eq⟩ :
      ∃ q m, r * q + m = n ∧ m < r ∧ q = n / r ∧ m = n % r :=
    ⟨n / r, n % r, Nat.div_add_mod n r, Nat.mod_lt n hr_pos, rfl, rfl⟩
  rw [← hm_eq] at hlow
  have h1_le_n : 1 ≤ n := by omega
  have h1_le_r : 1 ≤ r := by omega
  have hm_le_r : m ≤ r := hm_lt.le
  suffices hscaled :
      2 * r * (r + 1) * (2 * turanNumber n (r + 1)) <
        2 * r * (r + 1) * (n.choose 2 + turanNumber n r + 2) from
    Nat.lt_of_mul_lt_mul_left hscaled
  have hpos_core :
      ((r : ℤ) - 1) * (n : ℤ) ^ 2 - (r : ℤ) * (r + 1) * n -
        (r + 1) * m * ((r : ℤ) - m) + 4 * r * (r + 1) > 0 := by
    have hid :
        ((r : ℤ) - 1) * (n : ℤ) ^ 2 - (r : ℤ) * (r + 1) * n -
          (r + 1) * m * ((r : ℤ) - m) + 4 * r * (r + 1) =
        (r : ℤ) ^ 2 * q * ((r - 1) * q - (r + 1)) +
          2 * r * m * (m + (r - 1) * q - (r + 1)) + 4 * r * (r + 1) := by
      have hqmZ : (r : ℤ) * q + m = n := by exact_mod_cast hqm
      rw [← hqmZ]
      ring
    rw [hid]
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have hq0' : q = 0 := by omega
      rw [hq0', mul_zero, zero_add] at hqm
      omega
    have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
    have hmZ : (0 : ℤ) ≤ m := by positivity
    by_cases hq1 : q = 1
    · have hm_ge2 : 2 ≤ m := by
        rw [hq1, mul_one] at hqm
        omega
      have hm_ge2Z : (2 : ℤ) ≤ m := by exact_mod_cast hm_ge2
      have hsub :
          (r : ℤ) ^ 2 * q * ((r - 1) * q - (r + 1)) +
            2 * r * m * (m + (r - 1) * q - (r + 1)) + 4 * r * (r + 1) =
          2 * (r : ℤ) ^ 2 + 4 * r + 2 * r * m * (m - 2) := by
        rw [hq1]
        push_cast
        ring
      rw [hsub]
      have hm2_nonneg : (0 : ℤ) ≤ m - 2 := by linarith
      have hterm : (0 : ℤ) ≤ 2 * r * m * (m - 2) := by positivity
      nlinarith
    · have hq2 : 2 ≤ q := by omega
      by_cases hcond : r + 1 ≤ (r - 1) * q
      · have hcondZ : (r : ℤ) + 1 ≤ (r - 1) * q := by exact_mod_cast hcond
        have ha : (0 : ℤ) ≤ (r - 1) * q - (r + 1) := by linarith
        have hb : (0 : ℤ) ≤ m + (r - 1) * q - (r + 1) := by linarith
        have h1 : (0 : ℤ) ≤ (r : ℤ) ^ 2 * q * ((r - 1) * q - (r + 1)) := by positivity
        have h2 : (0 : ℤ) ≤ 2 * r * m * (m + (r - 1) * q - (r + 1)) := by positivity
        nlinarith
      · have hr2 : r = 2 := by
          by_contra hne
          have hr3 : 3 ≤ r := by omega
          have hle_mul : r + 1 ≤ (r - 1) * q := by
            calc r + 1 ≤ (r - 1) * 2 := by omega
              _ ≤ (r - 1) * q := Nat.mul_le_mul_left _ hq2
          exact hcond hle_mul
        have hq2' : q = 2 := by
          have : ¬ (2 + 1 ≤ (2 - 1) * q) := by simpa [hr2] using hcond
          omega
        rw [hr2, hq2']
        have hm01 : m = 0 ∨ m = 1 := by
          rw [hr2] at hm_lt
          omega
        rcases hm01 with rfl | rfl <;> norm_num
  zify [h1_le_n, h1_le_r, hm_le_r] at hup hlow hchoose ⊢
  have hrZ : (0 : ℤ) ≤ r := by positivity
  have hup' := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℤ) ≤ 2 * r)
  have hlow' : 2 * (r : ℤ) * (r + 1) * turanNumber n r =
      (r + 1) * ((r - 1) * n ^ 2 - m * (r - m)) := by
    linear_combination (r + 1 : ℤ) * hlow
  have hch' : 2 * (r : ℤ) * (r + 1) * n.choose 2 = r * (r + 1) * n * (n - 1) := by
    linear_combination (r * (r + 1) : ℤ) * hchoose
  ring_nf at hup' hlow' hch' hpos_core ⊢
  linarith

private lemma two_mul_turanNumber_succ_lt_two_mul_add_one {r : ℕ} (hr : 2 ≤ r) :
    2 * turanNumber (2 * r) (r + 1) < (2 * r).choose 2 + turanNumber (2 * r) r + 1 := by
  have hr_pos : 0 < r := by omega
  have hr1_pos : 0 < r + 1 := by omega
  have h1 := two_mul_turanNumber_eq (2 * r) r
  have h2 := two_mul_turanNumber_eq (2 * r) (r + 1)
  have hdiv1 : (2 * r) / r = 2 := Nat.mul_div_left 2 hr_pos
  have hmod1 : (2 * r) % r = 0 := Nat.mul_mod_left 2 r
  have h2r_eq : 2 * r = (r + 1) * 1 + (r - 1) := by omega
  have hdiv2 : (2 * r) / (r + 1) = 1 := by
    nth_rw 1 [h2r_eq]
    rw [Nat.mul_add_div hr1_pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod2 : (2 * r) % (r + 1) = r - 1 := by
    nth_rw 1 [h2r_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv1, hmod1] at h1
  rw [hdiv2, hmod2] at h2
  have hchoose : 2 * (2 * r).choose 2 = (2 * r) * (2 * r - 1) := by
    rw [Nat.choose_two_right, ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self _).two_dvd,
      Nat.mul_div_cancel_left _ zero_lt_two]
  have h1_le_r : 1 ≤ r := by omega
  have h1_le_2r : 1 ≤ 2 * r := by omega
  zify [h1_le_r, h1_le_2r] at h1 h2 hchoose ⊢
  linarith

private lemma turanNumber_diag_eq {k : ℕ} (hk : 4 ≤ k) :
    turanNumber k (k - 2) = k.choose 2 - 2 := by
  have hchoose : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self k).two_dvd,
      Nat.mul_div_cancel_left _ zero_lt_two]
  have h1_le_k : 1 ≤ k := by omega
  have h2_le_choose : 2 ≤ k.choose 2 := by
    have : 2 * 2 ≤ 2 * k.choose 2 := by
      rw [hchoose]
      have : 4 * 3 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
      omega
    omega
  by_cases hk4 : k = 4
  · subst hk4
    have h2t := two_mul_turanNumber_eq 4 2
    norm_num [Nat.choose_two_right] at h2t ⊢
    omega
  · have hk5 : 5 ≤ k := by omega
    have hr_pos : 0 < k - 2 := by omega
    have hk_eq : k = (k - 2) * 1 + 2 := by omega
    have hdiv : k / (k - 2) = 1 := by
      nth_rw 1 [hk_eq]
      rw [Nat.mul_add_div hr_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : k % (k - 2) = 2 := by
      nth_rw 1 [hk_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2t := two_mul_turanNumber_eq k (k - 2)
    rw [hdiv, hmod] at h2t
    zify [h1_le_k, h2_le_choose] at h2t hchoose ⊢
    linarith

end TuranColoringAndIdentities

/-! ### 4. Edge-Plus-Color Thresholds for Cliques and Exact Anti-Ramsey Numbers -/

section AntiRamseyCliques

private lemma isRainbow_of_multiColors_eq_empty {V K : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq K] {C : G.EdgeLabeling K} (h : #C.multiColors = 0) :
    Function.Injective C := by
  intro e₁ e₂ heq
  by_contra hne
  have hmem : C e₁ ∈ C.colorFinset := EdgeLabeling.mem_colorFinset_iff.mpr ⟨e₁, rfl⟩
  have hcard2 : 2 ≤ ({e : G.edgeSet | C e = C e₁}).ncard := by
    have h1lt : 1 < ({e : G.edgeSet | C e = C e₁}).ncard :=
      (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨e₁, rfl, e₂, heq.symm, hne⟩
    omega
  have hmulti : C e₁ ∈ C.multiColors :=
    EdgeLabeling.mem_multiColors_iff.mpr ⟨hmem, hcard2⟩
  rw [Finset.card_eq_zero.mp h] at hmulti
  exact Finset.notMem_empty _ hmulti

private lemma cliqueFree_of_isRainbow_of_not_hasRainbowClique {V K : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling K} (hR : Function.Injective C) {k : ℕ}
    (hno : ¬ C.HasRainbowClique k) :
    G.CliqueFree k := by
  intro s hs
  exact hno (EdgeLabeling.hasRainbowClique_iff_exists_isNClique.mpr
    ⟨s, hs, hR.comp (Hom.mapEdgeSet.injective _ Subtype.val_injective)⟩)

private lemma isRainbow_induce_compl_of_multiColors_eq_singleton {V K : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq K] {C : G.EdgeLabeling K} {α : K} {w : V}
    (hmulti : C.multiColors = {α}) (hsat : α ∈ C.saturatedColors {w}) :
    Function.Injective (C.pullback (Embedding.induce ({w}ᶜ : Set V)).toHom) := by
  let ι : G.induce ({w}ᶜ : Set V) →g G := (Embedding.induce ({w}ᶜ : Set V)).toHom
  intro e₁ e₂ heq
  by_contra hne
  have hinj_map : Function.Injective ι.mapEdgeSet :=
    Hom.mapEdgeSet.injective ι Subtype.val_injective
  have hne_map : ι.mapEdgeSet e₁ ≠ ι.mapEdgeSet e₂ := hinj_map.ne hne
  let r := C (ι.mapEdgeSet e₁)
  have hr_mem : r ∈ C.colorFinset := EdgeLabeling.mem_colorFinset_iff.mpr ⟨ι.mapEdgeSet e₁, rfl⟩
  have hcard2 : 2 ≤ ({e : G.edgeSet | C e = r}).ncard := by
    have h1lt : 1 < ({e : G.edgeSet | C e = r}).ncard :=
      (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨ι.mapEdgeSet e₁, rfl, ι.mapEdgeSet e₂,
        heq.symm, hne_map⟩
    omega
  have hr_multi : r ∈ C.multiColors :=
    EdgeLabeling.mem_multiColors_iff.mpr ⟨hr_mem, hcard2⟩
  rw [hmulti, Finset.mem_singleton] at hr_multi
  obtain ⟨u, hu, hue⟩ := hsat.2 (ι.mapEdgeSet e₁) hr_multi
  rw [Set.mem_singleton_iff] at hu
  subst hu
  obtain ⟨x, hx⟩ := e₁
  induction x using Sym2.ind with | _ a b =>
  simp only [ι, Hom.mapEdgeSet_coe, RelEmbedding.coe_toRelHom, Embedding.induce,
    Embedding.comap_apply, Function.Embedding.coe_subtype, Sym2.map_mk, Sym2.mem_iff] at hue
  rcases hue with h1 | h2
  · exact a.property (h1 ▸ Set.mem_singleton u)
  · exact b.property (h2 ▸ Set.mem_singleton u)

private lemma arith_s_zero {n n' q t D M : ℕ} (hn : n = n' + 1) (hn2 : 2 ≤ n)
    (hq1 : 1 ≤ q) (hqn : q - 1 ≤ n') (h2t : 2 * t + q * n = n ^ 2)
    (hcomb : n * (n + (n' - (q - 1)) + D) + M ≤ n * n' + 2 * t + 4 + 2 * D) :
    n + (n - 2) * D + M ≤ 4 := by
  have hnZ : (n' : ℤ) = (n : ℤ) - 1 := by omega
  zify [hn2, hq1, hqn] at h2t hcomb ⊢
  rw [hnZ] at hcomb
  nlinarith

private lemma arith_s_pos {n n' q s t D M : ℕ} (hn : n = n' + 1) (hn2 : 2 ≤ n)
    (hqn : q ≤ n') (h2t : 2 * t + q * (n + s) + s = n ^ 2)
    (hcomb : n * (n + (n' - q) + D) + M ≤ n * n' + 2 * t + 4 + 2 * D) :
    s * (q + 1) + (n - 2) * D + M ≤ 4 := by
  have hnZ : (n' : ℤ) = (n : ℤ) - 1 := by omega
  zify [hn2, hqn] at h2t hcomb ⊢
  rw [hnZ] at hcomb
  nlinarith

private lemma arith_q2_s1 {n n' t : ℕ} (hn : n = n' + 1) (h2n' : 2 ≤ n')
    (h2t : 2 * t + 2 * (n + 1) + 1 = n ^ 2) :
    n * (n + (n' - 2)) + 1 = n * n' + 2 * t + 4 := by
  have hnZ : (n' : ℤ) = (n : ℤ) - 1 := by omega
  zify [h2n'] at h2t ⊢
  rw [hnZ]
  nlinarith

private lemma hasRainbowClique_of_turanNumber_le_aux {K : Type*} [DecidableEq K] (k : ℕ)
    (hk : 4 ≤ k) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
      (C : G.EdgeLabeling K),
      Fintype.card V = n → k ≤ n →
      n.choose 2 + turanNumber n (k - 2) + 2 ≤ #G.edgeFinset + #C.colorFinset →
      C.HasRainbowClique k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ C hcard hkn hle
    classical
    let r := k - 2
    have hr : 2 ≤ r := by omega
    have hr_pos : 0 < r := by omega
    change n.choose 2 + turanNumber n r + 2 ≤ #G.edgeFinset + #C.colorFinset at hle
    by_cases heq_nk : n = k
    · subst heq_nk
      have hdiag : turanNumber n r = n.choose 2 - 2 := turanNumber_diag_eq hk
      have h2_le_choose : 2 ≤ n.choose 2 := by
        have hchoose2 : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self n).two_dvd,
            Nat.mul_div_cancel_left _ zero_lt_two]
        have : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hk (by omega)
        omega
      have hG_le : #G.edgeFinset ≤ n.choose 2 := hcard ▸ G.card_edgeFinset_le_card_choose_two
      have hC_le : #C.colorFinset ≤ #G.edgeFinset := C.card_colorFinset_le_card_edgeFinset
      have hG_eq : #G.edgeFinset = n.choose 2 := by omega
      have hC_eq : #C.colorFinset = #G.edgeFinset := by omega
      have htop_eq : G = ⊤ := by
        rw [← edgeFinset_inj]
        refine Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) ?_
        have htop_card : #(⊤ : SimpleGraph V).edgeFinset = n.choose 2 := by
          rw [card_edgeFinset_top_eq_card_choose_two, hcard]
        omega
      have hR : Function.Injective C := by
        have himg : #(Finset.univ.image C) = #(Finset.univ : Finset G.edgeSet) := by
          rw [← EdgeLabeling.colorFinset_def, hC_eq, Finset.card_univ, ← edgeFinset_card]
        have hinjOn := Finset.card_image_iff.mp himg
        intro e₁ e₂ he
        exact hinjOn (Finset.mem_univ e₁) (Finset.mem_univ e₂) he
      let eqv : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
      let fHom : (⊤ : SimpleGraph (Fin n)) →g G :=
        { toFun := eqv
          map_rel' := fun {a b} hab ↦ by
            rw [htop_eq, top_adj]
            exact eqv.injective.ne hab }
      exact ⟨fHom.toCopy eqv.injective,
        hR.comp (Hom.mapEdgeSet.injective _ (fHom.toCopy eqv.injective).injective)⟩
    · have hkn_lt : k < n := by omega
      have hn5 : 5 ≤ n := by omega
      have hrn : r + 2 ≤ n := by omega
      obtain ⟨n', hn_succ⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hk_le_n' : k ≤ n' := by omega
      let D := (#G.edgeFinset + #C.colorFinset) - (n.choose 2 + turanNumber n r + 2)
      have htot : #G.edgeFinset + #C.colorFinset = n.choose 2 + turanNumber n r + 2 + D := by
        omega
      by_contra hno
      have hchoose_succ : n.choose 2 = n'.choose 2 + n' := by
        nth_rw 1 [hn_succ]
        rw [Nat.choose_succ_succ n' 1, Nat.choose_one_right, add_comm]
      have hturan_succ : turanNumber n r = turanNumber n' r + (n' - n' / r) := by
        nth_rw 1 [hn_succ]
        exact turanNumber_succ n' r hr_pos
      have hv_bound : ∀ v : V, n + (n' - n' / r) + D ≤ G.degree v + C.saturatedColorCount {v} := by
        intro v
        let Vv := ({v}ᶜ : Set V)
        let Gv := G.induce Vv
        let Cv := C.pullback (Embedding.induce Vv).toHom
        have hcard_v : Fintype.card Vv = n' := by
          change Fintype.card ({v}ᶜ : Set V) = n'
          rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton,
            Finset.card_compl, Finset.card_singleton, hcard, hn_succ, Nat.add_sub_cancel]
        have hEdge_v : #Gv.edgeFinset + G.degree v = #G.edgeFinset := by
          convert card_edgeFinset_induce_compl_add_degree G v
        have hCol_v : #C.colorFinset = #Cv.colorFinset + C.saturatedColorCount {v} := by
          convert C.card_colorFinset_eq_add_saturatedColorCount {v}
        have hno_v : ¬ Cv.HasRainbowClique k :=
          fun h ↦ hno (h.pullback_of_injective Subtype.val_injective)
        have hlt_v : #Gv.edgeFinset + #Cv.colorFinset < n'.choose 2 + turanNumber n' r + 2 := by
          by_contra hge
          push Not at hge
          exact hno_v (ih n' (by omega) Cv hcard_v hk_le_n' hge)
        omega
      have hsum_deg : ∑ v : V, G.degree v = 2 * #G.edgeFinset := by
        convert G.sum_degrees_eq_twice_card_edges
      have hsum_sat := C.sum_saturatedColorCount_singleton_add_card_multiColors_le
      have hsum_v :
          n * (n + (n' - n' / r) + D) ≤ ∑ v : V, (G.degree v + C.saturatedColorCount {v}) := by
        calc n * (n + (n' - n' / r) + D)
            = ∑ _v : V, (n + (n' - n' / r) + D) := by
                rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
          _ ≤ ∑ v : V, (G.degree v + C.saturatedColorCount {v}) :=
                Finset.sum_le_sum fun v _ ↦ hv_bound v
      have hsum_eq :
          ∑ v : V, (G.degree v + C.saturatedColorCount {v}) =
            2 * #G.edgeFinset + ∑ v : V, C.saturatedColorCount {v} := by
        rw [Finset.sum_add_distrib, hsum_deg]
      have h2choose : 2 * n.choose 2 = n * n' := by
        rw [Nat.choose_two_right, ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self n).two_dvd,
          Nat.mul_div_cancel_left _ zero_lt_two, hn_succ, Nat.add_sub_cancel]
      have hcomb :
          n * (n + (n' - n' / r) + D) + #C.multiColors ≤
            n * n' + 2 * turanNumber n r + 4 + 2 * D := by
        omega
      obtain ⟨q, s, hqs, hs_lt, hq_eq, hm_eq⟩ :
          ∃ q s, r * q + s = n ∧ s < r ∧ q = n / r ∧ s = n % r :=
        ⟨n / r, n % r, Nat.div_add_mod n r, Nat.mod_lt n hr_pos, rfl, rfl⟩
      have h2t := two_mul_turanNumber_eq n r
      rw [← hq_eq, ← hm_eq] at h2t
      by_cases hs0 : s = 0
      · rw [hs0, add_zero] at hqs h2t
        have hq_pos : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
          rw [hq0, mul_zero] at hqs
          omega
        have hn'_eq : n' = r * (q - 1) + (r - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          have hle_rq : r ≤ r * q := Nat.le_mul_of_pos_right r hq_pos
          omega
        have hn'_div : n' / r = q - 1 := by
          rw [hn'_eq, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt (by omega), add_zero]
        have hq_le_n' : q - 1 ≤ n' := by
          rw [← hn'_div]
          exact Nat.div_le_self n' r
        rw [hn'_div] at hcomb
        have hcontra := arith_s_zero hn_succ (by omega) hq_pos hq_le_n' h2t hcomb
        omega
      · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs0
        have hn'_eq : n' = r * q + (s - 1) := by omega
        have hn'_div : n' / r = q := by
          rw [hn'_eq, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt (by omega), add_zero]
        have hq_le_n' : q ≤ n' := by
          rw [← hn'_div]
          exact Nat.div_le_self n' r
        rw [hn'_div] at hcomb
        have hkey := arith_s_pos hn_succ (by omega) hq_le_n' h2t hcomb
        have hq_ge2 : 2 ≤ q := by
          rcases eq_or_ne q 0 with rfl | hq0
          · rw [mul_zero, zero_add] at hqs
            omega
          · rcases eq_or_ne q 1 with rfl | hq1
            · rw [mul_one] at hqs
              have hs_ge3 : 3 ≤ s := by omega
              have hbig : 6 ≤ s * (1 + 1) := by omega
              omega
            · omega
        have hs1 : s = 1 := by
          by_contra hs_ne1
          have hs2 : 2 ≤ s := by omega
          have hbig : 2 * 3 ≤ s * (q + 1) := Nat.mul_le_mul hs2 (by omega)
          omega
        have hq23 : q = 2 ∨ q = 3 := by
          rw [hs1, one_mul] at hkey
          omega
        rcases hq23 with rfl | rfl
        · rw [hs1, one_mul] at hkey
          have hD0 : D = 0 := by
            by_contra hD
            have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD
            have hbig : (n - 2) * 1 ≤ (n - 2) * D := Nat.mul_le_mul_left _ hD1
            omega
          have hmulti01 : #C.multiColors = 0 ∨ #C.multiColors = 1 := by omega
          rcases hmulti01 with hm0 | hm1
          · have hR := isRainbow_of_multiColors_eq_empty hm0
            have hcf : G.CliqueFree (r + 2) := by
              convert cliqueFree_of_isRainbow_of_not_hasRainbowClique hR hno using 2
              omega
            have htur : #G.edgeFinset ≤ turanNumber n (r + 1) := by
              convert hcf.card_edgeFinset_le
              exact hcard.symm
            have hC_eq : #C.colorFinset = #G.edgeFinset := C.card_colorFinset_eq_of_injective hR
            have hlt_tur := two_mul_turanNumber_succ_lt hr hrn
            omega
          · obtain ⟨α, hmulti_eq⟩ := Finset.card_eq_one.mp hm1
            have hn_eq : n = 2 * r + 1 := by omega
            have hn'_eq' : n' = 2 * r := by omega
            rw [hs1] at h2t
            have hid_sum := arith_q2_s1 hn_succ (by omega) h2t
            have hsum_v' :
                n * (n + (n' - 2)) ≤ ∑ v : V, (G.degree v + C.saturatedColorCount {v}) := by
              simpa [hn'_div, hD0] using hsum_v
            have hsat_sum_eq :
                ∑ v : V, (G.degree v + C.saturatedColorCount {v}) = n * (n + (n' - 2)) := by
              omega
            have hsat_eq_double :
                ∑ v : V, C.saturatedColorCount {v} = 2 * #C.colorFinset - #C.multiColors := by
              omega
            obtain ⟨w, hwsat⟩ :=
              C.exists_singleton_saturatedColors_of_multiColors_eq_singleton
                hsat_eq_double hmulti_eq
            have hw_deg_sat : G.degree w + C.saturatedColorCount {w} = n + (n' - 2) := by
              have hsum_const :
                  ∑ _v : V, (n + (n' - 2)) =
                    ∑ v : V, (G.degree v + C.saturatedColorCount {v}) := by
                rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, hsat_sum_eq]
              have hv_bound' : ∀ v : V, n + (n' - 2) ≤ G.degree v + C.saturatedColorCount {v} := by
                intro v
                simpa [hn'_div, hD0] using hv_bound v
              have hall := (Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hv_bound' v)).mp hsum_const
              exact (hall w (Finset.mem_univ w)).symm
            let Vw := ({w}ᶜ : Set V)
            let Gw := G.induce Vw
            let Cw := C.pullback (Embedding.induce Vw).toHom
            have hRw : Function.Injective Cw :=
              isRainbow_induce_compl_of_multiColors_eq_singleton hmulti_eq hwsat
            have hno_w : ¬ Cw.HasRainbowClique k :=
              fun h ↦ hno (h.pullback_of_injective Subtype.val_injective)
            have hcf_w : Gw.CliqueFree (r + 2) := by
              convert cliqueFree_of_isRainbow_of_not_hasRainbowClique hRw hno_w using 2
              omega
            have hcard_w : Fintype.card Vw = 2 * r := by
              change Fintype.card ({w}ᶜ : Set V) = 2 * r
              rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton,
                Finset.card_compl, Finset.card_singleton, hcard, hn_eq]
              omega
            have htur_w : #Gw.edgeFinset ≤ turanNumber (2 * r) (r + 1) := by
              convert hcf_w.card_edgeFinset_le
              exact hcard_w.symm
            have hEdge_w : #Gw.edgeFinset + G.degree w = #G.edgeFinset := by
              convert card_edgeFinset_induce_compl_add_degree G w
            have hCol_w : #C.colorFinset = #Cw.colorFinset + C.saturatedColorCount {w} := by
              convert C.card_colorFinset_eq_add_saturatedColorCount {w}
            have hCw_eq : #Cw.colorFinset = #Gw.edgeFinset :=
              Cw.card_colorFinset_eq_of_injective hRw
            have h2r_div : (2 * r) / r = 2 := Nat.mul_div_left 2 hr_pos
            have hrem_sum :
                #Gw.edgeFinset + #Cw.colorFinset =
                  (2 * r).choose 2 + turanNumber (2 * r) r + 1 := by
              rw [hn'_eq'] at hchoose_succ hturan_succ hw_deg_sat
              rw [h2r_div] at hturan_succ
              omega
            have hlt_w := two_mul_turanNumber_succ_lt_two_mul_add_one hr
            omega
        · rw [hs1, one_mul] at hkey
          have hm0 : #C.multiColors = 0 := by omega
          have hR := isRainbow_of_multiColors_eq_empty hm0
          have hcf : G.CliqueFree (r + 2) := by
            convert cliqueFree_of_isRainbow_of_not_hasRainbowClique hR hno using 2
            omega
          have htur : #G.edgeFinset ≤ turanNumber n (r + 1) := by
            convert hcf.card_edgeFinset_le
            exact hcard.symm
          have hC_eq : #C.colorFinset = #G.edgeFinset := C.card_colorFinset_eq_of_injective hR
          have hlt_tur := two_mul_turanNumber_succ_lt hr hrn
          omega

/-- **Xu–Hu–Wang–Zhang (2016), Theorem 6**: for `4 ≤ k ≤ Fintype.card V`, any graph `G` on `V`
and edge labeling `C` satisfying
`(Fintype.card V).choose 2 + turanNumber (Fintype.card V) (k - 2) + 2 ≤ #G.edgeFinset +
#C.colorFinset` contains a rainbow `k`-clique. -/
theorem EdgeLabeling.hasRainbowClique_of_turanNumber_le {V K : Type*} {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] [DecidableEq K] (C : G.EdgeLabeling K)
    {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ Fintype.card V)
    (hle : (Fintype.card V).choose 2 + turanNumber (Fintype.card V) (k - 2) + 2 ≤
      #G.edgeFinset + #C.colorFinset) :
    C.HasRainbowClique k :=
  hasRainbowClique_of_turanNumber_le_aux k hk (Fintype.card V) C rfl hkn hle

/-- **Montellano-Ballesteros & Neumann-Lara (2005)**: for `4 ≤ k ≤ n`,
`rainbowNumber (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k)) = turanNumber n (k - 2) + 2`.
-/
theorem rainbowNumber_top_fin_eq {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) :
    rainbowNumber (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k)) =
      turanNumber n (k - 2) + 2 := by
  refine le_antisymm ?_ (turanNumber_add_two_le_rainbowNumber hk hkn)
  rw [rainbowNumber_le_iff]
  intro C hC
  have hEdge : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hle : (Fintype.card (Fin n)).choose 2 + turanNumber (Fintype.card (Fin n)) (k - 2) + 2 ≤
      #(⊤ : SimpleGraph (Fin n)).edgeFinset + #C.colorFinset := by
    rw [Fintype.card_fin, hEdge]
    omega
  exact EdgeLabeling.hasRainbowClique_of_turanNumber_le C hk (by simpa using hkn) hle

/-- **Xu–Hu–Wang–Zhang (2016), Corollary 1**: for `3 ≤ k ≤ Fintype.card V`, any graph `G` on `V`
and edge labeling `C` satisfying
`(Fintype.card V).choose 2 + rainbowNumber (⊤ : SimpleGraph (Fin (Fintype.card V)))
(⊤ : SimpleGraph (Fin k)) ≤ #G.edgeFinset + #C.colorFinset` contains a rainbow `k`-clique. -/
theorem EdgeLabeling.hasRainbowClique_of_rainbowNumber_le {V K : Type*} {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] [DecidableEq K] (C : G.EdgeLabeling K)
    {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ Fintype.card V)
    (hle : (Fintype.card V).choose 2 +
        rainbowNumber (⊤ : SimpleGraph (Fin (Fintype.card V))) (⊤ : SimpleGraph (Fin k)) ≤
      #G.edgeFinset + #C.colorFinset) :
    C.HasRainbowClique k := by
  by_cases hk3 : k = 3
  · subst hk3
    have hpos : 0 < Fintype.card V := by omega
    have h3 : rainbowNumber (⊤ : SimpleGraph (Fin (Fintype.card V)))
        (⊤ : SimpleGraph (Fin 3)) = Fintype.card V :=
      rainbowNumber_top_fin_three hkn
    rw [h3] at hle
    have hchoose : (Fintype.card V + 1).choose 2 = (Fintype.card V).choose 2 + Fintype.card V := by
      rw [Nat.choose_succ_succ (Fintype.card V) 1, Nat.choose_one_right, add_comm]
    exact C.hasRainbowClique_three_of_choose_le hpos (hchoose ▸ hle)
  · have hk4 : 4 ≤ k := by omega
    rw [rainbowNumber_top_fin_eq hk4 hkn, ← add_assoc] at hle
    exact C.hasRainbowClique_of_turanNumber_le hk4 hkn hle

end AntiRamseyCliques

/-! ### 5. Concrete Benchmarks and Sharpness Witnesses on K₄ -/

section Witnesses

/-- Exact anti-Ramsey number of `K_4` in `K_4`:
`rainbowNumber (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) = 6`. -/
theorem rainbowNumber_top_fin_four_four :
    rainbowNumber (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) = 6 := by
  rw [rainbowNumber_top_fin_eq (by decide) (by decide)]
  norm_num [turanNumber_two]

/-- The Turán rainbow coloring `turanRainbowColoring 4 4` uses `5` colors (`4 + 1`). -/
theorem card_colorFinset_turanRainbowColoring_four_four :
    #(turanRainbowColoring 4 4).colorFinset = 5 := by
  rw [card_colorFinset_turanRainbowColoring (by decide) (by decide)]
  norm_num [turanNumber_two]

/-- The Turán rainbow coloring `turanRainbowColoring 4 4` contains no rainbow `4`-clique. -/
theorem not_hasRainbowClique_four_turanRainbowColoring_four_four :
    ¬ (turanRainbowColoring 4 4).HasRainbowClique 4 :=
  not_hasRainbowClique_turanRainbowColoring (by decide)

/-- `[Nontrivial]` `K_4` sharpness witness: `rainbowNumber K_4 K_4 = 6`, while
`turanRainbowColoring 4 4` uses `5` colors and contains no rainbow `4`-clique. -/
theorem exists_nontrivial_sharp_antiRamsey_fin_four :
    Nontrivial (Fin 4) ∧
      rainbowNumber (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) = 6 ∧
      #(turanRainbowColoring 4 4).colorFinset = 5 ∧
      ¬ (turanRainbowColoring 4 4).HasRainbowClique 4 :=
  ⟨inferInstance, rainbowNumber_top_fin_four_four,
    card_colorFinset_turanRainbowColoring_four_four,
    not_hasRainbowClique_four_turanRainbowColoring_four_four⟩

/-- `[Nontrivial]` `K_4` rainbow witness: coloring every edge of `⊤ : SimpleGraph (Fin 4)` with
itself uses `6` colors and yields a rainbow `4`-clique via
`EdgeLabeling.hasRainbowClique_of_rainbowNumber_le`. -/
theorem exists_nontrivial_rainbow_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ C : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (Sym2 (Fin 4)),
        #C.colorFinset = 6 ∧ C.HasRainbowClique 4 := by
  let C : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (Sym2 (Fin 4)) := fun e ↦ e.val
  have hcard : #C.colorFinset = 6 := by
    have hinj : Function.Injective C := fun _ _ h ↦ Subtype.ext h
    rw [EdgeLabeling.colorFinset_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hrb : C.HasRainbowClique 4 := by
    have hEdge : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    refine EdgeLabeling.hasRainbowClique_of_rainbowNumber_le C (by decide) (by decide) ?_
    rw [Fintype.card_fin, rainbowNumber_top_fin_four_four, hEdge, hcard]
    decide
  exact ⟨inferInstance, C, hcard, hrb⟩

end Witnesses

end SimpleGraph
