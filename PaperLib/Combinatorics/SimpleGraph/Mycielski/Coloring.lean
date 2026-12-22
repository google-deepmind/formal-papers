module

public import PaperLib.Combinatorics.SimpleGraph.Mycielski.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Clique Preservation, Mycielski's Chromatic Theorem, and Iterated Mycielskians

This module proves the two foundational extremal properties of the Mycielskian
`PaperLib.SimpleGraph.mycielski G` (`μ(G)`, Mycielski 1955) on arbitrary `SimpleGraph V` carriers,
together with the iterated Mycielskian hierarchy `PaperLib.SimpleGraph.iteratedMycielski G m`
(`μ^[m](G)`):

1. **Clique-freeness preservation (`k ≥ 3`)**: `(mycielski G).CliqueFree k ↔ G.CliqueFree k` for
   every `k ≥ 3` (in particular triangle-freeness `k = 3`), sharpness at `k = 2`, and the finite
   clique-number formulas `(mycielski G).cliqueNum = max G.cliqueNum 2`
   (`[Finite V] [Nonempty V]`) and `(mycielski G).cliqueNum = G.cliqueNum` (`[Finite V]`,
   `G ≠ ⊥`).
2. **Mycielski's chromatic theorem**: explicit coloring transforms
   `PaperLib.SimpleGraph.Coloring.mycielskiOption`, `PaperLib.SimpleGraph.Coloring.mycielskiFin`,
   and `PaperLib.SimpleGraph.Coloring.ofMycielskiSucc` establishing
   `G.Colorable k ↔ (mycielski G).Colorable (k + 1)` and the exact `ℕ∞`-valued identity
   `(mycielski G).chromaticNumber = G.chromaticNumber + 1` (together with its `ℕ`-valued
   specialization `toNat_chromaticNumber_mycielski` on `[Finite V]`).
3. **Iterated Mycielskians and triangle-free graphs of arbitrary chromatic number**: the `m`-fold
   iterated Mycielskian `iteratedMycielski G m` of order `2 ^ m * (|V| + 1) - 1`, preserving
   `CliqueFree k` (`k ≥ 3`) and connectedness while shifting chromatic number by `+ m`, yielding
   finite (and connected, for `k ≥ 1`) triangle-free simple graphs of every chromatic number `k`.

## Main declarations

* `PaperLib.SimpleGraph.CliqueFree.of_mycielski`, `PaperLib.SimpleGraph.CliqueFree.mycielski`,
  `PaperLib.SimpleGraph.mycielski_cliqueFree_iff`,
  `PaperLib.SimpleGraph.mycielski_cliqueFree_three_iff`,
  `PaperLib.SimpleGraph.mycielski_cliqueFree_two_iff`,
  `PaperLib.SimpleGraph.cliqueFree_two_bot_fin_one_and_not_mycielski`: clique-freeness preservation
  and sharpness at `k = 2`.
* `PaperLib.SimpleGraph.cliqueNum_mycielski`,
  `PaperLib.SimpleGraph.cliqueNum_mycielski_of_ne_bot`: exact finite clique-number formulas for
  `μ(G)`.
* `PaperLib.SimpleGraph.Coloring.mycielskiOption`, `PaperLib.SimpleGraph.Coloring.mycielskiFin`,
  `PaperLib.SimpleGraph.Coloring.ofMycielskiSucc`, `PaperLib.SimpleGraph.Colorable.mycielski`,
  `PaperLib.SimpleGraph.Colorable.of_mycielski_succ`,
  `PaperLib.SimpleGraph.colorable_iff_mycielski_colorable_succ`: constructive forward and inverse
  proper coloring transforms between `G` and `mycielski G`.
* `PaperLib.SimpleGraph.chromaticNumber_mycielski`,
  `PaperLib.SimpleGraph.toNat_chromaticNumber_mycielski`: Mycielski's theorem
  `χ(μ(G)) = χ(G) + 1`.
* `PaperLib.SimpleGraph.IteratedMycielskiVert`, `PaperLib.SimpleGraph.iteratedMycielski`,
  `PaperLib.SimpleGraph.card_iteratedMycielskiVert`,
  `PaperLib.SimpleGraph.iteratedMycielski_cliqueFree_iff`,
  `PaperLib.SimpleGraph.chromaticNumber_iteratedMycielski`,
  `PaperLib.SimpleGraph.exists_connected_cliqueFree_three_chromaticNumber_eq`,
  `PaperLib.SimpleGraph.exists_cliqueFree_three_chromaticNumber_eq`: iterated Mycielskians and
  Mycielski's triangle-free arbitrary-chromatic-number corollary.
* `PaperLib.SimpleGraph.cliqueFree_three_mycielski_cycleGraph_five`,
  `PaperLib.SimpleGraph.chromaticNumber_mycielski_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_cliqueFree_three_mycielski_top_fin_three`: triangle-freeness and
  chromatic number `4` of the Grötzsch graph `μ(C₅)`, and a triangle-containing negative witness
  `μ(K₃)`.

## References

* J. Mycielski, *Sur le coloriage des graphes*, Colloq. Math. **3** (1955), no. 2, 161–162,
  `doi:10.4064/cm-3-2-161-162`.
* M. Larsen, J. Propp, and D. Ullman, *The fractional chromatic number of Mycielski's graphs*,
  J. Graph Theory **19** (1995), no. 3, 411–416, `doi:10.1002/jgt.3190190313`.
* G. J. Chang, L. Huang, and X. Zhu, *Circular chromatic numbers of Mycielski's graphs*, Discrete
  Math. **205** (1999), no. 1–3, 23–37, `doi:10.1016/s0012-365x(99)00033-3`.
* G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  `doi:10.1201/9780429438868`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  `doi:10.1007/978-1-84628-970-5`.
* Johan Kok, Susanth C, Sunny Joseph Kalayathankal, *A note on the Brush Numbers of Mycielski
  Graphs, $\mu(G)$*, arXiv:1501.03623 (2015) (source licensed under CC BY 3.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Clique-Freeness Preservation and Finite Clique Number -/

section Cliques

variable {V : Type*} {G : SimpleGraph V}

/-- If `mycielski G` is `k`-clique-free, then its induced subgraph `G` is `k`-clique-free. -/
theorem CliqueFree.of_mycielski {k : ℕ} (h : (mycielski G).CliqueFree k) : G.CliqueFree k :=
  h.comap (mycielskiOrigEmbedding G).isContained

/-- Project a non-apex vertex of `MycielskiVert V` back to its underlying vertex in `V`. -/
private def projNonApex : (x : MycielskiVert V) → x ≠ .apex → V
  | .orig v, _ => v
  | .shadow v, _ => v
  | .apex, h => (h rfl).elim

private lemma adj_projNonApex {x y : MycielskiVert V} (hx : x ≠ .apex) (hy : y ≠ .apex)
    (hadj : (mycielski G).Adj x y) : G.Adj (projNonApex x hx) (projNonApex y hy) := by
  cases x with
  | orig u =>
    cases y with
    | orig v => exact hadj
    | shadow v => exact hadj
    | apex => exact (hy rfl).elim
  | shadow u =>
    cases y with
    | orig v => exact hadj
    | shadow v => exact (not_mycielski_adj_shadow_shadow hadj).elim
    | apex => exact (hy rfl).elim
  | apex => exact (hx rfl).elim

/-- For `k ≥ 3`, if `G` is `k`-clique-free then `mycielski G` is `k`-clique-free. -/
theorem CliqueFree.mycielski {k : ℕ} (hG : G.CliqueFree k) (hk : 3 ≤ k) :
    (mycielski G).CliqueFree k := by
  by_contra hnot
  let f : completeGraph (Fin k) ↪g PaperLib.SimpleGraph.mycielski G :=
    topEmbeddingOfNotCliqueFree hnot
  have hno_apex : ∀ i : Fin k, f i ≠ .apex := by
    intro i hi
    have ⟨a, b, hab, hai, hbi⟩ : ∃ a b : Fin k, a ≠ b ∧ a ≠ i ∧ b ≠ i := by
      let i₀ : Fin k := ⟨0, by omega⟩
      let i₁ : Fin k := ⟨1, by omega⟩
      let i₂ : Fin k := ⟨2, by omega⟩
      have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
      have h02 : i₀ ≠ i₂ := fun h ↦ by simpa [i₀, i₂] using congrArg Fin.val h
      have h12 : i₁ ≠ i₂ := fun h ↦ by simpa [i₁, i₂] using congrArg Fin.val h
      by_cases h0 : i = i₀
      · subst h0; exact ⟨i₁, i₂, h12, h01.symm, h02.symm⟩
      · by_cases h1 : i = i₁
        · subst h1; exact ⟨i₀, i₂, h02, h01, h12.symm⟩
        · exact ⟨i₀, i₁, h01, Ne.symm h0, Ne.symm h1⟩
    have ha_adj : (PaperLib.SimpleGraph.mycielski G).Adj .apex (f a) :=
      hi ▸ f.map_rel_iff.mpr hai.symm
    have hb_adj : (PaperLib.SimpleGraph.mycielski G).Adj .apex (f b) :=
      hi ▸ f.map_rel_iff.mpr hbi.symm
    have hab_adj : (PaperLib.SimpleGraph.mycielski G).Adj (f a) (f b) := f.map_rel_iff.mpr hab
    rcases ha : f a with u | u | _
    · rw [ha] at ha_adj; exact not_mycielski_adj_apex_orig ha_adj
    · rcases hb : f b with v | v | _
      · rw [hb] at hb_adj; exact not_mycielski_adj_apex_orig hb_adj
      · rw [ha, hb] at hab_adj; exact not_mycielski_adj_shadow_shadow hab_adj
      · rw [hb] at hb_adj; exact not_mycielski_adj_apex_apex hb_adj
    · rw [ha] at ha_adj; exact not_mycielski_adj_apex_apex ha_adj
  let g : Fin k → V := fun i ↦ projNonApex (f i) (hno_apex i)
  have hg_adj : ∀ {i j : Fin k}, i ≠ j → G.Adj (g i) (g j) := fun {i j} hij ↦
    adj_projNonApex (hno_apex i) (hno_apex j) (f.map_rel_iff.mpr hij)
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    have hadj : G.Adj (g i) (g j) := hg_adj hne
    rw [hij] at hadj
    exact G.loopless.irrefl (g j) hadj
  let emb : completeGraph (Fin k) ↪g G :=
    { toEmbedding := ⟨g, hg_inj⟩
      map_rel_iff' := fun {i j} ↦
        ⟨fun h hij ↦ by subst hij; exact G.loopless.irrefl (g i) h, hg_adj⟩ }
  exact emb.isContained.not_cliqueFree hG

/-- For every `k ≥ 3`, `mycielski G` is `k`-clique-free if and only if `G` is
`k`-clique-free. -/
theorem mycielski_cliqueFree_iff {k : ℕ} (hk : 3 ≤ k) :
    (mycielski G).CliqueFree k ↔ G.CliqueFree k :=
  ⟨CliqueFree.of_mycielski, fun hG ↦ CliqueFree.mycielski hG hk⟩

/-- `mycielski G` is triangle-free if and only if `G` is triangle-free. -/
@[simp]
theorem mycielski_cliqueFree_three_iff :
    (mycielski G).CliqueFree 3 ↔ G.CliqueFree 3 :=
  mycielski_cliqueFree_iff (by omega)

/-- At `k = 2`, `mycielski G` is `2`-clique-free (edgeless) if and only if `V` is empty. -/
theorem mycielski_cliqueFree_two_iff :
    (mycielski G).CliqueFree 2 ↔ IsEmpty V := by
  rw [cliqueFree_two, mycielski_eq_bot_iff]

/-- Sharpness of `3 ≤ k` in `mycielski_cliqueFree_iff`: `⊥ : SimpleGraph (Fin 1)` is
`2`-clique-free whereas its Mycielskian contains the edge `{.apex, .shadow 0}` and is not
`2`-clique-free. -/
theorem cliqueFree_two_bot_fin_one_and_not_mycielski :
    (⊥ : SimpleGraph (Fin 1)).CliqueFree 2 ∧
      ¬ (mycielski (⊥ : SimpleGraph (Fin 1))).CliqueFree 2 := by
  refine ⟨cliqueFree_bot (by omega), ?_⟩
  rw [mycielski_cliqueFree_two_iff]
  exact not_isEmpty_of_nonempty (Fin 1)

/-- For any finite nonempty vertex type `V`, the clique number of `mycielski G` is
`max G.cliqueNum 2`. -/
theorem cliqueNum_mycielski [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (mycielski G).cliqueNum = max G.cliqueNum 2 := by
  classical
  apply le_antisymm
  · by_contra! hlt
    have hk3 : 3 ≤ (mycielski G).cliqueNum := by omega
    have hG_lt : G.cliqueNum < (mycielski G).cliqueNum := lt_of_le_of_lt (le_max_left _ _) hlt
    have hG_cf : G.CliqueFree (mycielski G).cliqueNum := by
      intro s hs
      have hcard : s.card ≤ G.cliqueNum := hs.isClique.card_le_cliqueNum
      have hseq : s.card = (mycielski G).cliqueNum := hs.card_eq
      omega
    obtain ⟨t, ht⟩ := (mycielski G).exists_isNClique_cliqueNum
    exact (CliqueFree.mycielski hG_cf hk3) t ht
  · refine max_le ?_ ?_
    · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      have hmap : (mycielski G).IsClique (s.map (MycielskiVert.origEmbedding V)) := by
        rw [Finset.coe_map]
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
        exact hs.isClique hu hv (fun huv ↦ hne (congrArg _ huv))
      simpa only [Finset.card_map, hs.card_eq] using hmap.card_le_cliqueNum
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      have hne : (MycielskiVert.apex : MycielskiVert V) ≠ .shadow v₀ := fun h ↦ by cases h
      have hpair : (mycielski G).IsClique ({.apex, .shadow v₀} : Finset (MycielskiVert V)) := by
        rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
        intro _
        exact mycielski_adj_apex_shadow
      simpa only [Finset.card_pair hne] using hpair.card_le_cliqueNum

/-- For any finite simple graph `G ≠ ⊥`, the Mycielskian preserves the clique number:
`(mycielski G).cliqueNum = G.cliqueNum`. -/
theorem cliqueNum_mycielski_of_ne_bot [Finite V] (hG : G ≠ ⊥) :
    (mycielski G).cliqueNum = G.cliqueNum := by
  have hnot_cf2 : ¬ G.CliqueFree 2 := by rwa [cliqueFree_two]
  simp only [CliqueFree, not_forall, not_not] at hnot_cf2
  obtain ⟨s, hs⟩ := hnot_cf2
  have hsc : s.card = 2 := hs.card_eq
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have : Nonempty V := ⟨v₀⟩
  have h2 : 2 ≤ G.cliqueNum := by
    simpa only [hs.card_eq] using hs.isClique.card_le_cliqueNum
  rw [cliqueNum_mycielski G, max_eq_left h2]

end Cliques

/-! ### 2. Mycielski's Chromatic Theorem -/

section Coloring

variable {V : Type*} {G : SimpleGraph V}

/-- Extend a proper `α`-coloring `C` of `G` to a proper `Option α`-coloring of `mycielski G` by
assigning `some (C v)` to both `.orig v` and `.shadow v` and `none` to `.apex`. -/
@[expose]
def Coloring.mycielskiOption {α : Type*} (C : G.Coloring α) :
    (mycielski G).Coloring (Option α) :=
  _root_.SimpleGraph.Coloring.mk
    (fun
      | .orig v => some (C v)
      | .shadow v => some (C v)
      | .apex => none)
    (fun {x y} hadj ↦ by
      cases x <;> cases y
      · exact Option.some_injective α |>.ne (C.valid hadj)
      · exact Option.some_injective α |>.ne (C.valid hadj)
      · exact (not_mycielski_adj_orig_apex hadj).elim
      · exact Option.some_injective α |>.ne (C.valid hadj)
      · exact (not_mycielski_adj_shadow_shadow hadj).elim
      · exact Option.some_ne_none _
      · exact (not_mycielski_adj_apex_orig hadj).elim
      · exact (Option.some_ne_none _).symm
      · exact (not_mycielski_adj_apex_apex hadj).elim)

@[simp, grind =]
theorem Coloring.mycielskiOption_apply_orig {α : Type*} (C : G.Coloring α) (v : V) :
    Coloring.mycielskiOption C (.orig v) = some (C v) :=
  rfl

@[simp, grind =]
theorem Coloring.mycielskiOption_apply_shadow {α : Type*} (C : G.Coloring α) (v : V) :
    Coloring.mycielskiOption C (.shadow v) = some (C v) :=
  rfl

@[simp, grind =]
theorem Coloring.mycielskiOption_apply_apex {α : Type*} (C : G.Coloring α) :
    Coloring.mycielskiOption C .apex = none :=
  rfl

/-- Extend a proper `Fin k`-coloring `C` of `G` to a proper `Fin (k + 1)`-coloring of
`mycielski G` using `(C v).castSucc` on `.orig v` and `.shadow v` and `Fin.last k` on
`.apex`. -/
@[expose]
def Coloring.mycielskiFin {k : ℕ} (C : G.Coloring (Fin k)) :
    (mycielski G).Coloring (Fin (k + 1)) :=
  _root_.SimpleGraph.Coloring.mk
    (fun
      | .orig v => (C v).castSucc
      | .shadow v => (C v).castSucc
      | .apex => Fin.last k)
    (fun {x y} hadj ↦ by
      cases x <;> cases y
      · exact Fin.castSucc_injective k |>.ne (C.valid hadj)
      · exact Fin.castSucc_injective k |>.ne (C.valid hadj)
      · exact (not_mycielski_adj_orig_apex hadj).elim
      · exact Fin.castSucc_injective k |>.ne (C.valid hadj)
      · exact (not_mycielski_adj_shadow_shadow hadj).elim
      · exact (Fin.castSucc_lt_last _).ne
      · exact (not_mycielski_adj_apex_orig hadj).elim
      · exact (Fin.castSucc_lt_last _).ne'
      · exact (not_mycielski_adj_apex_apex hadj).elim)

@[simp, grind =]
theorem Coloring.mycielskiFin_apply_orig {k : ℕ} (C : G.Coloring (Fin k)) (v : V) :
    Coloring.mycielskiFin C (.orig v) = (C v).castSucc :=
  rfl

@[simp, grind =]
theorem Coloring.mycielskiFin_apply_shadow {k : ℕ} (C : G.Coloring (Fin k)) (v : V) :
    Coloring.mycielskiFin C (.shadow v) = (C v).castSucc :=
  rfl

@[simp, grind =]
theorem Coloring.mycielskiFin_apply_apex {k : ℕ} (C : G.Coloring (Fin k)) :
    Coloring.mycielskiFin C .apex = Fin.last k :=
  rfl

/-- Mycielski's recoloring compression: from any proper `Fin (k + 1)`-coloring `C` of
`mycielski G`, construct a proper `Fin k`-coloring of `G` by replacing every vertex `v` colored
`C .apex` on `.orig v` with its shadow color `C (.shadow v) ≠ C .apex` and compressing
`Fin (k + 1) \ {C .apex}` into `Fin k`. -/
@[expose]
def Coloring.ofMycielskiSucc {k : ℕ} (C : (mycielski G).Coloring (Fin (k + 1))) :
    G.Coloring (Fin k) :=
  let a : Fin (k + 1) := C .apex
  let raw : (v : V) → {x : Fin (k + 1) // x ≠ a} := fun v ↦
    if h : C (.orig v) = a then
      ⟨C (.shadow v), C.valid mycielski_adj_shadow_apex⟩
    else
      ⟨C (.orig v), h⟩
  let compress (x : Fin (k + 1)) (hx : x ≠ a) : Fin k :=
    if hlt : x.val < a.val then
      ⟨x.val, by have := a.isLt; omega⟩
    else
      ⟨x.val - 1, by
        have := x.isLt
        have : x.val ≠ a.val := fun h ↦ hx (Fin.ext h)
        omega⟩
  _root_.SimpleGraph.Coloring.mk (fun v ↦
    compress (raw v).val (raw v).property) fun {u v} huv heq ↦ by
    have hraw : (raw u).val = (raw v).val := by
      have hval := congrArg Fin.val heq
      dsimp only [compress] at hval
      have hxa : (raw u).val.val ≠ a.val := fun h ↦ (raw u).property (Fin.ext h)
      have hya : (raw v).val.val ≠ a.val := fun h ↦ (raw v).property (Fin.ext h)
      split_ifs at hval with h₁ h₂ <;> simp only at hval
      · exact Fin.ext hval
      · omega
      · omega
      · exact Fin.ext (by omega)
    dsimp only [raw] at hraw
    split_ifs at hraw with hu hv hv
    · exact C.valid (mycielski_adj_orig_orig.mpr huv) (hu.trans hv.symm)
    · exact C.valid (mycielski_adj_shadow_orig.mpr huv) hraw
    · exact C.valid (mycielski_adj_orig_shadow.mpr huv) hraw
    · exact C.valid (mycielski_adj_orig_orig.mpr huv) hraw

/-- If `G` is `k`-colorable, then `mycielski G` is `(k + 1)`-colorable. -/
theorem Colorable.mycielski {k : ℕ} (hc : G.Colorable k) :
    (mycielski G).Colorable (k + 1) :=
  let ⟨C⟩ := hc
  ⟨Coloring.mycielskiFin C⟩

/-- If `mycielski G` is `(k + 1)`-colorable, then `G` is `k`-colorable. -/
theorem Colorable.of_mycielski_succ {k : ℕ}
    (hc : (PaperLib.SimpleGraph.mycielski G).Colorable (k + 1)) :
    G.Colorable k :=
  let ⟨C⟩ := hc
  ⟨Coloring.ofMycielskiSucc C⟩

/-- Exact colorability equivalence for Mycielskians: `G` is `k`-colorable if and only if
`mycielski G` is `(k + 1)`-colorable. -/
theorem colorable_iff_mycielski_colorable_succ {k : ℕ} :
    G.Colorable k ↔ (mycielski G).Colorable (k + 1) :=
  ⟨Colorable.mycielski, Colorable.of_mycielski_succ⟩

/-- `mycielski G` is never `0`-colorable because `.apex` witnesses nonemptiness of
`MycielskiVert V`. -/
theorem not_mycielski_colorable_zero : ¬ (mycielski G).Colorable 0 := by
  rw [colorable_zero_iff]
  exact not_isEmpty_of_nonempty (MycielskiVert V)

/-- Mycielski's Chromatic Theorem (1955): for every simple graph `G` on an arbitrary (finite or
infinite) vertex type `V`, `(mycielski G).chromaticNumber = G.chromaticNumber + 1` in `ℕ∞`. -/
@[simp]
theorem chromaticNumber_mycielski (G : SimpleGraph V) :
    (mycielski G).chromaticNumber = G.chromaticNumber + 1 := by
  by_cases htop : G.chromaticNumber = ⊤
  · rw [htop, top_add]
    by_contra hne
    obtain ⟨m, hm⟩ := chromaticNumber_ne_top_iff_exists.mp hne
    cases m with
    | zero => exact not_mycielski_colorable_zero hm
    | succ k =>
      exact chromaticNumber_ne_top_iff_exists.mpr ⟨k, Colorable.of_mycielski_succ hm⟩ htop
  · let k : ℕ := G.chromaticNumber.toNat
    have hchr : G.chromaticNumber = k := (ENat.natCast_toNat htop).symm
    have hk_col : G.Colorable k := colorable_of_chromaticNumber_ne_top htop
    have hnot_pred : ¬ (mycielski G).Colorable k := by
      rcases hk : k with _ | n
      · exact not_mycielski_colorable_zero
      · rw [hk, Nat.cast_add, Nat.cast_one] at hchr
        rw [← colorable_iff_mycielski_colorable_succ]
        exact (chromaticNumber_eq_iff_colorable_not_colorable.mp hchr).2
    rw [hchr, chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨Colorable.mycielski hk_col, hnot_pred⟩

/-- `ℕ`-valued Mycielski chromatic formula on finite vertex types:
`(mycielski G).chromaticNumber.toNat = G.chromaticNumber.toNat + 1`. -/
theorem toNat_chromaticNumber_mycielski [Finite V] (G : SimpleGraph V) :
    (mycielski G).chromaticNumber.toNat = G.chromaticNumber.toNat + 1 := by
  cases nonempty_fintype V
  have hne : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩
  rw [chromaticNumber_mycielski, ENat.toNat_add hne (by simp), ENat.toNat_one]

end Coloring

/-! ### 3. Iterated Mycielskians and Arbitrary-Chromatic Triangle-Free Graphs -/

universe u

/-- Vertex carrier of the `m`-fold iterated Mycielskian `iteratedMycielski G m` (`μ^[m](G)`). -/
@[expose]
def IteratedMycielskiVert (V : Type u) : ℕ → Type u
  | 0 => V
  | m + 1 => MycielskiVert (IteratedMycielskiVert V m)

/-- Decidable equality on `IteratedMycielskiVert V m` inherited from `V`. -/
instance instDecidableEqIteratedMycielskiVert (V : Type u) [DecidableEq V] :
    (m : ℕ) → DecidableEq (IteratedMycielskiVert V m)
  | 0 => inferInstanceAs (DecidableEq V)
  | m + 1 =>
    let _ := instDecidableEqIteratedMycielskiVert V m
    inferInstanceAs (DecidableEq (MycielskiVert (IteratedMycielskiVert V m)))

/-- `Fintype` structure on `IteratedMycielskiVert V m` inherited from `V`. -/
instance instFintypeIteratedMycielskiVert (V : Type u) [Fintype V] :
    (m : ℕ) → Fintype (IteratedMycielskiVert V m)
  | 0 => inferInstanceAs (Fintype V)
  | m + 1 =>
    let _ := instFintypeIteratedMycielskiVert V m
    inferInstanceAs (Fintype (MycielskiVert (IteratedMycielskiVert V m)))

/-- `Finite` structure on `IteratedMycielskiVert V m` inherited from `V`. -/
instance instFiniteIteratedMycielskiVert (V : Type u) [Finite V] (m : ℕ) :
    Finite (IteratedMycielskiVert V m) := by
  cases nonempty_fintype V
  infer_instance

/-- Closed-form vertex count of the `m`-fold iterated Mycielskian:
`|IteratedMycielskiVert V m| = 2 ^ m * (|V| + 1) - 1`. -/
@[simp]
theorem card_iteratedMycielskiVert {V : Type u} [Fintype V] (m : ℕ) :
    Fintype.card (IteratedMycielskiVert V m) = 2 ^ m * (Fintype.card V + 1) - 1 := by
  induction m with
  | zero =>
    change Fintype.card V = _
    simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m * (Fintype.card V + 1) :=
      Nat.mul_pos (Nat.two_pow_pos m) (Nat.succ_pos _)
    change Fintype.card (MycielskiVert (IteratedMycielskiVert V m)) = _
    rw [card_mycielskiVert, ih, pow_succ', Nat.mul_assoc]
    omega

/-- The `m`-fold iterated Mycielskian `μ^[m](G)` of a simple graph `G`. -/
@[expose]
def iteratedMycielski {V : Type u} (G : SimpleGraph V) :
    (m : ℕ) → SimpleGraph (IteratedMycielskiVert V m)
  | 0 => G
  | m + 1 => mycielski (iteratedMycielski G m)

theorem iteratedMycielski_zero {V : Type u} (G : SimpleGraph V) :
    iteratedMycielski G 0 = G :=
  rfl

theorem iteratedMycielski_succ {V : Type u} (G : SimpleGraph V) (m : ℕ) :
    iteratedMycielski G (m + 1) = mycielski (iteratedMycielski G m) :=
  rfl

/-- Decidable adjacency on `iteratedMycielski G m` inherited from `G`. -/
instance instDecidableRelIteratedMycielskiAdj {V : Type u} (G : SimpleGraph V)
    [DecidableRel G.Adj] : (m : ℕ) → DecidableRel (iteratedMycielski G m).Adj
  | 0 => inferInstanceAs (DecidableRel G.Adj)
  | m + 1 =>
    let _ := instDecidableRelIteratedMycielskiAdj G m
    inferInstanceAs (DecidableRel (mycielski (iteratedMycielski G m)).Adj)

/-- Iterating the Mycielskian preserves `k`-clique-freeness for every `k ≥ 3`. -/
theorem iteratedMycielski_cliqueFree_iff {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (m : ℕ) :
    (iteratedMycielski G m).CliqueFree k ↔ G.CliqueFree k := by
  induction m with
  | zero => rfl
  | succ m ih => exact (mycielski_cliqueFree_iff hk).trans ih

/-- Iterating the Mycielskian `m` times increases the chromatic number by `m` in `ℕ∞`. -/
@[simp]
theorem chromaticNumber_iteratedMycielski {V : Type u} (G : SimpleGraph V) (m : ℕ) :
    (iteratedMycielski G m).chromaticNumber = G.chromaticNumber + m := by
  induction m with
  | zero =>
    change G.chromaticNumber = _
    simp
  | succ m ih =>
    change (mycielski (iteratedMycielski G m)).chromaticNumber = _
    rw [chromaticNumber_mycielski, ih, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma forall_exists_adj_mycielski_of_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (h : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∀ x : MycielskiVert V, ∃ y : MycielskiVert V, (mycielski G).Adj x y
  | .orig v =>
    let ⟨w, hvw⟩ := h v
    ⟨.orig w, hvw⟩
  | .shadow _ => ⟨.apex, mycielski_adj_shadow_apex⟩
  | .apex =>
    let ⟨v₀⟩ := ‹Nonempty V›
    ⟨.shadow v₀, mycielski_adj_apex_shadow⟩

private lemma nonempty_iteratedMycielskiVert (V : Type u) [Nonempty V] :
    ∀ m : ℕ, Nonempty (IteratedMycielskiVert V m)
  | 0 => ‹Nonempty V›
  | m + 1 => by
    change Nonempty (MycielskiVert (IteratedMycielskiVert V m))
    infer_instance

private lemma forall_exists_adj_iteratedMycielski {V : Type u} [Nonempty V] {G : SimpleGraph V}
    (h : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∀ (m : ℕ) (x : IteratedMycielskiVert V m),
      ∃ y : IteratedMycielskiVert V m, (iteratedMycielski G m).Adj x y
  | 0 => h
  | m + 1 =>
    have : Nonempty (IteratedMycielskiVert V m) := nonempty_iteratedMycielskiVert V m
    forall_exists_adj_mycielski_of_nonempty (forall_exists_adj_iteratedMycielski h m)

/-- If `G` is connected on a nontrivial vertex type `V`, then every iterated Mycielskian
`iteratedMycielski G m` is connected. -/
theorem Connected.iteratedMycielski_of_nontrivial {V : Type u} [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ∀ m : ℕ, (iteratedMycielski G m).Connected
  | 0 => hG
  | m + 1 => by
    have hno_iso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
      simpa only [IsIsolated, Set.eq_empty_iff_forall_notMem, mem_neighborSet, not_forall,
        not_not] using hG.preconnected.not_isIsolated v
    exact mycielski_connected_of_forall_exists_adj (forall_exists_adj_iteratedMycielski hno_iso m)

/-- For every `k ≥ 1`, there exists a connected finite triangle-free simple graph on `Fin n` with
chromatic number `k` (realized by `K₁` for `k = 1` and the `(k - 2)`-fold iterated Mycielskian of
`K₂` on `3 * 2 ^ (k - 2) - 1` vertices for `k ≥ 2`). -/
theorem exists_connected_cliqueFree_three_chromaticNumber_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ G.CliqueFree 3 ∧ G.chromaticNumber = k := by
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · refine ⟨1, ⊥, ⟨Preconnected.of_subsingleton⟩, cliqueFree_bot (by omega), ?_⟩
    simpa using (chromaticNumber_bot (V := Fin 1))
  · let m : ℕ := k - 2
    let G₀ : SimpleGraph (Fin 2) := ⊤
    let W := IteratedMycielskiVert (Fin 2) m
    let H : SimpleGraph W := iteratedMycielski G₀ m
    let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let iso : H ≃g H.map e.toEmbedding := Iso.map e H
    have hG₀_conn : G₀.Connected := ⟨preconnected_top⟩
    have hH_conn : H.Connected := Connected.iteratedMycielski_of_nontrivial hG₀_conn m
    have _ : Nonempty W := hH_conn.nonempty
    have _ : Nonempty (Fin (Fintype.card W)) := Nonempty.map e ‹Nonempty W›
    have hmap_conn : (H.map e.toEmbedding).Connected :=
      ⟨iso.preconnected_iff.mp hH_conn.preconnected⟩
    have hG₀_tf : G₀.CliqueFree 3 := cliqueFree_of_card_lt (by decide)
    have hH_tf : H.CliqueFree 3 := (iteratedMycielski_cliqueFree_iff (by omega) m).mpr hG₀_tf
    have hmap_tf : (H.map e.toEmbedding).CliqueFree 3 := cliqueFree_map_iff.mpr hH_tf
    have hchr : (H.map e.toEmbedding).chromaticNumber = k := by
      rw [← chromaticNumber_congr iso, chromaticNumber_iteratedMycielski, chromaticNumber_top,
        Fintype.card_fin]
      have hkm : 2 + m = k := by omega
      exact_mod_cast hkm
    exact ⟨Fintype.card W, H.map e.toEmbedding, hmap_conn, hmap_tf, hchr⟩

/-- Mycielski's Theorem on Triangle-Free Graphs of Arbitrary Chromatic Number (1955): for every
`k : ℕ`, there exists a finite triangle-free simple graph on `Fin n` with chromatic number `k`. -/
theorem exists_cliqueFree_three_chromaticNumber_eq (k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 ∧ G.chromaticNumber = k := by
  cases k with
  | zero =>
    exact ⟨0, ⊥, cliqueFree_bot (by omega), by simp [chromaticNumber_eq_zero_of_isEmpty]⟩
  | succ k =>
    obtain ⟨n, G, _, htf, hchr⟩ :=
      exists_connected_cliqueFree_three_chromaticNumber_eq (Nat.succ_pos k)
    exact ⟨n, G, htf, hchr⟩

/-! ### 4. Concrete Grötzsch Graph Witness and Sharpness -/

/-- The Grötzsch graph `mycielski (cycleGraph 5)` is triangle-free. -/
theorem cliqueFree_three_mycielski_cycleGraph_five :
    (mycielski (cycleGraph 5)).CliqueFree 3 := by
  refine CliqueFree.mycielski (fun s hs ↦ ?_) (by omega)
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  have hno : ∀ x y z : Fin 5,
      ¬ ((cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj x z ∧ (cycleGraph 5).Adj y z) := by
    decide
  exact hno a b c ⟨hab, hac, hbc⟩

/-- The Grötzsch graph `mycielski (cycleGraph 5)` has chromatic number `4`. -/
theorem chromaticNumber_mycielski_cycleGraph_five :
    (mycielski (cycleGraph 5)).chromaticNumber = 4 := by
  rw [chromaticNumber_mycielski, chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)]
  decide

/-- Sharpness negative witness: the Mycielskian of `K₃` is not triangle-free. -/
theorem not_cliqueFree_three_mycielski_top_fin_three :
    ¬ (mycielski (⊤ : SimpleGraph (Fin 3))).CliqueFree 3 := by
  rw [mycielski_cliqueFree_three_iff]
  have hc : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ :=
    ⟨IsClique.top _, by decide⟩
  exact hc.not_cliqueFree

end PaperLib.SimpleGraph
