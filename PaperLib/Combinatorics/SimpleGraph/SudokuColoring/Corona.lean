module

public import PaperLib.Combinatorics.Caterpillar.Basic

/-!
# Chromatic Numbers and Degree Laws for Wheel and Corona Graphs

Chromatic number formulas, bipartiteness characterizations, fiber degree bounds, leaf
characterizations, and empty-fiber isomorphisms for wheel graphs `SimpleGraph.wheelGraph` and
Frucht--Harary corona products `SimpleGraph.corona` on canonical Mathlib `SimpleGraph` carriers,
reusing `SimpleGraph.corona`, `SimpleGraph.wheelGraph`, `SimpleGraph.IsLeaf`,
`SimpleGraph.coronaBotUnitIsoCoronaTopFinOne`, and `SimpleGraph.isLeaf_corona_bot_inr`.

## Main definitions

- `PaperLib.SimpleGraph.coronaIsoOfIsEmpty`: canonical graph isomorphism `G.corona H ≃g G` when the
  fiber vertex type `W` is empty.

## Main results

- **Wheel chromatic numbers**: `PaperLib.SimpleGraph.chromaticNumber_wheelGraph_of_even`,
  `PaperLib.SimpleGraph.chromaticNumber_wheelGraph_of_odd`,
  `PaperLib.SimpleGraph.chromaticNumber_wheelGraph_eq`.
- **Corona chromatic numbers and bipartiteness**: `PaperLib.SimpleGraph.colorable_corona_iff`,
  `PaperLib.SimpleGraph.chromaticNumber_corona`,
  `PaperLib.SimpleGraph.chromaticNumber_corona_eq_left`,
  `PaperLib.SimpleGraph.chromaticNumber_corona_of_card_le`,
  `PaperLib.SimpleGraph.chromaticNumber_corona_top_fin_one`,
  `PaperLib.SimpleGraph.isBipartite_corona_top_fin_one_iff`.
- **Corona fiber degree, leaf, and empty-fiber laws**:
  `PaperLib.SimpleGraph.isLeaf_corona_top_fin_one_inr`,
  `PaperLib.SimpleGraph.ncard_neighborSet_corona_inr`,
  `PaperLib.SimpleGraph.ncard_neighborSet_corona_inr_le`,
  `PaperLib.SimpleGraph.degree_corona_inr`,
  `PaperLib.SimpleGraph.degree_corona_inr_le`,
  `PaperLib.SimpleGraph.coronaIsoOfIsEmpty_apply_inl`,
  `PaperLib.SimpleGraph.coronaIsoOfIsEmpty_symm_apply`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.chromaticNumber_wheelGraph_three`,
  `PaperLib.SimpleGraph.chromaticNumber_wheelGraph_four`,
  `PaperLib.SimpleGraph.chromaticNumber_cycleGraph_three_corona_top_fin_one`.

## References

- R. Frucht and F. Harary, *On the corona of two graphs*, Aequationes Mathematicae **4** (1970),
  322--325, DOI:10.1007/bf01844162.
- S. Barik, S. Pati, and B. K. Sarma, *The spectrum of the corona of two graphs*, SIAM Journal on
  Discrete Mathematics **21** (2007), 47--56, DOI:10.1137/050624029.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC (2008),
  DOI:10.1201/9780429438868.
* Manju S Nair, Aparna Lakshmanan S, S Arumugam, *Sudoku Number of Corona of Graphs*,
  arXiv:2402.08933 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Chromatic Numbers of Wheel Graphs -/

section WheelChromatic

private lemma colorable_wheelGraph_succ {n k : ℕ} (hc : (cycleGraph n).Colorable k) :
    (wheelGraph n).Colorable (k + 1) := by
  obtain ⟨c⟩ := hc
  refine ⟨Coloring.mk (Option.elim' (Fin.last k) fun i ↦ (c i).castSucc) fun {x y} hxy ↦ ?_⟩
  rcases x with _ | i <;> rcases y with _ | j
  · exact (wheelGraph_adj_none_none n hxy).elim
  · exact (Fin.castSucc_lt_last (c j)).ne'
  · exact (Fin.castSucc_lt_last (c i)).ne
  · exact fun h ↦ c.valid ((wheelGraph_adj_some_some n i j).mp hxy) (Fin.castSucc_injective _ h)

private lemma three_le_chromaticNumber_wheelGraph {n : ℕ} (hn : 2 ≤ n) :
    3 ≤ (wheelGraph n).chromaticNumber := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let f : Fin 3 → Option (Fin (m + 2)) := ![none, some 0, some 1]
  have hf : Pairwise fun a b : Fin 3 ↦ (wheelGraph (m + 2)).Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact wheelGraph_adj_none_some (m + 2) 0
    · exact wheelGraph_adj_none_some (m + 2) 1
    · exact wheelGraph_adj_some_none (m + 2) 0
    · exact absurd rfl hab
    · exact (wheelGraph_adj_some_some (m + 2) 0 1).mpr (cycleGraph_adj.mpr (Or.inr (sub_zero 1)))
    · exact wheelGraph_adj_some_none (m + 2) 1
    · exact (wheelGraph_adj_some_some (m + 2) 1 0).mpr (cycleGraph_adj.mpr (Or.inl (sub_zero 1)))
    · exact absurd rfl hab
  exact le_chromaticNumber_of_pairwise_adj (by simp) f hf

/-- For even `n ≥ 2`, the chromatic number of `wheelGraph n` equals `3`. -/
theorem chromaticNumber_wheelGraph_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (wheelGraph n).chromaticNumber = 3 :=
  le_antisymm (colorable_wheelGraph_succ (IsBipartite.cycleGraph_of_even heven)).chromaticNumber_le
    (three_le_chromaticNumber_wheelGraph hn)

/-- For odd `n ≥ 3`, the chromatic number of `wheelGraph n` equals `4`. -/
theorem chromaticNumber_wheelGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (wheelGraph n).chromaticNumber = 4 := by
  have hcol4 : (wheelGraph n).Colorable 4 :=
    colorable_wheelGraph_succ (cycleGraph.tricoloring n).colorable
  have hnot3 : ¬ (wheelGraph n).Colorable 3 := by
    rintro ⟨c⟩
    let cRim : (cycleGraph n).Coloring {a : Fin 3 // a ≠ c none} :=
      Coloring.mk (fun i ↦ ⟨c (some i), (c.valid (wheelGraph_adj_none_some n i)).symm⟩)
        fun {i j} hij h ↦
          c.valid ((wheelGraph_adj_some_some n i j).mpr hij) (congrArg Subtype.val h)
    have hcard : Fintype.card {a : Fin 3 // a ≠ c none} = 2 := by
      classical
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hc2 : (cycleGraph n).Colorable 2 := hcard ▸ cRim.colorable
    have hle : (cycleGraph n).chromaticNumber ≤ 2 := hc2.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd n (by omega) hodd] at hle
    exact absurd hle (by decide)
  exact chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hcol4, hnot3⟩

/-- For every `n ≥ 3`, the chromatic number of `wheelGraph n` is `3` when `n` is even and `4` when
`n` is odd. -/
theorem chromaticNumber_wheelGraph_eq {n : ℕ} (hn : 3 ≤ n) :
    (wheelGraph n).chromaticNumber = if Even n then 3 else 4 := by
  rcases Nat.even_or_odd n with heven | hodd
  · simp [heven, chromaticNumber_wheelGraph_of_even (by omega) heven]
  · simp [Nat.not_even_iff_odd.mpr hodd, chromaticNumber_wheelGraph_of_odd hn hodd]

end WheelChromatic

/-! ### 2. Chromatic Numbers and Bipartiteness of Corona Graphs -/

section CoronaChromatic

variable {V W : Type*}

/-- For nonempty `V` and `1 ≤ k`, `G.corona H` is `k`-colorable if and only if `G` is
`k`-colorable and `H` is `(k - 1)`-colorable. -/
theorem colorable_corona_iff [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hk : 1 ≤ k) : (G.corona H).Colorable k ↔ G.Colorable k ∧ H.Colorable (k - 1) := by
  refine ⟨fun hC ↦ ⟨hC.of_hom (Embedding.coronaInl G H).toHom, ?_⟩, fun ⟨hG, hH⟩ ↦ ?_⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨c⟩ := hC
    let cH : H.Coloring {a : Fin k // a ≠ c (.inl v)} :=
      Coloring.mk
        (fun w ↦ ⟨c (.inr (v, w)), (c.valid (corona_adj_inl_inr.mpr rfl)).symm⟩)
        fun {w₁ w₂} hadj h ↦
          c.valid ((corona_adj_inr_inr (p := (v, w₁)) (q := (v, w₂))).mpr ⟨rfl, hadj⟩)
            (congrArg Subtype.val h)
    have hcard : Fintype.card {a : Fin k // a ≠ c (.inl v)} = k - 1 := by
      classical
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    exact hcard ▸ cH.colorable
  · cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      obtain ⟨cG⟩ := hG
      obtain ⟨cH⟩ := hH
      refine ⟨Coloring.mk (Sum.elim cG fun p ↦ (cG p.1).succAbove (cH p.2)) fun {x y} hxy ↦ ?_⟩
      rcases x with u | ⟨u, w⟩ <;> rcases y with v | ⟨v, z⟩
      · exact cG.valid (corona_adj_inl_inl.mp hxy)
      · obtain rfl : u = v := corona_adj_inl_inr.mp hxy
        exact (Fin.succAbove_ne (cG u) (cH z)).symm
      · obtain rfl : u = v := corona_adj_inr_inl.mp hxy
        exact Fin.succAbove_ne (cG u) (cH w)
      · obtain ⟨rfl, hwz⟩ := corona_adj_inr_inr.mp hxy
        exact Fin.succAbove_right_injective.ne (cH.valid hwz)

/-- For nonempty `V`, the chromatic number of `G.corona H` equals
`max G.chromaticNumber (H.chromaticNumber + 1)`. -/
theorem chromaticNumber_corona [Nonempty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).chromaticNumber = max G.chromaticNumber (H.chromaticNumber + 1) := by
  have hle : ∀ k : ℕ,
      (G.corona H).chromaticNumber ≤ k ↔ max G.chromaticNumber (H.chromaticNumber + 1) ≤ k := by
    intro k
    cases k with
    | zero =>
      obtain ⟨v⟩ := ‹Nonempty V›
      have hne1 : Nonempty (V ⊕ (V × W)) := ⟨.inl v⟩
      refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
      · rw [chromaticNumber_le_iff_colorable (n := 0), colorable_zero_iff] at h
        exact not_isEmpty_iff.mpr hne1 h
      · have hG0 : G.chromaticNumber ≤ (0 : ℕ) := (max_le_iff.mp h).1
        rw [chromaticNumber_le_iff_colorable (n := 0), colorable_zero_iff] at hG0
        exact not_isEmpty_iff.mpr ‹Nonempty V› hG0
    | succ m =>
      rw [chromaticNumber_le_iff_colorable, colorable_corona_iff (by omega), Nat.add_sub_cancel,
        ← chromaticNumber_le_iff_colorable, ← chromaticNumber_le_iff_colorable, max_le_iff]
      refine and_congr_right fun _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, ENat.add_le_add_iff_right ENat.one_ne_top]
  refine ENat.eq_of_forall_natCast_le_iff fun k ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top m),
      ENat.add_one_le_iff (ENat.natCast_ne_top m), lt_iff_not_ge, lt_iff_not_ge, not_iff_not]
    exact hle m

/-- If `H.chromaticNumber + 1 ≤ G.chromaticNumber` with `V` nonempty, then
`(G.corona H).chromaticNumber = G.chromaticNumber`. -/
theorem chromaticNumber_corona_eq_left [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.chromaticNumber + 1 ≤ G.chromaticNumber) :
    (G.corona H).chromaticNumber = G.chromaticNumber := by
  rw [chromaticNumber_corona, max_eq_left hH]

/-- If `W` is finite and `(Nat.card W + 1 : ℕ∞) ≤ G.chromaticNumber` with `V` nonempty, then
`(G.corona H).chromaticNumber = G.chromaticNumber`. -/
theorem chromaticNumber_corona_of_card_le [Nonempty V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hm : (Nat.card W + 1 : ℕ∞) ≤ G.chromaticNumber) :
    (G.corona H).chromaticNumber = G.chromaticNumber := by
  have : Fintype W := Fintype.ofFinite W
  refine chromaticNumber_corona_eq_left ?_
  have hle : H.chromaticNumber + 1 ≤ (Nat.card W + 1 : ℕ∞) := by
    rw [Nat.card_eq_fintype_card]
    exact add_le_add H.chromaticNumber_le_card le_rfl
  exact hle.trans hm

/-- If `2 ≤ G.chromaticNumber` with `V` nonempty, then attaching a single pendant vertex to each
vertex of `G` preserves the chromatic number:
`(G.corona (⊤ : SimpleGraph (Fin 1))).chromaticNumber = G.chromaticNumber`. -/
theorem chromaticNumber_corona_top_fin_one [Nonempty V] (G : SimpleGraph V)
    (hG : 2 ≤ G.chromaticNumber) :
    (G.corona (⊤ : SimpleGraph (Fin 1))).chromaticNumber = G.chromaticNumber :=
  chromaticNumber_corona_of_card_le
    (by simpa [Nat.card_eq_fintype_card, one_add_one_eq_two] using hG)

/-- Attaching a single pendant vertex to every vertex of `G` preserves bipartiteness:
`(G.corona (⊤ : SimpleGraph (Fin 1))).IsBipartite ↔ G.IsBipartite`. -/
theorem isBipartite_corona_top_fin_one_iff (G : SimpleGraph V) :
    (G.corona (⊤ : SimpleGraph (Fin 1))).IsBipartite ↔ G.IsBipartite := by
  by_cases hV : IsEmpty V
  · have : IsEmpty (V ⊕ (V × Fin 1)) :=
      ⟨fun | .inl v => isEmptyElim v | .inr p => isEmptyElim p.1⟩
    exact iff_of_true (Colorable.of_isEmpty 2) (Colorable.of_isEmpty 2)
  · have : Nonempty V := not_isEmpty_iff.mp hV
    rw [IsBipartite, IsBipartite, colorable_corona_iff (by decide)]
    simp [show (⊤ : SimpleGraph (Fin 1)) = ⊥ from Subsingleton.elim _ _]

end CoronaChromatic

/-! ### 3. Fiber Degree, Leaf, and Empty-Fiber Laws -/

section CoronaDegrees

variable {V W : Type*}

/-- Every fiber vertex `Sum.inr p` is a leaf in `G.corona (⊤ : SimpleGraph (Fin 1))`. -/
theorem isLeaf_corona_top_fin_one_inr (G : SimpleGraph V) (p : V × Fin 1) :
    (G.corona (⊤ : SimpleGraph (Fin 1))).IsLeaf (.inr p) := by
  rcases p with ⟨u, i⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact ((coronaBotUnitIsoCoronaTopFinOne G).isLeaf_iff (.inr (u, ()))).mp
    (isLeaf_corona_bot_inr G (u, ()))

/-- For finite `W`, the open neighborhood of a fiber vertex `Sum.inr p` in `G.corona H` has
cardinality `1 + (H.neighborSet p.2).ncard`. -/
theorem ncard_neighborSet_corona_inr [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × W) :
    ((G.corona H).neighborSet (.inr p)).ncard = 1 + (H.neighborSet p.2).ncard := by
  rw [neighborSet_corona_inr, Set.ncard_insert_of_notMem (by simp)
      (((Set.finite_singleton p.1).prod (Set.toFinite _)).image _),
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_prod, Set.ncard_singleton,
    one_mul, add_comm]

/-- For finite `W`, the open neighborhood cardinality of any fiber vertex `Sum.inr p` in
`G.corona H` is at most `Nat.card W`. -/
theorem ncard_neighborSet_corona_inr_le [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × W) : ((G.corona H).neighborSet (.inr p)).ncard ≤ Nat.card W := by
  rw [ncard_neighborSet_corona_inr, add_comm,
    ← Set.ncard_insert_of_notMem H.notMem_neighborSet_self (Set.toFinite _), ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- On finite vertex types, the degree of a fiber vertex `Sum.inr p` in `G.corona H` equals
`1 + H.degree p.2`. -/
theorem degree_corona_inr {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] (p : V × W) :
    (G.corona H).degree (.inr p) = 1 + H.degree p.2 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  exact ncard_neighborSet_corona_inr G H p

/-- On finite vertex types, the degree of a fiber vertex `Sum.inr p` in `G.corona H` is at most
`Fintype.card W`. -/
theorem degree_corona_inr_le {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] (p : V × W) :
    (G.corona H).degree (.inr p) ≤ Fintype.card W := by
  rw [← ncard_neighborSet, ← Nat.card_eq_fintype_card]
  exact ncard_neighborSet_corona_inr_le G H p

/-- When the fiber type `W` is empty, `G.corona H` is canonically isomorphic to `G`. -/
def coronaIsoOfIsEmpty [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.corona H ≃g G where
  toFun := Sum.elim id fun p ↦ isEmptyElim p.2
  invFun := Sum.inl
  left_inv x := by
    rcases x with u | ⟨u, w⟩
    · rfl
    · exact isEmptyElim w
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, w⟩
    · rcases y with v | ⟨v, z⟩
      · exact Iff.rfl
      · exact isEmptyElim z
    · exact isEmptyElim w

@[simp] lemma coronaIsoOfIsEmpty_apply_inl [IsEmpty W] (G : SimpleGraph V)
    (H : SimpleGraph W) (u : V) : coronaIsoOfIsEmpty G H (.inl u) = u := by rfl

@[simp] lemma coronaIsoOfIsEmpty_symm_apply [IsEmpty W] (G : SimpleGraph V)
    (H : SimpleGraph W) (u : V) : (coronaIsoOfIsEmpty G H).symm u = .inl u := by rfl

end CoronaDegrees

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete witness: the wheel graph `wheelGraph 3` ($W_3 \cong K_4$) has chromatic number `4`. -/
theorem chromaticNumber_wheelGraph_three : (wheelGraph 3).chromaticNumber = 4 :=
  chromaticNumber_wheelGraph_of_odd (by decide) (by decide)

/-- Concrete witness: the wheel graph `wheelGraph 4` has chromatic number `3`. -/
theorem chromaticNumber_wheelGraph_four : (wheelGraph 4).chromaticNumber = 3 :=
  chromaticNumber_wheelGraph_of_even (by decide) (by decide)

/-- Concrete witness: the corona `(cycleGraph 3).corona (⊤ : SimpleGraph (Fin 1))` has chromatic
number `3`. -/
theorem chromaticNumber_cycleGraph_three_corona_top_fin_one :
    ((cycleGraph 3).corona (⊤ : SimpleGraph (Fin 1))).chromaticNumber = 3 := by
  have hC3 : (cycleGraph 3).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 3 (by decide) (by decide)
  rw [chromaticNumber_corona_top_fin_one (cycleGraph 3) (by rw [hC3]; decide), hC3]

end Witnesses

end PaperLib.SimpleGraph
