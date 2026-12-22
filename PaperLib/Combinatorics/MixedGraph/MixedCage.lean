module

public import PaperLib.Combinatorics.MixedGraph.Girth

import Mathlib.Order.Lattice.Nat

/-!
# Mixed Regular Graphs, Mixed Cages, and the AHM Girth-Five Bound

This module develops the extremal combinatorics of mixed regular graphs, $[z, r; g]$-mixed graphs,
and $[z, r; g]$-mixed cages on finite vertex types, following Araujo-Pardo, Hernández-Cruz, and
Montellano-Ballesteros (*Graphs and Combinatorics* **35** (2019), 989--999):

1. **Mixed regular graphs (`MixedGraph.IsMixedRegular`)**:
   characterization of finite mixed graphs in which every vertex has incoming arc degree $z$,
   outgoing arc degree $z$, and unoriented digon degree $r$, total underlying degree $r + 2z$,
   arc-count and digon-count handshaking identities, reversal and isomorphism invariance,
   compatibility with `MixedGraph.ofSimpleGraph`, and the universal trivial lower bound
   `r + 2 * z + 1 ≤ Fintype.card V`.
2. **Prescribed-girth $[z, r; g]$-mixed graphs (`MixedGraph.IsMixedRegularOfGirth`)**:
   characterization `X.IsMixedRegular z r ∧ X.mixedGirth = g`, equivalence between
   `X.mixedGirth = g` and `X.mixedEgirth = g` for `g ≠ 0`, reversal and isomorphism invariance,
   existence of pure-arc directed cycles when `0 < z` on nonempty finite vertex types, and the
   resulting non-acyclicity and `3 ≤ g` lower bound.
3. **Order existence predicates, $[z, r; g]$-mixed cages, and `MixedGraph.mixedCageOrder`**:
   `MixedGraph.ExistsMixedRegularGirthOfOrder`, universe-polymorphic finite-type transfer,
   `MixedGraph.IsMixedCage`, the minimum order `MixedGraph.mixedCageOrder z r g` ($n[z, r; g]$),
   well-ordered attainment, cage-order characterization, and exact benchmark evaluations on
   `Fin 3` (`MixedGraph.directedTriangle` vs. `MixedGraph.mixedTriangle`).
4. **Araujo-Pardo--Hernández-Cruz--Montellano-Ballesteros girth-five lower bound**:
   for every nonempty finite $[z, r]$-mixed regular graph with `0 < z` and `5 ≤ X.mixedEgirth`,
   decomposing neighborhoods along a five-vertex pure-arc path yields
   `r ^ 2 + r + 5 ≤ Fintype.card V`, giving `r ^ 2 + r + 5 ≤ mixedCageOrder z r 5` whenever a
   $[z, r; 5]$-mixed graph exists (in particular the AHM bound
   `r ^ 2 + r + 5 ≤ mixedCageOrder 1 r 5` at `z = 1`).

## Main declarations

- `MixedGraph.IsMixedRegular`, `MixedGraph.isMixedRegular_iff`,
  `MixedGraph.IsMixedRegular.degree_eq`, `MixedGraph.IsMixedRegular.card_ge_add_two_mul_add_one`,
  `MixedGraph.IsMixedRegular.two_mul_digonCount_eq`, `MixedGraph.IsMixedRegular.arcCount_eq`,
  `MixedGraph.IsMixedRegular.reverse`, `MixedGraph.Iso.isMixedRegular_iff`,
  `MixedGraph.isMixedRegular_ofSimpleGraph_iff`
- `MixedGraph.IsMixedRegularOfGirth`, `MixedGraph.isMixedRegularOfGirth_iff`,
  `MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq`,
  `MixedGraph.IsMixedRegular.not_isMixedAcyclic_of_pos_arc`,
  `MixedGraph.IsMixedRegularOfGirth.three_le_girth_of_pos_arc`,
  `MixedGraph.Iso.isMixedRegularOfGirth_iff`
- `MixedGraph.ExistsMixedRegularGirthOfOrder`,
  `MixedGraph.ExistsMixedRegularGirthOfOrder.of_fintype`,
  `MixedGraph.existsMixedRegularGirthOfOrder_iff_fintype`,
  `MixedGraph.IsMixedCage`, `MixedGraph.mixedCageOrder`, `MixedGraph.mixedCageOrder_le`,
  `MixedGraph.mixedCageOrder_le_card`, `MixedGraph.existsMixedRegularGirthOfOrder_mixedCageOrder`,
  `MixedGraph.isMixedCage_iff_card_eq_mixedCageOrder`,
  `MixedGraph.isMixedCage_directedTriangle`, `MixedGraph.mixedCageOrder_one_zero_three`,
  `MixedGraph.not_isMixedRegular_mixedTriangle`
- `MixedGraph.IsMixedRegular.card_ge_sq_add_add_five_of_five_le_mixedEgirth`,
  `MixedGraph.IsMixedRegularOfGirth.card_ge_ahmBound`,
  `MixedGraph.ahmBound_le_mixedCageOrder`

## References

- G. Araujo-Pardo, C. Hernández-Cruz, and J. J. Montellano-Ballesteros, *Mixed cages*,
  Graphs and Combinatorics **35** (2019), no. 5, 989--999.
* Gabriela Araujo-Pardo, Lydia Mirabel Mendoza-Cadena, *A Note on Mixed Cages of Girth 5*,
  arXiv:2503.17152 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function TauCeti

namespace MixedGraph

/-! ### 1. Mixed Regularity and Prescribed-Girth Mixed Graphs -/

section MixedRegular

universe u

variable {V W : Type*}

private lemma digonDegree_congr [Fintype V] (X : MixedGraph V) (v : V)
    (i₁ i₂ : DecidableRel X.digon.Adj) :
    @digonDegree V _ X i₁ v = @digonDegree V _ X i₂ v := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma outArcDegree_congr [Fintype V] (X : MixedGraph V) (v : V)
    (i₁ i₂ : DecidableRel X.arc) :
    @outArcDegree V _ X i₁ v = @outArcDegree V _ X i₂ v := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma inArcDegree_congr [Fintype V] (X : MixedGraph V) (v : V)
    (i₁ i₂ : DecidableRel X.arc) :
    @inArcDegree V _ X i₁ v = @inArcDegree V _ X i₂ v := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma iso_digonDegree_eq [Fintype V] [Fintype W] {X : MixedGraph V} {Y : MixedGraph W}
    [DecidableRel X.digon.Adj] [DecidableRel Y.digon.Adj] (φ : X.Iso Y) (v : V) :
    Y.digonDegree (φ v) = X.digonDegree v := by
  rw [digonDegree_def, digonDegree_def]
  exact φ.toDigonIso.degree_eq v

private lemma iso_outArcDegree_eq [Fintype V] [Fintype W] {X : MixedGraph V} {Y : MixedGraph W}
    [DecidableRel X.arc] [DecidableRel Y.arc] (φ : X.Iso Y) (v : V) :
    Y.outArcDegree (φ v) = X.outArcDegree v := by
  rw [outArcDegree_def, outArcDegree_def]
  refine Finset.card_bij (fun u _ ↦ φ.symm u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rwa [← φ.map_arc_iff, φ.apply_symm_apply]
  · intro u₁ _ u₂ _ h
    exact φ.symm.injective h
  · intro u hu
    refine ⟨φ u, ?_, φ.symm_apply_apply u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact φ.map_arc_iff.mpr hu

private lemma iso_inArcDegree_eq [Fintype V] [Fintype W] {X : MixedGraph V} {Y : MixedGraph W}
    [DecidableRel X.arc] [DecidableRel Y.arc] (φ : X.Iso Y) (v : V) :
    Y.inArcDegree (φ v) = X.inArcDegree v := by
  rw [← outArcDegree_reverse, ← X.outArcDegree_reverse]
  exact iso_outArcDegree_eq φ.reverse v

/-- A finite mixed graph `X` is `(z, r)`-mixed regular if every vertex `v` has incoming arc degree
`z`, outgoing arc degree `z`, and unoriented digon degree `r`. -/
def IsMixedRegular [Fintype V] (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] (z r : ℕ) : Prop :=
  ∀ v : V, X.inArcDegree v = z ∧ X.outArcDegree v = z ∧ X.digonDegree v = r

lemma isMixedRegular_def [Fintype V] (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] (z r : ℕ) :
    X.IsMixedRegular z r =
      ∀ v : V, X.inArcDegree v = z ∧ X.outArcDegree v = z ∧ X.digonDegree v = r := by rfl

/-- Characterization of `MixedGraph.IsMixedRegular`. -/
@[grind =]
theorem isMixedRegular_iff [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r : ℕ} :
    X.IsMixedRegular z r ↔
      ∀ v : V, X.inArcDegree v = z ∧ X.outArcDegree v = z ∧ X.digonDegree v = r := by rfl

/-- Incoming arc degree of a vertex in a `(z, r)`-mixed regular graph. -/
theorem IsMixedRegular.inArcDegree_eq [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r : ℕ} (h : X.IsMixedRegular z r) (v : V) :
    X.inArcDegree v = z := (h v).1

/-- Outgoing arc degree of a vertex in a `(z, r)`-mixed regular graph. -/
theorem IsMixedRegular.outArcDegree_eq [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r : ℕ} (h : X.IsMixedRegular z r) (v : V) :
    X.outArcDegree v = z := (h v).2.1

/-- Unoriented digon degree of a vertex in a `(z, r)`-mixed regular graph. -/
theorem IsMixedRegular.digonDegree_eq [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r : ℕ} (h : X.IsMixedRegular z r) (v : V) :
    X.digonDegree v = r := (h v).2.2

/-- In a `(z, r)`-mixed regular graph, `X.digon` is regular of degree `r`. -/
theorem IsMixedRegular.digon_isRegularOfDegree [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ} (h : X.IsMixedRegular z r) :
    X.digon.IsRegularOfDegree r :=
  fun v ↦ (X.digonDegree_def v).symm.trans (h.digonDegree_eq v)

/-- Every vertex of a `(z, r)`-mixed regular graph has total underlying degree `r + 2 * z`. -/
theorem IsMixedRegular.degree_eq [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r : ℕ} (h : X.IsMixedRegular z r) (v : V) :
    X.degree v = r + 2 * z := by
  rw [X.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree v, h.digonDegree_eq v,
    h.outArcDegree_eq v, h.inArcDegree_eq v]
  omega

/-- Every nonempty finite `(z, r)`-mixed regular graph has at least `r + 2 * z + 1` vertices. -/
theorem IsMixedRegular.card_ge_add_two_mul_add_one [Fintype V] [Nonempty V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ} (h : X.IsMixedRegular z r) :
    r + 2 * z + 1 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hlt : X.degree v < Fintype.card V := X.underlyingGraph.degree_lt_card_verts v
  rw [h.degree_eq v] at hlt
  omega

/-- Twice the digon count of a `(z, r)`-mixed regular graph equals `Fintype.card V * r`. -/
theorem IsMixedRegular.two_mul_digonCount_eq [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ} (h : X.IsMixedRegular z r) :
    2 * X.digonCount = Fintype.card V * r := by
  rw [← X.sum_digonDegree_eq_two_mul_digonCount]
  simp [h.digonDegree_eq]

/-- The oriented arc count of a `(z, r)`-mixed regular graph equals `Fintype.card V * z`. -/
theorem IsMixedRegular.arcCount_eq [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r : ℕ} (h : X.IsMixedRegular z r) :
    X.arcCount = Fintype.card V * z := by
  rw [← X.sum_outArcDegree_eq_arcCount]
  simp [h.outArcDegree_eq]

/-- Reversing all arcs preserves `(z, r)`-mixed regularity. -/
theorem IsMixedRegular.reverse [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r : ℕ} (h : X.IsMixedRegular z r) :
    X.reverse.IsMixedRegular z r :=
  fun v ↦ ⟨by simpa using h.outArcDegree_eq v, by simpa using h.inArcDegree_eq v,
    by simpa using h.digonDegree_eq v⟩

/-- Mixed-graph isomorphisms preserve and reflect `(z, r)`-mixed regularity. -/
theorem Iso.isMixedRegular_iff [Fintype V] [Fintype W] {X : MixedGraph V} {Y : MixedGraph W}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    [DecidableRel Y.digon.Adj] [DecidableRel Y.arc] (φ : X.Iso Y) {z r : ℕ} :
    Y.IsMixedRegular z r ↔ X.IsMixedRegular z r := by
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · exact ⟨(iso_inArcDegree_eq φ v).symm.trans (h.inArcDegree_eq (φ v)),
      (iso_outArcDegree_eq φ v).symm.trans (h.outArcDegree_eq (φ v)),
      (iso_digonDegree_eq φ v).symm.trans (h.digonDegree_eq (φ v))⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    exact ⟨(iso_inArcDegree_eq φ v).trans (h.inArcDegree_eq v),
      (iso_outArcDegree_eq φ v).trans (h.outArcDegree_eq v),
      (iso_digonDegree_eq φ v).trans (h.digonDegree_eq v)⟩

/-- Embedding a finite simple graph `G` yields a `(0, r)`-mixed regular graph if and only if `G`
is regular of degree `r`. -/
@[simp]
theorem isMixedRegular_ofSimpleGraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} :
    (ofSimpleGraph G).IsMixedRegular 0 r ↔ G.IsRegularOfDegree r := by
  have hcard_eq : ∀ v : V,
      Fintype.card ((ofSimpleGraph G).digon.neighborSet v) = Fintype.card (G.neighborSet v) := by
    intro v
    have heq : (ofSimpleGraph G).digon.neighborSet v = G.neighborSet v := by
      rw [ofSimpleGraph_digon]
    let e : (ofSimpleGraph G).digon.neighborSet v ≃ G.neighborSet v := heq ▸ Equiv.refl _
    exact Fintype.card_congr e
  refine ⟨fun h v ↦ ?_, fun h v ↦ ⟨?_, ?_, ?_⟩⟩
  · have hd := h.digonDegree_eq v
    rw [digonDegree_def, ← SimpleGraph.card_neighborSet_eq_degree] at hd
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← hcard_eq v]
    exact hd
  · simp [inArcDegree_def]
  · simp [outArcDegree_def]
  · rw [digonDegree_def, ← SimpleGraph.card_neighborSet_eq_degree, hcard_eq v,
      SimpleGraph.card_neighborSet_eq_degree]
    exact h v

/-- A finite mixed graph `X` is a `[z, r; g]`-mixed graph (`IsMixedRegularOfGirth z r g`) if it is
`(z, r)`-mixed regular and has mixed girth `g`. -/
def IsMixedRegularOfGirth [Fintype V] (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] (z r g : ℕ) : Prop :=
  X.IsMixedRegular z r ∧ X.mixedGirth = g

lemma isMixedRegularOfGirth_def [Fintype V] (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] (z r g : ℕ) :
    X.IsMixedRegularOfGirth z r g = (X.IsMixedRegular z r ∧ X.mixedGirth = g) := by rfl

/-- Characterization of `MixedGraph.IsMixedRegularOfGirth`. -/
@[grind =]
theorem isMixedRegularOfGirth_iff [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r g : ℕ} :
    X.IsMixedRegularOfGirth z r g ↔ X.IsMixedRegular z r ∧ X.mixedGirth = g := by rfl

/-- Extract `(z, r)`-mixed regularity from `X.IsMixedRegularOfGirth z r g`. -/
theorem IsMixedRegularOfGirth.isMixedRegular [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r g : ℕ}
    (h : X.IsMixedRegularOfGirth z r g) : X.IsMixedRegular z r := h.1

/-- Extract `X.mixedGirth = g` from `X.IsMixedRegularOfGirth z r g`. -/
theorem IsMixedRegularOfGirth.mixedGirth_eq [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r g : ℕ}
    (h : X.IsMixedRegularOfGirth z r g) : X.mixedGirth = g := h.2

/-- For nonzero `g`, `X.mixedGirth = g` is equivalent to `X.mixedEgirth = (g : ℕ∞)`. -/
theorem mixedGirth_eq_iff_mixedEgirth_eq {X : MixedGraph V} {g : ℕ} (hg : g ≠ 0) :
    X.mixedGirth = g ↔ X.mixedEgirth = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [mixedGirth_def, h]⟩
  have hna : ¬ X.IsMixedAcyclic := fun ha ↦ hg (h ▸ mixedGirth_eq_zero_iff_isMixedAcyclic.mpr ha)
  have hne : X.mixedEgirth ≠ ⊤ := mixedEgirth_ne_top_iff.mpr hna
  rw [← h, mixedGirth_def, ENat.natCast_toNat hne]

/-- Reversing all arcs preserves `IsMixedRegularOfGirth z r g`. -/
theorem IsMixedRegularOfGirth.reverse [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r g : ℕ} (h : X.IsMixedRegularOfGirth z r g) :
    X.reverse.IsMixedRegularOfGirth z r g :=
  ⟨h.1.reverse, X.mixedGirth_reverse.trans h.2⟩

/-- Mixed-graph isomorphisms preserve and reflect `IsMixedRegularOfGirth z r g`. -/
theorem Iso.isMixedRegularOfGirth_iff [Fintype V] [Fintype W] {X : MixedGraph V}
    {Y : MixedGraph W} [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    [DecidableRel Y.digon.Adj] [DecidableRel Y.arc] (φ : X.Iso Y) {z r g : ℕ} :
    Y.IsMixedRegularOfGirth z r g ↔ X.IsMixedRegularOfGirth z r g :=
  ⟨fun ⟨hr, hg⟩ ↦ ⟨φ.isMixedRegular_iff.mp hr, φ.mixedGirth_eq.symm.trans hg⟩,
    fun ⟨hr, hg⟩ ↦ ⟨φ.isMixedRegular_iff.mpr hr, φ.mixedGirth_eq.trans hg⟩⟩

/-- Embedding a finite simple graph `G` yields a `[0, r; g]`-mixed graph if and only if `G` is
`r`-regular of girth `g`. -/
@[simp]
theorem isMixedRegularOfGirth_ofSimpleGraph_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r g : ℕ} :
    (ofSimpleGraph G).IsMixedRegularOfGirth 0 r g ↔ G.IsRegularOfDegree r ∧ G.girth = g := by
  rw [isMixedRegularOfGirth_iff, isMixedRegular_ofSimpleGraph_iff, mixedGirth_ofSimpleGraph]

private lemma exists_pure_arc_cycle_of_pos_arc [Fintype V] [Nonempty V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ}
    (h : X.IsMixedRegular z r) (hz : 0 < z) :
    ∃ (v : V) (c : ArrowWalk (Digraph.AdjHom ⟨X.arc⟩) v v),
      c.IsCycle ∧ X.mixedEgirth ≤ c.length := by
  let D : Digraph V := ⟨X.arc⟩
  let _ : DecidableRel D.Adj := ‹DecidableRel X.arc›
  have hD_ori : D.IsOriented := fun u v huv hvu ↦ X.arc_asymm huv hvu
  have hnot_acyc : ¬ D.IsAcyclic := by
    intro hacyc
    obtain ⟨v, hv⟩ := hacyc.exists_isSource
    have hin0 : D.inDegree v = 0 := (Digraph.isSource_iff_inDegree_eq_zero.mp hv)
    have hinz : D.inDegree v = z :=
      (D.inDegree_eq_card_filter v).trans ((inArcDegree_def X v).symm.trans (h.inArcDegree_eq v))
    omega
  have hne_top : D.egirth ≠ ⊤ := Digraph.egirth_ne_top_iff_not_isAcyclic.mpr hnot_acyc
  obtain ⟨v, c, hc, hlen⟩ := Digraph.exists_isCycle_length_eq_egirth_of_ne_top hne_top
  have heg_le : X.mixedEgirth ≤ D.egirth := by
    rw [← mixedEgirth_ofOrientedDigraph D hD_ori]
    exact mixedEgirth_anti bot_le (fun _ _ ha ↦ ha)
  exact ⟨v, c, hc, heg_le.trans hlen.symm.le⟩

/-- A nonempty finite `(z, r)`-mixed regular graph with `0 < z` is never mixed-acyclic. -/
theorem IsMixedRegular.not_isMixedAcyclic_of_pos_arc [Fintype V] [Nonempty V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ}
    (h : X.IsMixedRegular z r) (hz : 0 < z) :
    ¬ X.IsMixedAcyclic := by
  obtain ⟨_, c, _, hle⟩ := exists_pure_arc_cycle_of_pos_arc h hz
  exact mixedEgirth_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top c.length) hle)

/-- Every nonempty finite `[z, r; g]`-mixed graph with `0 < z` has girth `3 ≤ g`. -/
theorem IsMixedRegularOfGirth.three_le_girth_of_pos_arc [Fintype V] [Nonempty V]
    {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r g : ℕ}
    (h : X.IsMixedRegularOfGirth z r g) (hz : 0 < z) :
    3 ≤ g :=
  h.2 ▸ three_le_mixedGirth (h.1.not_isMixedAcyclic_of_pos_arc hz)

end MixedRegular

/-! ### 2. Order Predicates, Mixed Cages, and `mixedCageOrder` -/

section MixedCages

universe u

private def comapEquiv {V W : Type*} (X : MixedGraph W) (e : V ≃ W) : MixedGraph V where
  digon := X.digon.comap e
  arc u v := X.arc (e u) (e v)
  arc_asymm _ _ h := X.arc_asymm h
  disjoint_digon_arc _ _ hd ha := X.disjoint_digon_arc hd ha

private def isoComapEquiv {V W : Type*} (X : MixedGraph W) (e : V ≃ W) :
    (comapEquiv X e).Iso X :=
  ⟨e, .rfl, .rfl⟩

/-- `ExistsMixedRegularGirthOfOrder z r g n` holds when `0 < n` and `Fin n` carries a
`[z, r; g]`-mixed graph. -/
def ExistsMixedRegularGirthOfOrder (z r g n : ℕ) : Prop :=
  0 < n ∧ ∃ (X : MixedGraph (Fin n)) (_ : DecidableRel X.digon.Adj) (_ : DecidableRel X.arc),
    X.IsMixedRegularOfGirth z r g

lemma existsMixedRegularGirthOfOrder_def (z r g n : ℕ) :
    ExistsMixedRegularGirthOfOrder z r g n =
      (0 < n ∧ ∃ (X : MixedGraph (Fin n)) (_ : DecidableRel X.digon.Adj)
        (_ : DecidableRel X.arc), X.IsMixedRegularOfGirth z r g) := by rfl

/-- Characterization of `MixedGraph.ExistsMixedRegularGirthOfOrder`. -/
@[grind =]
theorem existsMixedRegularGirthOfOrder_iff {z r g n : ℕ} :
    ExistsMixedRegularGirthOfOrder z r g n ↔
      0 < n ∧ ∃ (X : MixedGraph (Fin n)) (_ : DecidableRel X.digon.Adj)
        (_ : DecidableRel X.arc), X.IsMixedRegularOfGirth z r g := by rfl

/-- Every witness to `ExistsMixedRegularGirthOfOrder z r g n` has positive order `0 < n`. -/
theorem ExistsMixedRegularGirthOfOrder.pos {z r g n : ℕ}
    (h : ExistsMixedRegularGirthOfOrder z r g n) : 0 < n := h.1

/-- No `[z, r; g]`-mixed graph witness has order `0`. -/
@[simp]
theorem not_existsMixedRegularGirthOfOrder_zero (z r g : ℕ) :
    ¬ ExistsMixedRegularGirthOfOrder z r g 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- Construct `ExistsMixedRegularGirthOfOrder z r g (Fintype.card V)` from a `[z, r; g]`-mixed
graph on any nonempty finite vertex type `V`. -/
theorem ExistsMixedRegularGirthOfOrder.of_fintype {V : Type*} [Fintype V] [Nonempty V]
    {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r g : ℕ}
    (h : X.IsMixedRegularOfGirth z r g) :
    ExistsMixedRegularGirthOfOrder z r g (Fintype.card V) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let X' : MixedGraph (Fin (Fintype.card V)) := comapEquiv X e
  let hd : DecidableRel X'.digon.Adj := Classical.decRel X'.digon.Adj
  let ha : DecidableRel X'.arc := Classical.decRel X'.arc
  have φ : X'.Iso X := isoComapEquiv X e
  exact ⟨Fintype.card_pos, X', hd, ha, φ.isMixedRegularOfGirth_iff.mp h⟩

/-- Universe-polymorphic characterization of `ExistsMixedRegularGirthOfOrder z r g n`. -/
theorem existsMixedRegularGirthOfOrder_iff_fintype {z r g n : ℕ} :
    ExistsMixedRegularGirthOfOrder z r g n ↔
      ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (X : MixedGraph V)
        (_ : DecidableRel X.digon.Adj) (_ : DecidableRel X.arc),
        Fintype.card V = n ∧ X.IsMixedRegularOfGirth z r g := by
  refine ⟨fun ⟨hn, X, hd, ha, hX⟩ ↦ ?_, fun ⟨V, _, _, X, _, _, hcard, hX⟩ ↦ ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let X' : MixedGraph (ULift.{u} (Fin n)) := comapEquiv X Equiv.ulift
    let hd' : DecidableRel X'.digon.Adj := fun a b ↦ hd a.down b.down
    let ha' : DecidableRel X'.arc := fun a b ↦ ha a.down b.down
    have φ : X'.Iso X := isoComapEquiv X Equiv.ulift
    exact ⟨ULift.{u} (Fin n), inferInstance, inferInstance, X', hd', ha',
      by rw [Fintype.card_ulift, Fintype.card_fin], φ.isMixedRegularOfGirth_iff.mp hX⟩
  · exact hcard ▸ ExistsMixedRegularGirthOfOrder.of_fintype hX

/-- A nonempty finite mixed graph `X` is a `[z, r; g]`-mixed cage if it is a `[z, r; g]`-mixed
graph of minimum possible vertex order. -/
def IsMixedCage {V : Type*} [Fintype V] (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] (z r g : ℕ) : Prop :=
  Nonempty V ∧ X.IsMixedRegularOfGirth z r g ∧
    ∀ ⦃n : ℕ⦄, ExistsMixedRegularGirthOfOrder z r g n → Fintype.card V ≤ n

lemma isMixedCage_def {V : Type*} [Fintype V] (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] (z r g : ℕ) :
    X.IsMixedCage z r g =
      (Nonempty V ∧ X.IsMixedRegularOfGirth z r g ∧
        ∀ ⦃n : ℕ⦄, ExistsMixedRegularGirthOfOrder z r g n → Fintype.card V ≤ n) := by rfl

/-- Characterization of `MixedGraph.IsMixedCage`. -/
@[grind =]
theorem isMixedCage_iff {V : Type*} [Fintype V] {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {z r g : ℕ} :
    X.IsMixedCage z r g ↔
      Nonempty V ∧ X.IsMixedRegularOfGirth z r g ∧
        ∀ ⦃n : ℕ⦄, ExistsMixedRegularGirthOfOrder z r g n → Fintype.card V ≤ n := by rfl

/-- The minimum order `n[z, r; g]` of a `[z, r; g]`-mixed cage, defined as the infimum of all
positive orders `n` admitting a `[z, r; g]`-mixed graph (`0` if none exists). -/
noncomputable def mixedCageOrder (z r g : ℕ) : ℕ :=
  sInf {n : ℕ | ExistsMixedRegularGirthOfOrder z r g n}

lemma mixedCageOrder_def (z r g : ℕ) :
    mixedCageOrder z r g = sInf {n : ℕ | ExistsMixedRegularGirthOfOrder z r g n} := by rfl

/-- Any order `n` carrying a `[z, r; g]`-mixed graph upper-bounds `mixedCageOrder z r g`. -/
theorem mixedCageOrder_le {z r g n : ℕ} (h : ExistsMixedRegularGirthOfOrder z r g n) :
    mixedCageOrder z r g ≤ n := by
  rw [mixedCageOrder_def]
  exact Nat.sInf_le h

/-- Any nonempty finite `[z, r; g]`-mixed graph `X : MixedGraph V` satisfies
`mixedCageOrder z r g ≤ Fintype.card V`. -/
theorem mixedCageOrder_le_card {V : Type*} [Fintype V] [Nonempty V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r g : ℕ}
    (h : X.IsMixedRegularOfGirth z r g) :
    mixedCageOrder z r g ≤ Fintype.card V :=
  mixedCageOrder_le (ExistsMixedRegularGirthOfOrder.of_fintype h)

/-- Whenever at least one `[z, r; g]`-mixed graph exists, `mixedCageOrder z r g` is attained by a
`[z, r; g]`-mixed graph of order `mixedCageOrder z r g`. -/
theorem existsMixedRegularGirthOfOrder_mixedCageOrder {z r g : ℕ}
    (h : ∃ n, ExistsMixedRegularGirthOfOrder z r g n) :
    ExistsMixedRegularGirthOfOrder z r g (mixedCageOrder z r g) := by
  rw [mixedCageOrder_def]
  have hne : {n : ℕ | ExistsMixedRegularGirthOfOrder z r g n}.Nonempty := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, hn⟩
  exact Nat.sInf_mem hne

/-- Whenever at least one `[z, r; g]`-mixed graph exists, `0 < mixedCageOrder z r g`. -/
theorem mixedCageOrder_pos {z r g : ℕ} (h : ∃ n, ExistsMixedRegularGirthOfOrder z r g n) :
    0 < mixedCageOrder z r g :=
  (existsMixedRegularGirthOfOrder_mixedCageOrder h).pos

/-- Lower-bound characterization of `mixedCageOrder z r g` when a `[z, r; g]`-mixed graph exists. -/
theorem le_mixedCageOrder_iff {z r g m : ℕ} (h : ∃ n, ExistsMixedRegularGirthOfOrder z r g n) :
    m ≤ mixedCageOrder z r g ↔ ∀ n, ExistsMixedRegularGirthOfOrder z r g n → m ≤ n :=
  ⟨fun hm _ hn ↦ hm.trans (mixedCageOrder_le hn),
    fun hall ↦ hall _ (existsMixedRegularGirthOfOrder_mixedCageOrder h)⟩

/-- A finite mixed graph `X` is a `[z, r; g]`-mixed cage if and only if `V` is nonempty, `X` is a
`[z, r; g]`-mixed graph, and `Fintype.card V = mixedCageOrder z r g`. -/
theorem isMixedCage_iff_card_eq_mixedCageOrder {V : Type*} [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r g : ℕ} :
    X.IsMixedCage z r g ↔
      Nonempty V ∧ X.IsMixedRegularOfGirth z r g ∧ Fintype.card V = mixedCageOrder z r g := by
  refine ⟨fun ⟨hne, hreg, hmin⟩ ↦ ⟨hne, hreg, ?_⟩, fun ⟨hne, hreg, hcard⟩ ↦ ⟨hne, hreg, ?_⟩⟩
  · have := hne
    have hex : ∃ n, ExistsMixedRegularGirthOfOrder z r g n :=
      ⟨Fintype.card V, ExistsMixedRegularGirthOfOrder.of_fintype hreg⟩
    exact le_antisymm (hmin (existsMixedRegularGirthOfOrder_mixedCageOrder hex))
      (mixedCageOrder_le_card hreg)
  · intro n hn
    rw [hcard]
    exact mixedCageOrder_le hn

/-- `MixedGraph.directedTriangle` on `Fin 3` is a `[1, 0; 3]`-mixed cage. -/
theorem isMixedCage_directedTriangle : directedTriangle.IsMixedCage 1 0 3 := by
  have hreg : directedTriangle.IsMixedRegular 1 0 := by
    intro v
    revert v; decide
  refine ⟨inferInstance, ⟨hreg, mixedGirth_directedTriangle⟩, ?_⟩
  intro n ⟨hn, Y, _, _, hY⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h3 : 3 ≤ Fintype.card (Fin n) := hY.1.card_ge_add_two_mul_add_one
  simpa using h3

/-- Exact evaluation `n[1, 0; 3] = 3`. -/
@[simp, grind =]
theorem mixedCageOrder_one_zero_three : mixedCageOrder 1 0 3 = 3 := by
  have hc := (isMixedCage_iff_card_eq_mixedCageOrder.mp isMixedCage_directedTriangle).2.2
  simpa using hc.symm

/-- Contrast witness: `MixedGraph.mixedTriangle` has constant total degree `2` and mixed girth `3`
on `Fin 3`, yet fails `IsMixedRegular z r` for all `z, r : ℕ`. -/
theorem not_isMixedRegular_mixedTriangle (z r : ℕ) : ¬ mixedTriangle.IsMixedRegular z r := by
  intro h
  have hd0 : mixedTriangle.digonDegree 0 = 1 := by decide
  have hd2 : mixedTriangle.digonDegree 2 = 0 := by decide
  have h0 := h.digonDegree_eq 0
  have h2 := h.digonDegree_eq 2
  omega

end MixedCages

/-! ### 3. The AHM Girth-Five Mixed-Cage Lower Bound -/

section AHMGirthFiveBound

variable {V : Type*}

private def mkMixedWalk3 {X : MixedGraph V} {a b c : V}
    (e₁ : X.toDigraph.Adj a b) (e₂ : X.toDigraph.Adj b c) (e₃ : X.toDigraph.Adj c a) :
    ArrowWalk X.toDigraph.AdjHom a a :=
  (((ArrowWalk.nil a).cons ⟨e₁⟩).cons ⟨e₂⟩).cons ⟨e₃⟩

private lemma not_mixed_triangle {X : MixedGraph V} (hg : 5 ≤ X.mixedEgirth)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (e₁ : X.toDigraph.Adj a b) (e₂ : X.toDigraph.Adj b c) (e₃ : X.toDigraph.Adj c a) : False := by
  let w := mkMixedWalk3 e₁ e₂ e₃
  have hlen : w.length = 3 := rfl
  have hw : X.IsMixedCycle w := by
    rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def, hlen]
    refine ⟨⟨by decide, ?_⟩, by decide⟩
    change ([b, c, a] : List V).Nodup
    simp [hab.symm, hbc, hca]
  have hle := hg.trans hw.mixedEgirth_le_length
  rw [hlen] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

private def mkMixedWalk4 {X : MixedGraph V} {a b c d : V}
    (e₁ : X.toDigraph.Adj a b) (e₂ : X.toDigraph.Adj b c)
    (e₃ : X.toDigraph.Adj c d) (e₄ : X.toDigraph.Adj d a) :
    ArrowWalk X.toDigraph.AdjHom a a :=
  ((((ArrowWalk.nil a).cons ⟨e₁⟩).cons ⟨e₂⟩).cons ⟨e₃⟩).cons ⟨e₄⟩

private lemma not_mixed_quad {X : MixedGraph V} (hg : 5 ≤ X.mixedEgirth)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e₁ : X.toDigraph.Adj a b) (e₂ : X.toDigraph.Adj b c)
    (e₃ : X.toDigraph.Adj c d) (e₄ : X.toDigraph.Adj d a) : False := by
  let w := mkMixedWalk4 e₁ e₂ e₃ e₄
  have hlen : w.length = 4 := rfl
  have hw : X.IsMixedCycle w := by
    rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def, hlen]
    refine ⟨⟨by decide, ?_⟩, by decide⟩
    change ([b, c, d, a] : List V).Nodup
    simp [hbc, hbd, hab.symm, hcd, hac.symm, had.symm]
  have hle := hg.trans hw.mixedEgirth_le_length
  rw [hlen] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

private lemma exists_arc_path_five [Fintype V] [Nonempty V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ}
    (h : X.IsMixedRegular z r) (hz : 0 < z) (hg : 5 ≤ X.mixedEgirth) :
    ∃ f : Fin 5 ↪ V,
      X.arc (f 0) (f 1) ∧ X.arc (f 1) (f 2) ∧ X.arc (f 2) (f 3) ∧ X.arc (f 3) (f 4) := by
  let D : Digraph V := ⟨X.arc⟩
  obtain ⟨v, c, hc, hle⟩ := exists_pure_arc_cycle_of_pos_arc h hz
  have hlen5 : 5 ≤ c.length := Nat.cast_le.mp (hg.trans hle)
  have hcl : (@Quiver.Path.vertices V ⟨D.AdjHom⟩ v v c).length = c.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
  have hvl : c.vertices.length = c.length + 1 := hcl
  have htail_nodup : c.vertices.tail.Nodup := ((ArrowWalk.isCycle_def c).mp hc).2
  have hchain : c.vertices.IsChain X.arc := Digraph.isChain_vertices (D := D) c
  have hadj : ∀ (k : ℕ) (hk : k + 1 < c.vertices.length),
      X.arc (c.vertices[k]'(by omega)) (c.vertices[k + 1]'hk) :=
    fun k hk ↦ List.isChain_iff_getElem.mp hchain k hk
  let g : Fin 5 → V := fun i ↦ c.vertices[i.val + 1]'(by have := i.isLt; omega)
  have htl : c.vertices.tail.length = c.length := by
    have hlt := @List.length_tail V c.vertices
    omega
  have hg_inj : Injective g := by
    intro i j hij
    have hilt := i.isLt
    have hjlt := j.isLt
    have hget : ∀ k : Fin 5,
        c.vertices.tail[k.val]'(by have := k.isLt; omega) = g k :=
      fun k ↦ List.getElem_tail (by have := k.isLt; omega)
    have hinj := List.nodup_iff_injective_getElem.mp htail_nodup
    let fi : Fin c.vertices.tail.length := ⟨i.val, by omega⟩
    let fj : Fin c.vertices.tail.length := ⟨j.val, by omega⟩
    have hfeq : c.vertices.tail[fi.val]'fi.isLt = c.vertices.tail[fj.val]'fj.isLt := by
      dsimp only [fi, fj]
      rw [hget i, hget j, hij]
    have hidx : fi = fj := @hinj fi fj hfeq
    have hval : fi.val = fj.val := congrArg Fin.val hidx
    exact Fin.ext hval
  exact ⟨⟨g, hg_inj⟩, hadj 1 (by omega), hadj 2 (by omega), hadj 3 (by omega), hadj 4 (by omega)⟩

/-- **Araujo-Pardo--Hernández-Cruz--Montellano-Ballesteros girth-five lower bound**: every nonempty
finite `(z, r)`-mixed regular graph `X` with `0 < z` and `5 ≤ X.mixedEgirth` has at least
`r ^ 2 + r + 5` vertices. -/
theorem IsMixedRegular.card_ge_sq_add_add_five_of_five_le_mixedEgirth [Fintype V] [Nonempty V]
    {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ}
    (h : X.IsMixedRegular z r) (hz : 0 < z) (hg : 5 ≤ X.mixedEgirth) :
    r ^ 2 + r + 5 ≤ Fintype.card V := by
  classical
  obtain ⟨f, ha01, ha12, ha23, ha34⟩ := exists_arc_path_five h hz hg
  let v1 := f 1
  let v2 := f 2
  have hne : ∀ {i j : Fin 5}, i ≠ j → f i ≠ f j := fun hij hEq ↦ hij (f.injective hEq)
  let S0 : Finset V := Finset.univ.map f
  let S1 : Finset V := X.digon.neighborFinset v1
  let S2 : Finset V := X.digon.neighborFinset v2
  let W : V → Finset V := fun u ↦ (X.digon.neighborFinset u).erase v2
  let S3 : Finset V := S2.biUnion W
  have hd01 : Disjoint S0 S1 := by
    refine Finset.disjoint_left.mpr fun x hx0 hx1 ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx0
    have hd : X.digon.Adj v1 (f i) := (X.digon.mem_neighborFinset v1 (f i)).mp hx1
    fin_cases i
    · exact X.disjoint_digon_arc hd.symm ha01
    · exact X.digon.loopless.irrefl v1 hd
    · exact X.disjoint_digon_arc hd ha12
    · exact not_mixed_triangle hg (hne (by decide)) (hne (by decide)) (hne (by decide))
        (.inr ha12) (.inr ha23) (.inl hd.symm)
    · exact not_mixed_quad hg (hne (by decide)) (hne (by decide)) (hne (by decide))
        (hne (by decide)) (hne (by decide)) (hne (by decide))
        (.inr ha12) (.inr ha23) (.inr ha34) (.inl hd.symm)
  have hd02 : Disjoint S0 S2 := by
    refine Finset.disjoint_left.mpr fun x hx0 hx2 ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx0
    have hd : X.digon.Adj v2 (f i) := (X.digon.mem_neighborFinset v2 (f i)).mp hx2
    fin_cases i
    · exact not_mixed_triangle hg (hne (by decide)) (hne (by decide)) (hne (by decide))
        (.inr ha01) (.inr ha12) (.inl hd)
    · exact X.disjoint_digon_arc hd.symm ha12
    · exact X.digon.loopless.irrefl v2 hd
    · exact X.disjoint_digon_arc hd ha23
    · exact not_mixed_triangle hg (hne (by decide)) (hne (by decide)) (hne (by decide))
        (.inr ha23) (.inr ha34) (.inl hd.symm)
  have hd12 : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    have hd1 : X.digon.Adj v1 u := (X.digon.mem_neighborFinset v1 u).mp hu1
    have hd2 : X.digon.Adj v2 u := (X.digon.mem_neighborFinset v2 u).mp hu2
    exact not_mixed_triangle hg (hne (by decide)) hd2.ne hd1.ne'
      (.inr ha12) (.inl hd2) (.inl hd1.symm)
  have hd03 : Disjoint S0 S3 := by
    refine Finset.disjoint_left.mpr fun x hx0 hx3 ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx0
    obtain ⟨u, hu2, hxu⟩ := Finset.mem_biUnion.mp hx3
    have hu_not0 : u ∉ S0 := Finset.disjoint_right.mp hd02 hu2
    have hunf : ∀ j : Fin 5, u ≠ f j :=
      fun j hj ↦ hu_not0 (hj ▸ Finset.mem_map_of_mem f (mem_univ j))
    have hd2u : X.digon.Adj v2 u := (X.digon.mem_neighborFinset v2 u).mp hu2
    obtain ⟨hne_v2, hdux⟩ := Finset.mem_erase.mp hxu
    have hdu : X.digon.Adj u (f i) := (X.digon.mem_neighborFinset u (f i)).mp hdux
    fin_cases i
    · exact not_mixed_quad hg (hne (by decide)) (hne (by decide)) (hunf 0).symm
        (hne (by decide)) (hunf 1).symm (hunf 2).symm
        (.inr ha01) (.inr ha12) (.inl hd2u) (.inl hdu)
    · exact not_mixed_triangle hg (hne (by decide)) (hunf 2).symm (hunf 1)
        (.inr ha12) (.inl hd2u) (.inl hdu)
    · exact hne_v2 rfl
    · exact not_mixed_triangle hg (hne (by decide)) (hunf 3).symm (hunf 2)
        (.inr ha23) (.inl hdu.symm) (.inl hd2u.symm)
    · exact not_mixed_quad hg (hne (by decide)) (hne (by decide)) (hunf 2).symm
        (hne (by decide)) (hunf 3).symm (hunf 4).symm
        (.inr ha23) (.inr ha34) (.inl hdu.symm) (.inl hd2u.symm)
  have hd13 : Disjoint S1 S3 := by
    refine Finset.disjoint_left.mpr fun w hw1 hw3 ↦ ?_
    obtain ⟨u, hu2, hwu⟩ := Finset.mem_biUnion.mp hw3
    have hd1w : X.digon.Adj v1 w := (X.digon.mem_neighborFinset v1 w).mp hw1
    have hd2u : X.digon.Adj v2 u := (X.digon.mem_neighborFinset v2 u).mp hu2
    obtain ⟨hw_ne_v2, hduw⟩ := Finset.mem_erase.mp hwu
    have hdu : X.digon.Adj u w := (X.digon.mem_neighborFinset u w).mp hduw
    have hu_ne_v1 : u ≠ v1 := fun hEq ↦ X.disjoint_digon_arc (hEq ▸ hd2u).symm ha12
    exact not_mixed_quad hg (hne (by decide)) hu_ne_v1.symm hd1w.ne
      hd2u.ne hw_ne_v2.symm hdu.ne
      (.inr ha12) (.inl hd2u) (.inl hdu) (.inl hd1w.symm)
  have hd23 : Disjoint S2 S3 := by
    refine Finset.disjoint_left.mpr fun w hw2 hw3 ↦ ?_
    obtain ⟨u, hu2, hwu⟩ := Finset.mem_biUnion.mp hw3
    have hd2w : X.digon.Adj v2 w := (X.digon.mem_neighborFinset v2 w).mp hw2
    have hd2u : X.digon.Adj v2 u := (X.digon.mem_neighborFinset v2 u).mp hu2
    have hdu : X.digon.Adj u w := (X.digon.mem_neighborFinset u w).mp (Finset.mem_erase.mp hwu).2
    exact not_mixed_triangle hg hd2u.ne hdu.ne hd2w.ne'
      (.inl hd2u) (.inl hdu) (.inl hd2w.symm)
  have hpair3 : (S2 : Set V).PairwiseDisjoint W := by
    intro u₁ hu₁ u₂ hu₂ hu12
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    have hd2u₁ : X.digon.Adj v2 u₁ := (X.digon.mem_neighborFinset v2 u₁).mp hu₁
    have hd2u₂ : X.digon.Adj v2 u₂ := (X.digon.mem_neighborFinset v2 u₂).mp hu₂
    obtain ⟨hw_ne_v2, hdu₁⟩ := Finset.mem_erase.mp hw₁
    have hdu₁w : X.digon.Adj u₁ w := (X.digon.mem_neighborFinset u₁ w).mp hdu₁
    have hdu₂w : X.digon.Adj u₂ w :=
      (X.digon.mem_neighborFinset u₂ w).mp (Finset.mem_erase.mp hw₂).2
    exact not_mixed_quad hg hd2u₁.ne hw_ne_v2.symm hd2u₂.ne hdu₁w.ne hu12 hdu₂w.ne'
      (.inl hd2u₁) (.inl hdu₁w) (.inl hdu₂w.symm) (.inl hd2u₂.symm)
  have hc0 : S0.card = 5 := by simp [S0]
  have hc1 : S1.card = r :=
    (X.digon.card_neighborFinset_eq_degree v1).trans
      ((X.digonDegree_def v1).symm.trans (h.digonDegree_eq v1))
  have hc2 : S2.card = r :=
    (X.digon.card_neighborFinset_eq_degree v2).trans
      ((X.digonDegree_def v2).symm.trans (h.digonDegree_eq v2))
  have hcW : ∀ u ∈ S2, (W u).card = r - 1 := by
    intro u hu
    have hmem : v2 ∈ X.digon.neighborFinset u :=
      (X.digon.mem_neighborFinset u v2).mpr ((X.digon.mem_neighborFinset v2 u).mp hu).symm
    rw [Finset.card_erase_of_mem hmem, X.digon.card_neighborFinset_eq_degree u,
      ← X.digonDegree_def u, h.digonDegree_eq u]
  have hc3 : S3.card = r * (r - 1) := by
    rw [Finset.card_biUnion hpair3, Finset.sum_congr rfl hcW, Finset.sum_const, hc2, smul_eq_mul]
  have hd_u1 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hd_u2 : Disjoint ((S0 ∪ S1) ∪ S2) S3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have htot : (((S0 ∪ S1) ∪ S2) ∪ S3).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hd_u2, Finset.card_union_of_disjoint hd_u1,
    Finset.card_union_of_disjoint hd01, hc0, hc1, hc2, hc3] at htot
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using htot
  · have hrr : r + r * (r - 1) = r ^ 2 := by
      rcases Nat.exists_eq_succ_of_ne_zero hr.ne' with ⟨m, rfl⟩
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring
    linarith

/-- Every nonempty finite `[z, r; 5]`-mixed graph with `0 < z` has at least `r ^ 2 + r + 5`
vertices. -/
theorem IsMixedRegularOfGirth.card_ge_ahmBound [Fintype V] [Nonempty V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ}
    (h : X.IsMixedRegularOfGirth z r 5) (hz : 0 < z) :
    r ^ 2 + r + 5 ≤ Fintype.card V := by
  have heg : X.mixedEgirth = 5 :=
    (mixedGirth_eq_iff_mixedEgirth_eq (by decide : (5 : ℕ) ≠ 0)).mp h.2
  exact h.1.card_ge_sq_add_add_five_of_five_le_mixedEgirth hz heg.symm.le

/-- **AHM lower bound on `mixedCageOrder z r 5`**: when `0 < z` and at least one `[z, r; 5]`-mixed
graph exists, `r ^ 2 + r + 5 ≤ mixedCageOrder z r 5` (in particular
`r ^ 2 + r + 5 ≤ mixedCageOrder 1 r 5` at `z = 1`). -/
theorem ahmBound_le_mixedCageOrder {z r : ℕ} (hz : 0 < z)
    (hex : ∃ n, ExistsMixedRegularGirthOfOrder z r 5 n) :
    r ^ 2 + r + 5 ≤ mixedCageOrder z r 5 := by
  rw [le_mixedCageOrder_iff hex]
  intro n ⟨hn, X, _, _, hX⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using hX.card_ge_ahmBound hz

end AHMGirthFiveBound

end MixedGraph
