module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import PaperLib.Combinatorics.HypergraphRegularity.BlowUpProof
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Super-Regular Pairs and the Komlós–Sárközy–Szemerédi Blow-Up Lemma

This module introduces `(ε, δ)`-super-regular pairs in finite simple graphs,
proves the canonical Komlós–Sárközy–Szemerédi bounded-degree Blow-Up Lemma in Lean with standard
axioms,
derives its standard graph-embedding corollaries,
and establishes base cases under standard Lean axioms and hypothesis-sharpness counterexamples.

1. **Super-regular pairs**: `SimpleGraph.IsSuperRegular G ε δ s t` combines `G.IsUniform ε s t`
   with minimum relative degree `δ` from every vertex in `s` into `t` and from every vertex in `t`
   into `s`. We develop its symmetry, monotonicity, edge-density lower bound, complete-bipartite
   criterion, small-cluster completeness forcing, and nontrivial witnesses on `Fin 4`.
2. **Blow-Up Lemma**: `SimpleGraph.blow_up_lemma.{u, v}` proves that for any
   `r Δ : ℕ` and `δ > 0`, there exists `ε > 0` such that any bounded-degree graph `H` admitting
   a homomorphism `c : H →g R` into an `r`-vertex reduced graph `R` embeds into any host graph `G`
   whose pairwise-disjoint clusters `V i` accommodate the fibers of `c` and form `(ε, δ)`-super-
   regular pairs along edges of `R`.
3. **Corollaries**: specialization to proper `r`-colorings
   (`SimpleGraph.blow_up_lemma_coloring`), spanning bijective embeddings
   (`SimpleGraph.blow_up_lemma_spanning`), and equipartite `K_r`-factors
   (`SimpleGraph.blow_up_lemma_equipartite_clique_factor`).
4. **Base cases (under standard Lean axioms)**: unconditional embeddings for complete-between
   cluster
   systems
   (`SimpleGraph.exists_copy_of_complete_between`), edgeless degree-zero pattern graphs
   (`SimpleGraph.exists_copy_of_degree_zero`), and small super-regular clusters with
   `ε < δ` and `|V i| * ε ≤ 1` (`SimpleGraph.exists_copy_of_isSuperRegular_small_clusters`).
5. **Sharpness counterexamples (under standard Lean axioms)**: refutations showing necessity of the
   minimum-degree
   condition (`SimpleGraph.not_blow_up_of_isUniform_without_minDegree`), the bounded maximum-degree
   hypothesis (`SimpleGraph.not_blow_up_without_bounded_maxDegree`), and `ε`-uniformity
   (`SimpleGraph.not_blow_up_without_isUniform`).

## Main declarations

* `SimpleGraph.IsSuperRegular`: `(ε, δ)`-super-regularity of a pair of vertex finsets `(s, t)`.
* `SimpleGraph.IsSuperRegular.le_edgeDensity`: nonempty `(ε, δ)`-super-regular pairs have edge
  density at least `δ`.
* `SimpleGraph.isSuperRegular_of_complete_between`,
  `SimpleGraph.IsSuperRegular.isCompleteBetween_of_card_le`: complete-between sufficiency and
  small-cluster completeness forcing.
* `SimpleGraph.blow_up_lemma`: canonical Komlós–Sárközy–Szemerédi Blow-Up Lemma.
* `SimpleGraph.blow_up_lemma_coloring`, `SimpleGraph.blow_up_lemma_spanning`,
  `SimpleGraph.blow_up_lemma_equipartite_clique_factor`: coloring, spanning, and equipartite
  clique-factor corollaries.
* `SimpleGraph.exists_copy_of_complete_between`, `SimpleGraph.exists_copy_of_degree_zero`,
  `SimpleGraph.exists_copy_of_isSuperRegular_small_clusters`: base cases in Lean with standard
  axioms.
* `SimpleGraph.not_blow_up_of_isUniform_without_minDegree`,
  `SimpleGraph.not_blow_up_without_bounded_maxDegree`,
  `SimpleGraph.not_blow_up_without_isUniform`: sharpness under standard Lean axioms
  counterexamples.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: `(ε, δ)`-Super-Regular Pairs -/

section SuperRegular

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A pair of vertex finsets `(s, t)` in a finite simple graph `G` is `(ε, δ)`-super-regular if it
is `ε`-uniform and every vertex in `s` (resp. `t`) has at least `δ * |t|` neighbors in `t`
(resp. `δ * |s|` neighbors in `s`). -/
def IsSuperRegular (G : SimpleGraph α) [DecidableRel G.Adj] (ε δ : ℝ)
    (s t : Finset α) : Prop :=
  G.IsUniform ε s t ∧
  (∀ a ∈ s, δ * (#t : ℝ) ≤ (#(G.neighborFinset a ∩ t) : ℝ)) ∧
  (∀ b ∈ t, δ * (#s : ℝ) ≤ (#(G.neighborFinset b ∩ s) : ℝ))

variable {G : SimpleGraph α} [DecidableRel G.Adj] {ε δ : ℝ} {s t : Finset α}

/-- Definitional unfolding of `SimpleGraph.IsSuperRegular`. -/
theorem isSuperRegular_def :
    G.IsSuperRegular ε δ s t =
      (G.IsUniform ε s t ∧
        (∀ a ∈ s, δ * (#t : ℝ) ≤ (#(G.neighborFinset a ∩ t) : ℝ)) ∧
        (∀ b ∈ t, δ * (#s : ℝ) ≤ (#(G.neighborFinset b ∩ s) : ℝ))) := by
  rfl

/-- Characterization of `(ε, δ)`-super-regularity in terms of uniformity and two-sided relative
minimum degree. -/
@[simp, grind =]
theorem isSuperRegular_iff :
    G.IsSuperRegular ε δ s t ↔
      G.IsUniform ε s t ∧
      (∀ a ∈ s, δ * (#t : ℝ) ≤ (#(G.neighborFinset a ∩ t) : ℝ)) ∧
      (∀ b ∈ t, δ * (#s : ℝ) ≤ (#(G.neighborFinset b ∩ s) : ℝ)) := by
  rfl

/-- An `(ε, δ)`-super-regular pair is `ε`-uniform. -/
theorem IsSuperRegular.isUniform (h : G.IsSuperRegular ε δ s t) : G.IsUniform ε s t := by
  exact h.1

/-- The uniformity parameter `ε` of an `(ε, δ)`-super-regular pair is strictly positive. -/
theorem IsSuperRegular.pos (h : G.IsSuperRegular ε δ s t) : 0 < ε :=
  h.isUniform.pos

/-- Every vertex in the left set `s` of an `(ε, δ)`-super-regular pair `(s, t)` has at least
`δ * |t|` neighbors in `t`. -/
theorem IsSuperRegular.deg_left (h : G.IsSuperRegular ε δ s t) {a : α} (ha : a ∈ s) :
    δ * (#t : ℝ) ≤ (#(G.neighborFinset a ∩ t) : ℝ) := by
  exact h.2.1 a ha

/-- Every vertex in the right set `t` of an `(ε, δ)`-super-regular pair `(s, t)` has at least
`δ * |s|` neighbors in `s`. -/
theorem IsSuperRegular.deg_right (h : G.IsSuperRegular ε δ s t) {b : α} (hb : b ∈ t) :
    δ * (#s : ℝ) ≤ (#(G.neighborFinset b ∩ s) : ℝ) := by
  exact h.2.2 b hb

/-- Super-regularity is symmetric in the two vertex sets. -/
theorem IsSuperRegular.symm (h : G.IsSuperRegular ε δ s t) : G.IsSuperRegular ε δ t s := by
  exact ⟨h.isUniform.symm, fun b hb ↦ h.deg_right hb, fun a ha ↦ h.deg_left ha⟩

/-- Symmetry equivalence for `(ε, δ)`-super-regular pairs. -/
theorem isSuperRegular_comm : G.IsSuperRegular ε δ s t ↔ G.IsSuperRegular ε δ t s :=
  ⟨IsSuperRegular.symm, IsSuperRegular.symm⟩

/-- Super-regularity is monotone in the uniformity error `ε` and antitone in the minimum-degree
threshold `δ`. -/
theorem IsSuperRegular.mono {ε' δ' : ℝ} (h : G.IsSuperRegular ε δ s t)
    (hε : ε ≤ ε') (hδ : δ' ≤ δ) : G.IsSuperRegular ε' δ' s t := by
  exact ⟨h.isUniform.mono hε,
    fun a ha ↦ (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans (h.deg_left ha),
    fun b hb ↦ (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans (h.deg_right hb)⟩

private lemma card_interedges_eq_sum_card_neighborFinset_inter (s t : Finset α) :
    #(G.interedges s t) = ∑ a ∈ s, #(G.neighborFinset a ∩ t) := by
  have hbi : G.interedges s t = s.biUnion fun a ↦
      (G.neighborFinset a ∩ t).map ⟨(a, ·), Prod.mk_right_injective a⟩ := by
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_biUnion, mem_map, mem_inter, mem_neighborFinset,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    exact ⟨fun ⟨ha, hb, hadj⟩ ↦ ⟨a, ha, b, ⟨hadj, hb⟩, rfl, rfl⟩,
      fun ⟨_, ha', _, ⟨hadj, hb'⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨ha', hb', hadj⟩⟩
  rw [hbi, card_biUnion]
  · exact sum_congr rfl fun _ _ ↦ card_map _
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_map.1 hx₁ with ⟨_, _, rfl⟩
    rcases mem_map.1 hx₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

/-- Any nonempty `(ε, δ)`-super-regular pair has edge density at least `δ`. -/
theorem IsSuperRegular.le_edgeDensity (h : G.IsSuperRegular ε δ s t)
    (hs : s.Nonempty) (ht : t.Nonempty) : δ ≤ (G.edgeDensity s t : ℝ) := by
  have hpos : (0 : ℝ) < (#s : ℝ) * (#t : ℝ) :=
    mul_pos (Nat.cast_pos.2 hs.card_pos) (Nat.cast_pos.2 ht.card_pos)
  rw [edgeDensity_def]
  push_cast
  rw [le_div_iff₀ hpos, card_interedges_eq_sum_card_neighborFinset_inter]
  push_cast
  calc
    δ * ((#s : ℝ) * (#t : ℝ)) = ∑ _a ∈ s, δ * (#t : ℝ) := by
      rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ s, (#(G.neighborFinset a ∩ t) : ℝ) := sum_le_sum fun a ha ↦ h.deg_left ha

omit [DecidableEq α] [Fintype α] in
private lemma edgeDensity_eq_one_of_complete_between
    {u v : Finset α} (hu : u.Nonempty) (hv : v.Nonempty)
    (hadj : ∀ a ∈ u, ∀ b ∈ v, G.Adj a b) :
    G.edgeDensity u v = 1 := by
  have hinter : G.interedges u v = u ×ˢ v := by
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_product]
    exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩,
      fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hadj a ha b hb⟩⟩
  rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self]
  exact mul_ne_zero (Nat.cast_ne_zero.2 hu.card_pos.ne') (Nat.cast_ne_zero.2 hv.card_pos.ne')

/-- Any pair of vertex sets `(s, t)` with all cross-edges present in `G` is `(ε, δ)`-super-regular
for every `ε > 0` and `δ ≤ 1`. -/
theorem isSuperRegular_of_complete_between (hε : 0 < ε) (hδ : δ ≤ 1)
    (hadj : ∀ a ∈ s, ∀ b ∈ t, G.Adj a b) : G.IsSuperRegular ε δ s t := by
  refine ⟨?_, ?_, ?_⟩
  · intro s' hs' t' ht' hs ht
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp [subset_empty.1 hs', hε]
    rcases t.eq_empty_or_nonempty with rfl | htne
    · simp [subset_empty.1 ht', hε]
    have hs'ne : s'.Nonempty := card_pos.1 <| Nat.cast_pos.1 <|
      (mul_pos (Nat.cast_pos.2 hsne.card_pos) hε).trans_le hs
    have ht'ne : t'.Nonempty := card_pos.1 <| Nat.cast_pos.1 <|
      (mul_pos (Nat.cast_pos.2 htne.card_pos) hε).trans_le ht
    have hd : G.edgeDensity s t = 1 := edgeDensity_eq_one_of_complete_between hsne htne hadj
    have hd' : G.edgeDensity s' t' = 1 :=
      edgeDensity_eq_one_of_complete_between hs'ne ht'ne
        fun a ha b hb ↦ hadj a (hs' ha) b (ht' hb)
    simp [hd, hd', hε]
  · intro a ha
    have heq : G.neighborFinset a ∩ t = t := inter_eq_right.2 fun b hb ↦
      (mem_neighborFinset G a b).2 (hadj a ha b hb)
    rw [heq]
    nlinarith [Nat.cast_nonneg (α := ℝ) #t]
  · intro b hb
    have heq : G.neighborFinset b ∩ s = s := inter_eq_right.2 fun a ha ↦
      (mem_neighborFinset G b a).2 (hadj a ha b hb).symm
    rw [heq]
    nlinarith [Nat.cast_nonneg (α := ℝ) #s]

/-- Small-cluster completeness forcing: if `(s, t)` is `(ε, δ)`-super-regular with `ε < δ` and
both `|s| * ε ≤ 1` and `|t| * ε ≤ 1`, then every vertex of `s` is adjacent to every vertex of
`t`. -/
theorem IsSuperRegular.isCompleteBetween_of_card_le (h : G.IsSuperRegular ε δ s t)
    (hεδ : ε < δ) (hs : (#s : ℝ) * ε ≤ 1) (ht : (#t : ℝ) * ε ≤ 1) :
    ∀ a ∈ s, ∀ b ∈ t, G.Adj a b := by
  intro a ha b hb
  by_contra hab
  have hsub : |(G.edgeDensity {a} {b} : ℝ) - (G.edgeDensity s t : ℝ)| < ε := by
    refine h.isUniform (singleton_subset_iff.2 ha) (singleton_subset_iff.2 hb) ?_ ?_
    · simpa using hs
    · simpa using ht
  have hzero : G.edgeDensity {a} {b} = 0 := by
    have hinter : G.interedges {a} {b} = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_interedges_iff, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl, rfl, hadj⟩
      exact hab hadj
    simp [edgeDensity_def, hinter]
  have hd_nonneg : (0 : ℝ) ≤ (G.edgeDensity s t : ℝ) := by
    exact_mod_cast G.edgeDensity_nonneg s t
  have hd_lt : (G.edgeDensity s t : ℝ) < ε := by
    rw [hzero, Rat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hd_nonneg] at hsub
    exact hsub
  linarith [h.le_edgeDensity ⟨a, ha⟩ ⟨b, hb⟩]

/-- Nontrivial positive witness on `Fin 4`: in the complete graph on `Fin 4`, the disjoint pair
`({0, 1}, {2, 3})` is `(1 / 2, 1)`-super-regular. -/
theorem isSuperRegular_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsSuperRegular (1 / 2) 1 ({0, 1} : Finset (Fin 4))
      ({2, 3} : Finset (Fin 4)) := by
  refine isSuperRegular_of_complete_between (by norm_num) le_rfl fun a ha b hb ↦ ?_
  fin_cases a <;> fin_cases b <;> simp_all

/-- Nontrivial negative witness on `Fin 4`: the nonempty single-edge graph with edge `{0, 2}`
fails `(1 / 2, 1 / 2)`-super-regularity on `({0, 1}, {2, 3})`. -/
theorem not_isSuperRegular_singleEdge_fin4 :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
    G.Adj 0 2 ∧ ¬ G.IsSuperRegular (1 / 2) (1 / 2) ({0, 1} : Finset (Fin 4))
      ({2, 3} : Finset (Fin 4)) := by
  intro G
  refine ⟨Or.inl ⟨rfl, rfl⟩, fun hsr ↦ ?_⟩
  have hdeg := hsr.deg_left (a := (1 : Fin 4)) (by decide)
  have hempty : G.neighborFinset (1 : Fin 4) ∩ ({2, 3} : Finset (Fin 4)) = ∅ := by
    ext x
    simp only [mem_inter, mem_neighborFinset, notMem_empty, iff_false, not_and]
    intro hadj
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  have hcard : #({2, 3} : Finset (Fin 4)) = 2 := by decide
  rw [hempty, hcard, card_empty] at hdeg
  norm_num at hdeg

end SuperRegular

/-! ### Section 2: Komlós–Sárközy–Szemerédi Blow-Up Lemma -/

/-- **Komlós–Sárközy–Szemerédi Blow-Up Lemma** (Combinatorica 17 (1997), 109–123):
for every cluster count `r`, maximum degree bound `Δ`, and minimum relative degree `δ > 0`,
there exists `ε > 0` such that any graph `H` of maximum degree at most `Δ` admitting a
homomorphism `c : H →g R` into an `r`-vertex reduced graph `R` embeds into any host graph `G`
with pairwise-disjoint clusters `V : Fin r → Finset α` satisfying `#{u : β | c u = i} ≤ #(V i)`
for all `i` and `G.IsSuperRegular ε δ (V i) (V j)` along every edge `R.Adj i j`, with each vertex
`u` mapped into `V (c u)`. -/
theorem blow_up_lemma.{u, v} (r Δ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α]
        {β : Type v} [Fintype β]
        (R : SimpleGraph (Fin r))
        (G : SimpleGraph α) [DecidableRel G.Adj]
        (H : SimpleGraph β) [DecidableRel H.Adj]
        (V : Fin r → Finset α)
        (c : H →g R),
        (∀ u : β, H.degree u ≤ Δ) →
        (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) →
        (∀ i : Fin r, #{u : β | c u = i} ≤ #(V i)) →
        (∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε δ (V i) (V j)) →
        ∃ φ : H.Copy G, ∀ u : β, φ u ∈ V (c u) := by
  obtain ⟨ε, hε, hproof⟩ := blow_up_lemma_proof.{u, v} r Δ hδ
  refine ⟨ε, hε, ?_⟩
  intro α _ _ β _ R G _ H _ V c hΔ hdisj hcard hsr
  exact hproof R G H V c hΔ hdisj hcard
    (fun i j hR ↦ (hsr i j hR).isUniform)
    (fun i j hR _ ha ↦ (hsr i j hR).deg_left ha)

/-! ### Section 3: Blow-Up Lemma Corollaries -/

/-- Coloring specialization of the Blow-Up Lemma (`R = ⊤`): any `r`-colored graph `H` with
`H.maxDegree ≤ Δ` embeds cluster-respectingly into `r` pairwise-disjoint, pairwise
`(ε, δ)`-super-regular clusters accommodating its color classes. -/
theorem blow_up_lemma_coloring.{u, v} (r Δ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α]
        {β : Type v} [Fintype β]
        (G : SimpleGraph α) [DecidableRel G.Adj]
        (H : SimpleGraph β) [DecidableRel H.Adj]
        (V : Fin r → Finset α)
        (c : H.Coloring (Fin r)),
        H.maxDegree ≤ Δ →
        (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) →
        (∀ i : Fin r, #{u : β | c u = i} ≤ #(V i)) →
        (∀ i j : Fin r, i ≠ j → G.IsSuperRegular ε δ (V i) (V j)) →
        ∃ φ : H.Copy G, ∀ u : β, φ u ∈ V (c u) := by
  obtain ⟨ε, hε, hblow⟩ := blow_up_lemma.{u, v} r Δ hδ
  refine ⟨ε, hε, ?_⟩
  intro α _ _ β _ G _ H _ V c hΔ hdisj hcard hsr
  exact hblow (⊤ : SimpleGraph (Fin r)) G H V c
    (fun u ↦ (H.degree_le_maxDegree u).trans hΔ) hdisj hcard
    (fun i j hij ↦ hsr i j hij)

/-- Spanning specialization of the Blow-Up Lemma: when the clusters `V i` partition the entire
vertex set of `G` and match the exact color-class cardinalities `#{u : β | c u = i} = #(V i)`, the
resulting cluster-respecting copy `φ : H.Copy G` is bijective on vertices. -/
theorem blow_up_lemma_spanning.{u, v} (r Δ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α]
        {β : Type v} [Fintype β]
        (R : SimpleGraph (Fin r))
        (G : SimpleGraph α) [DecidableRel G.Adj]
        (H : SimpleGraph β) [DecidableRel H.Adj]
        (V : Fin r → Finset α)
        (c : H →g R),
        (∀ u : β, H.degree u ≤ Δ) →
        (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) →
        (∀ i : Fin r, #{u : β | c u = i} = #(V i)) →
        Finset.univ.biUnion V = Finset.univ →
        (∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε δ (V i) (V j)) →
        ∃ φ : H.Copy G, Function.Bijective φ ∧ ∀ u : β, φ u ∈ V (c u) := by
  obtain ⟨ε, hε, hblow⟩ := blow_up_lemma.{u, v} r Δ hδ
  refine ⟨ε, hε, ?_⟩
  intro α _ _ β _ R G _ H _ V c hΔ hdisj hcard hcover hsr
  obtain ⟨φ, hφ⟩ := hblow R G H V c hΔ hdisj (fun i ↦ (hcard i).le) hsr
  have hcard_eq : Fintype.card β = Fintype.card α := by
    calc
      Fintype.card β = #(Finset.univ : Finset β) := rfl
      _ = ∑ i : Fin r, #{u : β | c u = i} := by
        rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
          (fun u _ ↦ Finset.mem_univ _)]
      _ = ∑ i : Fin r, #(V i) := sum_congr rfl fun i _ ↦ hcard i
      _ = #(Finset.univ.biUnion V) := (Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij).symm
      _ = #(Finset.univ : Finset α) := by rw [hcover]
      _ = Fintype.card α := rfl
  exact ⟨φ, (Fintype.bijective_iff_injective_and_card φ).2 ⟨φ.injective, hcard_eq⟩, hφ⟩

/-- Equipartite `K_r`-factor corollary of the Blow-Up Lemma: for every `r : ℕ` and `δ > 0`, there
exists `ε > 0` such that any host graph `G` containing `r` pairwise-disjoint clusters of common
size `m` that are pairwise `(ε, δ)`-super-regular contains `m` vertex-disjoint transversal copies
of `K_r`. -/
theorem blow_up_lemma_equipartite_clique_factor.{u} (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α]
        (G : SimpleGraph α) [DecidableRel G.Adj]
        (m : ℕ) (V : Fin r → Finset α),
        (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) →
        (∀ i : Fin r, #(V i) = m) →
        (∀ i j : Fin r, i ≠ j → G.IsSuperRegular ε δ (V i) (V j)) →
        ∃ ψ : Fin m × Fin r → α,
          Function.Injective ψ ∧
          (∀ t i, ψ (t, i) ∈ V i) ∧
          (∀ t i j, i ≠ j → G.Adj (ψ (t, i)) (ψ (t, j))) := by
  obtain ⟨ε, hε, hblow⟩ := blow_up_lemma_coloring.{u, 0} r (r - 1) hδ
  refine ⟨ε, hε, ?_⟩
  intro α _ _ G _ m V hdisj hcard hsr
  let H : SimpleGraph (Fin m × Fin r) :=
    { Adj := fun x y ↦ x.1 = y.1 ∧ x.2 ≠ y.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩ }
  let c : H.Coloring (Fin r) := Coloring.mk Prod.snd fun h ↦ h.2
  have hmax : H.maxDegree ≤ r - 1 := by
    refine maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_
    have hsub : H.neighborFinset u ⊆ ({u.1} : Finset (Fin m)) ×ˢ (Finset.univ.erase u.2) := by
      intro v hv
      rcases (mem_neighborFinset H u v).1 hv with ⟨h1, h2⟩
      exact mem_product.2 ⟨mem_singleton.2 h1.symm, mem_erase.2 ⟨h2.symm, mem_univ _⟩⟩
    calc
      H.degree u = #(H.neighborFinset u) := rfl
      _ ≤ #(({u.1} : Finset (Fin m)) ×ˢ (Finset.univ.erase u.2)) := card_le_card hsub
      _ = 1 * (r - 1) := by
        rw [card_product, card_singleton, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin]
      _ = r - 1 := one_mul _
  have hfiber : ∀ i : Fin r, #{u : Fin m × Fin r | c u = i} ≤ #(V i) := by
    intro i
    have heq : ({u : Fin m × Fin r | c u = i} : Finset (Fin m × Fin r)) =
        (Finset.univ : Finset (Fin m)) ×ˢ {i} := by
      ext ⟨t, j⟩
      simp [c, Coloring.mk, eq_comm]
    rw [heq, card_product, card_univ, Fintype.card_fin, card_singleton, mul_one, hcard i]
  obtain ⟨φ, hφ⟩ := hblow G H V c hmax hdisj hfiber hsr
  refine ⟨φ, φ.injective, fun t i ↦ hφ (t, i), fun t i j hij ↦ ?_⟩
  exact φ.toHom.map_rel (a := (t, i)) (b := (t, j)) ⟨rfl, hij⟩

/-! ### Section 4: Base Cases (under standard Lean axioms) -/

section BaseCases

/-- Complete-partite base case under standard Lean axioms of the Blow-Up Lemma (arbitrary maximum
degree): when all
edges of the reduced graph `R` correspond to complete bipartite pairs between the pairwise-disjoint
clusters `V i`, any graph `H` admitting `c : H →g R` with `#{u : β | c u = i} ≤ #(V i)` embeds
cluster-respectingly into `G`. -/
theorem exists_copy_of_complete_between {α β : Type*} [Fintype β]
    {r : ℕ} (R : SimpleGraph (Fin r)) (G : SimpleGraph α) (H : SimpleGraph β)
    (V : Fin r → Finset α) (c : H →g R)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j))
    (hcard : ∀ i : Fin r, #{u : β | c u = i} ≤ #(V i))
    (hcomp : ∀ i j : Fin r, R.Adj i j → ∀ a ∈ V i, ∀ b ∈ V j, G.Adj a b) :
    ∃ φ : H.Copy G, ∀ u : β, φ u ∈ V (c u) := by
  let S : Fin r → Finset β := fun i ↦ {u : β | c u = i}
  have hex : ∀ i : Fin r, Nonempty (S i ↪ V i) := fun i ↦ by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hcard i
  let f : ∀ i : Fin r, S i ↪ V i := fun i ↦ Classical.choice (hex i)
  let g : β → α := fun u ↦ (f (c u) ⟨u, by simp [S]⟩).val
  have hg_mem : ∀ u : β, g u ∈ V (c u) := fun u ↦ (f (c u) ⟨u, by simp [S]⟩).property
  have hg_inj : Function.Injective g := by
    intro u v huv
    have hcu : c u = c v := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj (c u) (c v) hne) (hg_mem u) (huv ▸ hg_mem v)
    generalize hi : c u = i
    have hj : c v = i := hcu.symm.trans hi
    have hsub : (⟨u, by simp [S, hi]⟩ : S i) = ⟨v, by simp [S, hj]⟩ := by
      apply (f i).injective
      apply Subtype.ext
      have hgu : g u = (f i ⟨u, by simp [S, hi]⟩).val := by cases hi; rfl
      have hgv : g v = (f i ⟨v, by simp [S, hj]⟩).val := by cases hj; rfl
      rw [← hgu, ← hgv, huv]
    exact congrArg Subtype.val hsub
  have hg_hom : ∀ {u v : β}, H.Adj u v → G.Adj (g u) (g v) := fun {u v} huv ↦
    hcomp (c u) (c v) (c.map_rel huv) (g u) (hg_mem u) (g v) (hg_mem v)
  exact ⟨⟨⟨g, hg_hom⟩, hg_inj⟩, hg_mem⟩

/-- Degree-zero base case under standard Lean axioms (`Δ = 0`): an edgeless pattern graph embeds
cluster-respectingly
into any host graph `G` whenever the clusters `V i` are pairwise disjoint and accommodate the
fibers of `c`. -/
theorem exists_copy_of_degree_zero {α β : Type*} [Fintype β]
    {r : ℕ} (R : SimpleGraph (Fin r)) (G : SimpleGraph α)
    (H : SimpleGraph β) [DecidableRel H.Adj]
    (V : Fin r → Finset α) (c : H →g R)
    (hdeg : ∀ u : β, H.degree u = 0)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j))
    (hcard : ∀ i : Fin r, #{u : β | c u = i} ≤ #(V i)) :
    ∃ φ : H.Copy G, ∀ u : β, φ u ∈ V (c u) := by
  let c' : H →g (⊥ : SimpleGraph (Fin r)) :=
    { toFun := c
      map_rel' := fun {u v} huv ↦ by
        have hpos : 0 < H.degree u := card_pos.2 ⟨v, (mem_neighborFinset H u v).2 huv⟩
        have hzero := hdeg u
        omega }
  exact exists_copy_of_complete_between ⊥ G H V c' hdisj hcard fun _ _ h ↦ False.elim h

/-- Small-cluster base case under standard Lean axioms of the Blow-Up Lemma: if `ε < δ` and every
cluster satisfies
`#(V i) * ε ≤ 1`, then `(ε, δ)`-super-regularity along edges of `R` forces complete adjacency
between adjacent clusters and yields a cluster-respecting copy unconditionally in Lean with standard
axioms. -/
theorem exists_copy_of_isSuperRegular_small_clusters {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    {r : ℕ} {ε δ : ℝ}
    (R : SimpleGraph (Fin r))
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (H : SimpleGraph β)
    (V : Fin r → Finset α)
    (c : H →g R)
    (hεδ : ε < δ)
    (hsmall : ∀ i : Fin r, (#(V i) : ℝ) * ε ≤ 1)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j))
    (hcard : ∀ i : Fin r, #{u : β | c u = i} ≤ #(V i))
    (hsr : ∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε δ (V i) (V j)) :
    ∃ φ : H.Copy G, ∀ u : β, φ u ∈ V (c u) :=
  exists_copy_of_complete_between R G H V c hdisj hcard fun i j hij ↦
    (hsr i j hij).isCompleteBetween_of_card_le hεδ (hsmall i) (hsmall j)

end BaseCases

/-! ### Section 5: Sharpness Counterexamples (under standard Lean axioms) -/

section Sharpness

private lemma abs_sub_lt_of_mem_interval {x y a ε : ℝ}
    (hxa : 1 - a ≤ x) (hx1 : x ≤ 1) (hya : 1 - a ≤ y) (hy1 : y ≤ 1) (ha : a < ε) :
    |x - y| < ε := by
  rw [abs_lt]
  constructor <;> linarith

private lemma inv_lt_of_mul_le {n k ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hnε : 1 / ε ^ 2 < n) (hk : n * ε ≤ k) : 1 / k < ε := by
  have h1 : 1 / k ≤ 1 / (n * ε) := one_div_le_one_div_of_le (mul_pos hn hε) hk
  have h2 : 1 / (n * ε) < ε := by
    rw [div_lt_iff₀ (mul_pos hn hε)]
    have hsq : 1 < n * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).1 hnε
    nlinarith
  exact h1.trans_lt h2

private lemma exists_nat_large_for_sharpness (ε δ : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ 1 / ε ^ 2 < (n : ℝ) ∧ 1 / (1 - δ) ≤ (n : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / ε ^ 2) (1 / (1 - δ)))
  refine ⟨max m 2, le_max_right _ _, ?_, ?_⟩
  · exact ((le_max_left _ _).trans_lt hm).trans_le (by exact_mod_cast le_max_left m 2)
  · exact ((le_max_right _ _).trans_lt hm).le.trans (by exact_mod_cast le_max_left m 2)

private lemma disjoint_singleton_product_univ {ι γ : Type*} [Fintype γ] {i j : ι}
    (hij : i ≠ j) :
    Disjoint (({i} : Finset ι) ×ˢ (Finset.univ : Finset γ))
      (({j} : Finset ι) ×ˢ (Finset.univ : Finset γ)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact hij ((mem_singleton.1 (mem_product.1 hx).1).symm.trans
    (mem_singleton.1 (mem_product.1 hy).1))

private lemma mod_succ_eq {n k : ℕ} (hk : k < n) :
    (k + 1) % n = if k + 1 < n then k + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : k + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma mod_pred_eq {n k : ℕ} (hk : k < n) (hn : 1 ≤ n) :
    (k + (n - 1)) % n = if k = 0 then n - 1 else k - 1 := by
  split_ifs with h
  · subst h
    rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  · have : k + (n - 1) = (k - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Sharpness of the minimum-degree hypothesis: for any `ε > 0` and `δ < 1`, deleting all edges
incident to one vertex of `K_{n, n}` (for large `n`) yields an `ε`-uniform pair of edge density at
least `δ`, yet the graph contains no copy of the `1`-regular matching `n K₂`. -/
theorem not_blow_up_of_isUniform_without_minDegree {ε δ : ℝ} (hε : 0 < ε) (hδ : δ < 1) :
    ∃ n : ℕ, 1 ≤ n ∧
      let G : SimpleGraph (Fin 2 × Fin n) :=
        { Adj := fun u v ↦
            (u.1 = 0 ∧ v.1 = 1 ∧ u.2.val ≠ 0) ∨ (u.1 = 1 ∧ v.1 = 0 ∧ v.2.val ≠ 0)
          symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3⟩)
            (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3⟩)⟩
          loopless := ⟨fun u h ↦ by
            rcases h with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ <;>
              exact absurd (h0.symm.trans h1) (by decide)⟩ }
      let H : SimpleGraph (Fin 2 × Fin n) :=
        { Adj := fun u v ↦ u.1 ≠ v.1 ∧ u.2 = v.2
          symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
      let V : Fin 2 → Finset (Fin 2 × Fin n) := fun i ↦ ({i} : Finset (Fin 2)) ×ˢ Finset.univ
      let c : H →g (⊤ : SimpleGraph (Fin 2)) := ⟨Prod.fst, fun h ↦ h.1⟩
      (∀ u, H.degree u = 1) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (V i) (V j)) ∧
      (∀ i : Fin 2, #{u | c u = i} = #(V i)) ∧
      (∀ i j : Fin 2, i ≠ j →
        G.IsUniform ε (V i) (V j) ∧ δ ≤ (G.edgeDensity (V i) (V j) : ℝ)) ∧
      IsEmpty (H.Copy G) := by
  obtain ⟨n, hn2, hnε, hnδ⟩ := exists_nat_large_for_sharpness ε δ
  have hn1 : 1 ≤ n := by omega
  refine ⟨n, hn1, ?_⟩
  intro G H V c
  have hcardV : ∀ i : Fin 2, #(V i) = n := fun i ↦ by simp [V]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let z : Fin 2 × Fin n := (0, ⟨0, hn1⟩)
  have hinter_eq : ∀ {s' t' : Finset (Fin 2 × Fin n)}, s' ⊆ V 0 → t' ⊆ V 1 →
      G.interedges s' t' = s'.erase z ×ˢ t' := by
    intro s' t' hs' ht'
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_product, mem_erase]
    constructor
    · rintro ⟨ha, hb, hadj⟩
      have ha0 : a.1 = 0 := mem_singleton.1 (mem_product.1 (hs' ha)).1
      refine ⟨⟨fun hza ↦ ?_, ha⟩, hb⟩
      rcases hadj with ⟨_, _, hne⟩ | ⟨ha1, _, _⟩
      · exact hne (by simp [hza, z])
      · exact absurd (ha0.symm.trans ha1) (by decide)
    · rintro ⟨⟨hne, ha⟩, hb⟩
      have ha0 : a.1 = 0 := mem_singleton.1 (mem_product.1 (hs' ha)).1
      have hb1 : b.1 = 1 := mem_singleton.1 (mem_product.1 (ht' hb)).1
      exact ⟨ha, hb, Or.inl ⟨ha0, hb1, fun hval ↦ hne (Prod.ext ha0 (Fin.ext hval))⟩⟩
  have hV_density : (G.edgeDensity (V 0) (V 1) : ℝ) = 1 - 1 / (n : ℝ) := by
    have hzV : z ∈ V 0 := by simp [V, z]
    rw [edgeDensity_def, hinter_eq subset_rfl subset_rfl, card_product, card_erase_of_mem hzV,
      hcardV 0, hcardV 1]
    push_cast [Nat.cast_sub hn1]
    field_simp [hn_pos.ne']
  have hδ_le : δ ≤ (G.edgeDensity (V 0) (V 1) : ℝ) := by
    rw [hV_density]
    have hmul := (div_le_iff₀ (sub_pos.2 hδ)).1 hnδ
    have hinv : 1 / (n : ℝ) ≤ 1 - δ := (div_le_iff₀ hn_pos).2 (by linarith)
    linarith
  have hunif01 : G.IsUniform ε (V 0) (V 1) := by
    intro s' hs' t' ht' hs ht
    rw [hcardV 0] at hs
    rw [hcardV 1] at ht
    have hs'_pos : (0 : ℝ) < #s' := (mul_pos hn_pos hε).trans_le hs
    have ht'_pos : (0 : ℝ) < #t' := (mul_pos hn_pos hε).trans_le ht
    have hs'_ge1 : 1 ≤ #s' := Nat.cast_pos.1 hs'_pos
    have herase : #s' - 1 ≤ #(s'.erase z) := by
      by_cases hz : z ∈ s'
      · rw [card_erase_of_mem hz]
      · rw [erase_eq_of_notMem hz]; omega
    have hd'_low : 1 - 1 / (#s' : ℝ) ≤ (G.edgeDensity s' t' : ℝ) := by
      rw [edgeDensity_def, hinter_eq hs' ht', card_product]
      push_cast
      rw [le_div_iff₀ (mul_pos hs'_pos ht'_pos)]
      have hcast : ((#s' : ℝ) - 1) ≤ (#(s'.erase z) : ℝ) := by
        have := Nat.cast_le (α := ℝ).2 herase
        rwa [Nat.cast_sub hs'_ge1, Nat.cast_one] at this
      have hmul := mul_le_mul_of_nonneg_right hcast (Nat.cast_nonneg (α := ℝ) #t')
      have hsimp : (1 - 1 / (#s' : ℝ)) * ((#s' : ℝ) * (#t' : ℝ)) =
          ((#s' : ℝ) - 1) * (#t' : ℝ) := by field_simp [hs'_pos.ne']
      linarith
    have hs'_le_n : (#s' : ℝ) ≤ n := by
      have := card_le_card hs'; rw [hcardV 0] at this; exact_mod_cast this
    have hd_low : 1 - 1 / (#s' : ℝ) ≤ (G.edgeDensity (V 0) (V 1) : ℝ) := by
      rw [hV_density]; linarith [one_div_le_one_div_of_le hs'_pos hs'_le_n]
    exact abs_sub_lt_of_mem_interval hd'_low (by exact_mod_cast G.edgeDensity_le_one s' t')
      hd_low (by exact_mod_cast G.edgeDensity_le_one (V 0) (V 1))
      (inv_lt_of_mul_le hn_pos hε hnε hs)
  refine ⟨?_, fun _ _ hij ↦ disjoint_singleton_product_univ hij, ?_, ?_, ?_⟩
  · rintro ⟨u1, u2⟩
    have hnb : H.neighborFinset (u1, u2) = {(u1 + 1, u2)} := by
      ext ⟨v1, v2⟩
      simp only [mem_neighborFinset, mem_singleton, Prod.mk.injEq, H]
      exact ⟨fun ⟨hne, heq⟩ ↦ ⟨by fin_cases u1 <;> fin_cases v1 <;> simp_all, heq.symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ by fin_cases u1 <;> decide, h2.symm⟩⟩
    rw [← card_neighborFinset_eq_degree, hnb, card_singleton]
  · intro i
    have heq : ({u : Fin 2 × Fin n | c u = i} : Finset (Fin 2 × Fin n)) = V i := by
      ext ⟨j, k⟩; simp [V, c, eq_comm]
    rw [heq]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨hunif01, hδ_le⟩
    · exact ⟨hunif01.symm, by rwa [edgeDensity_comm]⟩
    · exact absurd rfl hij
  · refine ⟨fun φ ↦ ?_⟩
    obtain ⟨⟨u1, u2⟩, hu⟩ := (Finite.surjective_of_injective φ.injective) z
    have hadjH : H.Adj (u1, u2) (u1 + 1, u2) := ⟨by dsimp; fin_cases u1 <;> decide, rfl⟩
    have hadjG : G.Adj z (φ (u1 + 1, u2)) := hu ▸ φ.toHom.map_rel hadjH
    rcases hadjG with ⟨_, _, hne⟩ | ⟨h1, _, _⟩
    · exact hne rfl
    · simp [z] at h1

/-- Sharpness of the bounded maximum-degree hypothesis: for any `ε > 0` and `δ < 1`, deleting a
perfect matching from `K_{n, n}` (for large `n`) gives an `(ε, δ)`-super-regular pair, yet the
host graph contains no copy of the `2`-colored star `K_{1, n}` whose color classes fit inside the
clusters. -/
theorem not_blow_up_without_bounded_maxDegree {ε δ : ℝ} (hε : 0 < ε) (hδ : δ < 1) :
    ∃ n : ℕ, 2 ≤ n ∧
      let G : SimpleGraph (Fin 2 × Fin n) :=
        { Adj := fun u v ↦ u.1 ≠ v.1 ∧ u.2 ≠ v.2
          symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
      let H : SimpleGraph (Option (Fin n)) :=
        { Adj := fun u v ↦ (u = none ∧ v ≠ none) ∨ (u ≠ none ∧ v = none)
          symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
          loopless := ⟨fun _ h ↦ by
            rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> exact h2 h1⟩ }
      let V : Fin 2 → Finset (Fin 2 × Fin n) := fun i ↦ ({i} : Finset (Fin 2)) ×ˢ Finset.univ
      let c : H →g (⊤ : SimpleGraph (Fin 2)) :=
        { toFun := fun u ↦ if u = none then 0 else 1
          map_rel' := fun {u v} h ↦ by
            rcases h with ⟨rfl, hv⟩ | ⟨hu, rfl⟩
            · simp [hv]
            · simp [hu] }
      (∀ i j : Fin 2, i ≠ j → Disjoint (V i) (V j)) ∧
      (∀ i : Fin 2, #{u | c u = i} ≤ #(V i)) ∧
      (∀ i j : Fin 2, i ≠ j → G.IsSuperRegular ε δ (V i) (V j)) ∧
      IsEmpty (H.Copy G) := by
  obtain ⟨n, hn2, hnε, hnδ⟩ := exists_nat_large_for_sharpness ε δ
  have hn1 : 1 ≤ n := by omega
  refine ⟨n, hn2, ?_⟩
  intro G H V c
  have hcardV : ∀ i : Fin 2, #(V i) = n := fun i ↦ by simp [V]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hδ_mul : δ * (n : ℝ) ≤ (n : ℝ) - 1 := by
    linarith [(div_le_iff₀ (sub_pos.2 hδ)).1 hnδ]
  have hdeg_side : ∀ i j : Fin 2, i ≠ j → ∀ a ∈ V i,
      #(G.neighborFinset a ∩ V j) = n - 1 := by
    intro i j hij a ha
    have hai : a.1 = i := mem_singleton.1 (mem_product.1 ha).1
    have heq : G.neighborFinset a ∩ V j =
        ({j} : Finset (Fin 2)) ×ˢ (Finset.univ.erase a.2) := by
      ext ⟨b1, b2⟩
      simp only [mem_inter, mem_neighborFinset, V, mem_product, mem_singleton, mem_univ, and_true,
        mem_erase, G]
      exact ⟨fun ⟨⟨_, h2⟩, hb⟩ ↦ ⟨hb, h2.symm⟩,
        fun ⟨hb, h2⟩ ↦ ⟨⟨hai.symm ▸ hb.symm ▸ hij, h2.symm⟩, hb⟩⟩
    rw [heq, card_product, card_singleton, one_mul, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  have hV_density : (G.edgeDensity (V 0) (V 1) : ℝ) = 1 - 1 / (n : ℝ) := by
    have hcard : #(G.interedges (V 0) (V 1)) = n * (n - 1) := by
      rw [card_interedges_eq_sum_card_neighborFinset_inter]
      have hsum : ∑ a ∈ V 0, #(G.neighborFinset a ∩ V 1) = ∑ _a ∈ V 0, (n - 1) :=
        sum_congr rfl fun a ha ↦ hdeg_side 0 1 (by decide) a ha
      rw [hsum, sum_const, smul_eq_mul, hcardV 0]
    rw [edgeDensity_def, hcard, hcardV 0, hcardV 1]
    push_cast [Nat.cast_sub hn1]
    field_simp [hn_pos.ne']
  have hunif01 : G.IsUniform ε (V 0) (V 1) := by
    intro s' hs' t' ht' hs ht
    rw [hcardV 0] at hs
    rw [hcardV 1] at ht
    have hs'_pos : (0 : ℝ) < #s' := (mul_pos hn_pos hε).trans_le hs
    have ht'_pos : (0 : ℝ) < #t' := (mul_pos hn_pos hε).trans_le ht
    have hdiag_le : #{p ∈ s' ×ˢ t' | p.1.2 = p.2.2} ≤ #s' := by
      have hcard_img :
          #((s' ×ˢ t').filter (fun p ↦ p.1.2 = p.2.2)) =
            #(((s' ×ˢ t').filter (fun p ↦ p.1.2 = p.2.2)).image Prod.fst) := by
        symm
        refine Finset.card_image_of_injOn fun p hp q hq hpq ↦ ?_
        rcases mem_filter.1 hp with ⟨hpst, hpeq⟩
        rcases mem_filter.1 hq with ⟨hqst, hqeq⟩
        have hp2 : p.2.1 = 1 := mem_singleton.1 (mem_product.1 (ht' (mem_product.1 hpst).2)).1
        have hq2 : q.2.1 = 1 := mem_singleton.1 (mem_product.1 (ht' (mem_product.1 hqst).2)).1
        exact Prod.ext hpq
          (Prod.ext (hp2.trans hq2.symm) (hpeq.symm.trans ((congrArg Prod.snd hpq).trans hqeq)))
      rw [hcard_img]
      exact card_le_card fun x hx ↦ by
        rcases mem_image.1 hx with ⟨p, hp, rfl⟩
        exact (mem_product.1 (mem_filter.1 hp).1).1
    have hsplit : #(G.interedges s' t') + #{p ∈ s' ×ˢ t' | p.1.2 = p.2.2} = #s' * #t' := by
      have hinter : G.interedges s' t' = {p ∈ s' ×ˢ t' | ¬ p.1.2 = p.2.2} := by
        ext ⟨a, b⟩
        simp only [mem_interedges_iff, mem_filter, mem_product, G]
        constructor
        · rintro ⟨ha, hb, _, h2⟩; exact ⟨⟨ha, hb⟩, h2⟩
        · rintro ⟨⟨ha, hb⟩, h2⟩
          have ha0 : a.1 = 0 := mem_singleton.1 (mem_product.1 (hs' ha)).1
          have hb1 : b.1 = 1 := mem_singleton.1 (mem_product.1 (ht' hb)).1
          exact ⟨ha, hb, by rw [ha0, hb1]; decide, h2⟩
      rw [hinter, add_comm, ← card_product]
      exact Finset.card_filter_add_card_filter_not (s := s' ×ˢ t') (p := fun p ↦ p.1.2 = p.2.2)
    have hd'_low : 1 - 1 / (#t' : ℝ) ≤ (G.edgeDensity s' t' : ℝ) := by
      rw [edgeDensity_def]
      push_cast
      rw [le_div_iff₀ (mul_pos hs'_pos ht'_pos)]
      have hsplitR : (#(G.interedges s' t') : ℝ) + (#{p ∈ s' ×ˢ t' | p.1.2 = p.2.2} : ℝ) =
          (#s' : ℝ) * (#t' : ℝ) := by exact_mod_cast hsplit
      have hdiagR : (#{p ∈ s' ×ˢ t' | p.1.2 = p.2.2} : ℝ) ≤ (#s' : ℝ) := by
        exact_mod_cast hdiag_le
      have hsimp : (1 - 1 / (#t' : ℝ)) * ((#s' : ℝ) * (#t' : ℝ)) =
          (#s' : ℝ) * (#t' : ℝ) - (#s' : ℝ) := by field_simp [ht'_pos.ne']
      linarith
    have ht'_le_n : (#t' : ℝ) ≤ n := by
      have := card_le_card ht'; rw [hcardV 1] at this; exact_mod_cast this
    have hd_low : 1 - 1 / (#t' : ℝ) ≤ (G.edgeDensity (V 0) (V 1) : ℝ) := by
      rw [hV_density]; linarith [one_div_le_one_div_of_le ht'_pos ht'_le_n]
    exact abs_sub_lt_of_mem_interval hd'_low (by exact_mod_cast G.edgeDensity_le_one s' t')
      hd_low (by exact_mod_cast G.edgeDensity_le_one (V 0) (V 1))
      (inv_lt_of_mul_le hn_pos hε hnε ht)
  have hsr01 : G.IsSuperRegular ε δ (V 0) (V 1) := by
    refine ⟨hunif01, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [hcardV 1, hdeg_side 0 1 (by decide) a ha, Nat.cast_sub hn1, Nat.cast_one]; exact hδ_mul
    · rw [hcardV 0, hdeg_side 1 0 (by decide) b hb, Nat.cast_sub hn1, Nat.cast_one]; exact hδ_mul
  refine ⟨fun _ _ hij ↦ disjoint_singleton_product_univ hij, ?_, ?_, ?_⟩
  · intro i
    rw [hcardV i]
    fin_cases i
    · have heq : ({u : Option (Fin n) | c u = 0} : Finset (Option (Fin n))) = {none} := by
        ext u; cases u <;> simp [c]
      change #({u : Option (Fin n) | c u = 0} : Finset (Option (Fin n))) ≤ n
      rw [heq, card_singleton]
      exact hn1
    · have heq : ({u : Option (Fin n) | c u = 1} : Finset (Option (Fin n))) =
          Finset.univ.image some := by
        ext u; cases u <;> simp [c]
      change #({u : Option (Fin n) | c u = 1} : Finset (Option (Fin n))) ≤ n
      rw [heq, card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsr01
    · exact hsr01.symm
    · exact absurd rfl hij
  · refine ⟨fun φ ↦ ?_⟩
    have hdegH : H.degree none = n := by
      have hnb : H.neighborFinset none = Finset.univ.image some := by
        ext u; cases u <;> simp [H]
      rw [← card_neighborFinset_eq_degree, hnb,
        card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin]
    have hdegG : G.degree (φ none) = n - 1 := by
      have hnb : G.neighborFinset (φ none) =
          ({(φ none).1 + 1} : Finset (Fin 2)) ×ˢ (Finset.univ.erase (φ none).2) := by
        ext ⟨b1, b2⟩
        simp only [mem_neighborFinset, mem_product, mem_singleton, mem_erase, mem_univ, and_true, G]
        generalize ha : (φ none).1 = a
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by fin_cases a <;> fin_cases b1 <;> simp_all, h2.symm⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ by fin_cases a <;> decide, h2.symm⟩⟩
      rw [← card_neighborFinset_eq_degree, hnb, card_product, card_singleton, one_mul,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hle : H.degree none ≤ G.degree (φ none) := by
      rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
      exact Fintype.card_le_of_embedding (φ.mapNeighborSet none)
    omega

/-- Sharpness of the `ε`-uniformity hypothesis: for every `m ≥ 1`, two disjoint copies of
`K_{m, m}` satisfy the `(1 / 2)`-relative minimum-degree condition on every vertex of the
bipartition `(V 0, V 1)` (while failing `ε`-uniformity for all `ε ≤ 1 / 2`), yet contain no copy
of the connected `2`-regular bipartite cycle `C_{4m}`. -/
theorem not_blow_up_without_isUniform {m : ℕ} (hm : 1 ≤ m) :
    let G : SimpleGraph (Fin 2 × Fin 2 × Fin m) :=
      { Adj := fun u v ↦ u.1 ≠ v.1 ∧ u.2.1 = v.2.1
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
    let H : SimpleGraph (Fin (4 * m)) :=
      { Adj := fun u v ↦ v.val = (u.val + 1) % (4 * m) ∨ u.val = (v.val + 1) % (4 * m)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by
          by_cases hu : u.val + 1 < 4 * m
          · rw [Nat.mod_eq_of_lt hu] at h; rcases h with h | h <;> omega
          · have heq : u.val + 1 = 4 * m := by omega
            rw [heq, Nat.mod_self] at h; rcases h with h | h <;> omega⟩ }
    let V : Fin 2 → Finset (Fin 2 × Fin 2 × Fin m) :=
      fun i ↦ ({i} : Finset (Fin 2)) ×ˢ Finset.univ
    let c : H →g (⊤ : SimpleGraph (Fin 2)) :=
      { toFun := fun u ↦ ⟨u.val % 2, Nat.mod_lt _ (by omega)⟩
        map_rel' := fun {u v} h heq ↦ by
          have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
          rcases h with h | h
          · by_cases h1 : u.val + 1 < 4 * m
            · rw [Nat.mod_eq_of_lt h1] at h; omega
            · have h2 : u.val + 1 = 4 * m := by omega
              rw [h2, Nat.mod_self] at h; omega
          · by_cases h1 : v.val + 1 < 4 * m
            · rw [Nat.mod_eq_of_lt h1] at h; omega
            · have h2 : v.val + 1 = 4 * m := by omega
              rw [h2, Nat.mod_self] at h; omega }
    H.Connected ∧
    (∀ u, H.degree u = 2) ∧
    (∀ i j : Fin 2, i ≠ j → Disjoint (V i) (V j)) ∧
    (∀ i : Fin 2, #{u | c u = i} = #(V i)) ∧
    (∀ i j : Fin 2, i ≠ j → ∀ a ∈ V i,
      (#(G.neighborFinset a ∩ V j) : ℝ) = (1 / 2 : ℝ) * (#(V j) : ℝ)) ∧
    (∀ ε : ℝ, ε ≤ 1 / 2 → ¬ G.IsUniform ε (V 0) (V 1)) ∧
    IsEmpty (H.Copy G) := by
  intro G H V c
  have h4m : 0 < 4 * m := by omega
  have hcardV : ∀ i : Fin 2, #(V i) = 2 * m := fun i ↦ by simp [V, Fintype.card_prod]
  have hdeg_side : ∀ i j : Fin 2, i ≠ j → ∀ a ∈ V i,
      #(G.neighborFinset a ∩ V j) = m := by
    intro i j hij a ha
    have hai : a.1 = i := mem_singleton.1 (mem_product.1 ha).1
    have heq : G.neighborFinset a ∩ V j = ({j} : Finset (Fin 2)) ×ˢ
        (({a.2.1} : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin m))) := by
      ext ⟨p, b, k⟩
      simp only [mem_inter, mem_neighborFinset, V, mem_product, mem_singleton, mem_univ,
        and_true, G]
      exact ⟨fun ⟨⟨_, hb⟩, hp⟩ ↦ ⟨hp, hb.symm⟩,
        fun ⟨hp, hb⟩ ↦ ⟨⟨hai.symm ▸ hp.symm ▸ hij, hb.symm⟩, hp⟩⟩
    rw [heq, card_product, card_product, card_singleton, card_singleton, card_univ,
      Fintype.card_fin, one_mul, one_mul]
  have hstep : ∀ k : ℕ, (hk : k + 1 < 4 * m) →
      H.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := fun k hk ↦ Or.inl (Nat.mod_eq_of_lt hk).symm
  have hconn : H.Connected := by
    have : Nonempty (Fin (4 * m)) := ⟨⟨0, h4m⟩⟩
    refine Connected.mk fun u v ↦ ?_
    have hreach0 : ∀ k : ℕ, (hk : k < 4 * m) → H.Reachable ⟨0, h4m⟩ ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih => intro hk; exact (ih (by omega)).trans (Adj.reachable (hstep k hk))
    exact (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)
  refine ⟨hconn, ?_, fun _ _ hij ↦ disjoint_singleton_product_univ hij, ?_, ?_, ?_, ?_⟩
  · intro u
    let u₁ : Fin (4 * m) := ⟨(u.val + 1) % (4 * m), Nat.mod_lt _ h4m⟩
    let u₂ : Fin (4 * m) := ⟨(u.val + (4 * m - 1)) % (4 * m), Nat.mod_lt _ h4m⟩
    have hne : u₁ ≠ u₂ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [u₁, u₂] at hval
      rw [mod_succ_eq u.isLt, mod_pred_eq u.isLt (by omega)] at hval
      split_ifs at hval <;> omega
    have hnb : H.neighborFinset u = {u₁, u₂} := by
      ext v
      simp only [mem_neighborFinset, mem_insert, mem_singleton, H]
      constructor
      · rintro (h | h)
        · exact Or.inl (Fin.ext h)
        · right; apply Fin.ext; dsimp [u₂]
          rw [mod_succ_eq v.isLt] at h; rw [mod_pred_eq u.isLt (by omega)]
          split_ifs at h ⊢ <;> omega
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right; dsimp [u₂]; rw [mod_pred_eq u.isLt (by omega)]
          split_ifs with h0
          · rw [mod_succ_eq (by omega)]; split_ifs <;> omega
          · rw [mod_succ_eq (by omega)]; split_ifs <;> omega
    rw [← card_neighborFinset_eq_degree, hnb, card_pair hne]
  · intro i
    rw [hcardV i]
    have hbij : #{u : Fin (4 * m) | c u = i} = #(Finset.univ : Finset (Fin (2 * m))) := by
      symm
      refine Finset.card_bij (fun k _ ↦ (⟨2 * k.val + i.val, by omega⟩ : Fin (4 * m)))
        ?_ ?_ ?_
      · intro k _; simp only [mem_filter, mem_univ, true_and, c]; exact Fin.ext (by dsimp; omega)
      · intro k₁ _ k₂ _ heq
        have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
      · intro u hu
        simp only [mem_filter, mem_univ, true_and, c] at hu
        have hmod : u.val % 2 = i.val := congrArg Fin.val hu
        exact ⟨⟨u.val / 2, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
    rw [hbij, card_univ, Fintype.card_fin]
  · intro i j hij a ha
    rw [hcardV j, hdeg_side i j hij a ha]; push_cast; ring
  · intro ε hε hunif
    let s' : Finset (Fin 2 × Fin 2 × Fin m) :=
      ({0} : Finset (Fin 2)) ×ˢ (({0} : Finset (Fin 2)) ×ˢ Finset.univ)
    let t' : Finset (Fin 2 × Fin 2 × Fin m) :=
      ({1} : Finset (Fin 2)) ×ˢ (({1} : Finset (Fin 2)) ×ˢ Finset.univ)
    have hs' : s' ⊆ V 0 := fun ⟨_, _, _⟩ hx ↦ by
      simp only [s', V, mem_product, mem_singleton, mem_univ, and_true] at hx ⊢; exact hx.1
    have ht' : t' ⊆ V 1 := fun ⟨_, _, _⟩ hx ↦ by
      simp only [t', V, mem_product, mem_singleton, mem_univ, and_true] at hx ⊢; exact hx.1
    have hs_card : (#(V 0) : ℝ) * ε ≤ (#s' : ℝ) := by
      have : #s' = m := by simp [s']
      rw [hcardV 0, this]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have ht_card : (#(V 1) : ℝ) * ε ≤ (#t' : ℝ) := by
      have : #t' = m := by simp [t']
      rw [hcardV 1, this]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hlt := hunif hs' ht' hs_card ht_card
    have hzero : G.edgeDensity s' t' = 0 := by
      have hinter : G.interedges s' t' = ∅ := by
        ext ⟨a, b⟩
        simp only [mem_interedges_iff, s', t', mem_product, mem_singleton, mem_univ, and_true,
          notMem_empty, iff_false, G]
        rintro ⟨⟨_, ha⟩, ⟨_, hb⟩, _, heq⟩
        exact absurd (ha.symm.trans (heq.trans hb)) (by decide)
      simp [edgeDensity_def, hinter]
    have hhalf : (G.edgeDensity (V 0) (V 1) : ℝ) = 1 / 2 := by
      have hcard : #(G.interedges (V 0) (V 1)) = 2 * m * m := by
        rw [card_interedges_eq_sum_card_neighborFinset_inter]
        have hsum : ∑ a ∈ V 0, #(G.neighborFinset a ∩ V 1) = ∑ _a ∈ V 0, m :=
          sum_congr rfl fun a ha ↦ hdeg_side 0 1 (by decide) a ha
        rw [hsum, sum_const, smul_eq_mul, hcardV 0]
      rw [edgeDensity_def, hcard, hcardV 0, hcardV 1]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast; field_simp [hm_ne]
    rw [hzero, Rat.cast_zero, hhalf, zero_sub, abs_neg, abs_of_pos (by norm_num)] at hlt
    linarith
  · refine ⟨fun φ ↦ ?_⟩
    let b₀ : Fin 2 := (φ ⟨0, h4m⟩).2.1
    have hsame : ∀ k : ℕ, (hk : k < 4 * m) → (φ ⟨k, hk⟩).2.1 = b₀ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; exact (φ.toHom.map_rel (hstep k hk)).2.symm.trans (ih (by omega))
    let C : Finset (Fin 2 × Fin 2 × Fin m) :=
      (Finset.univ : Finset (Fin 2)) ×ˢ (({b₀} : Finset (Fin 2)) ×ˢ Finset.univ)
    have hsub : Finset.univ.image φ ⊆ C := by
      intro x hx
      rcases mem_image.1 hx with ⟨u, _, rfl⟩
      simp only [C, mem_product, mem_univ, mem_singleton, true_and, and_true]
      exact hsame u.val u.isLt
    have hle : #(Finset.univ.image φ) ≤ #C := card_le_card hsub
    have hφ_inj : Function.Injective (φ : Fin (4 * m) → _) := fun _ _ h ↦ φ.injective h
    rw [card_image_of_injective _ hφ_inj, card_univ, Fintype.card_fin] at hle
    have hcardC : #C = 2 * m := by simp [C]
    omega

end Sharpness

end SimpleGraph
