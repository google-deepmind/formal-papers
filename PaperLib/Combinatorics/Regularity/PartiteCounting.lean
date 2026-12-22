module

public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Regularity.Uniform

/-!
# Two-Sided Dense Multipartite Graph Counting Lemma for Unequal Vertex Classes

Given a finite pattern simple graph `H` on `U`, a host simple graph `G` on `V`, and a family of
vertex classes `P : U → Finset V` (not required to have equal sizes or to be pairwise disjoint), a
canonical multipartite copy of `H` in `(G, P)` is a map `x : U → V` with `x u ∈ P u` for every
`u : U` that carries every edge of `H` to an edge of `G`.

When every pair `(P u, P w)` along an edge `{u, w} ∈ E(H)` is `ε`-uniform (or non-strictly
`(ε, 1)`-sparse-regular) in `G`, the number of canonical copies `H.partiteCopyCount G P` agrees
with the independence prediction
`(∏ u : U, (#(P u) : ℝ)) * ∏ e ∈ H.edgeFinset, G.pairEdgeDensity P e` up to an additive error of at
most `(#H.edgeFinset : ℝ) * ε * ∏ u : U, (#(P u) : ℝ)`. The proof telescopes one edge of `H` at a
time, reducing each single-edge discrepancy to `SimpleGraph.IsUniform.abs_sum_sum_mul_sub_le`
after factoring the remaining edge indicators into `[0, 1]`-valued test functions on the two
endpoints.

## Main declarations

* `SimpleGraph.pairEdgeDensity`, `SimpleGraph.pairEdgeDensity_def`,
  `SimpleGraph.pairEdgeDensity_mk`, `SimpleGraph.pairEdgeDensity_nonneg`,
  `SimpleGraph.pairEdgeDensity_le_one`: edge density of `(P u, P w)` lifted to unordered pairs
  `e : Sym2 U`.
* `SimpleGraph.partiteCopies`, `SimpleGraph.partiteCopies_def`, `SimpleGraph.mem_partiteCopies`,
  `SimpleGraph.partiteCopyCount`, `SimpleGraph.partiteCopyCount_def`,
  `SimpleGraph.partiteCopyCount_bot_left`,
  `SimpleGraph.partiteCopyCount_top_right_of_pairwiseDisjoint`,
  `SimpleGraph.partiteCopyCount_le_prod_card`, `SimpleGraph.partiteCopyCount_mono_right`,
  `SimpleGraph.partiteCopyCount_anti_left`, `SimpleGraph.partiteCopyCount_eq_zero_of_empty`:
  canonical multipartite copies of `H` in `(G, P)` and their basic structural calculus.
* `SimpleGraph.abs_partiteCopyCount_sub_le_of_isUniform`,
  `SimpleGraph.abs_partiteCopyCount_sub_le_of_isSparseRegular_one`,
  `SimpleGraph.exists_eps_abs_partiteCopyCount_sub_le`: the two-sided unequal-part dense graph
  counting lemma under strict `SimpleGraph.IsUniform` and non-strict `(ε, 1)`-regularity, together
  with its uniform `∀ δ > 0, ∃ ε > 0` form.
* `SimpleGraph.partiteCopyCount_top_fin3_unequal_witness`,
  `SimpleGraph.exists_irregular_density_half_zero_triangles`: nontrivial positive and negative
  witnesses illustrating exact unequal-part counting on `K_6` and failure of counting without
  regularity on a pairwise-density-`1 / 2` triangle-free tripartite graph.

## References

* Jun Gao, Suyun Jiang, Hong Liu, Maya Sankar, *Generalized Ramsey--Tur\'an density for
  cliques*, arXiv:2403.12919 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Pair Edge Density and Canonical Multipartite Copies -/

section PairEdgeDensity

variable {U V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The real-valued edge density of `G` between the vertex classes `P u` and `P w`, lifted to an
unordered pair `e = s(u, w) : Sym2 U`. -/
noncomputable def pairEdgeDensity (P : U → Finset V) (e : Sym2 U) : ℝ :=
  Sym2.lift ⟨fun u w ↦ (G.edgeDensity (P u) (P w) : ℝ),
    fun u w ↦ by dsimp only; rw [G.edgeDensity_comm]⟩ e

/-- Definitional equality unfolding `G.pairEdgeDensity P e`. -/
lemma pairEdgeDensity_def (P : U → Finset V) (e : Sym2 U) :
    G.pairEdgeDensity P e =
      Sym2.lift ⟨fun u w ↦ (G.edgeDensity (P u) (P w) : ℝ),
        fun u w ↦ by dsimp only; rw [G.edgeDensity_comm]⟩ e := by rfl

/-- Evaluation of `G.pairEdgeDensity P` on an unordered pair `s(u, w)`. -/
@[simp, grind =]
lemma pairEdgeDensity_mk (P : U → Finset V) (u w : U) :
    G.pairEdgeDensity P s(u, w) = (G.edgeDensity (P u) (P w) : ℝ) := by rfl

/-- The pair edge density is nonnegative. -/
lemma pairEdgeDensity_nonneg (P : U → Finset V) (e : Sym2 U) :
    0 ≤ G.pairEdgeDensity P e := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [pairEdgeDensity_mk]
    exact Rat.cast_nonneg.mpr (G.edgeDensity_nonneg (P u) (P w))

/-- The pair edge density is at most `1`. -/
lemma pairEdgeDensity_le_one (P : U → Finset V) (e : Sym2 U) :
    G.pairEdgeDensity P e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [pairEdgeDensity_mk]
    exact_mod_cast G.edgeDensity_le_one (P u) (P w)

end PairEdgeDensity

section PartiteCopies

variable {U V : Type*} [Fintype U] [DecidableEq U]
  (H : SimpleGraph U) [DecidableRel H.Adj]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The finset of canonical multipartite copies of `H` in `G` respecting the vertex classes `P`:
maps `x : U → V` with `x u ∈ P u` for every `u` that map every edge of `H` to an edge of `G`. -/
def partiteCopies (P : U → Finset V) : Finset (U → V) :=
  (Fintype.piFinset P).filter fun x ↦ ∀ u w : U, H.Adj u w → G.Adj (x u) (x w)

/-- Definitional equality unfolding `H.partiteCopies G P`. -/
lemma partiteCopies_def (P : U → Finset V) :
    H.partiteCopies G P =
      (Fintype.piFinset P).filter fun x ↦ ∀ u w : U, H.Adj u w → G.Adj (x u) (x w) := by rfl

/-- Membership characterization for `H.partiteCopies G P`. -/
@[simp, grind =]
lemma mem_partiteCopies {P : U → Finset V} {x : U → V} :
    x ∈ H.partiteCopies G P ↔ (∀ u : U, x u ∈ P u) ∧ ∀ u w : U, H.Adj u w → G.Adj (x u) (x w) := by
  simp [partiteCopies_def]

/-- The number of canonical multipartite copies of `H` in `G` with vertex classes `P`. -/
def partiteCopyCount (P : U → Finset V) : ℕ :=
  #(H.partiteCopies G P)

/-- Definitional equality unfolding `H.partiteCopyCount G P`. -/
lemma partiteCopyCount_def (P : U → Finset V) :
    H.partiteCopyCount G P = #(H.partiteCopies G P) := by rfl

/-- Every choice in `∏ u, P u` is a canonical multipartite copy of the edgeless pattern graph. -/
@[simp, grind =]
lemma partiteCopyCount_bot_left (P : U → Finset V) :
    (⊥ : SimpleGraph U).partiteCopyCount G P = ∏ u : U, #(P u) := by
  rw [partiteCopyCount_def, partiteCopies_def]
  have h : ((Fintype.piFinset P).filter
      fun x ↦ ∀ u w : U, (⊥ : SimpleGraph U).Adj u w → G.Adj (x u) (x w)) =
      Fintype.piFinset P :=
    filter_true_of_mem fun _ _ _ _ hadj ↦ False.elim hadj
  rw [h, Fintype.card_piFinset]

/-- On pairwise disjoint vertex classes, every tuple in `∏ u, P u` is a canonical multipartite copy
of `H` in the complete host graph `⊤`. -/
lemma partiteCopyCount_top_right_of_pairwiseDisjoint [DecidableEq V] {P : U → Finset V}
    (hP : Pairwise fun u w ↦ Disjoint (P u) (P w)) :
    H.partiteCopyCount (⊤ : SimpleGraph V) P = ∏ u : U, #(P u) := by
  rw [partiteCopyCount_def, partiteCopies_def]
  have h : ((Fintype.piFinset P).filter
      fun x ↦ ∀ u w : U, H.Adj u w → (⊤ : SimpleGraph V).Adj (x u) (x w)) =
      Fintype.piFinset P := by
    refine filter_true_of_mem fun x hx u w hadj ↦ ?_
    rw [Fintype.mem_piFinset] at hx
    exact (hP (H.ne_of_adj hadj)).forall_ne_finset (hx u) (hx w)
  rw [h, Fintype.card_piFinset]

/-- The number of canonical multipartite copies is at most the product of vertex-class sizes. -/
lemma partiteCopyCount_le_prod_card (P : U → Finset V) :
    H.partiteCopyCount G P ≤ ∏ u : U, #(P u) := by
  rw [partiteCopyCount_def, partiteCopies_def, ← Fintype.card_piFinset]
  exact card_filter_le _ _

/-- `H.partiteCopyCount G P` is monotone in the host graph `G`. -/
lemma partiteCopyCount_mono_right {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (hG : G₁ ≤ G₂) (P : U → Finset V) :
    H.partiteCopyCount G₁ P ≤ H.partiteCopyCount G₂ P := by
  rw [partiteCopyCount_def, partiteCopyCount_def]
  refine card_le_card fun x hx ↦ ?_
  rw [mem_partiteCopies] at hx ⊢
  exact ⟨hx.1, fun u w hadj ↦ hG (hx.2 u w hadj)⟩

/-- `H.partiteCopyCount G P` is antitone in the pattern graph `H`. -/
lemma partiteCopyCount_anti_left {H₁ H₂ : SimpleGraph U} [DecidableRel H₁.Adj]
    [DecidableRel H₂.Adj] (hH : H₁ ≤ H₂) (P : U → Finset V) :
    H₂.partiteCopyCount G P ≤ H₁.partiteCopyCount G P := by
  rw [partiteCopyCount_def, partiteCopyCount_def]
  refine card_le_card fun x hx ↦ ?_
  rw [mem_partiteCopies] at hx ⊢
  exact ⟨hx.1, fun u w hadj ↦ hx.2 u w (hH hadj)⟩

/-- If some vertex class `P u` is empty, there are no canonical multipartite copies. -/
lemma partiteCopyCount_eq_zero_of_empty {P : U → Finset V} {u : U} (hu : P u = ∅) :
    H.partiteCopyCount G P = 0 :=
  Nat.eq_zero_of_le_zero <|
    (H.partiteCopyCount_le_prod_card G P).trans_eq <|
      prod_eq_zero (mem_univ u) (by simp [hu])

end PartiteCopies

/-! ### Section 2: Unequal-Part Dense Multipartite Counting Lemma -/

section AdjIndHelpers

variable {U V : Type*}

private lemma prod_le_one_of_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [prod_cons]
    have h0s : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi ↦ h0 i (mem_cons_of_mem hi)
    have h1s : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (mem_cons_of_mem hi)) (fun i hi ↦ h1 i (mem_cons_of_mem hi))
    exact (mul_le_of_le_one_left h0s (h1 a (mem_cons_self a s))).trans h1s

/-- Real-valued adjacency indicator of `G` evaluated on a map `x : U → V` along an unordered pair
`e : Sym2 U`. -/
private def adjInd (G : SimpleGraph V) [DecidableRel G.Adj] (x : U → V) (e : Sym2 U) : ℝ :=
  Sym2.lift ⟨fun u w ↦ if G.Adj (x u) (x w) then (1 : ℝ) else 0,
    fun u w ↦ by simp [G.adj_comm]⟩ e

private lemma adjInd_mk (G : SimpleGraph V) [DecidableRel G.Adj] (x : U → V) (u w : U) :
    adjInd G x s(u, w) = if G.Adj (x u) (x w) then 1 else 0 := rfl

private lemma adjInd_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x : U → V) (e : Sym2 U) :
    0 ≤ adjInd G x e := by
  induction e using Sym2.ind with
  | _ u w => simp only [adjInd_mk]; split_ifs <;> norm_num

private lemma adjInd_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (x : U → V) (e : Sym2 U) :
    adjInd G x e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u w => simp only [adjInd_mk]; split_ifs <;> norm_num

private lemma adjInd_congr (G : SimpleGraph V) [DecidableRel G.Adj] {x y : U → V} {e : Sym2 U}
    (h : ∀ u ∈ e, x u = y u) : adjInd G x e = adjInd G y e := by
  induction e using Sym2.ind with
  | _ u w =>
    simp only [adjInd_mk, h u (Sym2.mem_mk_left u w), h w (Sym2.mem_mk_right u w)]

private lemma not_mem_left_of_mem_right_of_ne {u₀ w₀ : U} (hne : u₀ ≠ w₀) {e : Sym2 U}
    (he : e ≠ s(u₀, w₀)) (hw : w₀ ∈ e) : u₀ ∉ e := by
  intro hu
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff] at hu hw
    apply he
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

private lemma prod_adjInd_edgeFinset [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : U → V) :
    ∏ e ∈ H.edgeFinset, adjInd G x e =
      if ∀ u w : U, H.Adj u w → G.Adj (x u) (x w) then 1 else 0 := by
  split_ifs with hx
  · refine prod_eq_one fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u w =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      simp [adjInd_mk, hx u w he]
  · push Not at hx
    obtain ⟨u, w, hadj, hnot⟩ := hx
    have hmem : s(u, w) ∈ H.edgeFinset := by simp [hadj]
    exact prod_eq_zero hmem (by simp [adjInd_mk, hnot])

end AdjIndHelpers

section ExtendTwoHelpers

variable {U V : Type*} [DecidableEq U]

/-- Extend an assignment `z` on `U \ {u₀, w₀}` by `a` at `u₀` and `b` at `w₀`. -/
private def extendTwo {u₀ w₀ : U} (z : {u : U // u ≠ u₀ ∧ u ≠ w₀} → V) (a b : V) (u : U) : V :=
  if hu : u = u₀ then a else if hw : u = w₀ then b else z ⟨u, hu, hw⟩

private lemma extendTwo_left {u₀ w₀ : U} (z : {u : U // u ≠ u₀ ∧ u ≠ w₀} → V) (a b : V) :
    extendTwo z a b u₀ = a := by
  simp [extendTwo]

private lemma extendTwo_right {u₀ w₀ : U} (hne : u₀ ≠ w₀)
    (z : {u : U // u ≠ u₀ ∧ u ≠ w₀} → V) (a b : V) :
    extendTwo z a b w₀ = b := by
  simp [extendTwo, hne.symm]

private lemma extendTwo_other {u₀ w₀ u : U} (hu : u ≠ u₀) (hw : u ≠ w₀)
    (z : {u : U // u ≠ u₀ ∧ u ≠ w₀} → V) (a b : V) :
    extendTwo z a b u = z ⟨u, hu, hw⟩ := by
  simp [extendTwo, hu, hw]

end ExtendTwoHelpers

section CountingHelpers

variable {U V : Type*} [Fintype U] [DecidableEq U]

/-- Hybrid weight interpolating between the independence density product (`E = ∅`) and the exact
copy indicator (`E = H.edgeFinset`). -/
private noncomputable def hybridWeight (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) (E : Finset (Sym2 U))
    (x : U → V) : ℝ :=
  (∏ e ∈ E, adjInd G x e) * ∏ e ∈ H.edgeFinset \ E, G.pairEdgeDensity P e

private lemma sum_hybridWeight_empty (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) :
    ∑ x ∈ Fintype.piFinset P, hybridWeight H G P ∅ x =
      (∏ u : U, (#(P u) : ℝ)) * ∏ e ∈ H.edgeFinset, G.pairEdgeDensity P e := by
  simp only [hybridWeight, prod_empty, one_mul, sdiff_empty, sum_const, nsmul_eq_mul,
    Fintype.card_piFinset, Nat.cast_prod]

private lemma sum_hybridWeight_edgeFinset (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) :
    ∑ x ∈ Fintype.piFinset P, hybridWeight H G P H.edgeFinset x =
      (H.partiteCopyCount G P : ℝ) := by
  simp only [hybridWeight, sdiff_self, bot_eq_empty, prod_empty, mul_one, prod_adjInd_edgeFinset,
    sum_boole, partiteCopyCount_def, partiteCopies_def]

private lemma sum_piFinset_split_two {u₀ w₀ : U} (hne : u₀ ≠ w₀) (P : U → Finset V)
    (F : (U → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset P, F x =
      ∑ z ∈ Fintype.piFinset (fun u : {u : U // u ≠ u₀ ∧ u ≠ w₀} ↦ P u.val),
        ∑ a ∈ P u₀, ∑ b ∈ P w₀, F (extendTwo z a b) := by
  rw [← sum_product']
  simp_rw [← sum_product']
  refine sum_nbij' (fun x ↦ ((fun u ↦ x u.val, x u₀), x w₀))
    (fun p ↦ extendTwo p.1.1 p.1.2 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    rw [mem_product, mem_product, Fintype.mem_piFinset]
    exact ⟨⟨fun u ↦ hx u.val, hx u₀⟩, hx w₀⟩
  · rintro ⟨⟨z, a⟩, b⟩ hp
    rw [mem_product, mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro u
    by_cases hu : u = u₀
    · subst hu; simpa [extendTwo_left] using hp.1.2
    · by_cases hw : u = w₀
      · subst hw; simpa [extendTwo_right hne] using hp.2
      · simpa [extendTwo_other hu hw] using hp.1.1 ⟨u, hu, hw⟩
  · intro x _
    funext u
    by_cases hu : u = u₀
    · subst hu; exact extendTwo_left _ _ _
    · by_cases hw : u = w₀
      · subst hw; exact extendTwo_right hne _ _ _
      · exact extendTwo_other hu hw _ _ _
  · rintro ⟨⟨z, a⟩, b⟩ _
    refine Prod.ext (Prod.ext ?_ (extendTwo_left z a b)) (extendTwo_right hne z a b)
    funext ⟨u, hu, hw⟩
    exact extendTwo_other hu hw z a b
  · intro x _
    congr 1
    funext u
    by_cases hu : u = u₀
    · subst hu; exact (extendTwo_left _ _ _).symm
    · by_cases hw : u = w₀
      · subst hw; exact (extendTwo_right hne _ _ _).symm
      · exact (extendTwo_other hu hw (fun u ↦ x u.val) (x u₀) (x w₀)).symm

private lemma card_piFinset_split_two {u₀ w₀ : U} (hne : u₀ ≠ w₀) (P : U → Finset V) :
    (#(Fintype.piFinset (fun u : {u : U // u ≠ u₀ ∧ u ≠ w₀} ↦ P u.val)) : ℝ) *
        (#(P u₀) : ℝ) * (#(P w₀) : ℝ) =
      ∏ u : U, (#(P u) : ℝ) := by
  have h := sum_piFinset_split_two hne P (fun _ ↦ (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [Fintype.card_piFinset, Nat.cast_prod] at h
  linarith

private lemma abs_sum_hybridWeight_insert_sub_le (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) {ε : ℝ}
    (hreg : ∀ u w : U, H.Adj u w → G.IsUniform ε (P u) (P w))
    {E : Finset (Sym2 U)} {e₀ : Sym2 U} (he₀H : e₀ ∈ H.edgeFinset) (he₀E : e₀ ∉ E) :
    |∑ x ∈ Fintype.piFinset P, hybridWeight H G P (insert e₀ E) x -
      ∑ x ∈ Fintype.piFinset P, hybridWeight H G P E x| ≤
        ε * ∏ u : U, (#(P u) : ℝ) := by
  induction e₀ using Sym2.ind with
  | _ u₀ w₀ =>
    have hadj : H.Adj u₀ w₀ := by simpa using he₀H
    have hne : u₀ ≠ w₀ := H.ne_of_adj hadj
    have hunif : G.IsUniform ε (P u₀) (P w₀) := hreg u₀ w₀ hadj
    set C : ℝ := ∏ e ∈ H.edgeFinset \ insert s(u₀, w₀) E, G.pairEdgeDensity P e
    have hC₀ : 0 ≤ C := prod_nonneg fun e _ ↦ G.pairEdgeDensity_nonneg P e
    have hC₁ : C ≤ 1 := prod_le_one_of_nonneg (fun e _ ↦ G.pairEdgeDensity_nonneg P e)
      (fun e _ ↦ G.pairEdgeDensity_le_one P e)
    have hsdiff : H.edgeFinset \ E = insert s(u₀, w₀) (H.edgeFinset \ insert s(u₀, w₀) E) := by
      ext e
      simp only [mem_sdiff, mem_insert, not_or]
      constructor
      · intro ⟨heH, heE⟩
        by_cases he : e = s(u₀, w₀)
        · exact Or.inl he
        · exact Or.inr ⟨heH, he, heE⟩
      · rintro (rfl | ⟨heH, _, heE⟩)
        · exact ⟨he₀H, he₀E⟩
        · exact ⟨heH, heE⟩
    have hnotmem : s(u₀, w₀) ∉ H.edgeFinset \ insert s(u₀, w₀) E := by simp
    have hdiff : ∑ x ∈ Fintype.piFinset P, hybridWeight H G P (insert s(u₀, w₀) E) x -
        ∑ x ∈ Fintype.piFinset P, hybridWeight H G P E x =
        C * ∑ x ∈ Fintype.piFinset P,
          (∏ e ∈ E, adjInd G x e) *
            (adjInd G x s(u₀, w₀) - G.pairEdgeDensity P s(u₀, w₀)) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [hybridWeight, prod_insert he₀E, hsdiff, prod_insert hnotmem, C]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hC₀]
    refine (mul_le_of_le_one_left (abs_nonneg _) hC₁).trans ?_
    rw [sum_piFinset_split_two hne P]
    set E₁ : Finset (Sym2 U) := E.filter fun e ↦ w₀ ∉ e
    set E₂ : Finset (Sym2 U) := E.filter fun e ↦ w₀ ∈ e
    let f : ({u : U // u ≠ u₀ ∧ u ≠ w₀} → V) → V → ℝ :=
      fun z a ↦ ∏ e ∈ E₁, adjInd G (extendTwo z a a) e
    let g : ({u : U // u ≠ u₀ ∧ u ≠ w₀} → V) → V → ℝ :=
      fun z b ↦ ∏ e ∈ E₂, adjInd G (extendTwo z b b) e
    have hrewrite : ∀ z ∈ Fintype.piFinset (fun u : {u : U // u ≠ u₀ ∧ u ≠ w₀} ↦ P u.val),
        ∀ a ∈ P u₀, ∀ b ∈ P w₀,
          (∏ e ∈ E, adjInd G (extendTwo z a b) e) *
            (adjInd G (extendTwo z a b) s(u₀, w₀) - G.pairEdgeDensity P s(u₀, w₀)) =
            f z a * g z b *
              ((if G.Adj a b then 1 else 0) - (G.edgeDensity (P u₀) (P w₀) : ℝ)) := by
      intro z _ a _ b _
      have hprod : ∏ e ∈ E, adjInd G (extendTwo z a b) e = f z a * g z b := by
        rw [← prod_filter_mul_prod_filter_not E (fun e ↦ w₀ ∉ e)]
        congr 1
        · refine prod_congr rfl fun e he ↦ ?_
          have hw : w₀ ∉ e := (mem_filter.mp he).2
          refine adjInd_congr G fun u hu ↦ ?_
          have huw : u ≠ w₀ := fun h ↦ hw (h ▸ hu)
          by_cases hu0 : u = u₀
          · subst hu0; simp [extendTwo_left]
          · simp [extendTwo_other hu0 huw]
        · have hE₂ : E.filter (fun e ↦ ¬ w₀ ∉ e) = E₂ := by
            ext e; simp [E₂]
          rw [hE₂]
          refine prod_congr rfl fun e he ↦ ?_
          have ⟨heE, hw⟩ := mem_filter.mp he
          have hu : u₀ ∉ e := not_mem_left_of_mem_right_of_ne hne (fun h ↦ he₀E (h ▸ heE)) hw
          refine adjInd_congr G fun u hu' ↦ ?_
          have hu0 : u ≠ u₀ := fun h ↦ hu (h ▸ hu')
          by_cases huw : u = w₀
          · subst huw; simp [extendTwo_right hne]
          · simp [extendTwo_other hu0 huw]
      rw [hprod, adjInd_mk, extendTwo_left, extendTwo_right hne, pairEdgeDensity_mk]
    have hinner : ∀ z ∈ Fintype.piFinset (fun u : {u : U // u ≠ u₀ ∧ u ≠ w₀} ↦ P u.val),
        |∑ a ∈ P u₀, ∑ b ∈ P w₀,
          (∏ e ∈ E, adjInd G (extendTwo z a b) e) *
            (adjInd G (extendTwo z a b) s(u₀, w₀) - G.pairEdgeDensity P s(u₀, w₀))| ≤
          ε * #(P u₀) * #(P w₀) := by
      intro z hz
      have hcongr : ∑ a ∈ P u₀, ∑ b ∈ P w₀,
            (∏ e ∈ E, adjInd G (extendTwo z a b) e) *
              (adjInd G (extendTwo z a b) s(u₀, w₀) - G.pairEdgeDensity P s(u₀, w₀)) =
          ∑ a ∈ P u₀, ∑ b ∈ P w₀,
            f z a * g z b *
              ((if G.Adj a b then 1 else 0) - (G.edgeDensity (P u₀) (P w₀) : ℝ)) :=
        sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ hrewrite z hz a ha b hb
      rw [hcongr]
      exact hunif.abs_sum_sum_mul_sub_le
        (fun a _ ↦ prod_nonneg fun e _ ↦ adjInd_nonneg G _ e)
        (fun a _ ↦ prod_le_one_of_nonneg (fun e _ ↦ adjInd_nonneg G _ e)
          (fun e _ ↦ adjInd_le_one G _ e))
        (fun b _ ↦ prod_nonneg fun e _ ↦ adjInd_nonneg G _ e)
        (fun b _ ↦ prod_le_one_of_nonneg (fun e _ ↦ adjInd_nonneg G _ e)
          (fun e _ ↦ adjInd_le_one G _ e))
    calc |∑ z ∈ Fintype.piFinset (fun u : {u : U // u ≠ u₀ ∧ u ≠ w₀} ↦ P u.val),
            ∑ a ∈ P u₀, ∑ b ∈ P w₀,
              (∏ e ∈ E, adjInd G (extendTwo z a b) e) *
                (adjInd G (extendTwo z a b) s(u₀, w₀) - G.pairEdgeDensity P s(u₀, w₀))|
        ≤ ∑ z ∈ Fintype.piFinset (fun u : {u : U // u ≠ u₀ ∧ u ≠ w₀} ↦ P u.val),
            |∑ a ∈ P u₀, ∑ b ∈ P w₀,
              (∏ e ∈ E, adjInd G (extendTwo z a b) e) *
                (adjInd G (extendTwo z a b) s(u₀, w₀) - G.pairEdgeDensity P s(u₀, w₀))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ #(Fintype.piFinset (fun u : {u : U // u ≠ u₀ ∧ u ≠ w₀} ↦ P u.val)) •
            (ε * #(P u₀) * #(P w₀)) :=
          sum_le_card_nsmul _ _ _ hinner
      _ = ε * ((#(Fintype.piFinset (fun u : {u : U // u ≠ u₀ ∧ u ≠ w₀} ↦ P u.val)) : ℝ) *
            (#(P u₀) : ℝ) * (#(P w₀) : ℝ)) := by
          rw [nsmul_eq_mul]; ring
      _ = ε * ∏ u : U, (#(P u) : ℝ) := by
          rw [card_piFinset_split_two hne P]

end CountingHelpers

section CountingTheorems

variable {U V : Type*} [Fintype U] [DecidableEq U]
  (H : SimpleGraph U) [DecidableRel H.Adj]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Two-sided dense multipartite graph counting lemma (`IsUniform` form).** If every edge pair
`(P u, P w)` (`H.Adj u w`) is `ε`-uniform in `G`, then the number of canonical multipartite copies
of `H` in `(G, P)` differs from `(∏ u, |P u|) * ∏_{e ∈ E(H)} d_G(P_e)` by at most
`e(H) * ε * ∏ u, |P u|`. No equal-size or pairwise-disjointness hypothesis on `P` is required. -/
theorem abs_partiteCopyCount_sub_le_of_isUniform (P : U → Finset V) {ε : ℝ}
    (hreg : ∀ u w : U, H.Adj u w → G.IsUniform ε (P u) (P w)) :
    |(H.partiteCopyCount G P : ℝ) -
      (∏ u : U, (#(P u) : ℝ)) * ∏ e ∈ H.edgeFinset, G.pairEdgeDensity P e| ≤
        (#H.edgeFinset : ℝ) * ε * ∏ u : U, (#(P u) : ℝ) := by
  rw [← sum_hybridWeight_edgeFinset H G P, ← sum_hybridWeight_empty H G P]
  have htele : ∀ E : Finset (Sym2 U), E ⊆ H.edgeFinset →
      |∑ x ∈ Fintype.piFinset P, hybridWeight H G P E x -
        ∑ x ∈ Fintype.piFinset P, hybridWeight H G P ∅ x| ≤
          (#E : ℝ) * ε * ∏ u : U, (#(P u) : ℝ) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert e₀ E he₀E ih =>
      intro hsub
      have he₀H : e₀ ∈ H.edgeFinset := hsub (mem_insert_self e₀ E)
      have hEsub : E ⊆ H.edgeFinset := (subset_insert e₀ E).trans hsub
      have hstep := abs_sum_hybridWeight_insert_sub_le H G P hreg he₀H he₀E
      have hih := ih hEsub
      calc |∑ x ∈ Fintype.piFinset P, hybridWeight H G P (insert e₀ E) x -
              ∑ x ∈ Fintype.piFinset P, hybridWeight H G P ∅ x|
          ≤ |∑ x ∈ Fintype.piFinset P, hybridWeight H G P (insert e₀ E) x -
              ∑ x ∈ Fintype.piFinset P, hybridWeight H G P E x| +
            |∑ x ∈ Fintype.piFinset P, hybridWeight H G P E x -
              ∑ x ∈ Fintype.piFinset P, hybridWeight H G P ∅ x| :=
            abs_sub_le _ _ _
        _ ≤ ε * ∏ u : U, (#(P u) : ℝ) + (#E : ℝ) * ε * ∏ u : U, (#(P u) : ℝ) :=
            add_le_add hstep hih
        _ = (#(insert e₀ E) : ℝ) * ε * ∏ u : U, (#(P u) : ℝ) := by
            rw [card_insert_of_notMem he₀E, Nat.cast_add, Nat.cast_one]; ring
  exact htele H.edgeFinset Subset.rfl

/-- **Two-sided dense multipartite graph counting lemma (`IsSparseRegular` form at `p = 1`).**
Under non-strict `(ε, 1)`-regularity along every edge of `H`, the number of canonical multipartite
copies of `H` in `(G, P)` differs from `(∏ u, |P u|) * ∏_{e ∈ E(H)} d_G(P_e)` by at most
`e(H) * ε * ∏ u, |P u|`. -/
theorem abs_partiteCopyCount_sub_le_of_isSparseRegular_one (P : U → Finset V) {ε : ℝ}
    (hreg : ∀ u w : U, H.Adj u w → G.IsSparseRegular ε 1 (P u) (P w)) :
    |(H.partiteCopyCount G P : ℝ) -
      (∏ u : U, (#(P u) : ℝ)) * ∏ e ∈ H.edgeFinset, G.pairEdgeDensity P e| ≤
        (#H.edgeFinset : ℝ) * ε * ∏ u : U, (#(P u) : ℝ) := by
  set M : ℝ := (#H.edgeFinset : ℝ) * ∏ u : U, (#(P u) : ℝ)
  have hM : 0 ≤ M := by positivity
  rcases hM.eq_or_lt with hM0 | hMpos
  · have hM0' : (#H.edgeFinset : ℝ) = 0 ∨ ∏ u : U, (#(P u) : ℝ) = 0 :=
      mul_eq_zero.mp hM0.symm
    have hrhs : (#H.edgeFinset : ℝ) * ε * ∏ u : U, (#(P u) : ℝ) = 0 := by
      calc (#H.edgeFinset : ℝ) * ε * ∏ u : U, (#(P u) : ℝ)
          = M * ε := by ring
        _ = 0 := by rw [← hM0, zero_mul]
    rw [hrhs]
    rcases hM0' with hE0 | hP0
    · have hEempty : H.edgeFinset = ∅ := card_eq_zero.mp (Nat.cast_eq_zero.mp hE0)
      have hHbot : H = ⊥ := by
        ext u w
        simp only [bot_adj, iff_false]
        intro hadj
        have hmem : s(u, w) ∈ H.edgeFinset := by simp [hadj]
        rw [hEempty] at hmem
        exact notMem_empty _ hmem
      subst hHbot
      have hbot : (⊥ : SimpleGraph U).partiteCopyCount G P = ∏ u : U, #(P u) := by
        convert partiteCopyCount_bot_left G P
      rw [hEempty, prod_empty, mul_one, hbot, Nat.cast_prod, sub_self, abs_zero]
    · obtain ⟨u, _, hu⟩ := prod_eq_zero_iff.mp hP0
      have hPu : P u = ∅ := card_eq_zero.mp (Nat.cast_eq_zero.mp hu)
      rw [H.partiteCopyCount_eq_zero_of_empty G hPu, hP0]
      simp
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hlt : ε < ε + δ / M := lt_add_of_pos_right ε (div_pos hδ hMpos)
    have hunif : ∀ u w : U, H.Adj u w → G.IsUniform (ε + δ / M) (P u) (P w) :=
      fun u w hadj ↦ (hreg u w hadj).isUniform_of_lt hlt
    calc |(H.partiteCopyCount G P : ℝ) -
            (∏ u : U, (#(P u) : ℝ)) * ∏ e ∈ H.edgeFinset, G.pairEdgeDensity P e|
        ≤ (#H.edgeFinset : ℝ) * (ε + δ / M) * ∏ u : U, (#(P u) : ℝ) :=
          H.abs_partiteCopyCount_sub_le_of_isUniform G P hunif
      _ = (#H.edgeFinset : ℝ) * ε * ∏ u : U, (#(P u) : ℝ) + M * (δ / M) := by ring
      _ = (#H.edgeFinset : ℝ) * ε * ∏ u : U, (#(P u) : ℝ) + δ := by
          rw [mul_div_cancel₀ δ hMpos.ne']

end CountingTheorems

section UniformCounting

/-- **Uniform `ε`-`δ` form of the unequal-part dense multipartite counting lemma.** For every
finite pattern graph `H` and every additive error tolerance `δ > 0`, there exists `ε ∈ (0, 1 / 2]`
(depending only on `H` and `δ`) such that every host graph `G` and every tuple of vertex classes
`P` that is `(ε, 1)`-regular along every edge of `H` satisfies the two-sided counting bound with
error `δ * ∏ u, |P u|`. -/
theorem exists_eps_abs_partiteCopyCount_sub_le.{u, v} {U : Type u} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧
      ∀ {V : Type v} (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V),
        (∀ u w : U, H.Adj u w → G.IsSparseRegular ε 1 (P u) (P w)) →
        |(H.partiteCopyCount G P : ℝ) -
          (∏ u : U, (#(P u) : ℝ)) * ∏ e ∈ H.edgeFinset, G.pairEdgeDensity P e| ≤
            δ * ∏ u : U, (#(P u) : ℝ) := by
  refine ⟨min (1 / 2) (δ / ((#H.edgeFinset : ℝ) + 1)), ?_, min_le_left _ _, ?_⟩
  · exact lt_min (by norm_num) (div_pos hδ (by positivity))
  · intro V G _ P hreg
    have h1 := H.abs_partiteCopyCount_sub_le_of_isSparseRegular_one G P hreg
    have hcoeff : (#H.edgeFinset : ℝ) * min (1 / 2) (δ / ((#H.edgeFinset : ℝ) + 1)) ≤ δ := by
      have hle : min (1 / 2) (δ / ((#H.edgeFinset : ℝ) + 1)) ≤
          δ / ((#H.edgeFinset : ℝ) + 1) := min_le_right _ _
      calc (#H.edgeFinset : ℝ) * min (1 / 2) (δ / ((#H.edgeFinset : ℝ) + 1))
          ≤ (#H.edgeFinset : ℝ) * (δ / ((#H.edgeFinset : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        _ = ((#H.edgeFinset : ℝ) / ((#H.edgeFinset : ℝ) + 1)) * δ := by ring
        _ ≤ 1 * δ := by
            refine mul_le_mul_of_nonneg_right ?_ hδ.le
            rw [div_le_one (by positivity)]
            linarith
        _ = δ := one_mul δ
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

end UniformCounting

/-! ### Section 3: Nontrivial Positive and Negative Witnesses -/

section Witnesses

private def irregularTripartiteAdj (u v : Fin 6) : Prop :=
  (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 2 ∨ u = 3)) ∨
  (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) ∨
  (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
  (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)

private instance instDecIrregAdj : DecidableRel irregularTripartiteAdj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def irregularTripartiteGraph : SimpleGraph (Fin 6) where
  Adj := irregularTripartiteAdj
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

private instance instDecIrregGraph : DecidableRel irregularTripartiteGraph.Adj :=
  instDecIrregAdj

private def unequalClassesFin6 : Fin 3 → Finset (Fin 6)
  | 0 => {0}
  | 1 => {1, 2}
  | 2 => {3, 4, 5}

private def equalClassesFin6 : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {4, 5}

/-- Positive witness on `Fin 3` and `Fin 6` with unequal pairwise-disjoint vertex classes of sizes
`1, 2, 3`: in `K_6`, every pair is `(1 / 4, 1)`-sparse-regular with density `1`, and the triangle
partite copy count equals `6`, matching the independence prediction identically. -/
theorem partiteCopyCount_top_fin3_unequal_witness :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 6) ∧
      ∃ P : Fin 3 → Finset (Fin 6),
        (Pairwise fun u w ↦ Disjoint (P u) (P w)) ∧
        #(P 0) = 1 ∧ #(P 1) = 2 ∧ #(P 2) = 3 ∧
        (∀ u w : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u w →
          (⊤ : SimpleGraph (Fin 6)).IsSparseRegular (1 / 4) 1 (P u) (P w)) ∧
        (⊤ : SimpleGraph (Fin 3)).partiteCopyCount (⊤ : SimpleGraph (Fin 6)) P = 6 ∧
        ((⊤ : SimpleGraph (Fin 3)).partiteCopyCount (⊤ : SimpleGraph (Fin 6)) P : ℝ) =
          (∏ u : Fin 3, (#(P u) : ℝ)) *
            ∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
              (⊤ : SimpleGraph (Fin 6)).pairEdgeDensity P e := by
  have hdisj_all : Pairwise fun u w : Fin 3 ↦ Disjoint (unequalClassesFin6 u)
      (unequalClassesFin6 w) := fun u w hne ↦ by revert u w hne; decide
  have hPne : ∀ i : Fin 3, (unequalClassesFin6 i).Nonempty := by decide
  have hdens : ∀ (A B : Finset (Fin 6)), Disjoint A B → A.Nonempty → B.Nonempty →
      ((⊤ : SimpleGraph (Fin 6)).edgeDensity A B : ℝ) = 1 := by
    intro A B hd hA hB
    have hinter : (⊤ : SimpleGraph (Fin 6)).interedges A B = A ×ˢ B := by
      ext ⟨a, b⟩
      simp only [mem_interedges_iff, mem_product, top_adj, ne_eq]
      exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hd.forall_ne_finset ha hb⟩⟩
    rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self]
    · norm_num
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr hA.card_pos.ne')
        (Nat.cast_ne_zero.mpr hB.card_pos.ne')
  have hcount : (⊤ : SimpleGraph (Fin 3)).partiteCopyCount (⊤ : SimpleGraph (Fin 6))
      unequalClassesFin6 = 6 := by
    rw [partiteCopyCount_top_right_of_pairwiseDisjoint _ hdisj_all]
    decide
  refine ⟨inferInstance, inferInstance, unequalClassesFin6, hdisj_all, by decide, by decide,
    by decide, ?_, hcount, ?_⟩
  · intro u w hadj
    rw [isSparseRegular_iff]
    intro X' hX' Y' hY' hcX hcY
    have hXpos : (0 : ℝ) < (#X' : ℝ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Nat.cast_pos.mpr (hPne u).card_pos)) hcX
    have hYpos : (0 : ℝ) < (#Y' : ℝ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Nat.cast_pos.mpr (hPne w).card_pos)) hcY
    have hd : Disjoint (unequalClassesFin6 u) (unequalClassesFin6 w) := hdisj_all hadj
    rw [sparseDensity_one, sparseDensity_one,
      hdens X' Y' (hd.mono hX' hY') (card_pos.mp (Nat.cast_pos.mp hXpos))
        (card_pos.mp (Nat.cast_pos.mp hYpos)),
      hdens _ _ hd (hPne u) (hPne w)]
    norm_num
  · have hprod_edge : ∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
        (⊤ : SimpleGraph (Fin 6)).pairEdgeDensity unequalClassesFin6 e = 1 := by
      refine prod_eq_one fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u w =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        exact hdens _ _ (hdisj_all he) (hPne u) (hPne w)
    have hprod_card : ∏ u : Fin 3, (#(unequalClassesFin6 u) : ℝ) = 6 := by
      rw [Fin.prod_univ_three]
      norm_num [unequalClassesFin6]
    rw [hcount, hprod_card, hprod_edge]
    norm_num

/-- Negative witness on `Fin 3` and `Fin 6`: there exists a triangle-free tripartite graph on
three disjoint vertex classes of size `2` whose pairwise edge densities are all `1 / 2`, so the
independence prediction is `1` while the actual triangle count is `0`; consequently the pairs
cannot all be `(1 / 32, 1)`-sparse-regular. -/
theorem exists_irregular_density_half_zero_triangles :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 6) ∧
      ∃ (G : SimpleGraph (Fin 6)) (P : Fin 3 → Finset (Fin 6)),
        (Pairwise fun u w ↦ Disjoint (P u) (P w)) ∧
        (∀ u : Fin 3, #(P u) = 2) ∧
        ∀ [DecidableRel G.Adj],
          (∀ u w : Fin 3, u ≠ w → (G.edgeDensity (P u) (P w) : ℝ) = 1 / 2) ∧
          (⊤ : SimpleGraph (Fin 3)).partiteCopyCount G P = 0 ∧
          (∏ u : Fin 3, (#(P u) : ℝ)) *
              ∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, G.pairEdgeDensity P e = 1 ∧
          ¬ ∀ u w : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u w →
              G.IsSparseRegular (1 / 32) 1 (P u) (P w) := by
  refine ⟨inferInstance, inferInstance, irregularTripartiteGraph, equalClassesFin6,
    fun u w hne ↦ by revert u w hne; decide, by decide, ?_⟩
  intro inst
  have hinst : inst = instDecIrregGraph := Subsingleton.elim _ _
  subst hinst
  have hdens : ∀ u w : Fin 3, u ≠ w →
      (irregularTripartiteGraph.edgeDensity (equalClassesFin6 u) (equalClassesFin6 w) : ℝ) =
        1 / 2 := by
    have hcard_inter : ∀ u w : Fin 3, u ≠ w →
        #(irregularTripartiteGraph.interedges (equalClassesFin6 u) (equalClassesFin6 w)) = 2 := by
      have hpair : ∀ (A B : Finset (Fin 6)) (p₁ p₂ : Fin 6 × Fin 6),
          p₁ ≠ p₂ →
          (∀ p : Fin 6 × Fin 6, (p.1 ∈ A ∧ p.2 ∈ B ∧ irregularTripartiteGraph.Adj p.1 p.2) ↔
            p = p₁ ∨ p = p₂) →
          #(irregularTripartiteGraph.interedges A B) = 2 := by
        intro A B p₁ p₂ hne hiff
        have heq : irregularTripartiteGraph.interedges A B = {p₁, p₂} := by
          ext ⟨x, y⟩
          simp only [mem_interedges_iff, mem_insert, mem_singleton]
          exact hiff (x, y)
        rw [heq, card_pair hne]
      intro u w hne
      fin_cases u <;> fin_cases w
      · exact absurd rfl hne
      · exact hpair _ _ (0, 2) (0, 3) (by decide) (by decide)
      · exact hpair _ _ (1, 4) (1, 5) (by decide) (by decide)
      · exact hpair _ _ (2, 0) (3, 0) (by decide) (by decide)
      · exact absurd rfl hne
      · exact hpair _ _ (2, 4) (3, 5) (by decide) (by decide)
      · exact hpair _ _ (4, 1) (5, 1) (by decide) (by decide)
      · exact hpair _ _ (4, 2) (5, 3) (by decide) (by decide)
      · exact absurd rfl hne
    have hcard2 : ∀ i : Fin 3, #(equalClassesFin6 i) = 2 := by decide
    intro u w hne
    rw [edgeDensity_def, hcard_inter u w hne, hcard2 u, hcard2 w]
    norm_num
  have hcount : (⊤ : SimpleGraph (Fin 3)).partiteCopyCount irregularTripartiteGraph
      equalClassesFin6 = 0 := by
    rw [partiteCopyCount_def, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_partiteCopies] at hx
    have h01 : irregularTripartiteGraph.Adj (x 0) (x 1) := hx.2 0 1 (by decide)
    have h02 : irregularTripartiteGraph.Adj (x 0) (x 2) := hx.2 0 2 (by decide)
    have hx0 : x 0 ∈ ({0, 1} : Finset (Fin 6)) := hx.1 0
    have hx1 : x 1 ∈ ({2, 3} : Finset (Fin 6)) := hx.1 1
    have hx2 : x 2 ∈ ({4, 5} : Finset (Fin 6)) := hx.1 2
    generalize x 0 = a at h01 h02 hx0
    generalize x 1 = b at h01 hx1
    generalize x 2 = c at h02 hx2
    revert a b c h01 h02 hx0 hx1 hx2
    decide
  have hpred : (∏ u : Fin 3, (#(equalClassesFin6 u) : ℝ)) *
      ∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
        irregularTripartiteGraph.pairEdgeDensity equalClassesFin6 e = 1 := by
    have hcard : ∏ u : Fin 3, (#(equalClassesFin6 u) : ℝ) = 8 := by
      rw [Fin.prod_univ_three]
      norm_num [equalClassesFin6]
    have hedge : ∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
        irregularTripartiteGraph.pairEdgeDensity equalClassesFin6 e = (1 / 2 : ℝ) ^ 3 := by
      have hconst : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
          irregularTripartiteGraph.pairEdgeDensity equalClassesFin6 e = 1 / 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ u w =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          exact hdens u w he
      rw [prod_congr rfl hconst, prod_const]
      have hcardE : #((⊤ : SimpleGraph (Fin 3)).edgeFinset) = 3 := by decide
      rw [hcardE]
    rw [hcard, hedge]
    norm_num
  refine ⟨hdens, hcount, hpred, fun hreg ↦ ?_⟩
  have hbound := (⊤ : SimpleGraph (Fin 3)).abs_partiteCopyCount_sub_le_of_isSparseRegular_one
    irregularTripartiteGraph equalClassesFin6 hreg
  have hcardE : (#((⊤ : SimpleGraph (Fin 3)).edgeFinset) : ℝ) = 3 := by
    exact_mod_cast (show #((⊤ : SimpleGraph (Fin 3)).edgeFinset) = 3 by decide)
  have hcardP : ∏ u : Fin 3, (#(equalClassesFin6 u) : ℝ) = 8 := by
    rw [Fin.prod_univ_three]; norm_num [equalClassesFin6]
  rw [hcount, Nat.cast_zero, hpred, hcardE, hcardP] at hbound
  norm_num at hbound

end Witnesses

end SimpleGraph
