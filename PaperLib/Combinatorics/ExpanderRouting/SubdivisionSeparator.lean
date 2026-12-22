module

public import PaperLib.Combinatorics.ExpanderRouting.Basic
public import PaperLib.Combinatorics.SimpleGraph.ChainDecomposition
public import PaperLib.Combinatorics.SimpleGraph.PolynomialGrowth
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subdivided Expanders: Metric Scaling and Dvorak's Balanced-Separation Bound

This module develops finite edge-finset subdivisions `SimpleGraph.subdivideEdgeFinsetGraph` and
uniform `k`-subdivisions `SimpleGraph.uniformSubdivision` on top of `SimpleGraph.chainGraph`,
establishing their exact vertex counts, degree preservation on branch vertices, shortest-walk metric
scaling, and Dvorak's (2016) lower bound on `(2 / 3)`-balanced separations of subdivisions of cubic
edge-expanders under standard Lean axioms:

1. **Finite edge-finset and uniform subdivisions**: defines `SimpleGraph.subdivideSrc`,
   `SimpleGraph.subdivideDst`, `SimpleGraph.subdivideEdgeFinsetGraph`, and
   `SimpleGraph.uniformSubdivision`, verifies `IsSimpleSubdivision`, and proves exact vertex-count
   and degree identities (including `2 |V(G')| = 2 |V(G)| + 3 |V(G)| (k - 1)` when `G` is cubic).
2. **Walk splitting and metric scaling**: proves `SimpleGraph.walk_inr_eq_of_mem_support`,
   exact branch-vertex distance scaling `d_{G'}(u, v) = k d_G(u, v)`
   (`SimpleGraph.edist_uniformSubdivision_inl_inl`,
   `SimpleGraph.dist_uniformSubdivision_inl_inl_of_reachable`), and nearest-branch distance bounds
   (`SimpleGraph.exists_endpoint_edist_le_half_inr`,
   `SimpleGraph.exists_branch_walk_length_le_half`).
3. **Dvorak's separation theorem (`SimpleGraph.IsEdgeExpander.balancedSeparation_subdivision_le`)**:
   proves that if `G'` is obtained from a cubic `α`-edge-expander `G` (`α > 0`) by subdividing each
   edge at most `m` times (`1 ≤ len e ≤ m + 1`), then every `(2 / 3)`-balanced separation `(A, B)`
   of `G'` satisfies
   `|A ∩ B| ≥ |V(G')| / (3 (1 + 3m / 2) (6 / α + 2))`,
   together with its specialization
   `SimpleGraph.IsEdgeExpander.balancedSeparation_uniformSubdivision_le` and concrete `K₄` / `K₂`
   witnesses.

## Main declarations

- `SimpleGraph.subdivideSrc`, `SimpleGraph.subdivideDst`,
  `SimpleGraph.s_subdivideSrc_subdivideDst`, `SimpleGraph.subdivideSrc_adj_subdivideDst`,
  `SimpleGraph.subdivideSrc_ne_subdivideDst`, `SimpleGraph.isSimpleSubdivision_subdivideEdgeFinset`.
- `SimpleGraph.subdivideEdgeFinsetGraph`, `SimpleGraph.subdivideEdgeFinsetGraph_def`,
  `SimpleGraph.instDecidableRelSubdivideEdgeFinsetGraph`, `SimpleGraph.uniformSubdivision`,
  `SimpleGraph.uniformSubdivision_def`, `SimpleGraph.instDecidableRelUniformSubdivision`.
- `SimpleGraph.card_subdivideEdgeFinsetGraph`, `SimpleGraph.card_uniformSubdivision`,
  `SimpleGraph.two_mul_card_edgeFinset_of_isRegularOfDegree`,
  `SimpleGraph.card_uniformSubdivision_of_isRegularOfDegree_three`,
  `SimpleGraph.degree_subdivideEdgeFinsetGraph_inr`,
  `SimpleGraph.degree_subdivideEdgeFinsetGraph_inl`.
- `SimpleGraph.walk_inr_eq_of_mem_support`, `SimpleGraph.edist_uniformSubdivision_inl_inl`,
  `SimpleGraph.dist_uniformSubdivision_inl_inl_of_reachable`,
  `SimpleGraph.exists_endpoint_edist_le_half_inr`,
  `SimpleGraph.exists_branch_walk_length_le_half`.
- `SimpleGraph.IsEdgeExpander.balancedSeparation_subdivision_le`,
  `SimpleGraph.IsEdgeExpander.balancedSeparation_uniformSubdivision_le`,
  `SimpleGraph.uniformSubdivision_top_fin_four_witness`,
  `SimpleGraph.not_isBalancedSeparation_uniformSubdivision_top_fin_two_empty`.

## References

* Andrea Munaro, *Subdivided expanders and counterexamples to the Tree Product Conjecture*,
  arXiv:2608.04659 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Finite Edge-Finset and Uniform Subdivisions -/

section SubdivisionDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Canonical chosen source endpoint of an edge `e : G.edgeFinset`. -/
@[expose] noncomputable def subdivideSrc (e : G.edgeFinset) : V :=
  (Quot.out e.val).1

/-- Canonical chosen target endpoint of an edge `e : G.edgeFinset`. -/
@[expose] noncomputable def subdivideDst (e : G.edgeFinset) : V :=
  (Quot.out e.val).2

/-- The unordered pair of `subdivideSrc G e` and `subdivideDst G e` recovers `e.1`. -/
@[simp]
theorem s_subdivideSrc_subdivideDst (e : G.edgeFinset) :
    s(subdivideSrc G e, subdivideDst G e) = e.val :=
  Quot.out_eq e.val

/-- The endpoints `subdivideSrc G e` and `subdivideDst G e` are adjacent in `G`. -/
theorem subdivideSrc_adj_subdivideDst (e : G.edgeFinset) :
    G.Adj (subdivideSrc G e) (subdivideDst G e) := by
  have he : e.val ∈ G.edgeSet := (G.mem_edgeFinset).mp e.property
  rw [← s_subdivideSrc_subdivideDst G e, mem_edgeSet] at he
  exact he

/-- The endpoints `subdivideSrc G e` and `subdivideDst G e` are distinct. -/
theorem subdivideSrc_ne_subdivideDst (e : G.edgeFinset) :
    subdivideSrc G e ≠ subdivideDst G e :=
  (subdivideSrc_adj_subdivideDst G e).ne

/-- Whenever `∀ e, 1 ≤ len e`, `(subdivideSrc G, subdivideDst G, len)` satisfies
`IsSimpleSubdivision`. -/
theorem isSimpleSubdivision_subdivideEdgeFinset {len : G.edgeFinset → ℕ}
    (hlen : ∀ e : G.edgeFinset, 1 ≤ len e) :
    IsSimpleSubdivision (subdivideSrc G) (subdivideDst G) len := by
  refine ⟨hlen, fun e h ↦ absurd h (subdivideSrc_ne_subdivideDst G e),
    fun e₁ e₂ hne _ _ hsym ↦ ?_⟩
  rw [s_subdivideSrc_subdivideDst, s_subdivideSrc_subdivideDst] at hsym
  exact hne (Subtype.ext hsym)

/-- Subdivision of a finite simple graph `G` replacing each edge `e : G.edgeFinset` by a path of
length `len e` (`len e - 1` internal vertices). -/
@[expose] noncomputable def subdivideEdgeFinsetGraph (len : G.edgeFinset → ℕ) :
    SimpleGraph (V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) :=
  chainGraph (subdivideSrc G) (subdivideDst G) len

/-- Definitional expansion of `SimpleGraph.subdivideEdgeFinsetGraph`. -/
theorem subdivideEdgeFinsetGraph_def (len : G.edgeFinset → ℕ) :
    G.subdivideEdgeFinsetGraph len = chainGraph (subdivideSrc G) (subdivideDst G) len :=
  rfl

/-- Decidable adjacency instance for `SimpleGraph.subdivideEdgeFinsetGraph`. -/
noncomputable instance instDecidableRelSubdivideEdgeFinsetGraph [DecidableEq V]
    (len : G.edgeFinset → ℕ) :
    DecidableRel (G.subdivideEdgeFinsetGraph len).Adj :=
  inferInstanceAs (DecidableRel (chainGraph (subdivideSrc G) (subdivideDst G) len).Adj)

/-- Uniform `k`-subdivision of a finite simple graph `G`, replacing each edge by a path of length
`k` (`k - 1` internal vertices). -/
@[expose] noncomputable def uniformSubdivision (k : ℕ) :
    SimpleGraph (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) :=
  G.subdivideEdgeFinsetGraph (fun _ ↦ k)

/-- Definitional expansion of `SimpleGraph.uniformSubdivision`. -/
theorem uniformSubdivision_def (k : ℕ) :
    G.uniformSubdivision k = G.subdivideEdgeFinsetGraph (fun _ ↦ k) :=
  rfl

/-- Decidable adjacency instance for `SimpleGraph.uniformSubdivision`. -/
noncomputable instance instDecidableRelUniformSubdivision [DecidableEq V] (k : ℕ) :
    DecidableRel (G.uniformSubdivision k).Adj :=
  inferInstanceAs (DecidableRel (G.subdivideEdgeFinsetGraph (fun _ ↦ k)).Adj)

/-- Vertex count of `G.subdivideEdgeFinsetGraph len`. -/
theorem card_subdivideEdgeFinsetGraph (len : G.edgeFinset → ℕ) :
    Fintype.card (V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) =
      Fintype.card V + ∑ e : G.edgeFinset, (len e - 1) := by
  simp [Fintype.card_sum, Fintype.card_sigma]

/-- Vertex count of `G.uniformSubdivision k`. -/
theorem card_uniformSubdivision (k : ℕ) :
    Fintype.card (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) =
      Fintype.card V + #G.edgeFinset * (k - 1) := by
  rw [card_subdivideEdgeFinsetGraph, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul]

/-- Handshaking identity for `d`-regular graphs: `2 * #G.edgeFinset = d * Fintype.card V`. -/
theorem two_mul_card_edgeFinset_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * #G.edgeFinset = d * Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = d * Fintype.card V := by
    simp_rw [show ∀ v : V, G.degree v = d from hreg, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  omega

/-- Exact vertex count of `G.uniformSubdivision k` when `G` is cubic. -/
theorem card_uniformSubdivision_of_isRegularOfDegree_three (hreg : G.IsRegularOfDegree 3)
    (k : ℕ) :
    2 * Fintype.card (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) =
      2 * Fintype.card V + 3 * Fintype.card V * (k - 1) := by
  rw [card_uniformSubdivision]
  have hhand := two_mul_card_edgeFinset_of_isRegularOfDegree G hreg
  calc
    2 * (Fintype.card V + #G.edgeFinset * (k - 1))
      = 2 * Fintype.card V + (2 * #G.edgeFinset) * (k - 1) := by ring
    _ = 2 * Fintype.card V + 3 * Fintype.card V * (k - 1) := by rw [hhand]

private lemma degree_subdivideEdgeFinsetGraph_eq [DecidableEq V] (len : G.edgeFinset → ℕ)
    (x : V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) :
    (G.subdivideEdgeFinsetGraph len).degree x =
      (chainGraph (subdivideSrc G) (subdivideDst G) len).degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1

/-- Every internal vertex of `G.subdivideEdgeFinsetGraph len` has degree `2`. -/
theorem degree_subdivideEdgeFinsetGraph_inr [DecidableEq V] {len : G.edgeFinset → ℕ}
    (hlen : ∀ e : G.edgeFinset, 1 ≤ len e) (e : G.edgeFinset) (i : Fin (len e - 1)) :
    (G.subdivideEdgeFinsetGraph len).degree (Sum.inr ⟨e, i⟩) = 2 :=
  (degree_subdivideEdgeFinsetGraph_eq G len _).trans
    (degree_chainGraph_inr (isSimpleSubdivision_subdivideEdgeFinset G hlen) e i)

/-- Every branch vertex `Sum.inl v` of `G.subdivideEdgeFinsetGraph len` has the same degree as in
`G`. -/
theorem degree_subdivideEdgeFinsetGraph_inl [DecidableEq V] {len : G.edgeFinset → ℕ}
    (hlen : ∀ e : G.edgeFinset, 1 ≤ len e) (v : V) :
    (G.subdivideEdgeFinsetGraph len).degree (Sum.inl v) = G.degree v := by
  have hchain : (G.subdivideEdgeFinsetGraph len).degree (Sum.inl v) =
      (Finset.univ.filter fun e : G.edgeFinset ↦ subdivideSrc G e = v).card +
        (Finset.univ.filter fun e : G.edgeFinset ↦ subdivideDst G e = v).card :=
    (degree_subdivideEdgeFinsetGraph_eq G len _).trans
      (degree_chainGraph_inl (isSimpleSubdivision_subdivideEdgeFinset G hlen) v)
  rw [hchain, ← card_neighborFinset_eq_degree]
  let fs : Finset G.edgeFinset := Finset.univ.filter fun e ↦ subdivideSrc G e = v
  let fd : Finset G.edgeFinset := Finset.univ.filter fun e ↦ subdivideDst G e = v
  have hdisj : Disjoint fs fd := by
    rw [Finset.disjoint_left]
    intro e hs hd
    simp only [fs, fd, Finset.mem_filter, Finset.mem_univ, true_and] at hs hd
    exact subdivideSrc_ne_subdivideDst G e (hs.trans hd.symm)
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij (fun e _ ↦ if subdivideSrc G e = v then subdivideDst G e else
    subdivideSrc G e) ?_ ?_ ?_
  · intro e he
    rw [mem_neighborFinset]
    rcases Finset.mem_union.mp he with hs | hd
    · have hsv : subdivideSrc G e = v := (Finset.mem_filter.mp hs).2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsv h, ← hsv]
      exact subdivideSrc_adj_subdivideDst G e
    · have hdv : subdivideDst G e = v := (Finset.mem_filter.mp hd).2
      have hne : subdivideSrc G e ≠ v := fun h ↦
        subdivideSrc_ne_subdivideDst G e (h.trans hdv.symm)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ← hdv]
      exact (subdivideSrc_adj_subdivideDst G e).symm
  · intro e₁ he₁ e₂ he₂ heq
    have hmk : ∀ e ∈ fs ∪ fd, s(v, if subdivideSrc G e = v then subdivideDst G e else
        subdivideSrc G e) = e.val := fun e he ↦ by
      rcases Finset.mem_union.mp he with hs | hd
      · have hsv : subdivideSrc G e = v := (Finset.mem_filter.mp hs).2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsv h, ← hsv, s_subdivideSrc_subdivideDst]
      · have hdv : subdivideDst G e = v := (Finset.mem_filter.mp hd).2
        have hne : subdivideSrc G e ≠ v := fun h ↦
          subdivideSrc_ne_subdivideDst G e (h.trans hdv.symm)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ← hdv, Sym2.eq_swap,
          s_subdivideSrc_subdivideDst]
    exact Subtype.ext ((hmk e₁ he₁).symm.trans (by rw [heq, hmk e₂ he₂]))
  · intro w hw
    rw [mem_neighborFinset] at hw
    let e : G.edgeFinset := ⟨s(v, w), G.mem_edgeFinset.mpr hw⟩
    have hmem : v ∈ s(subdivideSrc G e, subdivideDst G e) := by
      rw [s_subdivideSrc_subdivideDst]; exact Sym2.mem_mk_left v w
    rw [Sym2.mem_iff] at hmem
    refine ⟨e, Finset.mem_union.mpr ?_, ?_⟩
    · rcases hmem with hsv | hdv
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsv.symm⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv.symm⟩)
    · have hmk : s(v, if subdivideSrc G e = v then subdivideDst G e else subdivideSrc G e) =
          s(v, w) := by
        rcases hmem with hsv | hdv
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsv.symm h]
          calc
            s(v, subdivideDst G e) = s(subdivideSrc G e, subdivideDst G e) := by rw [hsv]
            _ = e.val := s_subdivideSrc_subdivideDst G e
            _ = s(v, w) := rfl
        · have hne : subdivideSrc G e ≠ v := fun h ↦
            subdivideSrc_ne_subdivideDst G e (h.trans hdv)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          calc
            s(v, subdivideSrc G e) = s(subdivideSrc G e, v) := Sym2.eq_swap
            _ = s(subdivideSrc G e, subdivideDst G e) := by rw [hdv]
            _ = e.val := s_subdivideSrc_subdivideDst G e
            _ = s(v, w) := rfl
      rcases Sym2.eq_iff.mp hmk with ⟨_, hright⟩ | ⟨hleft, _⟩
      · exact hright
      · exact absurd hleft hw.ne

end SubdivisionDefs

/-! ### 2. Walk Splitting and Metric Scaling -/

section SubdivisionMetric

private def splitWalkAt {α : Type*} {K : SimpleGraph α} :
    ∀ {a b : α} (p : K.Walk a b) (i : ℕ), i ≤ p.length →
      Σ' (q₁ : K.Walk a (p.getVert i)) (q₂ : K.Walk (p.getVert i) b),
        q₁.length = i ∧ q₂.length + i = p.length
  | _, _, p, 0, _ =>
    ⟨Walk.nil.copy rfl (Walk.getVert_zero p).symm,
      p.copy (Walk.getVert_zero p).symm rfl, by simp, by simp⟩
  | _, _, .cons hadj q, i + 1, hi =>
    let ⟨q₁, q₂, h1, h2⟩ := splitWalkAt q i (Nat.le_of_succ_le_succ hi)
    ⟨.cons hadj q₁, q₂, by simp [h1], by simp [Walk.length_cons]; omega⟩

private lemma splitWalkAt_getVert {α : Type*} {K : SimpleGraph α} :
    ∀ {a b : α} (p : K.Walk a b) (i : ℕ) (hi : i ≤ p.length) (t : ℕ) (_ht : t ≤ i),
      (splitWalkAt p i hi).1.getVert t = p.getVert t
  | _, _, _, 0, _, 0, _ => by simp [splitWalkAt]
  | _, _, .cons _ _, _ + 1, _, 0, _ => by simp [splitWalkAt]
  | _, _, .cons hadj q, i + 1, hi, t + 1, ht => by
    simp only [splitWalkAt, Walk.getVert_cons_succ]
    exact splitWalkAt_getVert q i (Nat.le_of_succ_le_succ hi) t (Nat.le_of_succ_le_succ ht)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma walk_inr_eq_of_mem_support_aux {len : G.edgeFinset → ℕ}
    {x₁ x₂ : V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)}
    (p : (G.subdivideEdgeFinsetGraph len).Walk x₁ x₂)
    (hno : ∀ v : V, Sum.inl v ∉ p.support) :
    ∀ {e₁ e₂ : G.edgeFinset} {i₁ : Fin (len e₁ - 1)} {i₂ : Fin (len e₂ - 1)},
      x₁ = Sum.inr ⟨e₁, i₁⟩ → x₂ = Sum.inr ⟨e₂, i₂⟩ →
      e₁ = e₂ ∧ Int.natAbs ((i₁.val : ℤ) - (i₂.val : ℤ)) ≤ p.length := by
  induction p with
  | nil =>
    rintro e₁ e₂ i₁ i₂ h1 h2
    have hsum : (Sum.inr ⟨e₁, i₁⟩ : V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) =
        Sum.inr ⟨e₂, i₂⟩ := h1.symm.trans h2
    obtain ⟨rfl, hheq⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hsum)
    obtain rfl := eq_of_heq hheq
    simp
  | @cons a y b hadj q ih =>
    rintro e₁ e₂ i₁ i₂ rfl h2
    rcases y with v' | ⟨e', i'⟩
    · exact absurd (List.mem_cons_of_mem _ q.start_mem_support) (hno v')
    · have hqno : ∀ v : V, Sum.inl v ∉ q.support := fun v hv ↦
        hno v (List.mem_cons_of_mem _ hv)
      obtain ⟨heq, hdist⟩ := ih hqno rfl h2
      rw [subdivideEdgeFinsetGraph_def, chainGraph_adj_inr_inr] at hadj
      dsimp only at hadj
      refine ⟨hadj.1.trans heq, ?_⟩
      simp only [Walk.length_cons]
      rcases hadj.2 with hstep | hstep <;> omega

/-- Any walk between internal vertices of `G.subdivideEdgeFinsetGraph len` that avoids all
branch vertices `Sum.inl v` remains on a single subdivided edge `e` and has length at least
`|i₁ - i₂|`. -/
theorem walk_inr_eq_of_mem_support {len : G.edgeFinset → ℕ}
    {e₁ e₂ : G.edgeFinset} {i₁ : Fin (len e₁ - 1)} {i₂ : Fin (len e₂ - 1)}
    (p : (G.subdivideEdgeFinsetGraph len).Walk (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e₂, i₂⟩))
    (hno : ∀ v : V, Sum.inl v ∉ p.support) :
    e₁ = e₂ ∧ Int.natAbs ((i₁.val : ℤ) - (i₂.val : ℤ)) ≤ p.length :=
  walk_inr_eq_of_mem_support_aux G p hno rfl rfl

private lemma walk_eq_cons_of_pos {α : Type*} {K : SimpleGraph α} {a b : α} (p : K.Walk a b)
    (hp : 0 < p.length) :
    ∃ (c : α) (h : K.Adj a c) (q : K.Walk c b), p = .cons h q := by
  cases p with
  | nil => simp at hp
  | cons h q => exact ⟨_, h, q, rfl⟩

private noncomputable def chainWalkSubdiv {len : G.edgeFinset → ℕ}
    (hValid : IsSimpleSubdivision (subdivideSrc G) (subdivideDst G) len)
    (e : G.edgeFinset) :
    (G.subdivideEdgeFinsetGraph len).Walk (Sum.inl (subdivideSrc G e))
      (Sum.inl (subdivideDst G e)) :=
  chainWalk hValid e

private lemma chainWalkSubdiv_length {len : G.edgeFinset → ℕ}
    (hValid : IsSimpleSubdivision (subdivideSrc G) (subdivideDst G) len) (e : G.edgeFinset) :
    (chainWalkSubdiv G hValid e).length = len e :=
  chainWalk_length hValid e

private lemma chainWalkSubdiv_getVert {len : G.edgeFinset → ℕ}
    (hValid : IsSimpleSubdivision (subdivideSrc G) (subdivideDst G) len) (e : G.edgeFinset)
    {t : ℕ} (ht0 : 0 < t) (htl : t < len e) :
    (chainWalkSubdiv G hValid e).getVert t = Sum.inr ⟨e, ⟨t - 1, by omega⟩⟩ :=
  chainWalk_getVert_of_pos_of_lt hValid e ht0 htl

private noncomputable def chainWalkUniform {k : ℕ}
    (hValid : IsSimpleSubdivision (subdivideSrc G) (subdivideDst G) (fun _ ↦ k))
    (e : G.edgeFinset) :
    (G.uniformSubdivision k).Walk (Sum.inl (subdivideSrc G e))
      (Sum.inl (subdivideDst G e)) :=
  chainWalk hValid e

private lemma chainWalkUniform_length {k : ℕ}
    (hValid : IsSimpleSubdivision (subdivideSrc G) (subdivideDst G) (fun _ ↦ k))
    (e : G.edgeFinset) :
    (chainWalkUniform G hValid e).length = k :=
  chainWalk_length hValid e

private lemma chainWalkUniform_getVert {k : ℕ}
    (hValid : IsSimpleSubdivision (subdivideSrc G) (subdivideDst G) (fun _ ↦ k))
    (e : G.edgeFinset) {t : ℕ} (ht0 : 0 < t) (htl : t < k) :
    (chainWalkUniform G hValid e).getVert t = Sum.inr ⟨e, ⟨t - 1, by omega⟩⟩ :=
  chainWalk_getVert_of_pos_of_lt hValid e ht0 htl

private lemma edist_uniformSubdivision_inl_inl_le {k : ℕ} (hk : 1 ≤ k) {u v : V}
    (p : G.Walk u v) :
    (G.uniformSubdivision k).edist (Sum.inl u) (Sum.inl v) ≤ ((k * p.length : ℕ) : ℕ∞) := by
  have hValid := isSimpleSubdivision_subdivideEdgeFinset G (fun _ ↦ hk)
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    let e : G.edgeFinset := ⟨s(a, b), G.mem_edgeFinset.mpr hab⟩
    have hmem : a ∈ s(subdivideSrc G e, subdivideDst G e) := by
      rw [s_subdivideSrc_subdivideDst]; exact Sym2.mem_mk_left a b
    rw [Sym2.mem_iff] at hmem
    have hstep : (G.uniformSubdivision k).edist (Sum.inl a) (Sum.inl b) ≤ (k : ℕ∞) := by
      rcases hmem with hsa | hda
      · have hsb : subdivideDst G e = b := by
          have hmk : s(a, subdivideDst G e) = s(a, b) := calc
            s(a, subdivideDst G e) = s(subdivideSrc G e, subdivideDst G e) := by rw [hsa]
            _ = e.val := s_subdivideSrc_subdivideDst G e
            _ = s(a, b) := rfl
          rcases Sym2.eq_iff.mp hmk with ⟨_, hright⟩ | ⟨hab', _⟩
          · exact hright
          · exact absurd hab' hab.ne
        let w : (G.uniformSubdivision k).Walk (Sum.inl a) (Sum.inl b) :=
          (chainWalkUniform G hValid e).copy (congrArg Sum.inl hsa.symm) (congrArg Sum.inl hsb)
        have hlen : w.length = k := by
          dsimp only [w]; rw [Walk.length_copy, chainWalkUniform_length]
        exact (edist_le w).trans (by rw [hlen])
      · have hsb : subdivideSrc G e = b := by
          have hmk : s(subdivideSrc G e, a) = s(a, b) := calc
            s(subdivideSrc G e, a) = s(subdivideSrc G e, subdivideDst G e) := by rw [hda]
            _ = e.val := s_subdivideSrc_subdivideDst G e
            _ = s(a, b) := rfl
          rcases Sym2.eq_iff.mp hmk with ⟨_, hab'⟩ | ⟨hleft, _⟩
          · exact absurd hab' hab.ne
          · exact hleft
        let w : (G.uniformSubdivision k).Walk (Sum.inl a) (Sum.inl b) :=
          (chainWalkUniform G hValid e).reverse.copy
            (congrArg Sum.inl hda.symm) (congrArg Sum.inl hsb)
        have hlen : w.length = k := by
          dsimp only [w]; rw [Walk.length_copy, Walk.length_reverse, chainWalkUniform_length]
        exact (edist_le w).trans (by rw [hlen])
    calc
      (G.uniformSubdivision k).edist (Sum.inl a) (Sum.inl c)
        ≤ (G.uniformSubdivision k).edist (Sum.inl a) (Sum.inl b) +
            (G.uniformSubdivision k).edist (Sum.inl b) (Sum.inl c) :=
          (G.uniformSubdivision k).edist_triangle
      _ ≤ (k : ℕ∞) + ((k * q.length : ℕ) : ℕ∞) := add_le_add hstep ih
      _ = ((k * (Walk.cons hab q).length : ℕ) : ℕ∞) := by
          rw [Walk.length_cons, mul_add, mul_one, Nat.cast_add]; simp [add_comm]

private lemma k_mul_edist_le_walk_length_uniformSubdivision {k : ℕ} (hk : 1 ≤ k) :
    ∀ (L : ℕ) (u v : V) (p : (G.uniformSubdivision k).Walk (Sum.inl u) (Sum.inl v)),
      p.length ≤ L → (k : ℕ∞) * G.edist u v ≤ (p.length : ℕ∞) := by
  intro L
  induction L with
  | zero =>
    intro u v p hp
    have h0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
    have huv : u = v := Sum.inl.inj (Walk.eq_of_length_eq_zero h0)
    subst huv
    simp [h0]
  | succ L ih =>
    intro u v p hp
    by_cases h0 : p.length = 0
    · have huv : u = v := Sum.inl.inj (Walk.eq_of_length_eq_zero h0)
      subst huv
      simp [h0]
    · classical
      have hp_pos : 0 < p.length := Nat.pos_of_ne_zero h0
      let P : ℕ → Prop := fun i ↦ 0 < i ∧ i ≤ p.length ∧ ∃ w : V, p.getVert i = Sum.inl w
      have hP : ∃ i, P i := ⟨p.length, hp_pos, le_rfl, v, p.getVert_length⟩
      let i₀ : ℕ := Nat.find hP
      have hi₀_spec : P i₀ := Nat.find_spec hP
      have hi₀_pos : 0 < i₀ := hi₀_spec.1
      have hi₀_le : i₀ ≤ p.length := hi₀_spec.2.1
      obtain ⟨w, hw⟩ := hi₀_spec.2.2
      let sw := splitWalkAt p i₀ hi₀_le
      let q₁ := sw.1
      let q₂ := sw.2.1
      have hq₁_len : q₁.length = i₀ := sw.2.2.1
      have hq₂_len : q₂.length + i₀ = p.length := sw.2.2.2
      have hq₂_le : q₂.length ≤ L := by omega
      have ih_q₂ : (k : ℕ∞) * G.edist w v ≤ (q₂.length : ℕ∞) := by
        simpa using ih w v (q₂.copy hw rfl) (by simpa using hq₂_le)
      have hw_edist : (k : ℕ∞) * G.edist u w ≤ (i₀ : ℕ∞) := by
        by_cases hi1 : i₀ = 1
        · have hadj1 : (G.uniformSubdivision k).Adj (Sum.inl u) (Sum.inl w) := by
            have ha := p.adj_getVert_succ hp_pos
            simp only [Walk.getVert_zero, zero_add] at ha
            rw [hi1] at hw
            rwa [hw] at ha
          rw [uniformSubdivision_def, subdivideEdgeFinsetGraph_def,
            chainGraph_adj_inl_inl] at hadj1
          obtain ⟨_, e, hk1, hsym⟩ := hadj1
          have hadjG : G.Adj u w := by
            have he := G.mem_edgeFinset.mp e.property
            rw [← s_subdivideSrc_subdivideDst G e, hsym, mem_edgeSet] at he
            exact he
          have hed : G.edist u w ≤ 1 := (edist_eq_one_iff_adj.mpr hadjG).le
          calc
            (k : ℕ∞) * G.edist u w ≤ (k : ℕ∞) * 1 := mul_le_mul_of_nonneg_left hed bot_le
            _ = (1 : ℕ∞) := by rw [hk1]; simp
            _ = (i₀ : ℕ∞) := by rw [hi1]; simp
        · have hi2 : 2 ≤ i₀ := by omega
          by_cases huw : u = w
          · subst huw; simp
          · let q₁' := q₁.copy rfl hw
            have hq₁'_len : q₁'.length = i₀ := by simpa [q₁'] using hq₁_len
            have hq₁'_vert : ∀ t ≤ i₀, q₁'.getVert t = p.getVert t := fun t ht ↦ by
              have hsp := splitWalkAt_getVert p i₀ hi₀_le t ht
              simpa [q₁', q₁, sw] using hsp
            let swL := splitWalkAt q₁' (i₀ - 1) (by rw [hq₁'_len]; omega)
            let qL := swL.1
            have hqL_len : qL.length = i₀ - 1 := swL.2.2.1
            have hqL_pos : 0 < qL.length := by omega
            obtain ⟨z₁, hFirst, qMid, hqL_cases⟩ := walk_eq_cons_of_pos qL hqL_pos
            have hqMid_len : qMid.length = i₀ - 2 := by
              have := congrArg Walk.length hqL_cases
              rw [hqL_len, Walk.length_cons] at this
              omega
            have hnot_inl : ∀ t, 0 < t → t < i₀ → ¬ ∃ x : V, p.getVert t = Sum.inl x := by
              intro t ht0 hti hx
              exact Nat.find_min hP hti ⟨ht0, by omega, hx⟩
            have hz₁_eq : z₁ = q₁'.getVert 1 := by
              have h1 : qL.getVert 1 = z₁ := by rw [hqL_cases]; simp
              have h2 : qL.getVert 1 = q₁'.getVert 1 :=
                splitWalkAt_getVert q₁' (i₀ - 1) (by rw [hq₁'_len]; omega) 1 (by omega)
              exact h1.symm.trans h2
            have hz₁_not : ¬ ∃ x : V, z₁ = Sum.inl x := by
              rw [hz₁_eq, hq₁'_vert 1 (by omega)]
              exact hnot_inl 1 (by omega) (by omega)
            rcases hz₁_cases : z₁ with x | ⟨e₁, j₁⟩
            · exact absurd ⟨x, hz₁_cases⟩ hz₁_not
            · have hz₂_not : ¬ ∃ x : V, q₁'.getVert (i₀ - 1) = Sum.inl x := by
                rw [hq₁'_vert (i₀ - 1) (by omega)]
                exact hnot_inl (i₀ - 1) (by omega) (by omega)
              rcases hz₂_cases : q₁'.getVert (i₀ - 1) with x | ⟨e₂, j₂⟩
              · exact absurd ⟨x, hz₂_cases⟩ hz₂_not
              · have hMid_no : ∀ x : V, Sum.inl x ∉
                    (qMid.copy hz₁_cases hz₂_cases).support := by
                  intro x hmem
                  rw [Walk.support_copy] at hmem
                  obtain ⟨t, hget, htle⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
                  have hget' : qL.getVert (t + 1) = Sum.inl x := by
                    rw [hqL_cases, Walk.getVert_cons_succ]; exact hget
                  have hsp := splitWalkAt_getVert q₁' (i₀ - 1) (by rw [hq₁'_len]; omega)
                    (t + 1) (by omega)
                  have hget_p : p.getVert (t + 1) = Sum.inl x :=
                    (hq₁'_vert (t + 1) (by omega)).symm.trans (hsp.symm.trans hget')
                  exact hnot_inl (t + 1) (by omega) (by omega) ⟨x, hget_p⟩
                obtain ⟨he_eq, hdist_j⟩ :=
                  walk_inr_eq_of_mem_support G (qMid.copy hz₁_cases hz₂_cases) hMid_no
                subst he_eq
                have hFirst' : (G.uniformSubdivision k).Adj (Sum.inl u) (Sum.inr ⟨e₁, j₁⟩) :=
                  hz₁_cases ▸ hFirst
                have hLast' : (G.uniformSubdivision k).Adj (Sum.inr ⟨e₁, j₂⟩) (Sum.inl w) := by
                  have ha := q₁'.adj_getVert_succ (show i₀ - 1 < q₁'.length by
                    rw [hq₁'_len]; omega)
                  have hlastV : q₁'.getVert i₀ = Sum.inl w := by
                    rw [← hq₁'_len]; exact q₁'.getVert_length
                  rw [show i₀ - 1 + 1 = i₀ by omega, hlastV, hz₂_cases] at ha
                  exact ha
                rw [uniformSubdivision_def, subdivideEdgeFinsetGraph_def,
                  chainGraph_adj_inl_inr] at hFirst'
                rw [uniformSubdivision_def, subdivideEdgeFinsetGraph_def,
                  chainGraph_adj_inr_inl] at hLast'
                have hk2 : 2 ≤ k := by have := j₁.isLt; omega
                have hqMid_len' : (qMid.copy hz₁_cases hz₂_cases).length = i₀ - 2 := by
                  simpa using hqMid_len
                have hdist_j' : Int.natAbs ((j₁.val : ℤ) - (j₂.val : ℤ)) ≤ i₀ - 2 :=
                  hdist_j.trans_eq hqMid_len'
                have hadjG_and_ki : G.Adj u w ∧ k ≤ i₀ := by
                  rcases hFirst' with ⟨rfl, hj1⟩ | ⟨rfl, hj1⟩ <;>
                    rcases hLast' with ⟨rfl, hj2⟩ | ⟨rfl, hj2⟩
                  · exact absurd rfl huw
                  · refine ⟨subdivideSrc_adj_subdivideDst G e₁, ?_⟩
                    dsimp only at hj1 hj2; omega
                  · refine ⟨(subdivideSrc_adj_subdivideDst G e₁).symm, ?_⟩
                    dsimp only at hj1 hj2; omega
                  · exact absurd rfl huw
                have hed : G.edist u w ≤ 1 := (edist_eq_one_iff_adj.mpr hadjG_and_ki.1).le
                calc
                  (k : ℕ∞) * G.edist u w ≤ (k : ℕ∞) * 1 := mul_le_mul_of_nonneg_left hed bot_le
                  _ = (k : ℕ∞) := mul_one _
                  _ ≤ (i₀ : ℕ∞) := Nat.cast_le.mpr hadjG_and_ki.2
      calc
        (k : ℕ∞) * G.edist u v
          ≤ (k : ℕ∞) * (G.edist u w + G.edist w v) :=
            mul_le_mul_of_nonneg_left G.edist_triangle bot_le
        _ = (k : ℕ∞) * G.edist u w + (k : ℕ∞) * G.edist w v := mul_add _ _ _
        _ ≤ (i₀ : ℕ∞) + (q₂.length : ℕ∞) := add_le_add hw_edist ih_q₂
        _ = (p.length : ℕ∞) := by rw [← Nat.cast_add, add_comm, hq₂_len]

/-- Exact extended shortest-walk distance between branch vertices in `G.uniformSubdivision k`:
for `k ≥ 1`, `d_{G'}(u, v) = k * d_G(u, v)`. -/
theorem edist_uniformSubdivision_inl_inl {k : ℕ} (hk : 1 ≤ k) (u v : V) :
    (G.uniformSubdivision k).edist (Sum.inl u) (Sum.inl v) = (k : ℕ∞) * G.edist u v := by
  refine le_antisymm ?_ ?_
  · by_cases hreach : G.Reachable u v
    · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
      calc
        (G.uniformSubdivision k).edist (Sum.inl u) (Sum.inl v)
          ≤ ((k * p.length : ℕ) : ℕ∞) := edist_uniformSubdivision_inl_inl_le G hk p
        _ = (k : ℕ∞) * (p.length : ℕ∞) := Nat.cast_mul k p.length
        _ = (k : ℕ∞) * G.edist u v := by rw [hp]
    · rw [edist_eq_top_of_not_reachable hreach,
        show (k : ℕ∞) * ⊤ = ⊤ from WithTop.mul_top (Nat.cast_ne_zero.mpr (by omega))]
      exact le_top
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact k_mul_edist_le_walk_length_uniformSubdivision G hk p.length u v p le_rfl

/-- Natural-number distance formula between reachable branch vertices in
`G.uniformSubdivision k`. -/
theorem dist_uniformSubdivision_inl_inl_of_reachable {k : ℕ} (hk : 1 ≤ k) {u v : V}
    (hreach : G.Reachable u v) :
    (G.uniformSubdivision k).dist (Sum.inl u) (Sum.inl v) = k * G.dist u v := by
  have hreach' : (G.uniformSubdivision k).Reachable (Sum.inl u) (Sum.inl v) := by
    rw [← edist_ne_top_iff_reachable, edist_uniformSubdivision_inl_inl G hk,
      ← hreach.coe_dist_eq_edist, ← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  exact Nat.cast_injective (R := ℕ∞) <| by
    rw [hreach'.coe_dist_eq_edist, edist_uniformSubdivision_inl_inl G hk,
      ← hreach.coe_dist_eq_edist]
    push_cast
    rfl

/-- Every internal vertex `Sum.inr ⟨e, i⟩` of `G.uniformSubdivision k` (`k ≥ 1`) has a walk of
length at most `k / 2` to one of the two endpoints `subdivideSrc G e` or `subdivideDst G e`. -/
theorem exists_endpoint_edist_le_half_inr {k : ℕ} (hk : 1 ≤ k) (e : G.edgeFinset)
    (i : Fin (k - 1)) :
    ∃ z : V, (z = subdivideSrc G e ∨ z = subdivideDst G e) ∧
      ∃ w : (G.uniformSubdivision k).Walk (Sum.inr ⟨e, i⟩) (Sum.inl z), 2 * w.length ≤ k := by
  have hk2 : 2 ≤ k := by have := i.isLt; omega
  have hValid := isSimpleSubdivision_subdivideEdgeFinset G (fun _ ↦ hk)
  let cw := chainWalkUniform G hValid e
  have hcw_len : cw.length = k := chainWalkUniform_length G hValid e
  have hcw_vert : cw.getVert (i.val + 1) = Sum.inr ⟨e, i⟩ :=
    chainWalkUniform_getVert G hValid e (by omega : 0 < i.val + 1)
      (by have := i.isLt; omega : i.val + 1 < k)
  let sw := splitWalkAt cw (i.val + 1) (by rw [hcw_len]; omega)
  let w₁ := sw.1
  let w₂ := sw.2.1
  have hw₁_len : w₁.length = i.val + 1 := sw.2.2.1
  have hw₂_len : w₂.length + (i.val + 1) = cw.length := sw.2.2.2
  by_cases hhalf : 2 * (i.val + 1) ≤ k
  · exact ⟨subdivideSrc G e, Or.inl rfl, w₁.reverse.copy hcw_vert rfl, by simpa [hw₁_len]⟩
  · refine ⟨subdivideDst G e, Or.inr rfl, w₂.copy hcw_vert rfl, ?_⟩
    simp only [Walk.length_copy]
    omega

/-- Every vertex of `G.uniformSubdivision k` (`k ≥ 1`) has a walk of length at most `k / 2` to a
branch vertex `Sum.inl z`. -/
theorem exists_branch_walk_length_le_half {k : ℕ} (hk : 1 ≤ k)
    (x : V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) :
    ∃ z : V, ∃ w : (G.uniformSubdivision k).Walk x (Sum.inl z), 2 * w.length ≤ k := by
  rcases x with v | ⟨e, i⟩
  · exact ⟨v, .nil, by simp⟩
  · obtain ⟨z, _, w, hw⟩ := exists_endpoint_edist_le_half_inr G hk e i
    exact ⟨z, w, hw⟩

end SubdivisionMetric

/-! ### 3. Dvorak's Balanced-Separation Bound for Subdivided Expanders -/

section DvorakSeparator

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_incidentEdges_le_three_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (U : Finset V) :
    #(Finset.univ.filter fun e : G.edgeFinset ↦
        subdivideSrc G e ∈ U ∨ subdivideDst G e ∈ U) ≤ 3 * #U := by
  let EU := Finset.univ.filter fun e : G.edgeFinset ↦
    subdivideSrc G e ∈ U ∨ subdivideDst G e ∈ U
  let pick : {e : G.edgeFinset // e ∈ EU} →
      Σ u : {v : V // v ∈ U}, {w : V // G.Adj u.val w} := fun ⟨e, he⟩ ↦
    if hs : subdivideSrc G e ∈ U then
      ⟨⟨subdivideSrc G e, hs⟩, ⟨subdivideDst G e, subdivideSrc_adj_subdivideDst G e⟩⟩
    else
      have hd : subdivideDst G e ∈ U := ((Finset.mem_filter.mp he).2).resolve_left hs
      ⟨⟨subdivideDst G e, hd⟩, ⟨subdivideSrc G e, (subdivideSrc_adj_subdivideDst G e).symm⟩⟩
  have hinj : Function.Injective pick := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hpeq
    let pairSym : (Σ u : {v : V // v ∈ U}, {w : V // G.Adj u.val w}) → Sym2 V :=
      fun p ↦ s(p.1.val, p.2.val)
    have hmk : ∀ e (he : e ∈ EU), pairSym (pick ⟨e, he⟩) = e.val := fun e he ↦ by
      dsimp only [pick]
      by_cases hs : subdivideSrc G e ∈ U
      · rw [dite_eq_left hs]
        exact s_subdivideSrc_subdivideDst G e
      · rw [dite_eq_right hs]
        dsimp only [pairSym]
        rw [Sym2.eq_swap]
        exact s_subdivideSrc_subdivideDst G e
    have hs_eq : pairSym (pick ⟨e₁, he₁⟩) = pairSym (pick ⟨e₂, he₂⟩) := congrArg pairSym hpeq
    exact Subtype.ext (Subtype.ext ((hmk e₁ he₁).symm.trans (hs_eq.trans (hmk e₂ he₂))))
  have hcard : Fintype.card {e : G.edgeFinset // e ∈ EU} ≤
      Fintype.card (Σ u : {v : V // v ∈ U}, {w : V // G.Adj u.val w}) :=
    Fintype.card_le_of_injective pick hinj
  rw [Fintype.card_coe, Fintype.card_sigma] at hcard
  have hdeg : (∑ u : {v : V // v ∈ U}, Fintype.card {w : V // G.Adj u.val w}) = 3 * #U := by
    have hterm : ∀ u : {v : V // v ∈ U}, Fintype.card {w : V // G.Adj u.val w} = 3 := fun u ↦ by
      have h1 := (G.card_neighborSet_eq_degree (v := u.val)).trans (hreg u.val)
      have heqv : {w : V // G.Adj u.val w} ≃ G.neighborSet u.val :=
        Equiv.subtypeEquivRight fun w ↦ (G.mem_neighborSet (v := u.val) (w := w)).symm
      exact (Fintype.card_congr heqv).trans h1
    simp [hterm, mul_comm]
  rw [hdeg] at hcard
  exact hcard

omit [DecidableEq V] in
private lemma card_hitEdges_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {len : G.edgeFinset → ℕ}
    (ES2 : Finset G.edgeFinset) (S2 : Finset (Σ e : G.edgeFinset, Fin (len e - 1)))
    (hsub : ∀ e ∈ ES2, ∃ i : Fin (len e - 1), ⟨e, i⟩ ∈ S2) :
    #ES2 ≤ #S2 := by
  let f : {e : G.edgeFinset // e ∈ ES2} →
      {p : Σ e : G.edgeFinset, Fin (len e - 1) // p ∈ S2} :=
    fun ⟨e, he⟩ ↦ ⟨⟨e, Classical.choose (hsub e he)⟩, Classical.choose_spec (hsub e he)⟩
  have hinj : Function.Injective f := by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ hfeq
    exact Subtype.ext (congrArg (fun x ↦ x.val.1) hfeq)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

omit [DecidableEq V] in
private lemma card_sep_split_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {len : G.edgeFinset → ℕ}
    (SG : Finset V) (S2 : Finset (Σ e : G.edgeFinset, Fin (len e - 1)))
    (S : Finset (V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)))
    (h1 : ∀ v : V, v ∈ SG ↔ Sum.inl v ∈ S)
    (h2 : ∀ p : Σ e : G.edgeFinset, Fin (len e - 1), p ∈ S2 ↔ Sum.inr p ∈ S) :
    #SG + #S2 = #S := by
  classical
  let V' := V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)
  let inlEmb : V ↪ V' := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : (Σ e : G.edgeFinset, Fin (len e - 1)) ↪ V' := ⟨Sum.inr, Sum.inr_injective⟩
  have h1c : #(SG.map inlEmb) = #SG := Finset.card_map _
  have h2c : #(S2.map inrEmb) = #S2 := Finset.card_map _
  have hdisj : Disjoint (SG.map inlEmb) (S2.map inrEmb) := by
    rw [Finset.disjoint_left]
    rintro (v | p) hv hp <;> simp [inlEmb, inrEmb] at hv hp
  have hunion : S = SG.map inlEmb ∪ S2.map inrEmb := by
    ext (v | p)
    · simp [inlEmb, inrEmb, h1]
    · simp [inlEmb, inrEmb, h2]
  rw [hunion, Finset.card_union_of_disjoint hdisj, h1c, h2c]

private lemma card_edgeBoundaryFinset_sep_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {len : G.edgeFinset → ℕ}
    (hlen : ∀ e : G.edgeFinset, 1 ≤ len e)
    {A B : Set (V ⊕ Σ e : G.edgeFinset, Fin (len e - 1))}
    (hsep : (G.subdivideEdgeFinsetGraph len).IsSeparation A B)
    (X SG : Finset V) (S2 : Finset (Σ e : G.edgeFinset, Fin (len e - 1)))
    (hX : ∀ v : V, v ∈ X ↔ Sum.inl v ∈ A \ B)
    (hSG : ∀ v : V, v ∈ SG ↔ Sum.inl v ∈ A ∩ B)
    (hS2 : ∀ p : Σ e : G.edgeFinset, Fin (len e - 1), p ∈ S2 ↔ Sum.inr p ∈ A ∩ B) :
    #(G.edgeBoundaryFinset X) ≤ 3 * #SG + #S2 := by
  classical
  let EU := Finset.univ.filter fun e : G.edgeFinset ↦
    subdivideSrc G e ∈ SG ∨ subdivideDst G e ∈ SG
  let ES2 := Finset.univ.filter fun e : G.edgeFinset ↦
    ∃ i : Fin (len e - 1), Sum.inr ⟨e, i⟩ ∈ A ∩ B
  have hValid := isSimpleSubdivision_subdivideEdgeFinset G hlen
  have hwalk_hit : ∀ e : G.edgeFinset,
      (Sum.inl (subdivideSrc G e) ∈ A ∧ Sum.inl (subdivideDst G e) ∈ B) ∨
        (Sum.inl (subdivideSrc G e) ∈ B ∧ Sum.inl (subdivideDst G e) ∈ A) →
      Sum.inl (subdivideSrc G e) ∉ A ∩ B → Sum.inl (subdivideDst G e) ∉ A ∩ B →
      e ∈ ES2 := fun e hAB hsNot hdNot ↦ by
    have hex : ∃ z ∈ (chainWalk hValid e).support, z ∈ A ∩ B := by
      rcases hAB with ⟨hsA, hdB⟩ | ⟨hsB, hdA⟩
      · exact hsep.exists_mem_inter_of_walk hsA hdB (chainWalk hValid e)
      · obtain ⟨z, hzSup, hzBA⟩ :=
          hsep.symm.exists_mem_inter_of_walk hsB hdA (chainWalk hValid e)
        exact ⟨z, hzSup, Set.inter_comm B A ▸ hzBA⟩
    obtain ⟨z, hzSup, hzS⟩ := hex
    obtain ⟨t, ht_get, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzSup
    rw [chainWalk_length] at ht_le
    by_cases ht0 : t = 0
    · subst ht0; rw [Walk.getVert_zero] at ht_get; exact absurd (ht_get ▸ hzS) hsNot
    · by_cases htl : t = len e
      · subst htl
        have hend : (chainWalk hValid e).getVert (len e) = Sum.inl (subdivideDst G e) := by
          rw [← chainWalk_length hValid e]; exact (chainWalk hValid e).getVert_length
        rw [hend] at ht_get
        exact absurd (ht_get ▸ hzS) hdNot
      · have hg := chainWalk_getVert_of_pos_of_lt hValid e (by omega : 0 < t) (by omega : t < len e)
        rw [ht_get] at hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t - 1, by omega⟩, hg.symm ▸ hzS⟩
  have hsub : G.edgeBoundaryFinset X ⊆ (EU ∪ ES2).image Subtype.val := by
    intro f hf
    have hf_edge : f ∈ G.edgeFinset := (Finset.mem_filter.mp hf).1
    let e : G.edgeFinset := ⟨f, hf_edge⟩
    have hf_cross : s(subdivideSrc G e, subdivideDst G e) ∈ G.edgeBoundaryFinset X := by
      simpa [e, s_subdivideSrc_subdivideDst] using hf
    obtain ⟨_, hcross⟩ := sym2_mem_edgeBoundaryFinset_iff.mp hf_cross
    have he_mem : e ∈ EU ∪ ES2 := by
      rw [Finset.mem_union]
      rcases hcross with ⟨hsrcX, hdstNX⟩ | ⟨hdstX, hsrcNX⟩
      · have hsrcAB : Sum.inl (subdivideSrc G e) ∈ A \ B := (hX _).mp hsrcX
        by_cases hdstS : Sum.inl (subdivideDst G e) ∈ A ∩ B
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ((hSG _).mpr hdstS)⟩)
        · have hdstU : (Sum.inl (subdivideDst G e) :
              V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) ∈ A ∪ B := hsep.1.symm ▸ Set.mem_univ _
          have hdstBA : (Sum.inl (subdivideDst G e) :
              V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) ∈ B \ A := by
            rcases hdstU with hA | hB
            · exact absurd ((hX _).mpr ⟨hA, fun hB ↦ hdstS ⟨hA, hB⟩⟩) hdstNX
            · exact ⟨hB, fun hA ↦ hdstS ⟨hA, hB⟩⟩
          exact Or.inr (hwalk_hit e (Or.inl ⟨hsrcAB.1, hdstBA.1⟩) (fun h ↦ hsrcAB.2 h.2) hdstS)
      · have hdstAB : Sum.inl (subdivideDst G e) ∈ A \ B := (hX _).mp hdstX
        by_cases hsrcS : Sum.inl (subdivideSrc G e) ∈ A ∩ B
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ((hSG _).mpr hsrcS)⟩)
        · have hsrcU : (Sum.inl (subdivideSrc G e) :
              V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) ∈ A ∪ B := hsep.1.symm ▸ Set.mem_univ _
          have hsrcBA : (Sum.inl (subdivideSrc G e) :
              V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) ∈ B \ A := by
            rcases hsrcU with hA | hB
            · exact absurd ((hX _).mpr ⟨hA, fun hB ↦ hsrcS ⟨hA, hB⟩⟩) hsrcNX
            · exact ⟨hB, fun hA ↦ hsrcS ⟨hA, hB⟩⟩
          exact Or.inr (hwalk_hit e (Or.inr ⟨hsrcBA.1, hdstAB.1⟩) hsrcS (fun h ↦ hdstAB.2 h.2))
    exact Finset.mem_image.mpr ⟨e, he_mem, rfl⟩
  have hES2 : #ES2 ≤ #S2 := card_hitEdges_le ES2 S2 fun e he ↦ by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp he).2
    exact ⟨i, (hS2 _).mpr hi⟩
  calc
    #(G.edgeBoundaryFinset X) ≤ #((EU ∪ ES2).image Subtype.val) := Finset.card_le_card hsub
    _ ≤ #(EU ∪ ES2) := Finset.card_image_le
    _ ≤ #EU + #ES2 := Finset.card_union_le _ _
    _ ≤ 3 * #SG + #S2 := Nat.add_le_add (card_incidentEdges_le_three_mul hreg SG) hES2

private lemma balancedSeparation_subdivision_large_side {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : ℝ} (hα : 0 < α) (hreg : G.IsRegularOfDegree 3) (hexp : G.IsEdgeExpander α)
    (len : G.edgeFinset → ℕ) (m : ℕ)
    (hlen_pos : ∀ e : G.edgeFinset, 1 ≤ len e)
    (hlen_le : ∀ e : G.edgeFinset, len e ≤ m + 1)
    {A B : Set (V ⊕ Σ e : G.edgeFinset, Fin (len e - 1))}
    (hsep : (G.subdivideEdgeFinsetGraph len).IsBalancedSeparation (2 / 3) A B)
    (AG : Finset V) (hAG : ∀ v : V, v ∈ AG ↔ Sum.inl v ∈ A \ B)
    (hbig : Fintype.card V < 2 * #AG) :
    (Fintype.card (V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) : ℝ) /
        (3 * (1 + 3 * (m : ℝ) / 2) * (6 / α + 2)) ≤
      ((A ∩ B).ncard : ℝ) := by
  classical
  let V' := V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)
  let SG : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∈ A ∩ B
  let S2 : Finset (Σ e : G.edgeFinset, Fin (len e - 1)) :=
    Finset.univ.filter fun p ↦ Sum.inr p ∈ A ∩ B
  let S : Finset V' := Finset.univ.filter fun x ↦ x ∈ A ∩ B
  let U : Finset V := AGᶜ
  have hU_bound : α * (#U : ℝ) ≤ 3 * (#SG : ℝ) + (#S2 : ℝ) := by
    by_cases hU0 : #U = 0
    · rw [hU0, Nat.cast_zero, mul_zero]; positivity
    · have hU_pos : 0 < #U := Nat.pos_of_ne_zero hU0
      have h2U : 2 * #U ≤ Fintype.card V := by
        have hcomp : #AG + #U = Fintype.card V := Finset.card_add_card_compl AG
        omega
      have hexpU := (isEdgeExpander_iff.mp hexp) U hU_pos h2U
      have hcompl_eq : #(G.edgeBoundaryFinset U) = #(G.edgeBoundaryFinset AG) := by
        rw [show U = AGᶜ from rfl, edgeBoundaryFinset_compl]
      have hbd := card_edgeBoundaryFinset_sep_le hreg hlen_pos hsep.2.1 AG SG S2 hAG
        (fun _ ↦ by simp [SG]) (fun _ ↦ by simp [S2])
      have hbdR : (#(G.edgeBoundaryFinset U) : ℝ) ≤ 3 * (#SG : ℝ) + (#S2 : ℝ) := by
        rw [hcompl_eq]
        exact_mod_cast hbd
      exact hexpU.trans hbdR
  let Bset : Finset V' := Finset.univ.filter fun x ↦ x ∈ B
  let EU : Finset G.edgeFinset := Finset.univ.filter fun e ↦
    subdivideSrc G e ∈ U ∨ subdivideDst G e ∈ U
  let ES2 : Finset G.edgeFinset := Finset.univ.filter fun e ↦
    ∃ i : Fin (len e - 1), Sum.inr ⟨e, i⟩ ∈ A ∩ B
  let T : Finset V' := U.image Sum.inl ∪
    ((EU ∪ ES2).biUnion fun e ↦ Finset.univ.image fun i : Fin (len e - 1) ↦ (Sum.inr ⟨e, i⟩ : V'))
  have hValid := isSimpleSubdivision_subdivideEdgeFinset G hlen_pos
  have hBsub : Bset ⊆ T := by
    intro x hx
    have hxB : x ∈ B := (Finset.mem_filter.mp hx).2
    rcases x with v | ⟨e, i⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
      rw [Finset.mem_compl]
      intro hAGv
      exact ((hAG v).mp hAGv).2 hxB
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨e, Finset.mem_union.mpr ?_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      by_cases heU : e ∈ EU
      · exact Or.inl heU
      · right
        have hsrc_notU : subdivideSrc G e ∉ U := fun hsU ↦
          heU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hsU⟩)
        have hsrc_AG : subdivideSrc G e ∈ AG := by simpa [U] using hsrc_notU
        have hsrcAB : Sum.inl (subdivideSrc G e) ∈ A \ B := (hAG _).mp hsrc_AG
        have hi_lt : i.val + 1 < len e := by have := i.isLt; omega
        let cw := chainWalkSubdiv G hValid e
        have hcw_len : cw.length = len e := chainWalkSubdiv_length G hValid e
        have hcw_vert : cw.getVert (i.val + 1) = Sum.inr ⟨e, i⟩ :=
          chainWalkSubdiv_getVert G hValid e (Nat.succ_pos _) hi_lt
        let sw := splitWalkAt cw (i.val + 1) (by rw [hcw_len]; omega)
        let q₁ := sw.1
        have hq₁_len : q₁.length = i.val + 1 := sw.2.2.1
        obtain ⟨z, hzSup, hzS⟩ :=
          hsep.2.1.exists_mem_inter_of_walk hsrcAB.1 (hcw_vert.symm ▸ hxB) q₁
        obtain ⟨t, ht_get, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzSup
        rw [hq₁_len] at ht_le
        have hget_cw : cw.getVert t = z := by
          rw [← ht_get]
          exact (splitWalkAt_getVert cw (i.val + 1) (by rw [hcw_len]; omega) t ht_le).symm
        by_cases ht0 : t = 0
        · subst ht0; rw [Walk.getVert_zero] at hget_cw
          exact absurd (hget_cw ▸ hzS.2) hsrcAB.2
        · have hg := chainWalkSubdiv_getVert G hValid e (Nat.pos_of_ne_zero ht0)
            (lt_of_le_of_lt ht_le hi_lt)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t - 1, by omega⟩,
            (hget_cw.symm.trans hg).symm ▸ hzS⟩
  have hT_card : #T ≤ #U + m * (#EU + #ES2) := by
    have hbi_le : #((EU ∪ ES2).biUnion fun e ↦
        Finset.univ.image fun i : Fin (len e - 1) ↦ (Sum.inr ⟨e, i⟩ : V')) ≤
        m * #(EU ∪ ES2) := by
      calc
        #((EU ∪ ES2).biUnion fun e ↦
            Finset.univ.image fun i : Fin (len e - 1) ↦ (Sum.inr ⟨e, i⟩ : V'))
          ≤ ∑ e ∈ EU ∪ ES2,
              #(Finset.univ.image fun i : Fin (len e - 1) ↦ (Sum.inr ⟨e, i⟩ : V')) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ EU ∪ ES2, m := Finset.sum_le_sum fun e _ ↦ by
            refine Finset.card_image_le.trans ?_
            have := hlen_le e
            simp only [Finset.card_univ, Fintype.card_fin]
            omega
        _ = m * #(EU ∪ ES2) := by simp [mul_comm]
    calc
      #T ≤ #(U.image Sum.inl) + #((EU ∪ ES2).biUnion fun e ↦
            Finset.univ.image fun i : Fin (len e - 1) ↦ (Sum.inr ⟨e, i⟩ : V')) :=
          Finset.card_union_le _ _
      _ ≤ #U + m * #(EU ∪ ES2) := Nat.add_le_add Finset.card_image_le hbi_le
      _ ≤ #U + m * (#EU + #ES2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left m (Finset.card_union_le _ _)) #U
  have hBset_le : (#Bset : ℝ) ≤ (1 + 3 * (m : ℝ)) * (#U : ℝ) + (m : ℝ) * (#S2 : ℝ) := by
    have h1 : #Bset ≤ #T := Finset.card_le_card hBsub
    have h2 : #EU ≤ 3 * #U := card_incidentEdges_le_three_mul hreg U
    have h3 : #ES2 ≤ #S2 := card_hitEdges_le ES2 S2 fun e he ↦ by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp he).2
      exact ⟨i, by simpa [S2] using hi⟩
    have hnat : #Bset ≤ (1 + 3 * m) * #U + m * #S2 := by
      calc
        #Bset ≤ #T := h1
        _ ≤ #U + m * (#EU + #ES2) := hT_card
        _ ≤ #U + m * (3 * #U + #S2) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left m (Nat.add_le_add h2 h3)) #U
        _ = (1 + 3 * m) * #U + m * #S2 := by ring
    exact_mod_cast hnat
  have hBset_ge : (Fintype.card V' : ℝ) ≤ 3 * (#Bset : ℝ) := by
    let A0 : Finset V' := Finset.univ.filter fun x ↦ x ∈ A \ B
    have hA0_coe : (A0 : Set V') = A \ B := by ext x; simp [A0]
    have hA0_ncard : #A0 = (A \ B).ncard := by rw [← hA0_coe, Set.ncard_coe_finset]
    have hbal := (isBalancedSeparation_iff_fintype.mp hsep).2.1
    rw [← hA0_ncard] at hbal
    have hdisj : Disjoint A0 Bset := by
      rw [Finset.disjoint_left]
      intro x hA0 hB0
      exact (Finset.mem_filter.mp hA0).2.2 (Finset.mem_filter.mp hB0).2
    have hunion : A0 ∪ Bset = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A0,
        Bset]
      have hx : x ∈ A ∪ B := hsep.2.1.1.symm ▸ Set.mem_univ x
      rcases hx with hxA | hxB
      · by_cases hxb : x ∈ B
        · exact Or.inr hxb
        · exact Or.inl ⟨hxA, hxb⟩
      · exact Or.inr hxB
    have hcard_sum : #A0 + #Bset = Fintype.card V' := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsumR : (#A0 : ℝ) + (#Bset : ℝ) = (Fintype.card V' : ℝ) := by exact_mod_cast hcard_sum
    linarith
  have hS_coe : (S : Set V') = A ∩ B := by ext x; simp [S]
  have hS_ncard : #S = (A ∩ B).ncard := by rw [← hS_coe, Set.ncard_coe_finset]
  have hsplit : #SG + #S2 = #S :=
    card_sep_split_eq SG S2 S (fun _ ↦ by simp [SG, S]) (fun _ ↦ by simp [S2, S])
  have hsplitR : (#SG : ℝ) + (#S2 : ℝ) = (#S : ℝ) := by exact_mod_cast hsplit
  have hSG_ge0 : (0 : ℝ) ≤ (#SG : ℝ) := Nat.cast_nonneg _
  have hS2_le : (#S2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast (by omega : #S2 ≤ #S)
  have hS_ge0 : (0 : ℝ) ≤ (#S : ℝ) := Nat.cast_nonneg _
  have hm_ge0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hU_div : (#U : ℝ) ≤ (3 * (#SG : ℝ) + (#S2 : ℝ)) / α := (le_div_iff₀ hα).mpr (by linarith)
  have hU_S : (#U : ℝ) ≤ 3 * (#S : ℝ) / α := by
    refine hU_div.trans ?_
    have hnum : 3 * (#SG : ℝ) + (#S2 : ℝ) ≤ 3 * (#S : ℝ) := by linarith
    exact div_le_div_of_nonneg_right hnum hα.le
  have hBset_S : (#Bset : ℝ) ≤ (1 + 3 * (m : ℝ) / 2) * (6 / α + 2) * (#S : ℝ) := by
    have h1 : (#Bset : ℝ) ≤ (1 + 3 * (m : ℝ)) * (3 * (#S : ℝ) / α) + (m : ℝ) * (#S : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hU_S (by positivity : 0 ≤ 1 + 3 * (m : ℝ))
      have hmS : (m : ℝ) * (#S2 : ℝ) ≤ (m : ℝ) * (#S : ℝ) := mul_le_mul_of_nonneg_left hS2_le hm_ge0
      linarith
    have hdiff : 0 ≤ (3 / α + 2 + 2 * (m : ℝ)) * (#S : ℝ) := by positivity
    have hid : (1 + 3 * (m : ℝ) / 2) * (6 / α + 2) * (#S : ℝ) -
        ((1 + 3 * (m : ℝ)) * (3 * (#S : ℝ) / α) + (m : ℝ) * (#S : ℝ)) =
        (3 / α + 2 + 2 * (m : ℝ)) * (#S : ℝ) := by ring
    linarith
  have hden_pos : 0 < 3 * (1 + 3 * (m : ℝ) / 2) * (6 / α + 2) := by positivity
  rw [div_le_iff₀ hden_pos, ← hS_ncard]
  calc
    (Fintype.card V' : ℝ) ≤ 3 * (#Bset : ℝ) := hBset_ge
    _ ≤ 3 * ((1 + 3 * (m : ℝ) / 2) * (6 / α + 2) * (#S : ℝ)) := by linarith [hBset_S]
    _ = (#S : ℝ) * (3 * (1 + 3 * (m : ℝ) / 2) * (6 / α + 2)) := by ring

/-- **Dvorak's Separator Lemma for Subdivided Cubic Expanders (2016)**: if `G` is a cubic
`α`-edge-expander (`α > 0`) and `G'` is obtained from `G` by subdividing each edge at most `m`
times (`1 ≤ len e ≤ m + 1`), then every `(2 / 3)`-balanced separation `(A, B)` of `G'` has
order `|A ∩ B|` at least `|V(G')| / (3 * (1 + 3m / 2) * (6 / α + 2))`. -/
theorem IsEdgeExpander.balancedSeparation_subdivision_le
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hreg : G.IsRegularOfDegree 3) (hexp : G.IsEdgeExpander α)
    (len : G.edgeFinset → ℕ) (m : ℕ)
    (hlen_pos : ∀ e : G.edgeFinset, 1 ≤ len e)
    (hlen_le : ∀ e : G.edgeFinset, len e ≤ m + 1)
    {A B : Set (V ⊕ Σ e : G.edgeFinset, Fin (len e - 1))}
    (hsep : (G.subdivideEdgeFinsetGraph len).IsBalancedSeparation (2 / 3) A B) :
    (Fintype.card (V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)) : ℝ) /
        (3 * (1 + 3 * (m : ℝ) / 2) * (6 / α + 2)) ≤
      ((A ∩ B).ncard : ℝ) := by
  classical
  let V' := V ⊕ Σ e : G.edgeFinset, Fin (len e - 1)
  let AG : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∈ A \ B
  let BG : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∈ B \ A
  by_cases hA_big : Fintype.card V < 2 * #AG
  · exact balancedSeparation_subdivision_large_side hα hreg hexp len m hlen_pos hlen_le hsep AG
      (fun _ ↦ by simp [AG]) hA_big
  · by_cases hB_big : Fintype.card V < 2 * #BG
    · simpa [Set.inter_comm] using
        balancedSeparation_subdivision_large_side hα hreg hexp len m hlen_pos hlen_le hsep.symm BG
          (fun _ ↦ by simp [BG]) hB_big
    · push Not at hA_big hB_big
      let SG : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∈ A ∩ B
      let S2 : Finset (Σ e : G.edgeFinset, Fin (len e - 1)) :=
        Finset.univ.filter fun p ↦ Sum.inr p ∈ A ∩ B
      let S : Finset V' := Finset.univ.filter fun x ↦ x ∈ A ∩ B
      have hS_coe : (S : Set V') = A ∩ B := by ext x; simp [S]
      have hS_ncard : #S = (A ∩ B).ncard := by rw [← hS_coe, Set.ncard_coe_finset]
      have hsplit : #SG + #S2 = #S :=
        card_sep_split_eq SG S2 S (fun _ ↦ by simp [SG, S]) (fun _ ↦ by simp [S2, S])
      have hsplitR : (#SG : ℝ) + (#S2 : ℝ) = (#S : ℝ) := by exact_mod_cast hsplit
      have hSG_ge0 : (0 : ℝ) ≤ (#SG : ℝ) := Nat.cast_nonneg _
      have hAG_bound : α * (#AG : ℝ) ≤ 3 * (#SG : ℝ) + (#S2 : ℝ) := by
        by_cases h0 : #AG = 0
        · rw [h0, Nat.cast_zero, mul_zero]; positivity
        · have hexpA := (isEdgeExpander_iff.mp hexp) AG (Nat.pos_of_ne_zero h0) hA_big
          have hbd := card_edgeBoundaryFinset_sep_le hreg hlen_pos hsep.2.1 AG SG S2
            (fun _ ↦ by simp [AG]) (fun _ ↦ by simp [SG]) (fun _ ↦ by simp [S2])
          exact hexpA.trans (by exact_mod_cast hbd)
      have hBG_bound : α * (#BG : ℝ) ≤ 3 * (#SG : ℝ) + (#S2 : ℝ) := by
        by_cases h0 : #BG = 0
        · rw [h0, Nat.cast_zero, mul_zero]; positivity
        · have hexpB := (isEdgeExpander_iff.mp hexp) BG (Nat.pos_of_ne_zero h0) hB_big
          have hbd := card_edgeBoundaryFinset_sep_le hreg hlen_pos hsep.2.1.symm BG SG S2
            (fun _ ↦ by simp [BG]) (fun _ ↦ by simp [SG, Set.inter_comm])
            (fun _ ↦ by simp [S2, Set.inter_comm])
          exact hexpB.trans (by exact_mod_cast hbd)
      have hdisjAB : Disjoint AG BG := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
      have hdisjABS : Disjoint (AG ∪ BG) SG := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have hS := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with ha | hb
        · exact (Finset.mem_filter.mp ha).2.2 hS.2
        · exact (Finset.mem_filter.mp hb).2.2 hS.1
      have hunionV : (AG ∪ BG) ∪ SG = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, AG,
          BG, SG]
        have hv : (Sum.inl v : V') ∈ A ∪ B := hsep.2.1.1.symm ▸ Set.mem_univ _
        rcases hv with hA | hB
        · by_cases hB' : Sum.inl v ∈ B
          · exact Or.inr ⟨hA, hB'⟩
          · exact Or.inl (Or.inl ⟨hA, hB'⟩)
        · by_cases hA' : Sum.inl v ∈ A
          · exact Or.inr ⟨hA', hB⟩
          · exact Or.inl (Or.inr ⟨hB, hA'⟩)
      have hV_sum : #AG + #BG + #SG = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisjABS,
          hunionV, Finset.card_univ]
      have hSG_le : (#SG : ℝ) ≤ (#S : ℝ) := by exact_mod_cast (by omega : #SG ≤ #S)
      have hAG_le : (#AG : ℝ) ≤ (3 / α) * (#S : ℝ) := by
        have hnum : (#AG : ℝ) * α ≤ 3 * (#S : ℝ) := by linarith [mul_comm α (#AG : ℝ)]
        rw [← mul_div_right_comm, le_div_iff₀ hα]
        exact hnum
      have hBG_le : (#BG : ℝ) ≤ (3 / α) * (#S : ℝ) := by
        have hnum : (#BG : ℝ) * α ≤ 3 * (#S : ℝ) := by linarith [mul_comm α (#BG : ℝ)]
        rw [← mul_div_right_comm, le_div_iff₀ hα]
        exact hnum
      have hV_le : (Fintype.card V : ℝ) ≤ (6 / α + 1) * (#S : ℝ) := by
        have hsumR : (#AG : ℝ) + (#BG : ℝ) + (#SG : ℝ) = (Fintype.card V : ℝ) := by
          exact_mod_cast hV_sum
        have h6 : (3 / α) * (#S : ℝ) + (3 / α) * (#S : ℝ) + (#S : ℝ) = (6 / α + 1) * (#S : ℝ) := by
          ring
        linarith
      have hV'_le : (Fintype.card V' : ℝ) ≤ (1 + 3 * (m : ℝ) / 2) * (Fintype.card V : ℝ) := by
        have hcardV' : Fintype.card V' ≤ Fintype.card V + #G.edgeFinset * m := by
          rw [card_subdivideEdgeFinsetGraph]
          refine Nat.add_le_add_left ?_ _
          calc
            ∑ e : G.edgeFinset, (len e - 1) ≤ ∑ _e : G.edgeFinset, m :=
              Finset.sum_le_sum fun e _ ↦ by have := hlen_le e; omega
            _ = #G.edgeFinset * m := by simp
        have hhand := two_mul_card_edgeFinset_of_isRegularOfDegree G hreg
        have hhandR : 2 * (#G.edgeFinset : ℝ) = 3 * (Fintype.card V : ℝ) := by exact_mod_cast hhand
        have hcardR :
            (Fintype.card V' : ℝ) ≤ (Fintype.card V : ℝ) + (#G.edgeFinset : ℝ) * (m : ℝ) := by
          exact_mod_cast hcardV'
        nlinarith
      have hS_ge0 : (0 : ℝ) ≤ (#S : ℝ) := Nat.cast_nonneg _
      have hm_ge0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hden_pos : 0 < 3 * (1 + 3 * (m : ℝ) / 2) * (6 / α + 2) := by positivity
      rw [div_le_iff₀ hden_pos, ← hS_ncard]
      calc
        (Fintype.card V' : ℝ)
          ≤ (1 + 3 * (m : ℝ) / 2) * (Fintype.card V : ℝ) := hV'_le
        _ ≤ (1 + 3 * (m : ℝ) / 2) * ((6 / α + 1) * (#S : ℝ)) :=
            mul_le_mul_of_nonneg_left hV_le (by positivity)
        _ ≤ 3 * (1 + 3 * (m : ℝ) / 2) * (6 / α + 2) * (#S : ℝ) := by
            have hcmp : 6 / α + 1 ≤ 3 * (6 / α + 2) := by
              have h6pos : 0 ≤ 6 / α := by positivity
              linarith
            nlinarith [show 0 ≤ (1 + 3 * (m : ℝ) / 2) * (#S : ℝ) from by positivity]
        _ = (#S : ℝ) * (3 * (1 + 3 * (m : ℝ) / 2) * (6 / α + 2)) := by ring

/-- Specialization of Dvorak's separator lemma to uniform `k`-subdivisions (`k ≥ 1`) of cubic
`α`-edge-expanders (`α > 0`). -/
theorem IsEdgeExpander.balancedSeparation_uniformSubdivision_le
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hreg : G.IsRegularOfDegree 3) (hexp : G.IsEdgeExpander α)
    {k : ℕ} (hk : 1 ≤ k)
    {A B : Set (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1))}
    (hsep : (G.uniformSubdivision k).IsBalancedSeparation (2 / 3) A B) :
    (Fintype.card (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) : ℝ) /
        (3 * (1 + 3 * ((k - 1 : ℕ) : ℝ) / 2) * (6 / α + 2)) ≤
      ((A ∩ B).ncard : ℝ) :=
  hexp.balancedSeparation_subdivision_le hα hreg (fun _ ↦ k) (k - 1) (fun _ ↦ hk)
    (fun _ ↦ by omega) hsep

end DvorakSeparator

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `K₄`: `(⊤ : SimpleGraph (Fin 4)).uniformSubdivision 2` has `10`
vertices, doubles branch-vertex distances (`edist (inl 0) (inl 1) = 2`), and forces every
`(2 / 3)`-balanced separation to have order at least `10 / (3 * (1 + 3 / 2) * (6 / 2 + 2))`. -/
theorem uniformSubdivision_top_fin_four_witness :
    let G := (⊤ : SimpleGraph (Fin 4))
    Fintype.card (Fin 4 ⊕ Σ _ : G.edgeFinset, Fin (2 - 1)) = 10 ∧
      (G.uniformSubdivision 2).edist (Sum.inl 0) (Sum.inl 1) = 2 ∧
      ∀ {A B : Set (Fin 4 ⊕ Σ _ : G.edgeFinset, Fin (2 - 1))},
        (G.uniformSubdivision 2).IsBalancedSeparation (2 / 3) A B →
        (10 : ℝ) / (3 * (1 + 3 * ((2 - 1 : ℕ) : ℝ) / 2) * (6 / 2 + 2)) ≤
          ((A ∩ B).ncard : ℝ) := by
  intro G
  have hreg : G.IsRegularOfDegree 3 := fun v ↦ by fin_cases v <;> decide
  have hcard2 := card_uniformSubdivision_of_isRegularOfDegree_three G hreg 2
  have hcard : Fintype.card (Fin 4 ⊕ Σ _ : G.edgeFinset, Fin (2 - 1)) = 10 := by
    rw [Fintype.card_fin] at hcard2; omega
  have hed : (G.uniformSubdivision 2).edist (Sum.inl 0) (Sum.inl 1) = 2 := by
    rw [edist_uniformSubdivision_inl_inl G (by decide)]
    have h1 : G.edist 0 1 = 1 := edist_eq_one_iff_adj.mpr (by decide)
    rw [h1]; norm_num
  have hexp : G.IsEdgeExpander 2 := by
    convert isEdgeExpander_top (V := Fin 4) (by decide) using 1
    norm_num
  refine ⟨hcard, hed, fun {A B} hsep ↦ ?_⟩
  have hdv := hexp.balancedSeparation_uniformSubdivision_le (by norm_num) hreg (by decide) hsep
  simpa [hcard] using hdv

/-- Negative sharpness witness on `K₂`: the `2`-subdivision of `⊤ : SimpleGraph (Fin 2)` (a
`3`-vertex path) admits no `(2 / 3)`-balanced separation with empty separator `A ∩ B = ∅`. -/
theorem not_isBalancedSeparation_uniformSubdivision_top_fin_two_empty :
    let G := (⊤ : SimpleGraph (Fin 2))
    ∀ {A B : Set (Fin 2 ⊕ Σ _ : G.edgeFinset, Fin (2 - 1))},
      (G.uniformSubdivision 2).IsBalancedSeparation (2 / 3) A B → A ∩ B ≠ ∅ := by
  classical
  intro G A B hsep hempty
  let e₀ : G.edgeFinset := ⟨s(0, 1), by simp [G]⟩
  let m : Fin 2 ⊕ Σ _ : G.edgeFinset, Fin (2 - 1) := Sum.inr ⟨e₀, ⟨0, by decide⟩⟩
  let u : Fin 2 ⊕ Σ _ : G.edgeFinset, Fin (2 - 1) := Sum.inl (subdivideSrc G e₀)
  let v : Fin 2 ⊕ Σ _ : G.edgeFinset, Fin (2 - 1) := Sum.inl (subdivideDst G e₀)
  have hu_adj : (G.uniformSubdivision 2).Adj u m := by
    rw [uniformSubdivision_def, subdivideEdgeFinsetGraph_def, chainGraph_adj_inl_inr]
    exact Or.inl ⟨rfl, rfl⟩
  have hv_adj : (G.uniformSubdivision 2).Adj m v := by
    rw [uniformSubdivision_def, subdivideEdgeFinsetGraph_def, chainGraph_adj_inr_inl]
    exact Or.inr ⟨rfl, rfl⟩
  have hcard : Fintype.card (Fin 2 ⊕ Σ _ : G.edgeFinset, Fin (2 - 1)) = 3 := by
    have he : #G.edgeFinset = 1 := by
      have hdeg : G.IsRegularOfDegree 1 := fun x ↦ by fin_cases x <;> decide
      have hh := two_mul_card_edgeFinset_of_isRegularOfDegree G hdeg
      rw [Fintype.card_fin] at hh; omega
    rw [card_uniformSubdivision, Fintype.card_fin, he]
  have hne_uv : u ≠ v := fun h ↦ subdivideSrc_ne_subdivideDst G e₀ (Sum.inl.inj h)
  have hne_um : u ≠ m := hu_adj.ne
  have hne_mv : m ≠ v := hv_adj.ne
  have hsep_prop := isBalancedSeparation_iff_fintype.mp hsep
  rw [hcard] at hsep_prop
  have hm_univ : m ∈ A ∪ B := hsep_prop.1.1.symm ▸ Set.mem_univ m
  have hdisj : ∀ x, x ∈ A → x ∈ B → False := fun x hxA hxB ↦ by
    have : x ∈ (∅ : Set _) := hempty ▸ ⟨hxA, hxB⟩
    exact this
  rcases hm_univ with hmA | hmB
  · have hmAB : m ∈ A \ B := ⟨hmA, fun hmB ↦ hdisj m hmA hmB⟩
    have huA : u ∈ A \ B := by
      have huU : u ∈ A ∪ B := hsep_prop.1.1.symm ▸ Set.mem_univ u
      rcases huU with hA | hB
      · exact ⟨hA, fun hB ↦ hdisj u hA hB⟩
      · exact absurd hu_adj.symm (hsep_prop.1.2 hmAB ⟨hB, fun hA ↦ hdisj u hA hB⟩)
    have hvA : v ∈ A \ B := by
      have hvU : v ∈ A ∪ B := hsep_prop.1.1.symm ▸ Set.mem_univ v
      rcases hvU with hA | hB
      · exact ⟨hA, fun hB ↦ hdisj v hA hB⟩
      · exact absurd hv_adj (hsep_prop.1.2 hmAB ⟨hB, fun hA ↦ hdisj v hA hB⟩)
    have hsub : ({u, m, v} : Finset _) ⊆ Finset.univ.filter fun x ↦ x ∈ A \ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmAB⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩
    have h3 : 3 ≤ (A \ B).ncard := by
      have hc : #({u, m, v} : Finset _) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne_mv]
        simp [hne_um, hne_uv]
      have hnc : #(Finset.univ.filter fun x ↦ x ∈ A \ B) = (A \ B).ncard := by
        have hcoe : ((Finset.univ.filter fun x ↦ x ∈ A \ B : Finset _) : Set _) = A \ B := by
          ext x; simp
        exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard hcoe)
      rw [← hnc, ← hc]
      exact Finset.card_le_card hsub
    have h3R : (3 : ℝ) ≤ ((A \ B).ncard : ℝ) := by exact_mod_cast h3
    linarith [hsep_prop.2.1]
  · have hmBA : m ∈ B \ A := ⟨hmB, fun hmA ↦ hdisj m hmA hmB⟩
    have huB : u ∈ B \ A := by
      have huU : u ∈ A ∪ B := hsep_prop.1.1.symm ▸ Set.mem_univ u
      rcases huU with hA | hB
      · exact absurd hu_adj (hsep_prop.1.2 ⟨hA, fun hB ↦ hdisj u hA hB⟩ hmBA)
      · exact ⟨hB, fun hA ↦ hdisj u hA hB⟩
    have hvB : v ∈ B \ A := by
      have hvU : v ∈ A ∪ B := hsep_prop.1.1.symm ▸ Set.mem_univ v
      rcases hvU with hA | hB
      · exact absurd hv_adj.symm (hsep_prop.1.2 ⟨hA, fun hB ↦ hdisj v hA hB⟩ hmBA)
      · exact ⟨hB, fun hA ↦ hdisj v hA hB⟩
    have hsub : ({u, m, v} : Finset _) ⊆ Finset.univ.filter fun x ↦ x ∈ B \ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmBA⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩
    have h3 : 3 ≤ (B \ A).ncard := by
      have hc : #({u, m, v} : Finset _) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne_mv]
        simp [hne_um, hne_uv]
      have hnc : #(Finset.univ.filter fun x ↦ x ∈ B \ A) = (B \ A).ncard := by
        have hcoe : ((Finset.univ.filter fun x ↦ x ∈ B \ A : Finset _) : Set _) = B \ A := by
          ext x; simp
        exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard hcoe)
      rw [← hnc, ← hc]
      exact Finset.card_le_card hsub
    have h3R : (3 : ℝ) ≤ ((B \ A).ncard : ℝ) := by exact_mod_cast h3
    linarith [hsep_prop.2.2]

end Witnesses

end SimpleGraph
