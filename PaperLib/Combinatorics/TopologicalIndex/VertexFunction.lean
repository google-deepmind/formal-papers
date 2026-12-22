/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Vertex-Degree-Function Topological Indices and Degree Counts

Theory (under standard Lean axioms) of vertex degree counts $n_r(G)$ and general
vertex-degree-function topological indices on finite simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableRel G.Adj]`):

1. **Vertex degree counts and bounded-degree handshaking**: `SimpleGraph.degreeCount`
   ($n_r(G) = |\{v \in V : d_v = r\}|$), membership equivalence with `SimpleGraph.degreeSet`,
   isomorphism invariance, connected minimum-degree and edge-count bounds
   (`Connected.one_le_degree_of_nontrivial`, `Connected.card_sub_one_le_card_edgeFinset`), and
   bounded-degree vertex-partition and handshaking identities (`sum_degreeCount_eq_card`,
   `sum_mul_degreeCount_eq_twice_card_edges`, and their `Finset.Icc 1 B` connected forms).
2. **General vertex-degree-function index, sum index, and coindex**:
   `SimpleGraph.vertexDegreeFunctionIndex` ($H_f(G) = \sum_v f(d_v)$),
   `SimpleGraph.vertexDegreeSumIndex` ($TI_f(G) = \sum_{\{u, v\} \in E(G)} (f(d_u) + f(d_v))$),
   and `SimpleGraph.vertexDegreeCoindex`
   ($\overline{TI}_f(G) = \sum_{\{u, v\} \in E(G^c)} (f(d_u) + f(d_v))$), together with dart-fiber
   factorizations (`vertexDegreeSumIndex_eq_sum_degree_mul`,
   `vertexDegreeCoindex_eq_sum_degree_mul`), degree-count grouping
   (`vertexDegreeFunctionIndex_eq_sum_degreeCount`), and the conservation law
   `vertexDegreeSumIndex_add_vertexDegreeCoindex` ($TI_f(G) + \overline{TI}_f(G) = (n - 1) H_f(G)$).
3. **Classical specializations**: `SimpleGraph.genZerothOrderRandicIndex` (${}^0\!R_\alpha$),
   `SimpleGraph.genZerothOrderRandicCoindex` (${}^0\!\overline{R}_\alpha$),
   `SimpleGraph.forgottenCoindex` ($\overline{F}$, Lanzhou index),
   `SimpleGraph.variableSumLodegIndex` ($SLI_a$), `SimpleGraph.variableSumExdegIndex` ($SEI_a$),
   `SimpleGraph.genMulFirstZagrebIndex` ($\Pi_{1, a}$), and
   `SimpleGraph.genMulSecondZagrebIndex` ($\Pi_{2, a}$), with positivity, guarded logarithmic
   bridges, and isomorphism invariance.
4. **Concrete `[Nontrivial]` witnesses**: explicit evaluations on `⊤ : SimpleGraph (Fin 3)`,
   `pathGraph 3`, and `⊥ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.degreeCount`, `SimpleGraph.degreeCount_def`,
  `SimpleGraph.degreeCount_pos_iff_mem_degreeSet`, `SimpleGraph.Iso.degreeCount_eq`,
  `SimpleGraph.Connected.one_le_degree_of_nontrivial`,
  `SimpleGraph.Connected.card_sub_one_le_card_edgeFinset`, `SimpleGraph.sum_degreeCount_eq_card`,
  `SimpleGraph.sum_mul_degreeCount_eq_twice_card_edges`, `SimpleGraph.sum_Icc_degreeCount_eq_card`,
  `SimpleGraph.sum_Icc_mul_degreeCount_eq_twice_card_edges`.
- `SimpleGraph.vertexDegreeFunctionIndex`, `SimpleGraph.vertexDegreeFunctionIndex_def`,
  `SimpleGraph.vertexDegreeFunctionIndex_eq_sum_degreeCount`,
  `SimpleGraph.vertexDegreeFunctionIndex_eq_sum_Icc_degreeCount`,
  `SimpleGraph.vertexDegreeSumIndex`, `SimpleGraph.vertexDegreeSumIndex_eq_sum_degree_mul`,
  `SimpleGraph.vertexDegreeCoindex`, `SimpleGraph.vertexDegreeCoindex_eq_sum_degree_mul`,
  `SimpleGraph.vertexDegreeSumIndex_add_vertexDegreeCoindex`.
- `SimpleGraph.genZerothOrderRandicIndex`, `SimpleGraph.genZerothOrderRandicCoindex`,
  `SimpleGraph.forgottenCoindex`, `SimpleGraph.forgottenCoindex_eq_vertexDegreeCoindex_sq`,
  `SimpleGraph.variableSumLodegIndex`, `SimpleGraph.variableSumExdegIndex`,
  `SimpleGraph.genMulFirstZagrebIndex`, `SimpleGraph.log_genMulFirstZagrebIndex`,
  `SimpleGraph.genMulSecondZagrebIndex`, `SimpleGraph.genMulSecondZagrebIndex_eq_prod_degree_pow`,
  `SimpleGraph.log_genMulSecondZagrebIndex`.
- `SimpleGraph.vertexDegreeSumIndex_add_coindex_top_fin_three`,
  `SimpleGraph.forgottenCoindex_pathGraph_three`,
  `SimpleGraph.genMulSecondZagrebIndex_pathGraph_three`.

## References

* Abeer M. Albalahi, Igor Z. Milovanovic, Zahid Raza, Akbar Ali, Amjad E. Hamza, *On the
  Vertex-Degree-Function Indices of Connected (n,m)-Graphs of Maximum Degree at Most Four*,
  arXiv:2207.00353 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Vertex Degree Counts and Bounded-Degree Handshaking -/

section DegreeCounts

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **degree-$r$ vertex count** $n_r(G) = |\{v \in V : \deg_G(v) = r\}|$. -/
@[expose]
def degreeCount (r : ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ G.degree v = r).card

/-- Definitional unfolding of `SimpleGraph.degreeCount`. -/
theorem degreeCount_def (r : ℕ) :
    G.degreeCount r = (Finset.univ.filter fun v ↦ G.degree v = r).card := rfl

/-- In the edgeless graph `⊥`, all vertices have degree `0`. -/
@[simp, grind =]
theorem degreeCount_bot (r : ℕ) :
    (⊥ : SimpleGraph V).degreeCount r = if r = 0 then Fintype.card V else 0 := by
  rw [degreeCount_def]
  split_ifs with hr
  · subst hr; simp
  · simp [Ne.symm hr]

/-- In the complete graph `⊤`, every vertex has degree `Fintype.card V - 1`. -/
@[simp, grind =]
theorem degreeCount_top [DecidableEq V] (r : ℕ) :
    (⊤ : SimpleGraph V).degreeCount r =
      if r = Fintype.card V - 1 then Fintype.card V else 0 := by
  rw [degreeCount_def]
  split_ifs with hr
  · subst hr; simp
  · simp [Ne.symm hr]

/-- Every vertex degree is at most `G.maxDegree`, so `G.degreeCount r = 0` for `G.maxDegree < r`. -/
theorem degreeCount_eq_zero_of_maxDegree_lt {r : ℕ} (hr : G.maxDegree < r) :
    G.degreeCount r = 0 := by
  rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hdeg
  have hv := G.degree_le_maxDegree v
  omega

/-- Every vertex degree is strictly less than `Fintype.card V`, so `G.degreeCount r = 0` for
`Fintype.card V ≤ r`. -/
theorem degreeCount_eq_zero_of_card_le {r : ℕ} (hr : Fintype.card V ≤ r) :
    G.degreeCount r = 0 := by
  rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hdeg
  have hv := G.degree_lt_card_verts v
  omega

/-- A degree `r` has positive multiplicity `0 < G.degreeCount r` iff `r ∈ G.degreeSet`. -/
theorem degreeCount_pos_iff_mem_degreeSet (r : ℕ) :
    0 < G.degreeCount r ↔ r ∈ G.degreeSet := by
  simp [degreeCount_def, Finset.card_pos, Finset.Nonempty, mem_degreeSet_iff]

/-- A degree `r` has multiplicity `0` iff `r ∉ G.degreeSet`. -/
theorem degreeCount_eq_zero_iff_notMem_degreeSet (r : ℕ) :
    G.degreeCount r = 0 ↔ r ∉ G.degreeSet := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, not_not]
  exact G.degreeCount_pos_iff_mem_degreeSet r

/-- Graph isomorphisms preserve `SimpleGraph.degreeCount`. -/
theorem Iso.degreeCount_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (r : ℕ) :
    G₁.degreeCount r = G₂.degreeCount r := by
  rw [degreeCount_def, degreeCount_def]
  refine Finset.card_bij (fun v _ ↦ e v)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [e.degree_eq]; exact (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hdeg := (Finset.mem_filter.mp hw).2
      exact (e.degree_eq (e.symm w)).symm.trans (by simpa [e.apply_symm_apply] using hdeg)⟩,
      e.apply_symm_apply w⟩)

/-- If every vertex has degree at most `B`, then `G.maxDegree ≤ B`; conversely, `G.maxDegree ≤ B`
bounds every vertex degree. -/
theorem maxDegree_le_iff_forall_degree_le (B : ℕ) :
    G.maxDegree ≤ B ↔ ∀ v : V, G.degree v ≤ B :=
  ⟨fun h v ↦ (G.degree_le_maxDegree v).trans h, G.maxDegree_le_of_forall_degree_le B⟩

/-- Partition of the vertex set by degree: `∑ r ∈ Finset.range (B + 1), G.degreeCount r = |V|`
whenever `G.maxDegree ≤ B`. -/
theorem sum_degreeCount_eq_card {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ r ∈ Finset.range (B + 1), G.degreeCount r = Fintype.card V := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset V), G.degree v ∈ Finset.range (B + 1) := fun v _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((G.degree_le_maxDegree v).trans hB))
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [degreeCount_def]

/-- Handshaking lemma grouped by degree counts:
`∑ r ∈ Finset.range (B + 1), r * G.degreeCount r = 2 * #G.edgeFinset` whenever `G.maxDegree ≤ B`. -/
theorem sum_mul_degreeCount_eq_twice_card_edges {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ r ∈ Finset.range (B + 1), r * G.degreeCount r = 2 * #G.edgeFinset := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset V), G.degree v ∈ Finset.range (B + 1) := fun v _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((G.degree_le_maxDegree v).trans hB))
  rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst :
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = r), G.degree v =
        ∑ _v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = r), r :=
    Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, degreeCount_def]

/-- Positive-degree handshaking lemma grouped by degree counts:
`∑ r ∈ Finset.Icc 1 B, r * G.degreeCount r = 2 * #G.edgeFinset` whenever `G.maxDegree ≤ B`. -/
theorem sum_Icc_mul_degreeCount_eq_twice_card_edges {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ r ∈ Finset.Icc 1 B, r * G.degreeCount r = 2 * #G.edgeFinset := by
  have hrange : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← G.sum_mul_degreeCount_eq_twice_card_edges hB, hrange, Finset.sum_insert (by simp),
    zero_mul, zero_add]

section Connected

variable {G}

/-- Every vertex of a connected finite simple graph on at least two vertices has degree at least
`1`. -/
theorem Connected.one_le_degree_of_nontrivial [Nontrivial V] (hconn : G.Connected) (v : V) :
    1 ≤ G.degree v :=
  (hconn.preconnected.minDegree_pos_of_nontrivial).trans_le (G.minDegree_le_degree v)

/-- A connected finite simple graph on at least two vertices has no degree-`0` vertices. -/
theorem Connected.degreeCount_zero_eq_zero_of_nontrivial [Nontrivial V] (hconn : G.Connected) :
    G.degreeCount 0 = 0 := by
  rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hdeg
  have h1 := hconn.one_le_degree_of_nontrivial v
  omega

/-- Every connected finite simple graph on `n` vertices has at least `n - 1` edges. -/
theorem Connected.card_sub_one_le_card_edgeFinset (hconn : G.Connected) :
    Fintype.card V - 1 ≤ #G.edgeFinset := by
  have h := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at h
  omega

/-- For a connected finite graph on at least two vertices with `G.maxDegree ≤ B`,
`∑ r ∈ Finset.Icc 1 B, G.degreeCount r = |V|`. -/
theorem sum_Icc_degreeCount_eq_card [Nontrivial V] (hconn : G.Connected) {B : ℕ}
    (hB : G.maxDegree ≤ B) :
    ∑ r ∈ Finset.Icc 1 B, G.degreeCount r = Fintype.card V := by
  have hrange : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← G.sum_degreeCount_eq_card hB, hrange, Finset.sum_insert (by simp),
    hconn.degreeCount_zero_eq_zero_of_nontrivial, zero_add]

end Connected

end DegreeCounts

/-! ### 2. Vertex-Degree-Function Index, Sum Index, and Coindex -/

section VertexDegreeFunction

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **vertex-degree-function index** $H_f(G) = \sum_{v \in V} f(\deg_G(v))$. -/
@[expose]
def vertexDegreeFunctionIndex (f : ℕ → ℝ) : ℝ :=
  ∑ v : V, f (G.degree v)

/-- Definitional unfolding of `SimpleGraph.vertexDegreeFunctionIndex`. -/
theorem vertexDegreeFunctionIndex_def (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex f = ∑ v : V, f (G.degree v) := rfl

/-- On an empty vertex type, `G.vertexDegreeFunctionIndex f = 0`. -/
@[simp]
theorem vertexDegreeFunctionIndex_eq_zero_of_isEmpty [IsEmpty V] (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex f = 0 := by
  simp [vertexDegreeFunctionIndex_def]

/-- On the edgeless graph `⊥`, `vertexDegreeFunctionIndex` evaluates to `|V| * f 0`. -/
@[simp, grind =]
theorem vertexDegreeFunctionIndex_bot (f : ℕ → ℝ) :
    (⊥ : SimpleGraph V).vertexDegreeFunctionIndex f = (Fintype.card V : ℝ) * f 0 := by
  simp [vertexDegreeFunctionIndex_def]

/-- Additivity of `SimpleGraph.vertexDegreeFunctionIndex` in the vertex weight `f`. -/
theorem vertexDegreeFunctionIndex_add (f g : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex (fun d ↦ f d + g d) =
      G.vertexDegreeFunctionIndex f + G.vertexDegreeFunctionIndex g := by
  simp [vertexDegreeFunctionIndex_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `SimpleGraph.vertexDegreeFunctionIndex`. -/
theorem vertexDegreeFunctionIndex_smul (c : ℝ) (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex (fun d ↦ c * f d) = c * G.vertexDegreeFunctionIndex f := by
  simp [vertexDegreeFunctionIndex_def, Finset.mul_sum]

/-- Graph isomorphisms preserve `SimpleGraph.vertexDegreeFunctionIndex`. -/
theorem Iso.vertexDegreeFunctionIndex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (f : ℕ → ℝ) :
    G₁.vertexDegreeFunctionIndex f = G₂.vertexDegreeFunctionIndex f := by
  rw [vertexDegreeFunctionIndex_def, vertexDegreeFunctionIndex_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  change f (G₁.degree v) = f (G₂.degree (e v))
  rw [e.degree_eq]

/-- Degree-count grouping of `SimpleGraph.vertexDegreeFunctionIndex`:
`H_f(G) = ∑ r ∈ Finset.range (B + 1), (G.degreeCount r : ℝ) * f r` whenever `G.maxDegree ≤ B`. -/
theorem vertexDegreeFunctionIndex_eq_sum_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B) (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex f =
      ∑ r ∈ Finset.range (B + 1), (G.degreeCount r : ℝ) * f r := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset V), G.degree v ∈ Finset.range (B + 1) := fun v _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((G.degree_le_maxDegree v).trans hB))
  rw [vertexDegreeFunctionIndex_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst :
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = r), f (G.degree v) =
        ∑ _v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = r), f r :=
    Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, degreeCount_def]

/-- Connected positive-degree grouping of `SimpleGraph.vertexDegreeFunctionIndex`:
`H_f(G) = ∑ r ∈ Finset.Icc 1 B, (G.degreeCount r : ℝ) * f r` for connected graphs on at least two
vertices with `G.maxDegree ≤ B`. -/
theorem vertexDegreeFunctionIndex_eq_sum_Icc_degreeCount [Nontrivial V] (hconn : G.Connected)
    {B : ℕ} (hB : G.maxDegree ≤ B) (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex f = ∑ r ∈ Finset.Icc 1 B, (G.degreeCount r : ℝ) * f r := by
  have hrange : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [G.vertexDegreeFunctionIndex_eq_sum_degreeCount hB f, hrange, Finset.sum_insert (by simp),
    hconn.degreeCount_zero_eq_zero_of_nontrivial, Nat.cast_zero, zero_mul, zero_add]

/-- The **vertex-degree sum index** $TI_f(G) = \sum_{\{u, v\} \in E(G)} (f(d_u) + f(d_v))$. -/
@[expose]
def vertexDegreeSumIndex (f : ℕ → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ f (G.degree u) + f (G.degree v), fun _ _ ↦ add_comm _ _⟩ e

/-- Definitional unfolding of `SimpleGraph.vertexDegreeSumIndex`. -/
theorem vertexDegreeSumIndex_def (f : ℕ → ℝ) :
    G.vertexDegreeSumIndex f =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ f (G.degree u) + f (G.degree v), fun _ _ ↦ add_comm _ _⟩ e := rfl

/-- On the edgeless graph `⊥`, `vertexDegreeSumIndex` vanishes. -/
@[simp, grind =]
theorem vertexDegreeSumIndex_bot (f : ℕ → ℝ) :
    (⊥ : SimpleGraph V).vertexDegreeSumIndex f = 0 := by
  rw [vertexDegreeSumIndex_def]
  exact Finset.sum_eq_zero fun e he ↦ by simp [edgeFinset] at he

/-- Graph isomorphisms preserve `SimpleGraph.vertexDegreeSumIndex`. -/
theorem Iso.vertexDegreeSumIndex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (f : ℕ → ℝ) :
    G₁.vertexDegreeSumIndex f = G₂.vertexDegreeSumIndex f := by
  rw [vertexDegreeSumIndex_def, vertexDegreeSumIndex_def]
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ G₂.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G₁.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G₁.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (G₂.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by induction a using Sym2.ind with | _ u v => simp [e.degree_eq])

private lemma dart_edge_fiber_pair [DecidableEq V] {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    {u v : V} (huv : G₀.Adj u v) :
    (Finset.univ.filter fun d : G₀.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · cases h; rfl
    · cases h; exact Sym2.eq_swap

private lemma sum_edgeFinset_add_eq_sum_degree_mul {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    (g : V → ℝ) :
    (∑ e ∈ G₀.edgeFinset, Sym2.lift ⟨fun u v ↦ g u + g v, fun _ _ ↦ add_comm _ _⟩ e) =
      ∑ u : V, (G₀.degree u : ℝ) * g u := by
  classical
  have h1 : ∑ d : G₀.Dart, g d.fst =
      ∑ e ∈ G₀.edgeFinset, Sym2.lift ⟨fun u v ↦ g u + g v, fun _ _ ↦ add_comm _ _⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (t := G₀.edgeFinset) (fun d _ ↦ G₀.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G₀.Adj u v := G₀.mem_edgeFinset.mp he
      have hne : (⟨(u, v), huv⟩ : G₀.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G₀.ne_of_adj huv (congrArg (fun d : G₀.Dart ↦ d.fst) h)
      rw [dart_edge_fiber_pair huv, Finset.sum_pair hne]
      rfl
  have h2 : ∑ d : G₀.Dart, g d.fst = ∑ u : V, (G₀.degree u : ℝ) * g u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G₀.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hconst :
        ∑ d ∈ Finset.univ.filter (fun d : G₀.Dart ↦ d.fst = u), g d.fst =
          ∑ _d ∈ Finset.univ.filter (fun d : G₀.Dart ↦ d.fst = u), g u :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, G₀.dart_fst_fiber_card_eq_degree u, nsmul_eq_mul]
  exact h1.symm.trans h2

/-- Dart-fiber vertex-sum identity:
`G.vertexDegreeSumIndex f = ∑ u : V, (G.degree u : ℝ) * f (G.degree u)`. -/
theorem vertexDegreeSumIndex_eq_sum_degree_mul (f : ℕ → ℝ) :
    G.vertexDegreeSumIndex f = ∑ u : V, (G.degree u : ℝ) * f (G.degree u) :=
  sum_edgeFinset_add_eq_sum_degree_mul (fun u ↦ f (G.degree u))

/-- The **vertex-degree sum coindex** $\overline{TI}_f(G) = \sum_{\{u, v\} \in E(G^c)} (f(d_u) +
f(d_v))$, summing over non-adjacent pairs of distinct vertices using `G`-degrees. -/
@[expose]
noncomputable def vertexDegreeCoindex (f : ℕ → ℝ) : ℝ :=
  let _ := Classical.decEq V
  ∑ e ∈ Gᶜ.edgeFinset,
    Sym2.lift ⟨fun u v ↦ f (G.degree u) + f (G.degree v), fun _ _ ↦ add_comm _ _⟩ e

/-- Definitional unfolding of `SimpleGraph.vertexDegreeCoindex` given `[DecidableEq V]`. -/
theorem vertexDegreeCoindex_eq_sum_edgeFinset_compl [DecidableEq V] (f : ℕ → ℝ) :
    G.vertexDegreeCoindex f =
      ∑ e ∈ Gᶜ.edgeFinset,
        Sym2.lift ⟨fun u v ↦ f (G.degree u) + f (G.degree v), fun _ _ ↦ add_comm _ _⟩ e := by
  rw [vertexDegreeCoindex]
  exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl

/-- On the complete graph `⊤`, `vertexDegreeCoindex` vanishes. -/
@[simp, grind =]
theorem vertexDegreeCoindex_top [DecidableEq V] (f : ℕ → ℝ) :
    (⊤ : SimpleGraph V).vertexDegreeCoindex f = 0 := by
  rw [vertexDegreeCoindex_eq_sum_edgeFinset_compl,
    show (⊤ : SimpleGraph V)ᶜ.edgeFinset = ∅ by
      ext e; induction e using Sym2.ind with | _ u v => simp,
    Finset.sum_empty]

/-- Dart-fiber vertex-sum formula for the coindex: `G.vertexDegreeCoindex f` equals
`∑ u : V, ((Fintype.card V : ℝ) - 1 - (G.degree u : ℝ)) * f (G.degree u)`. -/
theorem vertexDegreeCoindex_eq_sum_degree_mul (f : ℕ → ℝ) :
    G.vertexDegreeCoindex f =
      ∑ u : V, ((Fintype.card V : ℝ) - 1 - (G.degree u : ℝ)) * f (G.degree u) := by
  classical
  rw [G.vertexDegreeCoindex_eq_sum_edgeFinset_compl,
    sum_edgeFinset_add_eq_sum_degree_mul (G₀ := Gᶜ) (fun u ↦ f (G.degree u))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hle : G.degree u ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  rw [G.degree_compl, Nat.cast_sub hle, Nat.cast_sub hpos, Nat.cast_one]

/-- Graph isomorphisms preserve `SimpleGraph.vertexDegreeCoindex`. -/
theorem Iso.vertexDegreeCoindex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (f : ℕ → ℝ) :
    G₁.vertexDegreeCoindex f = G₂.vertexDegreeCoindex f := by
  rw [G₁.vertexDegreeCoindex_eq_sum_degree_mul, G₂.vertexDegreeCoindex_eq_sum_degree_mul]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  change ((Fintype.card V : ℝ) - 1 - (G₁.degree v : ℝ)) * f (G₁.degree v) =
    ((Fintype.card W : ℝ) - 1 - (G₂.degree (e v) : ℝ)) * f (G₂.degree (e v))
  rw [e.degree_eq, Fintype.card_congr e.toEquiv]

/-- **Complement conservation identity**: for any finite simple graph `G` and vertex function
`f : ℕ → ℝ`, `TI_f(G) + \overline{TI}_f(G) = (n - 1) H_f(G)`. -/
theorem vertexDegreeSumIndex_add_vertexDegreeCoindex (f : ℕ → ℝ) :
    G.vertexDegreeSumIndex f + G.vertexDegreeCoindex f =
      ((Fintype.card V : ℝ) - 1) * G.vertexDegreeFunctionIndex f := by
  rw [G.vertexDegreeSumIndex_eq_sum_degree_mul, G.vertexDegreeCoindex_eq_sum_degree_mul,
    G.vertexDegreeFunctionIndex_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

end VertexDegreeFunction

/-! ### 3. Classical Vertex-Degree-Function Specializations -/

section ClassicalSpecializations

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **general zeroth-order Randić index** ${}^0\!R_\alpha(G) = \sum_{v \in V} d_v^\alpha$. -/
@[expose]
noncomputable def genZerothOrderRandicIndex (α : ℝ) : ℝ :=
  G.vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) ^ α)

/-- Definitional bridge to `SimpleGraph.vertexDegreeFunctionIndex`. -/
theorem genZerothOrderRandicIndex_def (α : ℝ) :
    G.genZerothOrderRandicIndex α = G.vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) ^ α) := rfl

/-- Evaluation form of `SimpleGraph.genZerothOrderRandicIndex`. -/
theorem genZerothOrderRandicIndex_eq_sum (α : ℝ) :
    G.genZerothOrderRandicIndex α = ∑ v : V, (G.degree v : ℝ) ^ α := rfl

/-- Graph isomorphisms preserve `SimpleGraph.genZerothOrderRandicIndex`. -/
theorem Iso.genZerothOrderRandicIndex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (α : ℝ) :
    G₁.genZerothOrderRandicIndex α = G₂.genZerothOrderRandicIndex α :=
  e.vertexDegreeFunctionIndex_eq _

/-- The **general zeroth-order Randić coindex**
${}^0\!\overline{R}_\alpha(G) = \sum_{v \in V} (|V| - 1 - d_v) d_v^{\alpha - 1}$. -/
@[expose]
noncomputable def genZerothOrderRandicCoindex (α : ℝ) : ℝ :=
  G.vertexDegreeFunctionIndex
    (fun d ↦ ((Fintype.card V : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ (α - 1))

/-- Definitional bridge to `SimpleGraph.vertexDegreeFunctionIndex`. -/
theorem genZerothOrderRandicCoindex_def (α : ℝ) :
    G.genZerothOrderRandicCoindex α =
      G.vertexDegreeFunctionIndex
        (fun d ↦ ((Fintype.card V : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ (α - 1)) := rfl

/-- Graph isomorphisms preserve `SimpleGraph.genZerothOrderRandicCoindex`. -/
theorem Iso.genZerothOrderRandicCoindex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (α : ℝ) :
    G₁.genZerothOrderRandicCoindex α = G₂.genZerothOrderRandicCoindex α := by
  rw [genZerothOrderRandicCoindex_def, genZerothOrderRandicCoindex_def,
    Fintype.card_congr e.toEquiv]
  exact e.vertexDegreeFunctionIndex_eq _

/-- The **forgotten topological coindex** (or **Lanzhou index**)
$\overline{F}(G) = \sum_{v \in V} (|V| - 1 - d_v) d_v^2$. -/
@[expose]
def forgottenCoindex : ℝ :=
  G.vertexDegreeFunctionIndex (fun d ↦ ((Fintype.card V : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2)

/-- Definitional bridge to `SimpleGraph.vertexDegreeFunctionIndex`. -/
theorem forgottenCoindex_def :
    G.forgottenCoindex =
      G.vertexDegreeFunctionIndex (fun d ↦ ((Fintype.card V : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2) :=
  rfl

/-- `forgottenCoindex` is the `α = 3` case of `genZerothOrderRandicCoindex`. -/
theorem forgottenCoindex_eq_genZerothOrderRandicCoindex_three :
    G.forgottenCoindex = G.genZerothOrderRandicCoindex 3 := by
  simp only [forgottenCoindex_def, genZerothOrderRandicCoindex_def, vertexDegreeFunctionIndex_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  norm_num

/-- `forgottenCoindex` coincides with `vertexDegreeCoindex` for `f d = (d : ℝ) ^ 2`. -/
theorem forgottenCoindex_eq_vertexDegreeCoindex_sq :
    G.forgottenCoindex = G.vertexDegreeCoindex (fun d ↦ (d : ℝ) ^ 2) := by
  rw [forgottenCoindex_def, vertexDegreeFunctionIndex_def, G.vertexDegreeCoindex_eq_sum_degree_mul]

/-- Graph isomorphisms preserve `SimpleGraph.forgottenCoindex`. -/
theorem Iso.forgottenCoindex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    G₁.forgottenCoindex = G₂.forgottenCoindex := by
  rw [forgottenCoindex_def, forgottenCoindex_def, Fintype.card_congr e.toEquiv]
  exact e.vertexDegreeFunctionIndex_eq _

/-- The **variable sum lodeg index** $SLI_a(G) = \sum_{v \in V} d_v (\ln d_v)^a$. -/
@[expose]
noncomputable def variableSumLodegIndex (a : ℝ) : ℝ :=
  G.vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a)

/-- Definitional bridge to `SimpleGraph.vertexDegreeFunctionIndex`. -/
theorem variableSumLodegIndex_def (a : ℝ) :
    G.variableSumLodegIndex a =
      G.vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) := rfl

/-- Graph isomorphisms preserve `SimpleGraph.variableSumLodegIndex`. -/
theorem Iso.variableSumLodegIndex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (a : ℝ) :
    G₁.variableSumLodegIndex a = G₂.variableSumLodegIndex a :=
  e.vertexDegreeFunctionIndex_eq _

/-- The **variable sum exdeg index** $SEI_a(G) = \sum_{v \in V} d_v a^{d_v}$. -/
@[expose]
noncomputable def variableSumExdegIndex (a : ℝ) : ℝ :=
  G.vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) * a ^ (d : ℕ))

/-- Definitional bridge to `SimpleGraph.vertexDegreeFunctionIndex`. -/
theorem variableSumExdegIndex_def (a : ℝ) :
    G.variableSumExdegIndex a =
      G.vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) * a ^ (d : ℕ)) := rfl

/-- Graph isomorphisms preserve `SimpleGraph.variableSumExdegIndex`. -/
theorem Iso.variableSumExdegIndex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (a : ℝ) :
    G₁.variableSumExdegIndex a = G₂.variableSumExdegIndex a :=
  e.vertexDegreeFunctionIndex_eq _

/-- The **general multiplicative first Zagreb index** $\Pi_{1, a}(G) = \prod_{v \in V} d_v^a$. -/
@[expose]
noncomputable def genMulFirstZagrebIndex (a : ℝ) : ℝ :=
  ∏ v : V, (G.degree v : ℝ) ^ a

/-- Definitional unfolding of `SimpleGraph.genMulFirstZagrebIndex`. -/
theorem genMulFirstZagrebIndex_def (a : ℝ) :
    G.genMulFirstZagrebIndex a = ∏ v : V, (G.degree v : ℝ) ^ a := rfl

/-- Positivity of `genMulFirstZagrebIndex` when every vertex has degree at least `1`. -/
theorem genMulFirstZagrebIndex_pos (hdeg : ∀ v : V, 1 ≤ G.degree v) (a : ℝ) :
    0 < G.genMulFirstZagrebIndex a := by
  rw [genMulFirstZagrebIndex_def]
  exact Finset.prod_pos fun v _ ↦ Real.rpow_pos_of_pos (by exact_mod_cast hdeg v) a

/-- Logarithmic bridge for `genMulFirstZagrebIndex` when every vertex has degree at least `1`. -/
theorem log_genMulFirstZagrebIndex (hdeg : ∀ v : V, 1 ≤ G.degree v) (a : ℝ) :
    Real.log (G.genMulFirstZagrebIndex a) =
      G.vertexDegreeFunctionIndex (fun d ↦ Real.log ((d : ℝ) ^ a)) := by
  rw [genMulFirstZagrebIndex_def, Real.log_prod fun v _ ↦
    (Real.rpow_pos_of_pos (by exact_mod_cast hdeg v) a).ne', vertexDegreeFunctionIndex_def]

/-- Graph isomorphisms preserve `SimpleGraph.genMulFirstZagrebIndex`. -/
theorem Iso.genMulFirstZagrebIndex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (a : ℝ) :
    G₁.genMulFirstZagrebIndex a = G₂.genMulFirstZagrebIndex a := by
  rw [genMulFirstZagrebIndex_def, genMulFirstZagrebIndex_def]
  refine Fintype.prod_equiv e.toEquiv _ _ fun v ↦ ?_
  change (G₁.degree v : ℝ) ^ a = (G₂.degree (e v) : ℝ) ^ a
  rw [e.degree_eq]

/-- The **general multiplicative second Zagreb index**
$\Pi_{2, a}(G) = \prod_{\{u, v\} \in E(G)} (d_u d_v)^a$. -/
@[expose]
noncomputable def genMulSecondZagrebIndex (a : ℝ) : ℝ :=
  ∏ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) * (G.degree v : ℝ)) ^ a,
      fun _ _ ↦ by dsimp only; rw [mul_comm]⟩ e

/-- Definitional unfolding of `SimpleGraph.genMulSecondZagrebIndex`. -/
theorem genMulSecondZagrebIndex_def (a : ℝ) :
    G.genMulSecondZagrebIndex a =
      ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) * (G.degree v : ℝ)) ^ a,
          fun _ _ ↦ by dsimp only; rw [mul_comm]⟩ e := rfl

/-- On the edgeless graph `⊥`, `genMulSecondZagrebIndex` equals `1`. -/
@[simp, grind =]
theorem genMulSecondZagrebIndex_bot (a : ℝ) :
    (⊥ : SimpleGraph V).genMulSecondZagrebIndex a = 1 := by
  rw [genMulSecondZagrebIndex_def]
  exact Finset.prod_eq_one fun e he ↦ by simp [edgeFinset] at he

/-- Unconditional positivity of `SimpleGraph.genMulSecondZagrebIndex`. -/
theorem genMulSecondZagrebIndex_pos (a : ℝ) : 0 < G.genMulSecondZagrebIndex a := by
  rw [genMulSecondZagrebIndex_def]
  refine Finset.prod_pos fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : (0 : ℝ) < G.degree u := by
      exact_mod_cast (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
    have hv : (0 : ℝ) < G.degree v := by
      exact_mod_cast (G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj.symm⟩
    exact Real.rpow_pos_of_pos (mul_pos hu hv) a

/-- Vertex-power factorization of `genMulSecondZagrebIndex` when every vertex has degree at least
`1`: `∏_{uv ∈ E(G)} (d_u d_v)^a = ∏_{v ∈ V} d_v^{a d_v}`. -/
theorem genMulSecondZagrebIndex_eq_prod_degree_pow (hdeg : ∀ v : V, 1 ≤ G.degree v) (a : ℝ) :
    G.genMulSecondZagrebIndex a = ∏ v : V, (G.degree v : ℝ) ^ (a * (G.degree v : ℝ)) := by
  classical
  let g : V → ℝ := fun v ↦ (G.degree v : ℝ) ^ a
  have h1 : ∏ d : G.Dart, g d.fst = G.genMulSecondZagrebIndex a := by
    rw [genMulSecondZagrebIndex_def, ← Finset.prod_fiberwise_of_maps_to (g := Dart.edge)
      (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      rw [dart_edge_fiber_pair huv, Finset.prod_pair hne]
      exact (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm
  have h2 : ∏ d : G.Dart, g d.fst = ∏ u : V, (G.degree u : ℝ) ^ (a * (G.degree u : ℝ)) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hconst :
        ∏ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u), g d.fst =
          ∏ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u), g u :=
      Finset.prod_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.prod_const, G.dart_fst_fiber_card_eq_degree u]
    have hpos : (0 : ℝ) < G.degree u := by exact_mod_cast hdeg u
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  exact h1.symm.trans h2

/-- Logarithmic bridge for `genMulSecondZagrebIndex` when every vertex has degree at least `1`. -/
theorem log_genMulSecondZagrebIndex (hdeg : ∀ v : V, 1 ≤ G.degree v) (a : ℝ) :
    Real.log (G.genMulSecondZagrebIndex a) =
      G.vertexDegreeFunctionIndex (fun d ↦ Real.log ((d : ℝ) ^ (a * (d : ℝ)))) := by
  rw [G.genMulSecondZagrebIndex_eq_prod_degree_pow hdeg a, Real.log_prod fun v _ ↦
    (Real.rpow_pos_of_pos (by exact_mod_cast hdeg v) _).ne', vertexDegreeFunctionIndex_def]

/-- Graph isomorphisms preserve `SimpleGraph.genMulSecondZagrebIndex`. -/
theorem Iso.genMulSecondZagrebIndex_eq [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (a : ℝ) :
    G₁.genMulSecondZagrebIndex a = G₂.genMulSecondZagrebIndex a := by
  rw [genMulSecondZagrebIndex_def, genMulSecondZagrebIndex_def]
  refine Finset.prod_bij (fun x _ ↦ Sym2.map e x)
    (fun x hx ↦ G₂.mem_edgeFinset.mpr <| by
      induction x using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G₁.mem_edgeFinset.mp hx))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun y hy ↦ ⟨Sym2.map e.symm y, G₁.mem_edgeFinset.mpr <| by
      induction y using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (G₂.mem_edgeFinset.mp hy), by
      induction y using Sym2.ind with | _ u v => simp⟩)
    (fun x _ ↦ by induction x using Sym2.ind with | _ u v => simp [e.degree_eq])

end ClassicalSpecializations

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete witness on `K₃`: `TI_f(K₃) + \overline{TI}_f(K₃) = 6 f(2) = 2 H_f(K₃)`. -/
theorem vertexDegreeSumIndex_add_coindex_top_fin_three (f : ℕ → ℝ) :
    (⊤ : SimpleGraph (Fin 3)).vertexDegreeSumIndex f +
      (⊤ : SimpleGraph (Fin 3)).vertexDegreeCoindex f = 6 * f 2 := by
  rw [vertexDegreeSumIndex_add_vertexDegreeCoindex, vertexDegreeFunctionIndex_def]
  have hd : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := fun v ↦ by simp
  simp [hd]
  ring

/-- Concrete witness on `P₃`: `forgottenCoindex (pathGraph 3) = 2`. -/
theorem forgottenCoindex_pathGraph_three :
    (pathGraph 3).forgottenCoindex = 2 := by
  rw [forgottenCoindex_def, vertexDegreeFunctionIndex_def]
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  have h2 : (pathGraph 3).degree 2 = 1 := by decide
  simp [Fin.sum_univ_three, h0, h1, h2]
  norm_num

/-- Concrete witness on `P₃`: `genMulSecondZagrebIndex (pathGraph 3) 1 = 4`. -/
theorem genMulSecondZagrebIndex_pathGraph_three :
    (pathGraph 3).genMulSecondZagrebIndex 1 = 4 := by
  have hdeg : ∀ v : Fin 3, 1 ≤ (pathGraph 3).degree v := by decide
  rw [genMulSecondZagrebIndex_eq_prod_degree_pow (pathGraph 3) hdeg 1]
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  have h2 : (pathGraph 3).degree 2 = 1 := by decide
  simp [Fin.prod_univ_three, h0, h1, h2]
  norm_num

end Witnesses

end SimpleGraph
