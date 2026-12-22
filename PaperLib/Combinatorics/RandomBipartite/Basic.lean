module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Combinatorics.Hall.Finite

/-!
# Random $k$-Left-Regular Bipartite Graphs

Foundational combinatorial and probabilistic theory of $k$-left-regular bipartite simple graphs
on $m$ left vertices (`Fin m`) and $n$ right vertices (`Fin n`), developed under standard Lean
axioms.

A $k$-left-regular configuration `ω : SimpleGraph.KLeftRegularConfig m n k` assigns to each left
vertex `u : Fin m` a $k$-element subset `ω u : SimpleGraph.KSubset n k` of right vertices. Its
bipartite realization `ω.toGraph : SimpleGraph (Fin m ⊕ Fin n)` has `m * k` edges, left-degrees
identically equal to `k`, and uniquely determines `ω`. When `k ≤ n`, sampling the $m$ left
neighborhoods independently and uniformly from `SimpleGraph.KSubset n k` defines the uniform
configuration measure `ProbabilityTheory.kLeftRegularMeasure m n k hkn` and its pushforward
`ProbabilityTheory.kLeftRegularGraphMeasure m n k hkn` on `SimpleGraph (Fin m ⊕ Fin n)`.

## Main declarations

- **Fixed-size right neighborhoods and configurations**:
  `SimpleGraph.KSubset`, `SimpleGraph.KSubset.ext`, `SimpleGraph.KSubset.card_coe`,
  `SimpleGraph.KSubset.le`, `SimpleGraph.instFintypeKSubset`,
  `SimpleGraph.instDecidableEqKSubset`, `SimpleGraph.instMeasurableSpaceKSubset`,
  `SimpleGraph.instMeasurableSingletonClassKSubset`, `SimpleGraph.kSubsetIio`,
  `Fintype.card_kSubset`, `SimpleGraph.nonempty_kSubset_iff`,
  `SimpleGraph.nontrivial_kSubset_iff`, `SimpleGraph.KLeftRegularConfig`,
  `Fintype.card_kLeftRegularConfig`, `SimpleGraph.nonempty_kLeftRegularConfig_of_le`,
  `SimpleGraph.nonempty_kLeftRegularConfig_iff`, `SimpleGraph.nontrivial_kLeftRegularConfig_iff`.
- **Bipartite graph realization (`SimpleGraph.KLeftRegularConfig.toGraph`)**:
  `SimpleGraph.KLeftRegularConfig.toGraph`,
  `SimpleGraph.KLeftRegularConfig.toGraph_adj_inl_inr`,
  `SimpleGraph.KLeftRegularConfig.toGraph_adj_inr_inl`,
  `SimpleGraph.KLeftRegularConfig.toGraph_not_adj_inl_inl`,
  `SimpleGraph.KLeftRegularConfig.toGraph_not_adj_inr_inr`,
  `SimpleGraph.KLeftRegularConfig.instDecidableRelToGraphAdj`,
  `SimpleGraph.KLeftRegularConfig.toGraph_isBipartiteWith`,
  `SimpleGraph.KLeftRegularConfig.toGraph_neighborFinset_inl`,
  `SimpleGraph.KLeftRegularConfig.toGraph_neighborFinset_inr`,
  `SimpleGraph.KLeftRegularConfig.toGraph_degree_inl`,
  `SimpleGraph.KLeftRegularConfig.toGraph_degree_inr`,
  `SimpleGraph.KLeftRegularConfig.sum_degree_inr_eq_mul`,
  `SimpleGraph.KLeftRegularConfig.toGraph_edgeFinset_card`,
  `SimpleGraph.KLeftRegularConfig.injective_toGraph`,
  `SimpleGraph.KLeftRegularConfig.toGraph_inj`.
- **Left-perfect matchings and Hall's condition**:
  `SimpleGraph.HasLeftPerfectMatching`, `SimpleGraph.hasLeftPerfectMatching_def`,
  `SimpleGraph.hasLeftPerfectMatching_iff`, `SimpleGraph.hasLeftPerfectMatching_mono`,
  `SimpleGraph.hasLeftPerfectMatching_iff_exists_injective`,
  `SimpleGraph.HasLeftPerfectMatching.card_le`, `SimpleGraph.hasLeftPerfectMatching_iff_hall`,
  `SimpleGraph.hasLeftPerfectMatching_iff_hall_finset`,
  `SimpleGraph.KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_exists_injective`,
  `SimpleGraph.KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_hall`,
  `SimpleGraph.KLeftRegularConfig.toGraph_not_hasLeftPerfectMatching_of_lt`.
- **Uniform random $k$-left-regular ensemble (`ProbabilityTheory`)**:
  `ProbabilityTheory.kSubsetUniformPMF`, `ProbabilityTheory.kSubsetUniformPMF_apply`,
  `ProbabilityTheory.kSubsetUniformPMF_toMeasure_singleton`,
  `ProbabilityTheory.kLeftRegularMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureKLeftRegularMeasure`,
  `ProbabilityTheory.map_eval_kLeftRegularMeasure`,
  `ProbabilityTheory.iIndepFun_eval_kLeftRegularMeasure`,
  `ProbabilityTheory.kLeftRegularMeasure_singleton`,
  `ProbabilityTheory.kLeftRegularMeasure_apply`,
  `ProbabilityTheory.kLeftRegularMeasure_real_apply`,
  `ProbabilityTheory.kLeftRegularMeasure_real_apply_ncard`,
  `ProbabilityTheory.kLeftRegularGraphMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureKLeftRegularGraphMeasure`,
  `ProbabilityTheory.kLeftRegularGraphMeasure_apply`,
  `ProbabilityTheory.kLeftRegularGraphMeasure_real_apply`,
  `ProbabilityTheory.kLeftRegularGraphMeasure_real_apply_ncard`,
  `ProbabilityTheory.kLeftRegularGraphMeasure_real_hasLeftPerfectMatching_eq_zero_of_lt`.
- **Concrete nontriviality and matching witnesses**:
  `SimpleGraph.nontrivial_kLeftRegularConfig_two_three_two`,
  `SimpleGraph.witnessLeftMatchingConfig`,
  `SimpleGraph.hasLeftPerfectMatching_witnessLeftMatchingConfig`,
  `SimpleGraph.witnessNoLeftMatchingConfig`,
  `SimpleGraph.not_hasLeftPerfectMatching_witnessNoLeftMatchingConfig`,
  `SimpleGraph.nontrivial_kLeftRegularConfig_three_three_two`,
  `SimpleGraph.witnessUniformNoLeftMatchingConfig`,
  `SimpleGraph.not_hasLeftPerfectMatching_witnessUniformNoLeftMatchingConfig`.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal Finset

namespace SimpleGraph

/-! ### 1. $k$-element right neighborhoods and left-regular configurations -/

section KSubsetAndConfig

/-- A $k$-element subset of `Fin n`, representing the neighborhood of a left vertex in a
$k$-left-regular bipartite graph on `Fin m ⊕ Fin n`. -/
@[ext]
structure KSubset (n k : ℕ) where
  /-- The underlying `k`-element finite subset of `Fin n`. -/
  val : Finset (Fin n)
  /-- Cardinality equality witnessing `val.card = k`. -/
  card_eq : val.card = k

/-- The underlying finite set of `S : KSubset n k` has cardinality `k`. -/
@[simp]
theorem KSubset.card_coe {n k : ℕ} (S : KSubset n k) : S.val.card = k :=
  S.card_eq

/-- Existence of a $k$-element subset of `Fin n` forces `k ≤ n`. -/
theorem KSubset.le {n k : ℕ} (S : KSubset n k) : k ≤ n := by
  calc
    k = S.val.card := S.card_eq.symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S.val
    _ = n := by simp

/-- Finiteness of the type of $k$-element subsets of `Fin n`. -/
instance instFintypeKSubset (n k : ℕ) : Fintype (KSubset n k) :=
  Fintype.ofEquiv {S : Finset (Fin n) // S.card = k}
    ⟨fun S ↦ ⟨S.val, S.property⟩, fun S ↦ ⟨S.val, S.card_eq⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Decidable equality on $k$-element subsets of `Fin n`. -/
instance instDecidableEqKSubset (n k : ℕ) : DecidableEq (KSubset n k) :=
  fun S T ↦ decidable_of_iff (S.val = T.val) KSubset.ext_iff.symm

/-- Discrete measurable space on $k$-element subsets of `Fin n`. -/
@[instance_reducible]
def instMeasurableSpaceKSubset (n k : ℕ) : MeasurableSpace (KSubset n k) := ⊤

attribute [instance] instMeasurableSpaceKSubset

/-- Every singleton in `KSubset n k` is measurable under the discrete $\sigma$-algebra. -/
instance instMeasurableSingletonClassKSubset (n k : ℕ) :
    MeasurableSingletonClass (KSubset n k) :=
  ⟨fun _ ↦ trivial⟩

/-- The canonical initial $k$-element subset `{0, ..., k - 1}` of `Fin n` when `k ≤ n`. -/
def kSubsetIio {n k : ℕ} (hkn : k ≤ n) : KSubset n k :=
  ⟨Finset.univ.filter fun i : Fin n ↦ i.val < k, by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h)
        (fun m hm ↦ ?_)
      · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · have hmk : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmk hkn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
    rw [hbij, Finset.card_range]⟩

/-- Membership characterization for `SimpleGraph.kSubsetIio`. -/
@[simp]
theorem mem_kSubsetIio {n k : ℕ} (hkn : k ≤ n) (i : Fin n) :
    i ∈ (kSubsetIio hkn).val ↔ i.val < k := by
  simp [kSubsetIio]

/-- There exists a $k$-element subset of `Fin n` if and only if `k ≤ n`. -/
theorem nonempty_kSubset_iff {n k : ℕ} : Nonempty (KSubset n k) ↔ k ≤ n :=
  ⟨fun ⟨S⟩ ↦ S.le, fun hkn ↦ ⟨kSubsetIio hkn⟩⟩

/-- There exist at least two distinct $k$-element subsets of `Fin n` if and only if `0 < k` and
`k < n`. -/
theorem nontrivial_kSubset_iff {n k : ℕ} : Nontrivial (KSubset n k) ↔ 0 < k ∧ k < n := by
  constructor
  · rintro ⟨⟨S, hS⟩, ⟨T, hT⟩, hne⟩
    have hkn : k ≤ n := KSubset.le ⟨S, hS⟩
    have hk_ne : k ≠ 0 := by
      rintro rfl
      exact hne (KSubset.ext ((Finset.card_eq_zero.mp hS).trans (Finset.card_eq_zero.mp hT).symm))
    have hk_lt : k < n := by
      rcases lt_or_eq_of_le hkn with h | rfl
      · exact h
      · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
        have hTu : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hT)
        exact (hne (KSubset.ext (hSu.trans hTu.symm))).elim
    exact ⟨Nat.pos_of_ne_zero hk_ne, hk_lt⟩
  · rintro ⟨hk, hkn⟩
    let S₁ : KSubset n k := kSubsetIio (le_of_lt hkn)
    let z : Fin n := ⟨0, lt_trans hk hkn⟩
    let w : Fin n := ⟨k, hkn⟩
    have hz : z ∈ S₁.val := (mem_kSubsetIio _ z).mpr hk
    have hw : w ∉ S₁.val := by simp [S₁, w]
    have hcard : (insert w (S₁.val.erase z)).card = k := by
      have hw' : w ∉ S₁.val.erase z := fun h ↦ hw (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hw', Finset.card_erase_of_mem hz, S₁.card_eq]
      omega
    refine ⟨S₁, ⟨insert w (S₁.val.erase z), hcard⟩, fun h ↦ hw ?_⟩
    have hval : S₁.val = insert w (S₁.val.erase z) := congrArg KSubset.val h
    rw [hval]
    exact Finset.mem_insert_self w _

/-- A configuration assigning a $k$-element right neighborhood in `Fin n` to each of the `m`
left vertices in `Fin m`. -/
abbrev KLeftRegularConfig (m n k : ℕ) := Fin m → KSubset n k

/-- When `k ≤ n`, the space `KLeftRegularConfig m n k` is nonempty for every `m`. -/
theorem nonempty_kLeftRegularConfig_of_le {m n k : ℕ} (hkn : k ≤ n) :
    Nonempty (KLeftRegularConfig m n k) :=
  ⟨fun _ ↦ kSubsetIio hkn⟩

/-- The configuration space `KLeftRegularConfig m n k` is nonempty if and only if either `m = 0`
or `k ≤ n`. -/
theorem nonempty_kLeftRegularConfig_iff {m n k : ℕ} :
    Nonempty (KLeftRegularConfig m n k) ↔ m = 0 ∨ k ≤ n := by
  constructor
  · rintro ⟨ω⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr (ω ⟨0, hm⟩).le
  · rintro (rfl | hkn)
    · exact ⟨fun i ↦ Fin.elim0 i⟩
    · exact nonempty_kLeftRegularConfig_of_le hkn

/-- The configuration space `KLeftRegularConfig m n k` has at least two distinct configurations if
and only if `0 < m`, `0 < k`, and `k < n`. -/
theorem nontrivial_kLeftRegularConfig_iff {m n k : ℕ} :
    Nontrivial (KLeftRegularConfig m n k) ↔ 0 < m ∧ 0 < k ∧ k < n := by
  constructor
  · rintro ⟨ω₁, ω₂, hne⟩
    have hex : ∃ u : Fin m, ω₁ u ≠ ω₂ u := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨u, hu⟩ := hex
    exact ⟨Fin.pos u, nontrivial_kSubset_iff.mp ⟨ω₁ u, ω₂ u, hu⟩⟩
  · rintro ⟨hm, hk, hkn⟩
    obtain ⟨S₁, S₂, hne⟩ := nontrivial_kSubset_iff.mpr ⟨hk, hkn⟩
    refine ⟨fun _ ↦ S₁, fun _ ↦ S₂, fun h ↦ hne ?_⟩
    exact congrFun h ⟨0, hm⟩

end KSubsetAndConfig

end SimpleGraph

namespace Fintype

/-- The number of $k$-element subsets of `Fin n` is `n.choose k`. -/
theorem card_kSubset (n k : ℕ) : Fintype.card (SimpleGraph.KSubset n k) = n.choose k := by
  have e : SimpleGraph.KSubset n k ≃ {S : Finset (Fin n) // S.card = k} :=
    ⟨fun S ↦ ⟨S.val, S.card_eq⟩, fun S ↦ ⟨S.val, S.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

/-- The number of $k$-left-regular configurations on `Fin m ⊕ Fin n` is `(n.choose k) ^ m`. -/
theorem card_kLeftRegularConfig (m n k : ℕ) :
    Fintype.card (SimpleGraph.KLeftRegularConfig m n k) = (n.choose k) ^ m := by
  rw [Fintype.card_fun, Fintype.card_kSubset, Fintype.card_fin]

end Fintype

namespace SimpleGraph

/-! ### 2. Bipartite graph realization of a left-regular configuration -/

section ToGraph

/-- The bipartite simple graph on `Fin m ⊕ Fin n` determined by a $k$-left-regular configuration
`ω : KLeftRegularConfig m n k`: `Sum.inl u` is adjacent to `Sum.inr v` if and only if
`v ∈ (ω u).val`, with no edges inside either part. -/
def KLeftRegularConfig.toGraph {m n k : ℕ} (ω : KLeftRegularConfig m n k) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inr v => v ∈ (ω u).val
    | Sum.inr v, Sum.inl u => v ∈ (ω u).val
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Left-to-right adjacency in `ω.toGraph`. -/
@[simp, grind =]
theorem KLeftRegularConfig.toGraph_adj_inl_inr {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (u : Fin m) (v : Fin n) :
    ω.toGraph.Adj (Sum.inl u) (Sum.inr v) ↔ v ∈ (ω u).val :=
  Iff.rfl

/-- Right-to-left adjacency in `ω.toGraph`. -/
@[simp, grind =]
theorem KLeftRegularConfig.toGraph_adj_inr_inl {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (v : Fin n) (u : Fin m) :
    ω.toGraph.Adj (Sum.inr v) (Sum.inl u) ↔ v ∈ (ω u).val :=
  Iff.rfl

/-- No two left vertices are adjacent in `ω.toGraph`. -/
@[simp, grind .]
theorem KLeftRegularConfig.toGraph_not_adj_inl_inl {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (u₁ u₂ : Fin m) :
    ¬ ω.toGraph.Adj (Sum.inl u₁) (Sum.inl u₂) :=
  not_false

/-- No two right vertices are adjacent in `ω.toGraph`. -/
@[simp, grind .]
theorem KLeftRegularConfig.toGraph_not_adj_inr_inr {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (v₁ v₂ : Fin n) :
    ¬ ω.toGraph.Adj (Sum.inr v₁) (Sum.inr v₂) :=
  not_false

/-- Computable decidability of the adjacency relation of `ω.toGraph`. -/
instance KLeftRegularConfig.instDecidableRelToGraphAdj {m n k : ℕ}
    (ω : KLeftRegularConfig m n k) : DecidableRel ω.toGraph.Adj
  | Sum.inl u, Sum.inr v => inferInstanceAs (Decidable (v ∈ (ω u).val))
  | Sum.inr v, Sum.inl u => inferInstanceAs (Decidable (v ∈ (ω u).val))
  | Sum.inl _, Sum.inl _ => isFalse not_false
  | Sum.inr _, Sum.inr _ => isFalse not_false

/-- The graph `ω.toGraph` is bipartite with left part `Set.range Sum.inl` and right part
`Set.range Sum.inr`. -/
theorem KLeftRegularConfig.toGraph_isBipartiteWith {m n k : ℕ} (ω : KLeftRegularConfig m n k) :
    ω.toGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, h⟩
    cases h
  mem_of_adj := by
    rintro (u | v) (u' | v') hadj
    · exact False.elim hadj
    · exact Or.inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
    · exact False.elim hadj

/-- The neighbor finset of a left vertex `Sum.inl u` in `ω.toGraph` is the image of `(ω u).val`
under `Sum.inr`. -/
@[simp, grind =]
theorem KLeftRegularConfig.toGraph_neighborFinset_inl {m n k : ℕ}
    (ω : KLeftRegularConfig m n k) (u : Fin m) :
    ω.toGraph.neighborFinset (Sum.inl u) = (ω u).val.map Function.Embedding.inr := by
  ext (u' | v) <;> simp

/-- The neighbor finset of a right vertex `Sum.inr v` in `ω.toGraph` consists of those left
vertices `Sum.inl u` whose assigned neighborhood contains `v`. -/
@[simp, grind =]
theorem KLeftRegularConfig.toGraph_neighborFinset_inr {m n k : ℕ}
    (ω : KLeftRegularConfig m n k) (v : Fin n) :
    ω.toGraph.neighborFinset (Sum.inr v) =
      (Finset.univ.filter fun u : Fin m ↦ v ∈ (ω u).val).map Function.Embedding.inl := by
  ext (u | v') <;> simp

/-- Every left vertex `Sum.inl u` in `ω.toGraph` has degree `k`. -/
@[simp, grind =]
theorem KLeftRegularConfig.toGraph_degree_inl {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (u : Fin m) :
    ω.toGraph.degree (Sum.inl u) = k := by
  rw [← card_neighborFinset_eq_degree, toGraph_neighborFinset_inl, Finset.card_map, (ω u).card_eq]

/-- The degree of a right vertex `Sum.inr v` in `ω.toGraph` equals the number of left vertices
`u` with `v ∈ (ω u).val`. -/
theorem KLeftRegularConfig.toGraph_degree_inr {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (v : Fin n) :
    ω.toGraph.degree (Sum.inr v) = (Finset.univ.filter fun u : Fin m ↦ v ∈ (ω u).val).card := by
  rw [← card_neighborFinset_eq_degree, toGraph_neighborFinset_inr, Finset.card_map]

/-- The sum of the degrees of all right vertices in `ω.toGraph` equals `m * k`. -/
theorem KLeftRegularConfig.sum_degree_inr_eq_mul {m n k : ℕ} (ω : KLeftRegularConfig m n k) :
    ∑ v : Fin n, ω.toGraph.degree (Sum.inr v) = m * k := by
  let L : Finset (Fin m ⊕ Fin n) := Finset.univ.map Function.Embedding.inl
  let R : Finset (Fin m ⊕ Fin n) := Finset.univ.map Function.Embedding.inr
  have hbip : ω.toGraph.IsBipartiteWith (L : Set (Fin m ⊕ Fin n)) (R : Set (Fin m ⊕ Fin n)) := by
    simpa [L, R, Finset.coe_map] using ω.toGraph_isBipartiteWith
  have hdeg := isBipartiteWith_sum_degrees_eq hbip
  simp only [L, R, Finset.sum_map] at hdeg
  change ∑ u : Fin m, ω.toGraph.degree (Sum.inl u) =
    ∑ v : Fin n, ω.toGraph.degree (Sum.inr v) at hdeg
  simp only [toGraph_degree_inl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hdeg
  exact hdeg.symm

/-- The total number of edges in `ω.toGraph` is `m * k`. -/
@[simp, grind =]
theorem KLeftRegularConfig.toGraph_edgeFinset_card {m n k : ℕ} (ω : KLeftRegularConfig m n k) :
    ω.toGraph.edgeFinset.card = m * k := by
  let L : Finset (Fin m ⊕ Fin n) := Finset.univ.map Function.Embedding.inl
  let R : Finset (Fin m ⊕ Fin n) := Finset.univ.map Function.Embedding.inr
  have hbip : ω.toGraph.IsBipartiteWith (L : Set (Fin m ⊕ Fin n)) (R : Set (Fin m ⊕ Fin n)) := by
    simpa [L, R, Finset.coe_map] using ω.toGraph_isBipartiteWith
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip]
  simp only [L, Finset.sum_map]
  change ∑ u : Fin m, ω.toGraph.degree (Sum.inl u) = m * k
  simp

/-- The realization map `KLeftRegularConfig.toGraph` is injective: distinct configurations produce
distinct graphs on `Fin m ⊕ Fin n`. -/
theorem KLeftRegularConfig.injective_toGraph {m n k : ℕ} :
    Function.Injective (@KLeftRegularConfig.toGraph m n k) := by
  intro ω₁ ω₂ h
  funext u
  apply KSubset.ext
  ext v
  exact iff_of_eq (congrArg (fun G ↦ G.Adj (Sum.inl u) (Sum.inr v)) h)

/-- Two configurations produce equal graphs if and only if they are equal. -/
@[simp, grind =]
theorem KLeftRegularConfig.toGraph_inj {m n k : ℕ} (ω₁ ω₂ : KLeftRegularConfig m n k) :
    ω₁.toGraph = ω₂.toGraph ↔ ω₁ = ω₂ :=
  KLeftRegularConfig.injective_toGraph.eq_iff

end ToGraph

/-! ### 3. Left-perfect matchings and Hall's condition -/

section LeftPerfectMatching

/-- A simple graph `G` on `U ⊕ V` admits a *left-perfect matching* if there exists a matching
subgraph `M : G.Subgraph` whose vertex set contains every left vertex `Sum.inl u`. -/
def HasLeftPerfectMatching {U V : Type*} (G : SimpleGraph (U ⊕ V)) : Prop :=
  ∃ M : G.Subgraph, M.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M.verts

/-- Definitional unfolding of `SimpleGraph.HasLeftPerfectMatching`. -/
theorem hasLeftPerfectMatching_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) :
    G.HasLeftPerfectMatching =
      (∃ M : G.Subgraph, M.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M.verts) :=
  rfl

/-- Logical characterization of `SimpleGraph.HasLeftPerfectMatching`. -/
@[grind =]
theorem hasLeftPerfectMatching_iff {U V : Type*} (G : SimpleGraph (U ⊕ V)) :
    G.HasLeftPerfectMatching ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M.verts :=
  Iff.rfl

/-- Monotonicity of `HasLeftPerfectMatching` under edge addition. -/
theorem hasLeftPerfectMatching_mono {U V : Type*} {G H : SimpleGraph (U ⊕ V)} (hGH : G ≤ H)
    (hG : G.HasLeftPerfectMatching) : H.HasLeftPerfectMatching := by
  obtain ⟨M, hM, hU⟩ := hG
  exact ⟨M.map (Hom.ofLE hGH), hM.map_ofLE hGH, fun u ↦ ⟨Sum.inl u, hU u, rfl⟩⟩

/-- In a bipartite graph `G` on `U ⊕ V`, a left-perfect matching exists if and only if there is an
injective map `f : U → V` with `G.Adj (Sum.inl u) (Sum.inr (f u))` for every `u : U`. -/
theorem hasLeftPerfectMatching_iff_exists_injective {U V : Type*} (G : SimpleGraph (U ⊕ V))
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G.HasLeftPerfectMatching ↔
      ∃ f : U → V, Function.Injective f ∧ ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (f u)) := by
  classical
  constructor
  · rintro ⟨M, hM, hU⟩
    have hex : ∀ u : U, ∃ v : V, M.Adj (Sum.inl u) (Sum.inr v) := fun u ↦ by
      obtain ⟨w, hw, -⟩ := hM (hU u)
      obtain ⟨v, rfl⟩ := hbip.mem_of_mem_adj ⟨u, rfl⟩ (M.adj_sub hw)
      exact ⟨v, hw⟩
    let f : U → V := fun u ↦ (hex u).choose
    have hf_spec : ∀ u : U, M.Adj (Sum.inl u) (Sum.inr (f u)) := fun u ↦ (hex u).choose_spec
    refine ⟨f, fun u₁ u₂ heq ↦ ?_, fun u ↦ M.adj_sub (hf_spec u)⟩
    have h₂ : M.Adj (Sum.inl u₂) (Sum.inr (f u₁)) := by
      rw [heq]
      exact hf_spec u₂
    exact Sum.inl.inj (hM.eq_of_adj_right (hf_spec u₁) h₂)
  · rintro ⟨f, hf, hadj⟩
    let M : G.Subgraph :=
      { verts := Set.range Sum.inl ∪ Set.range (fun u ↦ Sum.inr (f u))
        Adj := fun x y ↦ (∃ u, x = Sum.inl u ∧ y = Sum.inr (f u)) ∨
          (∃ u, y = Sum.inl u ∧ x = Sum.inr (f u))
        adj_sub := by
          rintro x y (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
          · exact hadj u
          · exact (hadj u).symm
        edge_vert := by
          rintro x y (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
          · exact Or.inl ⟨u, rfl⟩
          · exact Or.inr ⟨u, rfl⟩
        symm := ⟨fun _ _ h ↦ h.symm⟩ }
    refine ⟨M, ?_, fun u ↦ Or.inl ⟨u, rfl⟩⟩
    rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · refine ⟨Sum.inr (f u), Or.inl ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', hu', rfl⟩ | ⟨u', _, hy⟩)
      · cases Sum.inl.inj hu'
        rfl
      · cases hy
    · refine ⟨Sum.inl u, Or.inr ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', hy, _⟩ | ⟨u', rfl, hu'⟩)
      · cases hy
      · exact congrArg Sum.inl (hf (Sum.inr.inj hu').symm)

/-- If a finite bipartite graph on `U ⊕ V` admits a left-perfect matching, then
`Fintype.card U ≤ Fintype.card V`. -/
theorem HasLeftPerfectMatching.card_le {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (h : G.HasLeftPerfectMatching)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    Fintype.card U ≤ Fintype.card V := by
  obtain ⟨f, hf, _⟩ := (hasLeftPerfectMatching_iff_exists_injective G hbip).mp h
  exact Fintype.card_le_of_injective f hf

/-- Hall's marriage theorem for left-perfect matchings in finite bipartite graphs: `G` admits a
left-perfect matching if and only if every subset `S : Finset U` has at least `S.card` neighbors
in `V`. -/
theorem hasLeftPerfectMatching_iff_hall {U V : Type*} [Finite U] [Finite V]
    (G : SimpleGraph (U ⊕ V))
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G.HasLeftPerfectMatching ↔
      ∀ S : Finset U, S.card ≤ {v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)}.ncard := by
  classical
  cases nonempty_fintype V
  rw [hasLeftPerfectMatching_iff_exists_injective G hbip]
  let t : U → Finset V := fun u ↦ Finset.univ.filter fun v : V ↦ G.Adj (Sum.inl u) (Sum.inr v)
  have hiff : (∃ f : U → V, Function.Injective f ∧ ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (f u))) ↔
      ∃ f : U → V, Function.Injective f ∧ ∀ u : U, f u ∈ t u := by
    simp [t]
  rw [hiff, ← Finset.all_card_le_biUnion_card_iff_existsInjective' t]
  refine forall_congr' fun S ↦ ?_
  have hset : (S.biUnion t : Set V) = {v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)} := by
    ext v
    simp [t]
  rw [← hset, Set.ncard_coe_finset]

/-- Finset-neighborhood formulation of Hall's marriage theorem for left-perfect matchings when
`V` has decidable equality and `G.Adj` is decidable. -/
theorem hasLeftPerfectMatching_iff_hall_finset {U V : Type*} [Finite U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G.HasLeftPerfectMatching ↔
      ∀ S : Finset U, S.card ≤
        (S.biUnion fun u ↦ Finset.univ.filter fun v : V ↦ G.Adj (Sum.inl u) (Sum.inr v)).card := by
  rw [hasLeftPerfectMatching_iff_hall G hbip]
  refine forall_congr' fun S ↦ ?_
  have hset : ((S.biUnion fun u ↦ Finset.univ.filter fun v : V ↦
      G.Adj (Sum.inl u) (Sum.inr v) : Finset V) : Set V) =
      {v : V | ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)} := by
    ext v
    simp
  rw [← hset, Set.ncard_coe_finset]

/-- A realization `ω.toGraph` admits a left-perfect matching if and only if there is an injective
system of distinct representatives `f : Fin m → Fin n` with `f u ∈ (ω u).val` for every `u`. -/
theorem KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_exists_injective {m n k : ℕ}
    (ω : KLeftRegularConfig m n k) :
    ω.toGraph.HasLeftPerfectMatching ↔
      ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ u : Fin m, f u ∈ (ω u).val := by
  rw [hasLeftPerfectMatching_iff_exists_injective ω.toGraph ω.toGraph_isBipartiteWith]
  simp_rw [toGraph_adj_inl_inr]

/-- Hall's marriage theorem specialized to `ω.toGraph`: `ω.toGraph` admits a left-perfect
matching if and only if `S.card ≤ (S.biUnion fun u ↦ (ω u).val).card` for every
`S : Finset (Fin m)`. -/
theorem KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_hall {m n k : ℕ}
    (ω : KLeftRegularConfig m n k) :
    ω.toGraph.HasLeftPerfectMatching ↔
      ∀ S : Finset (Fin m), S.card ≤ (S.biUnion fun u ↦ (ω u).val).card := by
  rw [hasLeftPerfectMatching_iff_hall_finset ω.toGraph ω.toGraph_isBipartiteWith]
  refine forall_congr' fun S ↦ ?_
  have hbi : (S.biUnion fun u ↦ Finset.univ.filter fun v : Fin n ↦
      ω.toGraph.Adj (Sum.inl u) (Sum.inr v)) = S.biUnion fun u ↦ (ω u).val := by
    ext v
    simp
  rw [hbi]

/-- When `n < m`, no $k$-left-regular configuration on `Fin m ⊕ Fin n` admits a left-perfect
matching. -/
theorem KLeftRegularConfig.toGraph_not_hasLeftPerfectMatching_of_lt {m n k : ℕ} (hnm : n < m)
    (ω : KLeftRegularConfig m n k) :
    ¬ ω.toGraph.HasLeftPerfectMatching := by
  intro h
  have hle := h.card_le ω.toGraph_isBipartiteWith
  simp only [Fintype.card_fin] at hle
  omega

end LeftPerfectMatching

end SimpleGraph

namespace ProbabilityTheory

open MeasureTheory SimpleGraph

/-! ### 4. Uniform probabilistic model on $k$-left-regular bipartite graphs -/

section UniformModel

/-- The uniform probability mass function on $k$-element subsets of `Fin n`, defined whenever
`k ≤ n`. -/
noncomputable def kSubsetUniformPMF (n k : ℕ) (hkn : k ≤ n) : PMF (KSubset n k) :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card (KSubset n k) : ℝ≥0∞))⁻¹) (by
    have hne : Nonempty (KSubset n k) := nonempty_kSubset_iff.mpr hkn
    have hpos : 0 < Fintype.card (KSubset n k) := Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)])

/-- Every $k$-element subset `S : KSubset n k` has probability mass `(n.choose k : ℝ≥0∞)⁻¹` under
`kSubsetUniformPMF n k hkn`. -/
@[simp, grind =]
theorem kSubsetUniformPMF_apply (n k : ℕ) (hkn : k ≤ n) (S : KSubset n k) :
    kSubsetUniformPMF n k hkn S = (n.choose k : ℝ≥0∞)⁻¹ := by
  rw [kSubsetUniformPMF, PMF.ofFintype_apply, Fintype.card_kSubset]

/-- Singleton probability mass under the measure associated to `kSubsetUniformPMF n k hkn`. -/
theorem kSubsetUniformPMF_toMeasure_singleton (n k : ℕ) (hkn : k ≤ n) (S : KSubset n k) :
    (kSubsetUniformPMF n k hkn).toMeasure {S} = (n.choose k : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton S), kSubsetUniformPMF_apply]

/-- The uniform product probability measure on $k$-left-regular configurations
`KLeftRegularConfig m n k = Fin m → KSubset n k`, assigning independent uniform $k$-element
subsets of `Fin n` to each of the `m` left vertices. -/
noncomputable def kLeftRegularMeasure (m n k : ℕ) (hkn : k ≤ n) :
    Measure (KLeftRegularConfig m n k) :=
  Measure.pi fun _ : Fin m ↦ (kSubsetUniformPMF n k hkn).toMeasure

/-- `kLeftRegularMeasure m n k hkn` is a probability measure. -/
instance instIsProbabilityMeasureKLeftRegularMeasure (m n k : ℕ) (hkn : k ≤ n) :
    IsProbabilityMeasure (kLeftRegularMeasure m n k hkn) :=
  Measure.pi.instIsProbabilityMeasure _

/-- The marginal distribution of the `u`-th left neighborhood under `kLeftRegularMeasure` is the
uniform distribution on `KSubset n k`. -/
@[simp]
theorem map_eval_kLeftRegularMeasure (m n k : ℕ) (hkn : k ≤ n) (u : Fin m) :
    (kLeftRegularMeasure m n k hkn).map (Function.eval u) =
      (kSubsetUniformPMF n k hkn).toMeasure :=
  (measurePreserving_eval (fun _ : Fin m ↦ (kSubsetUniformPMF n k hkn).toMeasure) u).map_eq

/-- The `m` left-vertex neighborhood choices `ω ↦ ω u` are mutually independent under
`kLeftRegularMeasure m n k hkn`. -/
theorem iIndepFun_eval_kLeftRegularMeasure (m n k : ℕ) (hkn : k ≤ n) :
    iIndepFun (fun u (ω : KLeftRegularConfig m n k) ↦ ω u) (kLeftRegularMeasure m n k hkn) :=
  iIndepFun_pi (X := fun _ (S : KSubset n k) ↦ S) fun _ ↦ aemeasurable_id

/-- Every individual configuration `ω : KLeftRegularConfig m n k` has probability mass
`((n.choose k : ℝ≥0∞) ^ m)⁻¹` under `kLeftRegularMeasure m n k hkn`. -/
@[simp]
theorem kLeftRegularMeasure_singleton (m n k : ℕ) (hkn : k ≤ n)
    (ω : KLeftRegularConfig m n k) :
    kLeftRegularMeasure m n k hkn {ω} = ((n.choose k : ℝ≥0∞) ^ m)⁻¹ := by
  rw [kLeftRegularMeasure, Measure.pi_singleton]
  simp [ENNReal.inv_pow]

/-- Extended-nonnegative-real uniform counting formula for `kLeftRegularMeasure m n k hkn`. -/
theorem kLeftRegularMeasure_apply (m n k : ℕ) (hkn : k ≤ n)
    (A : Set (KLeftRegularConfig m n k)) [Fintype A] :
    kLeftRegularMeasure m n k hkn A =
      (A.toFinset.card : ℝ≥0∞) / ((n.choose k : ℝ≥0∞) ^ m) := by
  have hdecomp : (A.toFinset : Set (KLeftRegularConfig m n k)) =
      ⋃ ω ∈ A.toFinset, ({ω} : Set (KLeftRegularConfig m n k)) := by
    ext ω
    simp
  conv_lhs => rw [← Set.coe_toFinset A, hdecomp]
  rw [measure_biUnion_finset
    (fun ω₁ _ ω₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun ω _ ↦ measurableSet_singleton ω)]
  rw [Finset.sum_congr rfl (fun ω _ ↦ kLeftRegularMeasure_singleton m n k hkn ω),
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Uniform counting formula for the real-valued probability of an event
`A : Set (KLeftRegularConfig m n k)` under `kLeftRegularMeasure m n k hkn`. -/
theorem kLeftRegularMeasure_real_apply (m n k : ℕ) (hkn : k ≤ n)
    (A : Set (KLeftRegularConfig m n k)) [Fintype A] :
    (kLeftRegularMeasure m n k hkn).real A =
      (A.toFinset.card : ℝ) / ((n.choose k : ℝ) ^ m) := by
  rw [measureReal_def, kLeftRegularMeasure_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- Cardinality-free (`Set.ncard`) uniform counting formula for `kLeftRegularMeasure m n k hkn`. -/
theorem kLeftRegularMeasure_real_apply_ncard (m n k : ℕ) (hkn : k ≤ n)
    (A : Set (KLeftRegularConfig m n k)) :
    (kLeftRegularMeasure m n k hkn).real A =
      (A.ncard : ℝ) / ((n.choose k : ℝ) ^ m) := by
  classical
  rw [kLeftRegularMeasure_real_apply, ← Set.ncard_coe_finset, Set.coe_toFinset]

private lemma measurable_toGraph (m n k : ℕ) :
    Measurable (@KLeftRegularConfig.toGraph m n k) :=
  fun s _ ↦ (KLeftRegularConfig.toGraph ⁻¹' s).toFinite.measurableSet

private lemma measurableSet_simpleGraph {V : Type*} [Finite V] (E : Set (SimpleGraph V)) :
    MeasurableSet E := by
  cases nonempty_fintype V
  have hfin : Finite (SimpleGraph V) := Finite.of_injective _ SimpleGraph.edgeSet_injective
  have hsing : ∀ G : SimpleGraph V, MeasurableSet ({G} : Set (SimpleGraph V)) := by
    intro G
    have heq : ({G} : Set (SimpleGraph V)) =
        ⋂ (u : V) (v : V), (fun H : SimpleGraph V ↦ H.Adj u v) ⁻¹' {p : Prop | p ↔ G.Adj u v} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
        SimpleGraph.ext_iff, funext_iff, eq_iff_iff]
    rw [heq]
    exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
      (SimpleGraph.measurable_iff_adj.mp measurable_id u v) trivial
  have hms : MeasurableSingletonClass (SimpleGraph V) := ⟨hsing⟩
  exact E.toFinite.measurableSet

/-- The law of a uniform random $k$-left-regular bipartite simple graph on `Fin m ⊕ Fin n`,
defined as the pushforward of `kLeftRegularMeasure m n k hkn` along `KLeftRegularConfig.toGraph`.
-/
noncomputable def kLeftRegularGraphMeasure (m n k : ℕ) (hkn : k ≤ n) :
    Measure (SimpleGraph (Fin m ⊕ Fin n)) :=
  (kLeftRegularMeasure m n k hkn).map KLeftRegularConfig.toGraph

/-- `kLeftRegularGraphMeasure m n k hkn` is a probability measure. -/
instance instIsProbabilityMeasureKLeftRegularGraphMeasure (m n k : ℕ) (hkn : k ≤ n) :
    IsProbabilityMeasure (kLeftRegularGraphMeasure m n k hkn) := by
  unfold kLeftRegularGraphMeasure
  infer_instance

/-- Evaluation of `kLeftRegularGraphMeasure m n k hkn` on any set `E` of simple graphs via
preimage under `KLeftRegularConfig.toGraph`. -/
theorem kLeftRegularGraphMeasure_apply (m n k : ℕ) (hkn : k ≤ n)
    (E : Set (SimpleGraph (Fin m ⊕ Fin n))) :
    kLeftRegularGraphMeasure m n k hkn E =
      kLeftRegularMeasure m n k hkn (@KLeftRegularConfig.toGraph m n k ⁻¹' E) :=
  Measure.map_apply (measurable_toGraph m n k) (measurableSet_simpleGraph E)

/-- Uniform counting formula for the real-valued probability of a graph event
`E : Set (SimpleGraph (Fin m ⊕ Fin n))` under `kLeftRegularGraphMeasure m n k hkn`. -/
theorem kLeftRegularGraphMeasure_real_apply (m n k : ℕ) (hkn : k ≤ n)
    (E : Set (SimpleGraph (Fin m ⊕ Fin n)))
    [Fintype (@KLeftRegularConfig.toGraph m n k ⁻¹' E)] :
    (kLeftRegularGraphMeasure m n k hkn).real E =
      ((@KLeftRegularConfig.toGraph m n k ⁻¹' E).toFinset.card : ℝ) / ((n.choose k : ℝ) ^ m) := by
  rw [measureReal_def, kLeftRegularGraphMeasure_apply, ← measureReal_def,
    kLeftRegularMeasure_real_apply]

/-- Cardinality-free (`Set.ncard`) uniform counting formula for
`kLeftRegularGraphMeasure m n k hkn`. -/
theorem kLeftRegularGraphMeasure_real_apply_ncard (m n k : ℕ) (hkn : k ≤ n)
    (E : Set (SimpleGraph (Fin m ⊕ Fin n))) :
    (kLeftRegularGraphMeasure m n k hkn).real E =
      ((E ∩ Set.range (@KLeftRegularConfig.toGraph m n k)).ncard : ℝ) /
        ((n.choose k : ℝ) ^ m) := by
  rw [measureReal_def, kLeftRegularGraphMeasure_apply, ← measureReal_def,
    kLeftRegularMeasure_real_apply_ncard,
    ← Set.ncard_image_of_injective _ KLeftRegularConfig.injective_toGraph,
    Set.image_preimage_eq_inter_range]

/-- When `n < m`, the event of admitting a left-perfect matching has probability zero under
`kLeftRegularGraphMeasure m n k hkn`. -/
theorem kLeftRegularGraphMeasure_real_hasLeftPerfectMatching_eq_zero_of_lt (m n k : ℕ)
    (hkn : k ≤ n) (hnm : n < m) :
    (kLeftRegularGraphMeasure m n k hkn).real {G | G.HasLeftPerfectMatching} = 0 := by
  rw [kLeftRegularGraphMeasure_real_apply_ncard]
  have hemp : ({G : SimpleGraph (Fin m ⊕ Fin n) | G.HasLeftPerfectMatching} ∩
      Set.range (@KLeftRegularConfig.toGraph m n k)) = ∅ := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro hmatch ⟨ω, rfl⟩
    exact ω.toGraph_not_hasLeftPerfectMatching_of_lt hnm hmatch
  rw [hemp, Set.ncard_empty, Nat.cast_zero, zero_div]

end UniformModel

end ProbabilityTheory

namespace SimpleGraph

/-! ### 5. Concrete nontriviality and matching witnesses -/

section Witnesses

/-- `KLeftRegularConfig 2 3 2` is nontrivial (it has `(3.choose 2) ^ 2 = 9` configurations). -/
theorem nontrivial_kLeftRegularConfig_two_three_two : Nontrivial (KLeftRegularConfig 2 3 2) :=
  nontrivial_kLeftRegularConfig_iff.mpr (by decide)

/-- Explicit configuration in `KLeftRegularConfig 2 3 2` assigning `{0, 1}` to left vertex `0`
and `{1, 2}` to left vertex `1`. -/
def witnessLeftMatchingConfig : KLeftRegularConfig 2 3 2 :=
  fun u ↦ if u = 0 then ⟨{0, 1}, by decide⟩ else ⟨{1, 2}, by decide⟩

/-- The bipartite graph `witnessLeftMatchingConfig.toGraph` admits a left-perfect matching
(matching `0 ↦ 0` and `1 ↦ 2`). -/
theorem hasLeftPerfectMatching_witnessLeftMatchingConfig :
    witnessLeftMatchingConfig.toGraph.HasLeftPerfectMatching := by
  rw [witnessLeftMatchingConfig.toGraph_hasLeftPerfectMatching_iff_exists_injective]
  refine ⟨fun u ↦ if u = 0 then 0 else 2, ?_, ?_⟩
  · intro u₁ u₂ h
    fin_cases u₁ <;> fin_cases u₂ <;> simp_all
  · intro u
    fin_cases u <;> simp [witnessLeftMatchingConfig]

/-- Explicit configuration in `KLeftRegularConfig 3 2 2` assigning all of `Fin 2` to each of the
three left vertices. -/
def witnessNoLeftMatchingConfig : KLeftRegularConfig 3 2 2 :=
  fun _ ↦ ⟨Finset.univ, by decide⟩

/-- The bipartite graph `witnessNoLeftMatchingConfig.toGraph` admits no left-perfect matching
because `3 > 2`. -/
theorem not_hasLeftPerfectMatching_witnessNoLeftMatchingConfig :
    ¬ witnessNoLeftMatchingConfig.toGraph.HasLeftPerfectMatching :=
  witnessNoLeftMatchingConfig.toGraph_not_hasLeftPerfectMatching_of_lt (by decide)

/-- `KLeftRegularConfig 3 3 2` is nontrivial (it has `(3.choose 2) ^ 3 = 27` configurations). -/
theorem nontrivial_kLeftRegularConfig_three_three_two : Nontrivial (KLeftRegularConfig 3 3 2) :=
  nontrivial_kLeftRegularConfig_iff.mpr (by decide)

/-- Explicit configuration in `KLeftRegularConfig 3 3 2` where all three left vertices share the
identical `2`-element right neighborhood `{0, 1}`. -/
def witnessUniformNoLeftMatchingConfig : KLeftRegularConfig 3 3 2 :=
  fun _ ↦ ⟨{0, 1}, by decide⟩

/-- The bipartite graph `witnessUniformNoLeftMatchingConfig.toGraph` admits no left-perfect
matching by Hall's condition on `Finset.univ : Finset (Fin 3)` (size `3 > 2`). -/
theorem not_hasLeftPerfectMatching_witnessUniformNoLeftMatchingConfig :
    ¬ witnessUniformNoLeftMatchingConfig.toGraph.HasLeftPerfectMatching := by
  rw [witnessUniformNoLeftMatchingConfig.toGraph_hasLeftPerfectMatching_iff_hall]
  push Not
  refine ⟨Finset.univ, ?_⟩
  have hbi : (Finset.univ.biUnion fun u : Fin 3 ↦ (witnessUniformNoLeftMatchingConfig u).val) =
      ({0, 1} : Finset (Fin 3)) := by
    ext v
    simp [witnessUniformNoLeftMatchingConfig]
  rw [hbi]
  decide

end Witnesses

end SimpleGraph
