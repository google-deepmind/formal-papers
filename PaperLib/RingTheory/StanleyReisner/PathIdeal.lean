/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Path Ideals of Simple Graphs and Path Graphs

This module develops path ideals of simple graphs `G : SimpleGraph V` over arbitrary vertex types
`V` and commutative semirings or rings `R`, together with their explicit minimal monomial generating
sets on Mathlib's path graphs `SimpleGraph.pathGraph n` (`Fin n`), proved unconditionally under
standard Lean axioms:

1. **Path tuples (`SimpleGraph.IsPathTuple`)**:
   order-indexed `t`-tuples `f : Fin t → V` (`1 ≤ t`, injective, consecutive vertices adjacent in
   `G`), reversal invariance (`SimpleGraph.IsPathTuple.rev`), monotonicity, pushforward along
   injective graph homomorphisms, and equivalence with simple-graph paths `G.Walk` of length
   `t - 1` (`SimpleGraph.isPathTuple_iff_exists_isPath_walk`).
2. **Path ideals (`SimpleGraph.pathIdeal`)**:
   the ideal `G.pathIdeal R t` of `MvPolynomial V R` spanned by `∏ i : Fin t, X (f i)` over all
   `t`-path tuples `f` of `G`; squarefree monomiality, monomiality, total-degree homogeneity,
   radicality over reduced rings, monomial support criterion (`SimpleGraph.mem_pathIdeal_iff`),
   boundary cases `t = 0` (`⊥`), `t = 1` (`MvPolynomial.idealOfVars V R`), `t = 2`
   (`G.edgeIdeal R`), vanishing on edgeless graphs (`t ≥ 2`) and small vertex types
   (`Fintype.card V < t`), monotonicity, properness over `[Nontrivial R]`, uniform degree `t` of
   minimal monomial exponents, and functoriality under injective graph homomorphisms, embeddings,
   and isomorphisms.
3. **Path graphs (`SimpleGraph.pathGraph n`)**:
   contiguous segment exponents `SimpleGraph.pathSegmentExp` and monomials
   `SimpleGraph.pathSegmentMonomial`, classification of path tuples in `pathGraph n`
   (`SimpleGraph.isPathTuple_pathGraph_iff`), minimal monomial generating set
   `SimpleGraph.pathIdeal_pathGraph_eq_span`, antichain/uniqueness identification
   `SimpleGraph.minimalMonomialExponents_pathIdeal_pathGraph`,
   `SimpleGraph.minimalMonomialFinset_pathIdeal_pathGraph`, cardinality formula
   `SimpleGraph.card_minimalMonomialFinset_pathIdeal_pathGraph` (`n - t + 1`), and uniform
   generator degree `t`.
4. **Concrete examples on `pathGraph 4` over `ℚ`**:
   explicit evaluations for `t = 2` (edge ideal), `t = 3` (`Ideal.span {X 0 * X 1 * X 2,
   X 1 * X 2 * X 3}`, two minimal generators, nonzero), `t = 5` (`⊥`), and a counterexample
   showing that injectivity is necessary for functoriality (`P_3 → P_2`).

## Main definitions

- `SimpleGraph.IsPathTuple`: vertex-tuple model of simple paths of `t` vertices in `G`.
- `SimpleGraph.pathIdeal`: the `t`-path ideal `I_t(G)` in `MvPolynomial V R`.
- `SimpleGraph.pathSegmentExp`: exponent vector of a contiguous `t`-vertex subpath of
  `pathGraph n`.
- `SimpleGraph.pathSegmentMonomial`: squarefree monomial of a contiguous `t`-vertex subpath of
  `pathGraph n`.

## Main results

- `SimpleGraph.isPathTuple_zero_iff`, `SimpleGraph.isPathTuple_one`,
  `SimpleGraph.isPathTuple_two_iff`, `SimpleGraph.IsPathTuple.rev`,
  `SimpleGraph.IsPathTuple.mono`, `SimpleGraph.IsPathTuple.map`,
  `SimpleGraph.isPathTuple_iff_exists_isPath_walk`: characterizations and functoriality of
  path tuples.
- `SimpleGraph.prod_X_mem_pathIdeal_of_isPathTuple`,
  `SimpleGraph.isSquarefreeMonomialIdeal_pathIdeal`,
  `SimpleGraph.isMonomialIdeal_pathIdeal`, `SimpleGraph.isHomogeneous_pathIdeal`,
  `SimpleGraph.isRadical_pathIdeal`, `SimpleGraph.mem_pathIdeal_iff`,
  `SimpleGraph.monomial_one_mem_pathIdeal_iff`,
  `SimpleGraph.squarefreeMonomial_mem_pathIdeal_iff`,
  `SimpleGraph.pathIdeal_zero`, `SimpleGraph.pathIdeal_one_eq_idealOfVars`,
  `SimpleGraph.pathIdeal_two_eq_edgeIdeal`, `SimpleGraph.pathIdeal_bot_graph`,
  `SimpleGraph.pathIdeal_eq_bot_of_card_lt`, `SimpleGraph.pathIdeal_mono`,
  `SimpleGraph.pathIdeal_ne_top`,
  `SimpleGraph.degree_mem_minimalMonomialExponents_pathIdeal`,
  `SimpleGraph.pathIdeal_le_comap_rename`, `SimpleGraph.map_rename_pathIdeal_le`,
  `SimpleGraph.comap_rename_pathIdeal_of_embedding`,
  `SimpleGraph.map_rename_pathIdeal_of_iso`: algebraic and functorial properties of path ideals.
- `SimpleGraph.pathSegmentExp_apply`, `SimpleGraph.pathSegmentExp_degree`,
  `SimpleGraph.pathSegmentExp_injective`,
  `SimpleGraph.isAntichain_range_pathSegmentExp`,
  `SimpleGraph.pathSegmentMonomial_eq_monomial`,
  `SimpleGraph.pathSegmentMonomial_ne_zero`,
  `SimpleGraph.pathSegmentMonomial_mem_pathIdeal`,
  `SimpleGraph.pathSegmentMonomial_injective`,
  `SimpleGraph.isPathTuple_pathGraph_iff`,
  `SimpleGraph.IsPathTuple.range_eq_pathGraph`,
  `SimpleGraph.IsPathTuple.prod_X_eq_pathSegmentMonomial`,
  `SimpleGraph.pathIdeal_pathGraph_eq_span`,
  `SimpleGraph.pathIdeal_pathGraph_eq_bot_of_lt`,
  `SimpleGraph.minimalMonomialExponents_pathIdeal_pathGraph`,
  `SimpleGraph.minimalMonomialFinset_pathIdeal_pathGraph`,
  `SimpleGraph.card_minimalMonomialFinset_pathIdeal_pathGraph`,
  `SimpleGraph.degree_mem_minimalMonomialExponents_pathIdeal_pathGraph`: path ideals and
  minimal monomial bases of path graphs `pathGraph n`.
- `SimpleGraph.pathIdeal_pathGraph_four_two`,
  `SimpleGraph.pathIdeal_pathGraph_four_two_eq_span`,
  `SimpleGraph.pathIdeal_pathGraph_four_three`,
  `SimpleGraph.card_minimalMonomialFinset_pathIdeal_pathGraph_four_three`,
  `SimpleGraph.pathIdeal_pathGraph_four_three_ne_bot`,
  `SimpleGraph.pathIdeal_pathGraph_four_five`,
  `SimpleGraph.exists_not_map_rename_pathIdeal_le_of_noninjective`: `pathGraph 4` examples
  over `ℚ` and non-injective map counterexample.

## References

- A. Conca and E. De Negri, *M-Sequences, Graph Ideals, and Ladder Ideals of Linear Type*,
  J. Algebra **211** (1999), 599–624, doi:10.1006/jabr.1998.7740.
- J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics **260**, Springer,
  London, 2011, doi:10.1007/978-0-85729-106-6.
- R. H. Villarreal, *Monomial Algebras*, Pure and Applied Mathematics **238**, Marcel Dekker,
  New York, 2001, doi:10.1201/9780824746193.
* Jiawen Shan, Dancheng Lu, *Regularity of powers of path ideals of line graphs*,
  arXiv:2305.00670 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Path Tuples and Simple Walks -/

section PathTuples
variable {V : Type*}

/-- A `t`-tuple `f : Fin t → V` is a path tuple in `G` if `1 ≤ t`, `f` is injective, and
consecutive entries `f i` and `f (i + 1)` are adjacent in `G`. -/
@[expose] def IsPathTuple (G : SimpleGraph V) (t : ℕ) (f : Fin t → V) : Prop :=
  1 ≤ t ∧ Function.Injective f ∧
    ∀ (i : ℕ) (hi : i + 1 < t),
      G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩)

/-- Definitional formula for `SimpleGraph.IsPathTuple`. -/
lemma isPathTuple_def (G : SimpleGraph V) (t : ℕ) (f : Fin t → V) :
    G.IsPathTuple t f =
      (1 ≤ t ∧ Function.Injective f ∧
        ∀ (i : ℕ) (hi : i + 1 < t),
          G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩)) := (rfl)

/-- Membership/expansion characterization of `SimpleGraph.IsPathTuple`. -/
@[grind =] lemma isPathTuple_iff {G : SimpleGraph V} {t : ℕ} {f : Fin t → V} :
    G.IsPathTuple t f ↔
      1 ≤ t ∧ Function.Injective f ∧
        ∀ (i : ℕ) (hi : i + 1 < t),
          G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) := Iff.rfl

/-- No `0`-tuple is a path tuple (`1 ≤ 0` fails). -/
@[simp] theorem isPathTuple_zero_iff (G : SimpleGraph V) (f : Fin 0 → V) :
    G.IsPathTuple 0 f ↔ False := by
  rw [isPathTuple_iff]
  simp

/-- Every `1`-tuple `Fin 1 → V` is a path tuple in `G`. -/
@[simp] theorem isPathTuple_one (G : SimpleGraph V) (f : Fin 1 → V) :
    G.IsPathTuple 1 f := by
  refine ⟨le_rfl, fun a b _ ↦ Subsingleton.elim a b, fun i hi ↦ ?_⟩
  omega

/-- A `2`-tuple `f : Fin 2 → V` is a path tuple in `G` iff `G.Adj (f 0) (f 1)`. -/
@[simp] theorem isPathTuple_two_iff (G : SimpleGraph V) (f : Fin 2 → V) :
    G.IsPathTuple 2 f ↔ G.Adj (f 0) (f 1) := by
  refine ⟨fun h ↦ h.2.2 0 (by decide), fun hadj ↦ ⟨by decide, fun a b hab ↦ ?_, fun i hi ↦ ?_⟩⟩
  · fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hadj.ne hab)
    · exact False.elim (hadj.ne hab.symm)
    · rfl
  · obtain rfl : i = 0 := by omega
    exact hadj

/-- Reversing the order of a path tuple via `Fin.rev` yields a path tuple in `G`. -/
theorem IsPathTuple.rev {G : SimpleGraph V} {t : ℕ} {f : Fin t → V}
    (hf : G.IsPathTuple t f) : G.IsPathTuple t (f ∘ Fin.rev) := by
  refine ⟨hf.1, hf.2.1.comp Fin.rev_injective, fun i hi ↦ ?_⟩
  have hrev_adj : G.Adj (f ⟨t - 1 - (i + 1), by omega⟩) (f ⟨t - 1 - (i + 1) + 1, by omega⟩) :=
    hf.2.2 (t - 1 - (i + 1)) (by omega)
  have h1 : (⟨t - 1 - (i + 1), by omega⟩ : Fin t) = (⟨i + 1, hi⟩ : Fin t).rev :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have h2 : (⟨t - 1 - (i + 1) + 1, by omega⟩ : Fin t) =
      (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin t).rev :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [h1, h2] at hrev_adj
  exact hrev_adj.symm

/-- `SimpleGraph.IsPathTuple` is monotone with respect to graph inclusion. -/
theorem IsPathTuple.mono {G H : SimpleGraph V} (hGH : G ≤ H) {t : ℕ} {f : Fin t → V}
    (hf : G.IsPathTuple t f) : H.IsPathTuple t f :=
  ⟨hf.1, hf.2.1, fun i hi ↦ hGH (hf.2.2 i hi)⟩

/-- An injective graph homomorphism pushes path tuples forward. -/
theorem IsPathTuple.map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {φ : G →g H}
    (hφ : Function.Injective φ) {t : ℕ} {f : Fin t → V} (hf : G.IsPathTuple t f) :
    H.IsPathTuple t (φ ∘ f) :=
  ⟨hf.1, hφ.comp hf.2.1, fun i hi ↦ φ.map_rel (hf.2.2 i hi)⟩

/-- For `1 ≤ t`, `G.IsPathTuple t f` holds iff there is a `G`-path `p` from `f 0` to `f (t - 1)`
of length `t - 1` whose `i`-th vertex equals `f i` for all `i : Fin t`. -/
theorem isPathTuple_iff_exists_isPath_walk {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    {f : Fin t → V} :
    G.IsPathTuple t f ↔
      ∃ (p : G.Walk (f ⟨0, ht⟩) (f ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩)),
        p.IsPath ∧ p.length = t - 1 ∧ ∀ i : Fin t, p.getVert i.val = f i := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · let l : List V := List.ofFn f
    have hne : l ≠ [] := by
      rw [ne_eq, List.eq_nil_iff_length_eq_zero, List.length_ofFn]
      omega
    have hchain : l.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [l, List.length_ofFn] at hi
      simpa [l] using hf.2.2 i hi
    have hhead_pt : l.head hne = f ⟨0, ht⟩ := by
      rw [← List.getElem_zero (List.length_pos_of_ne_nil hne)]
      simp [l]
    have hlast_pt : l.getLast hne = f ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ := by
      rw [List.getLast_eq_getElem]
      simp [l]
    let p : G.Walk (f ⟨0, ht⟩) (f ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩) :=
      (Walk.ofSupport l hne hchain).copy hhead_pt hlast_pt
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [Walk.isPath_def]
      simpa [p, l, List.nodup_ofFn] using hf.2.1
    · simp [p, l]
    · intro i
      have hlen : i.val ≤ p.length := by
        simp only [p, Walk.length_copy, Walk.length_ofSupport, l, List.length_ofFn]
        omega
      rw [Walk.getVert_eq_support_getElem p hlen]
      simp [p, l]
  · rintro ⟨p, hp, hlen, hget⟩
    refine ⟨ht, fun a b hab ↦ ?_, fun i hi ↦ ?_⟩
    · have ha : a.val ≤ p.length := by omega
      have hb : b.val ≤ p.length := by omega
      have hval := hp.getVert_injOn ha hb (by simpa [hget] using hab)
      exact Fin.ext hval
    · have hadj := p.adj_getVert_succ (i := i) (by omega)
      have hi1 : p.getVert i = f ⟨i, Nat.lt_of_succ_lt hi⟩ := hget ⟨i, Nat.lt_of_succ_lt hi⟩
      have hi2 : p.getVert (i + 1) = f ⟨i + 1, hi⟩ := hget ⟨i + 1, hi⟩
      rwa [hi1, hi2] at hadj

end PathTuples

/-! ### 2. Path Ideals of Simple Graphs -/

section PathIdeal
variable {V : Type*}

/-- The `t`-path ideal of a simple graph `G : SimpleGraph V` over a commutative semiring `R`,
spanned by the squarefree monomials `∏ i : Fin t, X (f i)` over all `t`-path tuples `f` of `G`. -/
@[expose] noncomputable def pathIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V) (t : ℕ) :
    Ideal (MvPolynomial V R) :=
  Ideal.span {m : MvPolynomial V R |
    ∃ f : Fin t → V, G.IsPathTuple t f ∧ m = ∏ i : Fin t, MvPolynomial.X (f i)}

/-- Definitional formula for `SimpleGraph.pathIdeal`. -/
lemma pathIdeal_def (R : Type*) [CommSemiring R] (G : SimpleGraph V) (t : ℕ) :
    G.pathIdeal R t =
      Ideal.span {m : MvPolynomial V R |
        ∃ f : Fin t → V, G.IsPathTuple t f ∧ m = ∏ i : Fin t, MvPolynomial.X (f i)} := (rfl)

/-- If `G.IsPathTuple t f`, then `∏ i : Fin t, X (f i)` belongs to `G.pathIdeal R t`. -/
theorem prod_X_mem_pathIdeal_of_isPathTuple (R : Type*) [CommSemiring R] {G : SimpleGraph V}
    {t : ℕ} {f : Fin t → V} (hf : G.IsPathTuple t f) :
    ∏ i : Fin t, MvPolynomial.X (f i) ∈ G.pathIdeal R t :=
  Ideal.subset_span ⟨f, hf, rfl⟩

private lemma prod_X_eq_monomial {ι R : Type*} [CommSemiring R] {t : ℕ} (f : Fin t → ι) :
    ∏ i : Fin t, MvPolynomial.X (f i) =
      MvPolynomial.monomial (∑ i : Fin t, Finsupp.single (f i) 1) (1 : R) := by
  induction t with
  | zero =>
    rw [Fin.prod_univ_zero, Fin.sum_univ_zero, MvPolynomial.one_def]
  | succ t ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun i ↦ f i.succ),
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma prod_X_eq_squarefreeMonomial_map {ι R : Type*} [CommSemiring R] {t : ℕ}
    {f : Fin t → ι} (hf : Function.Injective f) :
    ∏ i : Fin t, (MvPolynomial.X (f i) : MvPolynomial ι R) =
      MvPolynomial.squarefreeMonomial R (Finset.univ.map ⟨f, hf⟩) := by
  rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_map, Function.Embedding.coeFn_mk]

/-- Every path ideal `G.pathIdeal R t` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_pathIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V)
    (t : ℕ) :
    MvPolynomial.IsSquarefreeMonomialIdeal (G.pathIdeal R t) := by
  rw [MvPolynomial.isSquarefreeMonomialIdeal_iff]
  refine ⟨{S : Finset V |
    ∃ (f : Fin t → V) (hf : G.IsPathTuple t f), S = Finset.univ.map ⟨f, hf.2.1⟩}, ?_⟩
  rw [pathIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨f, hf, hp⟩ ↦ ?_, fun ⟨S, ⟨f, hf, hS⟩, hp⟩ ↦ ?_⟩
  · refine ⟨Finset.univ.map ⟨f, hf.2.1⟩, ⟨f, hf, rfl⟩, ?_⟩
    rw [hp, prod_X_eq_squarefreeMonomial_map hf.2.1]
  · refine ⟨f, hf, ?_⟩
    rw [← hp, hS, prod_X_eq_squarefreeMonomial_map hf.2.1]

/-- Every path ideal `G.pathIdeal R t` is a monomial ideal. -/
theorem isMonomialIdeal_pathIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V) (t : ℕ) :
    MvPolynomial.IsMonomialIdeal (G.pathIdeal R t) :=
  (isSquarefreeMonomialIdeal_pathIdeal R G t).isMonomialIdeal

section Homogeneous
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every path ideal `G.pathIdeal R t` is homogeneous with respect to
`MvPolynomial.homogeneousSubmodule V R`. -/
theorem isHomogeneous_pathIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V) (t : ℕ) :
    (G.pathIdeal R t).IsHomogeneous (MvPolynomial.homogeneousSubmodule V R) :=
  (isSquarefreeMonomialIdeal_pathIdeal R G t).isHomogeneous

end Homogeneous

/-- Over any reduced commutative ring `R`, `G.pathIdeal R t` is a radical ideal. -/
theorem isRadical_pathIdeal (R : Type*) [CommRing R] [IsReduced R] (G : SimpleGraph V) (t : ℕ) :
    (G.pathIdeal R t).IsRadical :=
  (isSquarefreeMonomialIdeal_pathIdeal R G t).isRadical

private lemma pathIdeal_eq_span_monomial (R : Type*) [CommSemiring R] (G : SimpleGraph V)
    (t : ℕ) :
    G.pathIdeal R t =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        {α : V →₀ ℕ | ∃ f : Fin t → V, G.IsPathTuple t f ∧
          α = ∑ i : Fin t, Finsupp.single (f i) 1}) := by
  rw [pathIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨f, hf, hp⟩ ↦ ⟨∑ i : Fin t, Finsupp.single (f i) 1, ⟨f, hf, rfl⟩, ?_⟩,
    fun ⟨α, ⟨f, hf, hα⟩, hp⟩ ↦ ⟨f, hf, ?_⟩⟩
  · rw [hp, prod_X_eq_monomial]
  · rw [← hp, hα, prod_X_eq_monomial]

private lemma sum_single_one_le_iff {t : ℕ} {f : Fin t → V} (hf : Function.Injective f)
    {m : V →₀ ℕ} :
    (∑ i : Fin t, Finsupp.single (f i) 1) ≤ m ↔ ∀ i : Fin t, f i ∈ m.support := by
  classical
  have hsum : (∑ i : Fin t, Finsupp.single (f i) 1) =
      (Finset.univ.map ⟨f, hf⟩).sum fun v ↦ Finsupp.single v 1 := by
    rw [Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [hsum, MvPolynomial.finset_sum_single_one_le_iff]
  simp [Set.subset_def]

/-- Monomial support criterion for `G.pathIdeal R t`: `p ∈ G.pathIdeal R t` iff every exponent
`m ∈ p.support` contains the image of some `t`-path tuple of `G` in `m.support`. -/
@[grind =] theorem mem_pathIdeal_iff {R : Type*} [CommSemiring R] {G : SimpleGraph V} {t : ℕ}
    {p : MvPolynomial V R} :
    p ∈ G.pathIdeal R t ↔
      ∀ m ∈ p.support, ∃ g : Fin t → V, G.IsPathTuple t g ∧ ∀ i : Fin t, g i ∈ m.support := by
  rw [pathIdeal_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ ↦ ⟨?_, ?_⟩
  · rintro ⟨α, ⟨g, hg, rfl⟩, hle⟩
    exact ⟨g, hg, (sum_single_one_le_iff hg.2.1).mp hle⟩
  · rintro ⟨g, hg, hmem⟩
    exact ⟨∑ i : Fin t, Finsupp.single (g i) 1, ⟨g, hg, rfl⟩,
      (sum_single_one_le_iff hg.2.1).mpr hmem⟩

/-- Over `[Nontrivial R]`, `monomial α 1 ∈ G.pathIdeal R t` iff `α.support` contains the image of
some `t`-path tuple of `G`. -/
@[grind =] theorem monomial_one_mem_pathIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {t : ℕ} {α : V →₀ ℕ} :
    MvPolynomial.monomial α (1 : R) ∈ G.pathIdeal R t ↔
      ∃ g : Fin t → V, G.IsPathTuple t g ∧ ∀ i : Fin t, g i ∈ α.support := by
  classical
  rw [mem_pathIdeal_iff, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  simp

/-- Over `[Nontrivial R]`, `squarefreeMonomial R S ∈ G.pathIdeal R t` iff `S` contains the image
of some `t`-path tuple of `G`. -/
@[grind =] theorem squarefreeMonomial_mem_pathIdeal_iff (R : Type*) [CommSemiring R]
    [Nontrivial R] {G : SimpleGraph V} {t : ℕ} {S : Finset V} :
    MvPolynomial.squarefreeMonomial R S ∈ G.pathIdeal R t ↔
      ∃ g : Fin t → V, G.IsPathTuple t g ∧ ∀ i : Fin t, g i ∈ S := by
  simp only [mem_pathIdeal_iff, MvPolynomial.support_squarefreeMonomial, Finset.mem_singleton,
    forall_eq, MvPolynomial.support_finset_sum_single_one]

/-- The `0`-path ideal of any simple graph `G` is `⊥`. -/
@[simp, grind =] theorem pathIdeal_zero (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.pathIdeal R 0 = ⊥ := by
  rw [pathIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨f, hf, _⟩
  exact False.elim ((isPathTuple_zero_iff G f).mp hf)

/-- The `1`-path ideal of any simple graph `G` equals the coordinate-variable ideal
`MvPolynomial.idealOfVars V R`. -/
theorem pathIdeal_one_eq_idealOfVars (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.pathIdeal R 1 = MvPolynomial.idealOfVars V R := by
  rw [pathIdeal_def, MvPolynomial.idealOfVars]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_range, isPathTuple_one, true_and]
  refine ⟨fun ⟨f, hp⟩ ↦ ⟨f 0, by simpa [Fin.prod_univ_one] using hp.symm⟩,
    fun ⟨v, hp⟩ ↦ ⟨fun _ ↦ v, by simpa [Fin.prod_univ_one] using hp.symm⟩⟩

/-- The `2`-path ideal of any simple graph `G` coincides with its edge ideal `G.edgeIdeal R`. -/
theorem pathIdeal_two_eq_edgeIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.pathIdeal R 2 = G.edgeIdeal R := by
  rw [pathIdeal_def, edgeIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, isPathTuple_two_iff, Fin.prod_univ_two]
  refine ⟨fun ⟨f, hadj, hp⟩ ↦ ⟨f 0, f 1, hadj, hp⟩, fun ⟨u, v, hadj, hp⟩ ↦ ?_⟩
  refine ⟨fun i ↦ if i = 0 then u else v, ?_, ?_⟩
  · simpa using hadj
  · simpa using hp

/-- For `2 ≤ t`, the `t`-path ideal of the edgeless graph `⊥` is `⊥`. -/
theorem pathIdeal_bot_graph (R : Type*) [CommSemiring R] {t : ℕ} (ht : 2 ≤ t) :
    (⊥ : SimpleGraph V).pathIdeal R t = ⊥ := by
  rw [pathIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨f, hf, _⟩
  exact False.elim (hf.2.2 0 ht)

/-- When `[Fintype V]` and `Fintype.card V < t`, `G.pathIdeal R t = ⊥`. -/
theorem pathIdeal_eq_bot_of_card_lt (R : Type*) [CommSemiring R] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} (ht : Fintype.card V < t) : G.pathIdeal R t = ⊥ := by
  rw [pathIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨f, hf, _⟩
  have hle : t ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf.2.1
  omega

/-- `G ↦ G.pathIdeal R t` is monotone with respect to graph inclusion. -/
theorem pathIdeal_mono (R : Type*) [CommSemiring R] (t : ℕ) :
    Monotone (fun G : SimpleGraph V ↦ G.pathIdeal R t) :=
  fun _ _ hGH ↦ Ideal.span_mono fun _ ⟨f, hf, hm⟩ ↦ ⟨f, hf.mono hGH, hm⟩

/-- Over `[Nontrivial R]`, `G.pathIdeal R t` is always a proper ideal (`≠ ⊤`). -/
theorem pathIdeal_ne_top (R : Type*) [CommSemiring R] [Nontrivial R] (G : SimpleGraph V) (t : ℕ) :
    G.pathIdeal R t ≠ ⊤ := by
  intro htop
  have h1 : (MvPolynomial.monomial (0 : V →₀ ℕ) (1 : R)) ∈ G.pathIdeal R t := by
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, htop]
    exact Submodule.mem_top
  obtain ⟨g, hg, hmem⟩ := monomial_one_mem_pathIdeal_iff.mp h1
  have h0 := hmem ⟨0, hg.1⟩
  rw [Finsupp.support_zero] at h0
  exact Finset.notMem_empty _ h0

/-- Over `[Nontrivial R]`, every minimal monomial exponent of `G.pathIdeal R t` has total degree
`t`. -/
theorem degree_mem_minimalMonomialExponents_pathIdeal {R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {t : ℕ} {α : V →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents (G.pathIdeal R t)) :
    α.degree = t := by
  have hsub := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
    (pathIdeal_eq_span_monomial R G t) hα
  obtain ⟨f, _, rfl⟩ := hsub
  rw [map_sum]
  simp

section Functoriality
variable {W : Type*}

/-- An injective graph homomorphism `f : G →g H` satisfies
`G.pathIdeal R t ≤ (H.pathIdeal R t).comap (MvPolynomial.rename f).toRingHom`. -/
theorem pathIdeal_le_comap_rename (R : Type*) [CommSemiring R] {G : SimpleGraph V}
    {H : SimpleGraph W} {f : G →g H} (hf : Function.Injective f) (t : ℕ) :
    G.pathIdeal R t ≤ (H.pathIdeal R t).comap (MvPolynomial.rename f).toRingHom := by
  rw [pathIdeal_def, Ideal.span_le]
  rintro _ ⟨g, hg, rfl⟩
  change MvPolynomial.rename f (∏ i : Fin t, MvPolynomial.X (g i)) ∈ H.pathIdeal R t
  rw [map_prod]
  simp only [MvPolynomial.rename_X]
  exact prod_X_mem_pathIdeal_of_isPathTuple R (hg.map hf)

/-- An injective graph homomorphism `f : G →g H` maps `G.pathIdeal R t` into `H.pathIdeal R t`. -/
theorem map_rename_pathIdeal_le (R : Type*) [CommSemiring R] {G : SimpleGraph V}
    {H : SimpleGraph W} {f : G →g H} (hf : Function.Injective f) (t : ℕ) :
    Ideal.map (MvPolynomial.rename f).toRingHom (G.pathIdeal R t) ≤ H.pathIdeal R t :=
  Ideal.map_le_iff_le_comap.mpr (pathIdeal_le_comap_rename R hf t)

/-- Contracting `H.pathIdeal R t` along an induced-subgraph embedding `f : G ↪g H` recovers
`G.pathIdeal R t`. -/
theorem comap_rename_pathIdeal_of_embedding (R : Type*) [CommSemiring R] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) (t : ℕ) :
    (H.pathIdeal R t).comap (MvPolynomial.rename f).toRingHom = G.pathIdeal R t := by
  classical
  refine le_antisymm ?_ (pathIdeal_le_comap_rename R (f := f.toHom) f.injective t)
  intro p hp
  rw [mem_pathIdeal_iff]
  intro m hm
  have hmem_supp : Finsupp.mapDomain f m ∈ (MvPolynomial.rename f p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain f f.injective]
    exact MvPolynomial.mem_support_iff.mp hm
  obtain ⟨h, hh, hh_supp⟩ := (mem_pathIdeal_iff.mp hp) (Finsupp.mapDomain f m) hmem_supp
  have hex : ∀ i : Fin t, ∃ v ∈ m.support, f v = h i := fun i ↦ by
    have hsub := Finsupp.mapDomain_support (hh_supp i)
    simpa [Finset.mem_image] using hsub
  let g : Fin t → V := fun i ↦ Classical.choose (hex i)
  have hg_mem : ∀ i : Fin t, g i ∈ m.support := fun i ↦ (Classical.choose_spec (hex i)).1
  have hg_eq : ∀ i : Fin t, f (g i) = h i := fun i ↦ (Classical.choose_spec (hex i)).2
  refine ⟨g, ⟨hh.1, fun i j hij ↦ hh.2.1 ?_, fun i hi ↦ ?_⟩, hg_mem⟩
  · rw [← hg_eq i, ← hg_eq j, hij]
  · rw [← f.map_rel_iff, hg_eq, hg_eq]
    exact hh.2.2 i hi

/-- A graph isomorphism `e : G ≃g H` maps `G.pathIdeal R t` onto `H.pathIdeal R t`. -/
theorem map_rename_pathIdeal_of_iso (R : Type*) [CommSemiring R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    Ideal.map (MvPolynomial.rename e).toRingHom (G.pathIdeal R t) = H.pathIdeal R t := by
  refine le_antisymm (map_rename_pathIdeal_le R (f := e.toHom) e.injective t) ?_
  have hcomp : ((MvPolynomial.rename (R := R) e).comp (MvPolynomial.rename e.symm)) =
      AlgHom.id R (MvPolynomial W R) := by
    rw [MvPolynomial.rename_comp_rename]
    have hfun : (e : V → W) ∘ (e.symm : W → V) = id := funext e.apply_symm_apply
    rw [hfun, MvPolynomial.rename_id]
  have hring : ((MvPolynomial.rename (R := R) e).toRingHom.comp
      (MvPolynomial.rename e.symm).toRingHom) = RingHom.id (MvPolynomial W R) :=
    congrArg AlgHom.toRingHom hcomp
  calc H.pathIdeal R t
      = Ideal.map (RingHom.id _) (H.pathIdeal R t) := (Ideal.map_id _).symm
    _ = Ideal.map (MvPolynomial.rename e).toRingHom
          (Ideal.map (MvPolynomial.rename e.symm).toRingHom (H.pathIdeal R t)) := by
        rw [Ideal.map_map, hring]
    _ ≤ Ideal.map (MvPolynomial.rename e).toRingHom (G.pathIdeal R t) :=
        Ideal.map_mono (map_rename_pathIdeal_le R (f := e.symm.toHom) e.symm.injective t)

end Functoriality

end PathIdeal

/-! ### 3. Path Ideals of Path (Line) Graphs `SimpleGraph.pathGraph n` -/

section PathGraph

/-- Exponent vector of the contiguous `t`-vertex subpath starting at `k` in `pathGraph n`. -/
@[expose] noncomputable def pathSegmentExp {n t : ℕ} (ht : t ≤ n) (k : Fin (n - t + 1)) :
    Fin n →₀ ℕ :=
  ∑ j : Fin t, Finsupp.single ⟨k.val + j.val, by omega⟩ 1

/-- Definitional formula for `SimpleGraph.pathSegmentExp`. -/
lemma pathSegmentExp_def {n t : ℕ} (ht : t ≤ n) (k : Fin (n - t + 1)) :
    pathSegmentExp ht k = ∑ j : Fin t, Finsupp.single ⟨k.val + j.val, by omega⟩ 1 := (rfl)

/-- Coordinate evaluation of `SimpleGraph.pathSegmentExp`: `1` on `[k, k + t)` and `0` elsewhere. -/
@[simp, grind =] lemma pathSegmentExp_apply {n t : ℕ} (ht : t ≤ n) (k : Fin (n - t + 1))
    (i : Fin n) :
    pathSegmentExp ht k i = if k.val ≤ i.val ∧ i.val < k.val + t then 1 else 0 := by
  have hsum : (∑ j : Fin t, Finsupp.single (⟨k.val + j.val, by omega⟩ : Fin n) 1) i =
      ∑ j : Fin t, (Finsupp.single (⟨k.val + j.val, by omega⟩ : Fin n) 1) i :=
    map_sum (FunLike.evalLinearMap ℕ (Fin n →₀ ℕ) i) _ Finset.univ
  rw [pathSegmentExp_def, hsum]
  split_ifs with h
  · let j₀ : Fin t := ⟨i.val - k.val, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hij : (⟨k.val + j₀.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j₀]; omega)
      rw [hij, Finsupp.single_eq_same]
    · intro j _ hne
      have hij : (⟨k.val + j.val, by omega⟩ : Fin n) ≠ i := by
        intro heq
        apply hne
        have hval : k.val + j.val = i.val := congrArg Fin.val heq
        exact Fin.ext (by dsimp [j₀]; omega)
      rw [Finsupp.single_eq_of_ne hij.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j₀))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij : (⟨k.val + j.val, by omega⟩ : Fin n) ≠ i := by
      intro heq
      apply h
      have hval : k.val + j.val = i.val := congrArg Fin.val heq
      exact ⟨by omega, by omega⟩
    rw [Finsupp.single_eq_of_ne hij.symm]

/-- The total degree of `pathSegmentExp ht k` is `t`. -/
@[simp, grind =] theorem pathSegmentExp_degree {n t : ℕ} (ht : t ≤ n) (k : Fin (n - t + 1)) :
    (pathSegmentExp ht k).degree = t := by
  rw [pathSegmentExp_def, map_sum]
  simp

private lemma eq_of_pathSegmentExp_le {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n)
    {k₁ k₂ : Fin (n - t + 1)} (hle : pathSegmentExp ht k₁ ≤ pathSegmentExp ht k₂) :
    k₁ = k₂ := by
  have hle₁ := hle ⟨k₁.val, by omega⟩
  have hle₂ := hle ⟨k₁.val + (t - 1), by omega⟩
  simp only [pathSegmentExp_apply] at hle₁ hle₂
  have h₁ : 1 ≤ (if k₂.val ≤ k₁.val ∧ k₁.val < k₂.val + t then 1 else 0) := by
    have : k₁.val ≤ k₁.val ∧ k₁.val < k₁.val + t := ⟨le_rfl, by omega⟩
    simpa [this] using hle₁
  have h₂ : 1 ≤ (if k₂.val ≤ k₁.val + (t - 1) ∧ k₁.val + (t - 1) < k₂.val + t then 1 else 0) := by
    have : k₁.val ≤ k₁.val + (t - 1) ∧ k₁.val + (t - 1) < k₁.val + t := ⟨by omega, by omega⟩
    simpa [this] using hle₂
  split_ifs at h₁ with hk₁ <;> [skip; omega]
  split_ifs at h₂ with hk₂ <;> [skip; omega]
  exact Fin.ext (by omega)

/-- For `1 ≤ t`, `pathSegmentExp ht` is injective on `Fin (n - t + 1)`. -/
theorem pathSegmentExp_injective {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) :
    Function.Injective (pathSegmentExp ht) :=
  fun _ _ heq ↦ eq_of_pathSegmentExp_le ht1 ht heq.le

/-- For `1 ≤ t`, `Set.range (pathSegmentExp ht)` is an antichain under coordinatewise `≤`. -/
theorem isAntichain_range_pathSegmentExp {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) :
    IsAntichain (· ≤ ·) (Set.range (pathSegmentExp ht)) := by
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne hle
  exact hne (congrArg (pathSegmentExp ht) (eq_of_pathSegmentExp_le ht1 ht hle))

/-- Squarefree monomial `∏ j : Fin t, X (k + j)` of a contiguous `t`-vertex subpath of
`pathGraph n`. -/
@[expose] noncomputable def pathSegmentMonomial (R : Type*) [CommSemiring R] {n t : ℕ}
    (ht : t ≤ n) (k : Fin (n - t + 1)) : MvPolynomial (Fin n) R :=
  ∏ j : Fin t, MvPolynomial.X ⟨k.val + j.val, by omega⟩

/-- Definitional formula for `SimpleGraph.pathSegmentMonomial`. -/
lemma pathSegmentMonomial_def (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n)
    (k : Fin (n - t + 1)) :
    pathSegmentMonomial R ht k = ∏ j : Fin t, MvPolynomial.X ⟨k.val + j.val, by omega⟩ := (rfl)

/-- `pathSegmentMonomial R ht k` equals `MvPolynomial.monomial (pathSegmentExp ht k) 1`. -/
theorem pathSegmentMonomial_eq_monomial (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n)
    (k : Fin (n - t + 1)) :
    pathSegmentMonomial R ht k = MvPolynomial.monomial (pathSegmentExp ht k) 1 := by
  rw [pathSegmentMonomial_def, pathSegmentExp_def, prod_X_eq_monomial]

/-- Over `[Nontrivial R]`, `pathSegmentMonomial R ht k ≠ 0`. -/
theorem pathSegmentMonomial_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] {n t : ℕ}
    (ht : t ≤ n) (k : Fin (n - t + 1)) :
    pathSegmentMonomial R ht k ≠ 0 := by
  rw [pathSegmentMonomial_eq_monomial]
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff (pathSegmentExp ht k)) h0
  simp at hc

/-- For `1 ≤ t ≤ n`, every `pathSegmentMonomial R ht k` belongs to `(pathGraph n).pathIdeal R t`. -/
theorem pathSegmentMonomial_mem_pathIdeal (R : Type*) [CommSemiring R] {n t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ n) (k : Fin (n - t + 1)) :
    pathSegmentMonomial R ht k ∈ (pathGraph n).pathIdeal R t := by
  let f : Fin t → Fin n := fun j ↦ ⟨k.val + j.val, by omega⟩
  have hf : (pathGraph n).IsPathTuple t f := by
    refine ⟨ht1, fun a b hab ↦ Fin.ext ?_, fun i hi ↦ ?_⟩
    · have hval : (f a).val = (f b).val := congrArg Fin.val hab
      dsimp [f] at hval
      omega
    · rw [pathGraph_adj]
      left
      dsimp [f]
      omega
  exact prod_X_mem_pathIdeal_of_isPathTuple R hf

/-- Over `[Nontrivial R]` and `1 ≤ t`, `pathSegmentMonomial R ht` is injective on
`Fin (n - t + 1)`. -/
theorem pathSegmentMonomial_injective (R : Type*) [CommSemiring R] [Nontrivial R] {n t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) :
    Function.Injective (pathSegmentMonomial R ht) := by
  intro k₁ k₂ heq
  rw [pathSegmentMonomial_eq_monomial, pathSegmentMonomial_eq_monomial] at heq
  exact pathSegmentExp_injective ht1 ht (MvPolynomial.monomial_left_injective one_ne_zero heq)

private lemma pathGraph_tuple_step_fwd {n t : ℕ} {f : Fin t → Fin n}
    (hf : (pathGraph n).IsPathTuple t f) (ht2 : 2 ≤ t)
    (h01 : (f ⟨0, hf.1⟩).val + 1 = (f ⟨1, ht2⟩).val) :
    ∀ (i : ℕ) (hi : i < t), (f ⟨i, hi⟩).val = (f ⟨0, hf.1⟩).val + i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rcases i with _ | _ | i
    · simp
    · simpa using h01.symm
    · have ih₁ := ih (i + 1) (by omega) (by omega)
      have ih₀ := ih i (by omega) (by omega)
      have hadj := pathGraph_adj.mp (hf.2.2 (i + 1) hi)
      rcases hadj with hinc | hdec
      · omega
      · have heq : (f ⟨i, by omega⟩).val = (f ⟨i + 1 + 1, hi⟩).val := by omega
        have hfin := hf.2.1 (Fin.ext heq)
        have hval := congrArg Fin.val hfin
        dsimp at hval
        omega

private lemma pathGraph_tuple_step_bwd {n t : ℕ} {f : Fin t → Fin n}
    (hf : (pathGraph n).IsPathTuple t f) (ht2 : 2 ≤ t)
    (h10 : (f ⟨1, ht2⟩).val + 1 = (f ⟨0, hf.1⟩).val) :
    ∀ (i : ℕ) (hi : i < t), (f ⟨i, hi⟩).val + i = (f ⟨0, hf.1⟩).val := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rcases i with _ | _ | i
    · simp
    · simpa using h10
    · have ih₁ := ih (i + 1) (by omega) (by omega)
      have ih₀ := ih i (by omega) (by omega)
      have hadj := pathGraph_adj.mp (hf.2.2 (i + 1) hi)
      rcases hadj with hinc | hdec
      · have heq : (f ⟨i + 1 + 1, hi⟩).val = (f ⟨i, by omega⟩).val := by omega
        have hfin := hf.2.1 (Fin.ext heq)
        have hval := congrArg Fin.val hfin
        dsimp at hval
        omega
      · omega

/-- Characterization of `t`-path tuples in `pathGraph n` for `1 ≤ t`: they are precisely the
increasing or decreasing contiguous subsegments `k, k + 1, ..., k + t - 1` (`k : Fin (n - t + 1)`).
-/
theorem isPathTuple_pathGraph_iff {n t : ℕ} (ht1 : 1 ≤ t) {f : Fin t → Fin n} :
    (pathGraph n).IsPathTuple t f ↔
      t ≤ n ∧ ∃ k : Fin (n - t + 1),
        (∀ j : Fin t, (f j).val = k.val + j.val) ∨
          (∀ j : Fin t, (f j).val = k.val + (t - 1 - j.val)) := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have htn : t ≤ n := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf.2.1
    by_cases ht2 : 2 ≤ t
    · rcases pathGraph_adj.mp (hf.2.2 0 ht2) with h01 | h10
      · have hstep := pathGraph_tuple_step_fwd hf ht2 h01
        have hlast := hstep (t - 1) (by omega)
        let k : Fin (n - t + 1) := ⟨(f ⟨0, ht1⟩).val, by omega⟩
        refine ⟨htn, k, Or.inl fun j ↦ ?_⟩
        exact hstep j.val j.isLt
      · have hstep := pathGraph_tuple_step_bwd hf ht2 h10
        have hlast := hstep (t - 1) (by omega)
        let k : Fin (n - t + 1) := ⟨(f ⟨t - 1, by omega⟩).val, by omega⟩
        refine ⟨htn, k, Or.inr fun j ↦ ?_⟩
        have hj : (f j).val + j.val = (f ⟨0, ht1⟩).val := hstep j.val j.isLt
        dsimp [k]
        omega
    · let k : Fin (n - t + 1) := ⟨(f ⟨0, ht1⟩).val, by omega⟩
      refine ⟨htn, k, Or.inl fun j ↦ ?_⟩
      have hj0 : j = ⟨0, ht1⟩ := Fin.ext (by omega)
      rw [hj0]
      simp [k]
  · rintro ⟨_, k, hdir⟩
    refine ⟨ht1, fun a b hab ↦ Fin.ext ?_, fun i hi ↦ ?_⟩
    · rcases hdir with hfwd | hbwd
      · have ha := hfwd a; have hb := hfwd b; omega
      · have ha := hbwd a; have hb := hbwd b; omega
    · rw [pathGraph_adj]
      rcases hdir with hfwd | hbwd
      · left
        rw [hfwd ⟨i, Nat.lt_of_succ_lt hi⟩, hfwd ⟨i + 1, hi⟩]
        dsimp
        omega
      · right
        rw [hbwd ⟨i, Nat.lt_of_succ_lt hi⟩, hbwd ⟨i + 1, hi⟩]
        dsimp
        omega

/-- Every `t`-path tuple in `pathGraph n` has range equal to a contiguous interval
`{k, k + 1, ..., k + t - 1}`. -/
theorem IsPathTuple.range_eq_pathGraph {n t : ℕ} {f : Fin t → Fin n}
    (hf : (pathGraph n).IsPathTuple t f) :
    ∃ (ht : t ≤ n) (k : Fin (n - t + 1)),
      Set.range f = Set.range (fun j : Fin t ↦ (⟨k.val + j.val, by omega⟩ : Fin n)) := by
  obtain ⟨htn, k, hdir⟩ := (isPathTuple_pathGraph_iff hf.1).mp hf
  refine ⟨htn, k, ?_⟩
  rcases hdir with hfwd | hbwd
  · have hfun : f = fun j : Fin t ↦ (⟨k.val + j.val, by omega⟩ : Fin n) :=
      funext fun j ↦ Fin.ext (hfwd j)
    rw [hfun]
  · have hfun : f = (fun j : Fin t ↦ (⟨k.val + j.val, by omega⟩ : Fin n)) ∘ Fin.rev :=
      funext fun j ↦ Fin.ext (by
        dsimp only [Function.comp_apply]
        rw [hbwd j]
        simp only [Fin.val_rev]
        omega)
    rw [hfun, Set.range_comp, Fin.rev_surjective.range_eq, Set.image_univ]

/-- The monomial `∏ i : Fin t, X (f i)` of any `t`-path tuple in `pathGraph n` equals
`pathSegmentMonomial R ht k` for some `ht : t ≤ n` and `k : Fin (n - t + 1)`. -/
theorem IsPathTuple.prod_X_eq_pathSegmentMonomial (R : Type*) [CommSemiring R] {n t : ℕ}
    {f : Fin t → Fin n} (hf : (pathGraph n).IsPathTuple t f) :
    ∃ (ht : t ≤ n) (k : Fin (n - t + 1)),
      ∏ i : Fin t, MvPolynomial.X (f i) = pathSegmentMonomial R ht k := by
  obtain ⟨htn, k, hdir⟩ := (isPathTuple_pathGraph_iff hf.1).mp hf
  refine ⟨htn, k, ?_⟩
  rcases hdir with hfwd | hbwd
  · rw [pathSegmentMonomial_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact congrArg MvPolynomial.X (Fin.ext (hfwd j))
  · rw [pathSegmentMonomial_def]
    have hfun : (fun i : Fin t ↦ (MvPolynomial.X (f i) : MvPolynomial (Fin n) R)) =
        fun i ↦ MvPolynomial.X ⟨k.val + i.rev.val, by omega⟩ :=
      funext fun i ↦ congrArg MvPolynomial.X (Fin.ext (by
        rw [hbwd i]
        simp only [Fin.val_rev]
        omega))
    rw [hfun]
    exact Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl

/-- For `1 ≤ t ≤ n`, `(pathGraph n).pathIdeal R t` is spanned by the contiguous segment monomials
`pathSegmentMonomial R ht k` (`k : Fin (n - t + 1)`). -/
theorem pathIdeal_pathGraph_eq_span (R : Type*) [CommSemiring R] {n t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ n) :
    (pathGraph n).pathIdeal R t = Ideal.span (Set.range (pathSegmentMonomial R ht)) := by
  refine le_antisymm ?_ ?_
  · rw [pathIdeal_def, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨_, k, hprod⟩ := hf.prod_X_eq_pathSegmentMonomial R
    rw [SetLike.mem_coe, hprod]
    exact Ideal.subset_span ⟨k, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact pathSegmentMonomial_mem_pathIdeal R ht1 ht k

/-- For `n < t`, the `t`-path ideal of `pathGraph n` is `⊥`. -/
theorem pathIdeal_pathGraph_eq_bot_of_lt (R : Type*) [CommSemiring R] {n t : ℕ} (ht : n < t) :
    (pathGraph n).pathIdeal R t = ⊥ :=
  pathIdeal_eq_bot_of_card_lt R (by simpa using ht)

/-- Over `[Nontrivial R]` and `1 ≤ t ≤ n`, the minimal monomial exponents of
`(pathGraph n).pathIdeal R t` are precisely `Set.range (pathSegmentExp ht)`. -/
theorem minimalMonomialExponents_pathIdeal_pathGraph (R : Type*) [CommSemiring R] [Nontrivial R]
    {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) :
    MvPolynomial.minimalMonomialExponents ((pathGraph n).pathIdeal R t) =
      Set.range (pathSegmentExp ht) := by
  refine ((isMonomialIdeal_pathIdeal R (pathGraph n) t).eq_minimalMonomialExponents_iff.mpr
    ⟨isAntichain_range_pathSegmentExp ht1 ht, ?_⟩).symm
  rw [pathIdeal_pathGraph_eq_span R ht1 ht, ← Set.range_comp]
  congr 1
  ext p
  simp [pathSegmentMonomial_eq_monomial]

/-- Over `[Nontrivial R]` and `1 ≤ t ≤ n`, `minimalMonomialFinset ((pathGraph n).pathIdeal R t)`
equals `Finset.univ.image (pathSegmentExp ht)`. -/
theorem minimalMonomialFinset_pathIdeal_pathGraph (R : Type*) [CommSemiring R] [Nontrivial R]
    {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) :
    MvPolynomial.minimalMonomialFinset ((pathGraph n).pathIdeal R t) =
      Finset.univ.image (pathSegmentExp ht) := by
  rw [← Finset.coe_inj, MvPolynomial.coe_minimalMonomialFinset, Finset.coe_image,
    Finset.coe_univ, Set.image_univ, minimalMonomialExponents_pathIdeal_pathGraph R ht1 ht]

/-- Over `[Nontrivial R]` and `1 ≤ t ≤ n`, the number of minimal monomial generators of
`(pathGraph n).pathIdeal R t` is `n - t + 1`. -/
theorem card_minimalMonomialFinset_pathIdeal_pathGraph (R : Type*) [CommSemiring R] [Nontrivial R]
    {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) :
    (MvPolynomial.minimalMonomialFinset ((pathGraph n).pathIdeal R t)).card = n - t + 1 := by
  rw [minimalMonomialFinset_pathIdeal_pathGraph R ht1 ht,
    Finset.card_image_of_injective _ (pathSegmentExp_injective ht1 ht),
    Finset.card_univ, Fintype.card_fin]

/-- Over `[Nontrivial R]`, every minimal monomial exponent of `(pathGraph n).pathIdeal R t` has
total degree `t`. -/
theorem degree_mem_minimalMonomialExponents_pathIdeal_pathGraph (R : Type*) [CommSemiring R]
    [Nontrivial R] {n t : ℕ} {α : Fin n →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents ((pathGraph n).pathIdeal R t)) :
    α.degree = t :=
  degree_mem_minimalMonomialExponents_pathIdeal hα

end PathGraph

/-! ### 4. Concrete Examples on `pathGraph 4` over `ℚ` -/

section Examples

/-- Over `ℚ`, the `2`-path ideal of `pathGraph 4` coincides with its edge ideal. -/
theorem pathIdeal_pathGraph_four_two :
    (pathGraph 4).pathIdeal ℚ 2 = (pathGraph 4).edgeIdeal ℚ :=
  pathIdeal_two_eq_edgeIdeal ℚ (pathGraph 4)

/-- Over `ℚ`, `(pathGraph 4).pathIdeal ℚ 2 = Ideal.span {X 0 * X 1, X 1 * X 2, X 2 * X 3}`. -/
theorem pathIdeal_pathGraph_four_two_eq_span :
    (pathGraph 4).pathIdeal ℚ 2 =
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1,
        MvPolynomial.X 1 * MvPolynomial.X 2,
        MvPolynomial.X 2 * MvPolynomial.X 3} : Set (MvPolynomial (Fin 4) ℚ)) := by
  have ht : (2 : ℕ) ≤ 4 := by decide
  rw [pathIdeal_pathGraph_eq_span ℚ (by decide : 1 ≤ 2) ht]
  congr 1
  ext p
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hp ↦ ?_⟩
  · fin_cases k
    · left; simpa [pathSegmentMonomial_def, Fin.prod_univ_two] using hk.symm
    · right; left; simpa [pathSegmentMonomial_def, Fin.prod_univ_two] using hk.symm
    · right; right; simpa [pathSegmentMonomial_def, Fin.prod_univ_two] using hk.symm
  · rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp [pathSegmentMonomial_def, Fin.prod_univ_two]⟩
    · exact ⟨1, by simp [pathSegmentMonomial_def, Fin.prod_univ_two]⟩
    · exact ⟨2, by simp [pathSegmentMonomial_def, Fin.prod_univ_two]⟩

/-- Over `ℚ`, `(pathGraph 4).pathIdeal ℚ 3 = Ideal.span {X 0 * X 1 * X 2, X 1 * X 2 * X 3}`. -/
theorem pathIdeal_pathGraph_four_three :
    (pathGraph 4).pathIdeal ℚ 3 =
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2,
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3} :
          Set (MvPolynomial (Fin 4) ℚ)) := by
  have ht : (3 : ℕ) ≤ 4 := by decide
  rw [pathIdeal_pathGraph_eq_span ℚ (by decide : 1 ≤ 3) ht]
  congr 1
  ext p
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hp ↦ ?_⟩
  · fin_cases k
    · left; simpa [pathSegmentMonomial_def, Fin.prod_univ_three, mul_assoc] using hk.symm
    · right; simpa [pathSegmentMonomial_def, Fin.prod_univ_three, mul_assoc] using hk.symm
  · rcases hp with rfl | rfl
    · exact ⟨0, by simp [pathSegmentMonomial_def, Fin.prod_univ_three, mul_assoc]⟩
    · exact ⟨1, by simp [pathSegmentMonomial_def, Fin.prod_univ_three, mul_assoc]⟩

/-- The minimal monomial generating set of `(pathGraph 4).pathIdeal ℚ 3` has cardinality `2`. -/
theorem card_minimalMonomialFinset_pathIdeal_pathGraph_four_three :
    (MvPolynomial.minimalMonomialFinset ((pathGraph 4).pathIdeal ℚ 3)).card = 2 := by
  simpa using card_minimalMonomialFinset_pathIdeal_pathGraph ℚ (n := 4) (t := 3)
    (by decide) (by decide)

/-- Over `ℚ`, `(pathGraph 4).pathIdeal ℚ 3` is nonzero (`≠ ⊥`). -/
theorem pathIdeal_pathGraph_four_three_ne_bot :
    (pathGraph 4).pathIdeal ℚ 3 ≠ ⊥ := by
  intro hbot
  have ht : (3 : ℕ) ≤ 4 := by decide
  have hmem := pathSegmentMonomial_mem_pathIdeal ℚ (by decide : 1 ≤ 3) ht 0
  rw [hbot, Ideal.mem_bot] at hmem
  exact pathSegmentMonomial_ne_zero ℚ ht 0 hmem

/-- Over `ℚ`, `(pathGraph 4).pathIdeal ℚ 5 = ⊥` since `4 < 5`. -/
theorem pathIdeal_pathGraph_four_five :
    (pathGraph 4).pathIdeal ℚ 5 = ⊥ :=
  pathIdeal_pathGraph_eq_bot_of_lt ℚ (by decide : 4 < 5)

/-- Counterexample showing that injectivity cannot be dropped in `map_rename_pathIdeal_le`:
folding `pathGraph 3` onto `pathGraph 2` via `0 ↦ 0, 1 ↦ 1, 2 ↦ 0` gives a non-injective graph
homomorphism that does not map `(pathGraph 3).pathIdeal ℚ 3` into
`(pathGraph 2).pathIdeal ℚ 3 = ⊥`. -/
theorem exists_not_map_rename_pathIdeal_le_of_noninjective :
    ∃ f : pathGraph 3 →g pathGraph 2,
      ¬ Ideal.map (MvPolynomial.rename f).toRingHom ((pathGraph 3).pathIdeal ℚ 3) ≤
        (pathGraph 2).pathIdeal ℚ 3 := by
  let f : pathGraph 3 →g pathGraph 2 :=
    { toFun := fun i ↦ if i.val = 1 then 1 else 0
      map_rel' := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj] }
  refine ⟨f, fun hle ↦ ?_⟩
  have hmem : pathSegmentMonomial ℚ (n := 3) (t := 3) (by decide) 0 ∈
      (pathGraph 3).pathIdeal ℚ 3 :=
    pathSegmentMonomial_mem_pathIdeal ℚ (by decide) (by decide) 0
  have hmap := hle (Ideal.mem_map_of_mem _ hmem)
  rw [pathIdeal_pathGraph_eq_bot_of_lt ℚ (by decide : 2 < 3), Ideal.mem_bot] at hmap
  have hval : MvPolynomial.rename f
      (pathSegmentMonomial ℚ (n := 3) (t := 3) (by decide) 0) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1 * MvPolynomial.X 0 := by
    simp [pathSegmentMonomial_def, Fin.prod_univ_three, f, mul_assoc]
  change MvPolynomial.rename f (pathSegmentMonomial ℚ (n := 3) (t := 3) (by decide) 0) = 0 at hmap
  rw [hval] at hmap
  have heval := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℚ))) hmap
  simp at heval

end Examples

end SimpleGraph

end
