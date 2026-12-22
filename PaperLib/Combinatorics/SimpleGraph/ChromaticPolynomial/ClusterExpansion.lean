module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial.RootedSubtrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Parameter.Deriv
import TauCeti.Analysis.Complex.Parameter.Series

/-!
# Zero-Free Disk and Second-Order Cluster Expansion of the Chromatic Polynomial

This module develops the reciprocal-variable reduced chromatic polynomial, the root-component
cluster recurrence on induced subgraphs, the Sokal–Borgs bounded-degree zero-free disk, and
Fadnavis's second-order logarithmic cluster expansion of the chromatic polynomial, proved under
standard Lean axioms:

1. **Reciprocal-variable reduced chromatic polynomial**: We define
   `SimpleGraph.reducedChromaticPolynomial` ($Q_G(Z) = \sum_{F \subseteq E(G)} (-1)^{|F|}
   Z^{|V| - c(V, F)} \in \mathbb{Z}[Z]$) without decidability typeclasses in its signature, prove
   $P_G(q) = q^{|V|} Q_G(z)$ whenever $q z = 1$, and compute $[Z^0] Q_G = 1$,
   $[Z^1] Q_G = -|E(G)|$, and $[Z^2] Q_G = \binom{|E(G)|}{2} - |\mathcal{K}_3(G)|$ unconditionally
   on $|V|$.
2. **Root-component recurrence and Sokal–Borgs zero-free disk**: Partitioning spanning edge subsets
   of $G[W]$ by the connected component of $u \in W$ yields an exact recurrence for $Q_{G[W]}(Z)$
   in terms of $\mu(G[S])$. Using $|\mu(G[S])| \le |\mathcal{T}(G[S])|$ and the bounded-degree
   rooted subtree generating bound proves
   $|Q_{G[W]}(z) / Q_{G[W \setminus \{u\}]}(z) - 1| \le 3 / 7$ for $|z| \le 4 / (35 \Delta)$,
   whence $P_G(q) \ne 0$ for complex $|q| \ge (35 / 4) \Delta$ and $P_G(q) > 0$ for real
   $q \ge (35 / 4) \Delta$.
3. **Holomorphic log telescoping and Fadnavis's second-order expansion**: Telescoping principal
   complex logarithms of single-vertex ratios constructs a holomorphic branch $L_G(z)$ of
   $\log Q_G(z)$ on $|z| \le 1 / (9 \Delta)$ bounded by $|V|$. Cauchy power-series bounds on
   $|z| \le 1 / (18 \Delta)$ and coefficient matching at $z = 0$ yield
   \[
     \left|\log\frac{P_G(q)}{q^{|V|}} - \left(-\frac{|E(G)|}{q}
       - \frac{|E(G)| / 2 + |\mathcal{K}_3(G)|}{q^2}\right)\right|
     \le \frac{1458\,\Delta^3\,|V|}{q^3}
   \]
   for real $q \ge 18 \Delta$, multiplicative exponential bounds, and witnesses on $K_3$ and $P_3$.

## Main declarations

- **Reduced chromatic polynomial and low-degree coefficients**:
  `SimpleGraph.reducedChromaticPolynomial`, `SimpleGraph.reducedChromaticPolynomial_def`,
  `SimpleGraph.reducedChromaticPolynomial_eq_sum_powerset`,
  `SimpleGraph.reducedChromaticPolynomial_of_isEmpty`,
  `SimpleGraph.reducedChromaticPolynomial_of_unique`, `SimpleGraph.reducedChromaticPolynomial_bot`,
  `SimpleGraph.Iso.reducedChromaticPolynomial_eq`,
  `SimpleGraph.aeval_chromaticPolynomial_eq_pow_mul_aeval_reducedChromaticPolynomial`,
  `SimpleGraph.aeval_chromaticPolynomial_eq_pow_mul_aeval_inv`,
  `SimpleGraph.coeff_reducedChromaticPolynomial_zero`,
  `SimpleGraph.coeff_reducedChromaticPolynomial_one`,
  `SimpleGraph.coeff_reducedChromaticPolynomial_two`.
- **Root-component recurrence and Sokal–Borgs zero-free disk**:
  `SimpleGraph.reducedChromaticPolynomial_induce_eq_add_sum`,
  `SimpleGraph.aeval_reducedChromaticPolynomial_ne_zero`,
  `SimpleGraph.aeval_reducedChromaticPolynomial_ne_zero_of_maxDegree_le`,
  `SimpleGraph.aeval_chromaticPolynomial_ne_zero`,
  `SimpleGraph.aeval_chromaticPolynomial_ne_zero_of_maxDegree_le`,
  `SimpleGraph.aeval_chromaticPolynomial_pos`,
  `SimpleGraph.aeval_chromaticPolynomial_pos_of_maxDegree_le`.
- **Second-order logarithmic cluster expansion and three-vertex witnesses**:
  `SimpleGraph.abs_log_aeval_chromaticPolynomial_div_pow_sub_le`,
  `SimpleGraph.exists_aeval_chromaticPolynomial_eq_pow_mul_exp`,
  `SimpleGraph.aeval_chromaticPolynomial_le_pow_mul_exp`,
  `SimpleGraph.pow_mul_exp_le_aeval_chromaticPolynomial`,
  `SimpleGraph.reducedChromaticPolynomial_top_fin_three`,
  `SimpleGraph.reducedChromaticPolynomial_pathGraph_three`,
  `SimpleGraph.aeval_chromaticPolynomial_top_lt_pathGraph_three_at_36`.

## References

* Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei Yan, *The sharp threshold for rainbow stackings of
  random edge‐colourings*, arXiv:2606.31376 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Reciprocal-Variable Reduced Chromatic Polynomial and Low-Degree Coefficients -/

section ReducedChromaticPolynomial

variable {V W : Type*}

/-- The **reciprocal-variable reduced chromatic polynomial**
$Q_G(Z) := \sum_{F \subseteq E(G)} (-1)^{|F|} Z^{|V| - c(V, F)} \in \mathbb{Z}[Z]$ of a finite
simple graph `G`, defined without decidability typeclasses in its signature. -/
noncomputable def reducedChromaticPolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℤ := by
  classical
  exact ∑ F ∈ G.edgeFinset.powerset,
    (-1 : Polynomial ℤ) ^ F.card * Polynomial.X ^ (Fintype.card V - spanningComponentCount F)

/-- Definitional unfolding of `SimpleGraph.reducedChromaticPolynomial` via `G.edgeSet.toFinite`. -/
theorem reducedChromaticPolynomial_def [Fintype V] (G : SimpleGraph V) :
    G.reducedChromaticPolynomial = ∑ F ∈ G.edgeSet.toFinite.toFinset.powerset,
      (-1 : Polynomial ℤ) ^ F.card *
        Polynomial.X ^ (Fintype.card V - spanningComponentCount F) := by
  classical
  unfold reducedChromaticPolynomial
  have h : G.edgeFinset = G.edgeSet.toFinite.toFinset := by ext e; simp
  rw [h]

/-- Expansion of `SimpleGraph.reducedChromaticPolynomial` over `G.edgeFinset.powerset` for any
`[Fintype G.edgeSet]` instance. -/
theorem reducedChromaticPolynomial_eq_sum_powerset [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.reducedChromaticPolynomial = ∑ F ∈ G.edgeFinset.powerset,
      (-1 : Polynomial ℤ) ^ F.card *
        Polynomial.X ^ (Fintype.card V - spanningComponentCount F) := by
  rw [reducedChromaticPolynomial_def]
  have h : G.edgeSet.toFinite.toFinset = G.edgeFinset := by ext e; simp
  rw [h]

private lemma coeff_reducedChromaticPolynomial_eq_sum_filter [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) :
    G.reducedChromaticPolynomial.coeff k =
      ∑ F ∈ G.edgeFinset.powerset with Fintype.card V - spanningComponentCount F = k,
        (-1 : ℤ) ^ F.card := by
  rw [reducedChromaticPolynomial_eq_sum_powerset, ← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hC : (-1 : Polynomial ℤ) ^ F.card = Polynomial.C ((-1 : ℤ) ^ F.card) := by simp
  rw [Polynomial.lcoeff_apply, hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h1 h2 h3
  · ring
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · ring

private lemma coeff_reducedChromaticPolynomial_of_le [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    G.reducedChromaticPolynomial.coeff k = (PaperLib.Combinatorics.chromaticPolynomial G).coeff
      (Fintype.card V - k) := by
  classical
  rw [coeff_reducedChromaticPolynomial_eq_sum_filter, chromaticPolynomial_eq_sum_powerset,
    ← Polynomial.lcoeff_apply, map_sum, Finset.sum_filter]
  symm
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hc_le : spanningComponentCount F ≤ Fintype.card V := by
    simpa using spanningComponentCount_anti (Finset.empty_subset F)
  have hC : (-1 : Polynomial ℤ) ^ F.card = Polynomial.C ((-1 : ℤ) ^ F.card) := by simp
  rw [Polynomial.lcoeff_apply, hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h1 h2
  · ring
  · omega
  · omega
  · ring

private lemma coeff_reducedChromaticPolynomial_of_gt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) :
    G.reducedChromaticPolynomial.coeff k = 0 := by
  classical
  rw [coeff_reducedChromaticPolynomial_eq_sum_filter]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  have h := (Finset.mem_filter.mp hF).2
  omega

/-- On an empty vertex type, `SimpleGraph.reducedChromaticPolynomial` is identically `1`. -/
@[simp, grind =]
theorem reducedChromaticPolynomial_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.reducedChromaticPolynomial = 1 := by
  classical
  have hE : G.edgeFinset = ∅ := by ext e; exact False.elim (IsEmpty.false e.out.1)
  rw [reducedChromaticPolynomial_eq_sum_powerset, hE]
  simp [Fintype.card_eq_zero]

/-- On a singleton vertex type, `SimpleGraph.reducedChromaticPolynomial` is identically `1`. -/
@[simp, grind =]
theorem reducedChromaticPolynomial_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    G.reducedChromaticPolynomial = 1 := by
  classical
  have hE : G.edgeFinset = ∅ := by
    ext e; induction e using Sym2.ind with | _ a b => simp [Subsingleton.elim a b]
  rw [reducedChromaticPolynomial_eq_sum_powerset, hE]; simp

/-- On the edgeless graph `⊥`, `SimpleGraph.reducedChromaticPolynomial` is identically `1`. -/
@[simp, grind =]
theorem reducedChromaticPolynomial_bot [Fintype V] :
    (⊥ : SimpleGraph V).reducedChromaticPolynomial = 1 := by
  rw [reducedChromaticPolynomial_eq_sum_powerset]; simp

/-- Isomorphic finite simple graphs have equal reduced chromatic polynomials. -/
theorem Iso.reducedChromaticPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.reducedChromaticPolynomial = H.reducedChromaticPolynomial := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  ext k
  by_cases hk : k ≤ Fintype.card V
  · classical
    rw [coeff_reducedChromaticPolynomial_of_le G hk,
      coeff_reducedChromaticPolynomial_of_le H (hcard ▸ hk), hcard,
      PaperLib.Combinatorics.chromaticPolynomial_eq e]
  · rw [coeff_reducedChromaticPolynomial_of_gt G (Nat.lt_of_not_ge hk),
      coeff_reducedChromaticPolynomial_of_gt H (hcard ▸ Nat.lt_of_not_ge hk)]

/-- **Reciprocal bridge for the chromatic polynomial**: over any commutative ring `R`, whenever
`q * z = 1`, evaluating `(PaperLib.Combinatorics.chromaticPolynomial G)` at `q` equals `q ^ |V|`
  times
`G.reducedChromaticPolynomial` evaluated at `z`. -/
theorem aeval_chromaticPolynomial_eq_pow_mul_aeval_reducedChromaticPolynomial {R : Type*}
    [Fintype V] [CommRing R] (G : SimpleGraph V) {q z : R} (hqz : q * z = 1) :
    Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) =
      q ^ Fintype.card V * Polynomial.aeval z G.reducedChromaticPolynomial := by
  classical
  rw [chromaticPolynomial_eq_sum_powerset, reducedChromaticPolynomial_eq_sum_powerset,
    map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X]
  have hc_le : spanningComponentCount F ≤ Fintype.card V := by
    simpa using spanningComponentCount_anti (Finset.empty_subset F)
  have hsplit : Fintype.card V = spanningComponentCount F +
      (Fintype.card V - spanningComponentCount F) := (Nat.add_sub_of_le hc_le).symm
  calc (-1 : R) ^ F.card * q ^ spanningComponentCount F
      = (-1 : R) ^ F.card * (q ^ spanningComponentCount F *
          (q * z) ^ (Fintype.card V - spanningComponentCount F)) := by rw [hqz, one_pow, mul_one]
    _ = (-1 : R) ^ F.card * ((q ^ spanningComponentCount F *
          q ^ (Fintype.card V - spanningComponentCount F)) *
          z ^ (Fintype.card V - spanningComponentCount F)) := by rw [mul_pow]; ring
    _ = q ^ Fintype.card V *
          ((-1 : R) ^ F.card * z ^ (Fintype.card V - spanningComponentCount F)) := by
      rw [← pow_add, ← hsplit]; ring

/-- Field specialization of `aeval_chromaticPolynomial_eq_pow_mul_aeval_reducedChromaticPolynomial`
for `q ≠ 0` and `z = q⁻¹`. -/
theorem aeval_chromaticPolynomial_eq_pow_mul_aeval_inv {K : Type*} [Fintype V] [Field K]
    (G : SimpleGraph V) {q : K} (hq : q ≠ 0) :
    Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) =
      q ^ Fintype.card V * Polynomial.aeval q⁻¹ G.reducedChromaticPolynomial :=
  aeval_chromaticPolynomial_eq_pow_mul_aeval_reducedChromaticPolynomial G (mul_inv_cancel₀ hq)

/-- The constant coefficient `[Z^0] Q_G(Z)` of `G.reducedChromaticPolynomial` equals `1`. -/
@[simp, grind =]
theorem coeff_reducedChromaticPolynomial_zero [Fintype V] (G : SimpleGraph V) :
    G.reducedChromaticPolynomial.coeff 0 = 1 := by
  rw [coeff_reducedChromaticPolynomial_of_le G (Nat.zero_le _), Nat.sub_zero,
    coeff_chromaticPolynomial_card_sub_zero]

/-- The linear coefficient `[Z^1] Q_G(Z)` of `G.reducedChromaticPolynomial` equals `-|E(G)|`
unconditionally on `|V|`. -/
theorem coeff_reducedChromaticPolynomial_one [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.reducedChromaticPolynomial.coeff 1 = -(G.edgeFinset.card : ℤ) := by
  by_cases hV : 1 ≤ Fintype.card V
  · classical
    have hco : PaperLib.Combinatorics.chromaticPolynomial G = G.chromaticPolynomial :=
      (SimpleGraph.eq_chromaticPolynomial_of_eval_natCast fun n ↦ by
        simpa [Nat.card_eq_fintype_card] using G.eval_chromaticPolynomial n).symm
    rw [coeff_reducedChromaticPolynomial_of_le G hV, hco,
      coeff_chromaticPolynomial_card_sub_one G hV]
  · rw [coeff_reducedChromaticPolynomial_of_gt G (by omega)]
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have hE : G.edgeFinset = ∅ := by ext e; exact False.elim (IsEmpty.false e.out.1)
    rw [hE]; simp

/-- The quadratic coefficient `[Z^2] Q_G(Z)` of `G.reducedChromaticPolynomial` equals
$\binom{|E(G)|}{2} - |\mathcal{K}_3(G)|$ unconditionally on `|V|`. -/
theorem coeff_reducedChromaticPolynomial_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] :
    G.reducedChromaticPolynomial.coeff 2 =
      (G.edgeFinset.card.choose 2 : ℤ) - ((G.cliqueFinset 3).card : ℤ) := by
  by_cases hV : 2 ≤ Fintype.card V
  · rw [coeff_reducedChromaticPolynomial_of_le G hV, coeff_chromaticPolynomial_card_sub_two G hV,
      ← card_cliqueFinset_eq_inducedSubgraphCopyCount_top G 3]
  · rw [coeff_reducedChromaticPolynomial_of_gt G (by omega)]
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hE : G.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ a b => simp [Subsingleton.elim a b]
    have hK : G.cliqueFinset 3 = ∅ := by
      ext K; simp only [mem_cliqueFinset_iff, Finset.notMem_empty, iff_false]
      intro h3; have := Finset.card_le_univ K; have := h3.card_eq; omega
    rw [hE, hK]; simp

end ReducedChromaticPolynomial

/-! ### 2. Root-Component Recurrence on Induced Subgraphs -/

section RootComponentRecurrence

variable {V : Type*}

private def embInduceEdge (U : Finset V) : Sym2 (U : Set V) ↪ Sym2 V :=
  ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

private noncomputable def induceEdgeFinset (G : SimpleGraph V) (U : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact (G.induce (U : Set V)).edgeFinset.map (embInduceEdge U)

private lemma mem_induceEdgeFinset {G : SimpleGraph V} {U : Finset V} {e : Sym2 V} :
    e ∈ induceEdgeFinset G U ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ U := by
  classical
  unfold induceEdgeFinset
  simp only [Finset.mem_map, mem_edgeFinset, embInduceEdge, Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with | _ a b =>
    refine ⟨he₀, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact a.property
    · exact b.property
  · rintro ⟨heG, hU⟩
    induction e using Sym2.ind with | _ a b =>
    exact ⟨s(⟨a, hU a (Sym2.mem_mk_left a b)⟩, ⟨b, hU b (Sym2.mem_mk_right a b)⟩), heG, rfl⟩

private noncomputable def subCompCount (U : Finset V) (F : Finset (Sym2 V)) : ℕ :=
  Nat.card ((fromEdgeSet (F : Set (Sym2 V))).induce (U : Set V)).ConnectedComponent

private lemma spanningComponentCount_eq_subCompCount_map (U : Finset V)
    (F₀ : Finset (Sym2 (U : Set V))) :
    spanningComponentCount F₀ = subCompCount U (F₀.map (embInduceEdge U)) := by
  rw [spanningComponentCount_def]
  unfold subCompCount
  have hgr : fromEdgeSet (F₀ : Set (Sym2 (U : Set V))) =
      (fromEdgeSet ((F₀.map (embInduceEdge U) : Finset (Sym2 V)) : Set (Sym2 V))).induce
        (U : Set V) := by
    ext x y
    simp only [fromEdgeSet_adj, induce_adj, Finset.mem_coe, Finset.mem_map, embInduceEdge,
      Function.Embedding.coeFn_mk, ne_eq, Subtype.ext_iff]
    refine ⟨fun ⟨hmem, hne⟩ ↦ ⟨⟨s(x, y), hmem, rfl⟩, hne⟩,
      fun ⟨⟨e₀, he₀, heq⟩, hne⟩ ↦ ⟨?_, hne⟩⟩
    have h1 : embInduceEdge U e₀ = embInduceEdge U s(x, y) := heq
    exact (embInduceEdge U).injective h1 ▸ he₀
  exact congrArg (fun H : SimpleGraph (U : Set V) ↦ Nat.card H.ConnectedComponent) hgr

private lemma sum_powerset_induceEdgeFinset {M : Type*} [AddCommMonoid M] (G : SimpleGraph V)
    (U : Finset V) [Fintype (G.induce (U : Set V)).edgeSet] (f : Finset (Sym2 V) → M) :
    ∑ F ∈ (induceEdgeFinset G U).powerset, f F =
      ∑ F₀ ∈ (G.induce (U : Set V)).edgeFinset.powerset, f (F₀.map (embInduceEdge U)) := by
  classical
  have hE : induceEdgeFinset G U =
      (G.induce (U : Set V)).edgeFinset.map (embInduceEdge U) := by
    unfold induceEdgeFinset; congr 1; ext e; simp
  rw [hE]
  symm
  refine Finset.sum_bij (fun F₀ _ ↦ F₀.map (embInduceEdge U))
    (fun _ hF₀ ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hF₀)))
    (fun _ _ _ _ heq ↦ Finset.map_injective (embInduceEdge U) heq) ?_ (fun _ _ ↦ rfl)
  intro F hF
  rw [Finset.mem_powerset] at hF
  refine ⟨(G.induce (U : Set V)).edgeFinset.filter (embInduceEdge U · ∈ F),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  ext e
  simp only [Finset.mem_map, Finset.mem_filter]
  refine ⟨?_, fun heF ↦ ?_⟩
  · rintro ⟨e₀, ⟨_, he₀F⟩, rfl⟩; exact he₀F
  · rcases Finset.mem_map.mp (hF heF) with ⟨e₀, he₀, heq⟩
    exact ⟨e₀, ⟨he₀, heq.symm ▸ heF⟩, heq⟩

private lemma reducedChromaticPolynomial_induce_eq_sum (G : SimpleGraph V) (U : Finset V) :
    (G.induce (U : Set V)).reducedChromaticPolynomial =
      ∑ F ∈ (induceEdgeFinset G U).powerset,
        (-1 : Polynomial ℤ) ^ F.card * Polynomial.X ^ (U.card - subCompCount U F) := by
  classical
  have hcard : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
  rw [reducedChromaticPolynomial_eq_sum_powerset, hcard, sum_powerset_induceEdgeFinset]
  refine Finset.sum_congr rfl fun F₀ _ ↦ ?_
  rw [Finset.card_map, spanningComponentCount_eq_subCompCount_map]

private lemma connectedSpanningAlternatingSum_induce_eq_sum (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).connectedSpanningAlternatingSum =
      ∑ F₁ ∈ (induceEdgeFinset G S).powerset with subCompCount S F₁ = 1,
        (-1 : ℤ) ^ F₁.card := by
  classical
  rw [connectedSpanningAlternatingSum_eq_sum_filter, Finset.sum_filter, Finset.sum_filter,
    sum_powerset_induceEdgeFinset]
  refine Finset.sum_congr rfl fun F₀ _ ↦ ?_
  rw [Finset.card_map, spanningComponentCount_eq_subCompCount_map]

private lemma reachable_induce_iff' {U : Finset V} {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ∀ v ∈ e, v ∈ U) (x y : (U : Set V)) :
    ((fromEdgeSet (F : Set (Sym2 V))).induce (U : Set V)).Reachable x y ↔
      (fromEdgeSet (F : Set (Sym2 V))).Reachable x.val y.val := by
  refine ⟨?_, fun ⟨p⟩ ↦ ?_⟩
  · rintro ⟨p⟩
    induction p with
    | nil => exact .rfl
    | cons hadj _ ih => exact Reachable.trans (SimpleGraph.Adj.reachable hadj) ih
  · suffices ∀ (a b : V), (fromEdgeSet (F : Set (Sym2 V))).Walk a b →
        ∀ (ha : a ∈ U) (hb : b ∈ U),
          ((fromEdgeSet (F : Set (Sym2 V))).induce (U : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
      this x.val y.val p x.property y.property
    intro a b q
    induction q with
    | nil => intro ha _; exact .rfl
    | @cons a c b hadj _ ih =>
      intro ha hb
      rcases (fromEdgeSet_adj _).mp hadj with ⟨hacF, _⟩
      have hc : c ∈ U := hF s(a, c) (Finset.mem_coe.mp hacF) c (Sym2.mem_mk_right a c)
      have hadj' : ((fromEdgeSet (F : Set (Sym2 V))).induce (U : Set V)).Adj ⟨a, ha⟩ ⟨c, hc⟩ :=
        hadj
      exact hadj'.reachable.trans (ih hc hb)

private lemma reachable_union_iff_of_sep [DecidableEq V] {S : Finset V} {F₁ F₂ : Finset (Sym2 V)}
    (hF₁ : ∀ e ∈ F₁, ∀ v ∈ e, v ∈ S) (hF₂ : ∀ e ∈ F₂, ∀ v ∈ e, v ∉ S)
    {x : V} (hx : x ∈ S) (y : V) :
    (fromEdgeSet (((F₁ ∪ F₂ : Finset (Sym2 V)) : Set (Sym2 V)))).Reachable x y ↔
      y ∈ S ∧ (fromEdgeSet (F₁ : Set (Sym2 V))).Reachable x y := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨_, hr⟩ ↦
    hr.mono (fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_left))⟩
  suffices ∀ (a b : V),
      (fromEdgeSet (((F₁ ∪ F₂ : Finset (Sym2 V)) : Set (Sym2 V)))).Walk a b →
      a ∈ S → b ∈ S ∧ (fromEdgeSet (F₁ : Set (Sym2 V))).Reachable a b from this x y p hx
  intro a b q
  induction q with
  | nil => intro ha; exact ⟨ha, .rfl⟩
  | @cons a c b hadj _ ih =>
    intro ha
    rcases (fromEdgeSet_adj _).mp hadj with ⟨hac, hac_ne⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hac) with h1 | h2
    · have hc : c ∈ S := hF₁ s(a, c) h1 c (Sym2.mem_mk_right a c)
      rcases ih hc with ⟨hbS, hcb⟩
      have hadj₁ : (fromEdgeSet (F₁ : Set (Sym2 V))).Adj a c :=
        (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr h1, hac_ne⟩
      exact ⟨hbS, hadj₁.reachable.trans hcb⟩
    · exact absurd ha (hF₂ s(a, c) h2 a (Sym2.mem_mk_left a c))

private lemma subCompCount_eq_one_iff {S : Finset V} {u : V} (huS : u ∈ S) {F₁ : Finset (Sym2 V)}
    (hF₁ : ∀ e ∈ F₁, ∀ v ∈ e, v ∈ S) :
    subCompCount S F₁ = 1 ↔ ∀ v ∈ S, (fromEdgeSet (F₁ : Set (Sym2 V))).Reachable u v := by
  classical
  unfold subCompCount
  rw [Nat.card_eq_fintype_card]
  let H := (fromEdgeSet (F₁ : Set (Sym2 V))).induce (S : Set V)
  let u₀ : (S : Set V) := ⟨u, huS⟩
  have : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk u₀⟩
  rw [Fintype.card_eq_one_iff]
  refine ⟨fun ⟨c₀, hc₀⟩ v hvS ↦ ?_, fun hall ↦ ⟨H.connectedComponentMk u₀, fun c ↦ ?_⟩⟩
  · have h1 := hc₀ (H.connectedComponentMk u₀)
    have h2 := hc₀ (H.connectedComponentMk ⟨v, hvS⟩)
    exact (reachable_induce_iff' hF₁ u₀ ⟨v, hvS⟩).mp (ConnectedComponent.exact (h1.trans h2.symm))
  · refine c.ind fun w ↦ ConnectedComponent.sound ?_
    exact ((reachable_induce_iff' hF₁ u₀ w).mpr (hall w.val w.property)).symm

private lemma subCompCount_union_eq [DecidableEq V] {W S : Finset V} (hSW : S ⊆ W) {u : V}
    (huS : u ∈ S) {F₁ F₂ : Finset (Sym2 V)} (hF₁ : ∀ e ∈ F₁, ∀ v ∈ e, v ∈ S)
    (hF₂ : ∀ e ∈ F₂, ∀ v ∈ e, v ∈ W \ S) (hconn : subCompCount S F₁ = 1) :
    subCompCount W (F₁ ∪ F₂) = 1 + subCompCount (W \ S) F₂ := by
  have hall₁ := (subCompCount_eq_one_iff huS hF₁).mp hconn
  have hF₂_notS : ∀ e ∈ F₂, ∀ v ∈ e, v ∉ S :=
    fun e he v hv ↦ (Finset.mem_sdiff.mp (hF₂ e he v hv)).2
  have hF₁_notWS : ∀ e ∈ F₁, ∀ v ∈ e, v ∉ W \ S :=
    fun e he v hv hmem ↦ (Finset.mem_sdiff.mp hmem).2 (hF₁ e he v hv)
  have hFW : ∀ e ∈ F₁ ∪ F₂, ∀ v ∈ e, v ∈ W := fun e he v hv ↦ by
    rcases Finset.mem_union.mp he with h1 | h2
    · exact hSW (hF₁ e h1 v hv)
    · exact (Finset.mem_sdiff.mp (hF₂ e h2 v hv)).1
  unfold subCompCount
  set HW := (fromEdgeSet (((F₁ ∪ F₂ : Finset (Sym2 V)) : Set (Sym2 V)))).induce (W : Set V)
  set H₂ := (fromEdgeSet (F₂ : Set (Sym2 V))).induce ((W \ S : Finset V) : Set V)
  let uW : (W : Set V) := ⟨u, hSW huS⟩
  let toSum : HW.ConnectedComponent → Unit ⊕ H₂.ConnectedComponent :=
    ConnectedComponent.lift
      (fun w : (W : Set V) ↦
        if hwS : w.val ∈ S then Sum.inl ()
        else Sum.inr (H₂.connectedComponentMk ⟨w.val, Finset.mem_sdiff.mpr ⟨w.property, hwS⟩⟩))
      (fun a b p _ ↦ by
        have hr := (reachable_induce_iff' hFW a b).mp p.reachable
        by_cases haS : a.val ∈ S
        · rcases (reachable_union_iff_of_sep hF₁ hF₂_notS haS b.val).mp hr with ⟨hbS, _⟩
          simp [haS, hbS]
        · have haWS : a.val ∈ W \ S := Finset.mem_sdiff.mpr ⟨a.property, haS⟩
          have hr' : (fromEdgeSet (((F₂ ∪ F₁ : Finset (Sym2 V)) : Set (Sym2 V)))).Reachable
              a.val b.val := by simpa [Finset.union_comm] using hr
          rcases (reachable_union_iff_of_sep hF₂ hF₁_notWS haWS b.val).mp hr' with ⟨hbWS, hr₂⟩
          simp only [haS, (Finset.mem_sdiff.mp hbWS).2, ↓reduceDIte, Sum.inr.injEq]
          exact ConnectedComponent.sound ((reachable_induce_iff' hF₂ _ _).mpr hr₂))
  let fromSum : Unit ⊕ H₂.ConnectedComponent → HW.ConnectedComponent := fun x ↦
    match x with
    | Sum.inl () => HW.connectedComponentMk uW
    | Sum.inr c => c.lift
        (fun z : ((W \ S : Finset V) : Set V) ↦
          HW.connectedComponentMk ⟨z.val, (Finset.mem_sdiff.mp z.property).1⟩)
        (fun a b p _ ↦ by
          have hr₂ := (reachable_induce_iff' hF₂ a b).mp p.reachable
          have hr := hr₂.mono
            (fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ := F₁))))
          exact ConnectedComponent.sound ((reachable_induce_iff' hFW _ _).mpr hr))
  have hequiv : HW.ConnectedComponent ≃ Unit ⊕ H₂.ConnectedComponent :=
    { toFun := toSum
      invFun := fromSum
      left_inv := fun c ↦ c.ind fun w ↦ by
        simp only [toSum, ConnectedComponent.lift_mk]
        split_ifs with hwS
        · have hr := (hall₁ w.val hwS).mono
            (fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.subset_union_left (s₂ := F₂))))
          exact ConnectedComponent.sound ((reachable_induce_iff' hFW uW w).mpr hr)
        · rfl
      right_inv := fun x ↦ by
        cases x with
        | inl u_unit => cases u_unit; simp [fromSum, toSum, uW, huS]
        | inr c =>
          refine c.ind fun z ↦ by simp [fromSum, toSum, (Finset.mem_sdiff.mp z.property).2] }
  rw [Nat.card_congr hequiv, Nat.card_sum, Nat.card_unique]

/-- **Root-component cluster recurrence** for `SimpleGraph.reducedChromaticPolynomial` on induced
subgraphs: for any vertex subset `W : Finset V` and chosen root `u ∈ W`, partitioning spanning
edge subsets of `G[W]` by the connected component `S ⊆ W` containing `u` expresses
`Q_{G[W]}(Z)` as `Q_{G[W.erase u]}(Z)` plus the sum over subsets `S ⊆ W` with `u ∈ S` and
`2 ≤ S.card` of $\mu(G[S])\, Z^{|S| - 1}\, Q_{G[W \setminus S]}(Z)$. -/
theorem reducedChromaticPolynomial_induce_eq_add_sum [DecidableEq V] (G : SimpleGraph V)
    (W : Finset V) {u : V} (hu : u ∈ W) :
    (G.induce (W : Set V)).reducedChromaticPolynomial =
      (G.induce ((W.erase u : Finset V) : Set V)).reducedChromaticPolynomial +
        ∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
          Polynomial.C (G.induce (S : Set V)).connectedSpanningAlternatingSum *
            Polynomial.X ^ (S.card - 1) *
            (G.induce ((W \ S : Finset V) : Set V)).reducedChromaticPolynomial := by
  classical
  let compOf (F : Finset (Sym2 V)) : Finset V :=
    W.filter (fun v ↦ (fromEdgeSet (F : Set (Sym2 V))).Reachable u v)
  have hmaps : ∀ F ∈ (induceEdgeFinset G W).powerset,
      compOf F ∈ {S ∈ W.powerset | u ∈ S} := fun F _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Finset.mem_filter.mpr ⟨hu, .rfl⟩⟩
  have hfull : (G.induce (W : Set V)).reducedChromaticPolynomial =
      ∑ S ∈ W.powerset with u ∈ S,
        Polynomial.C (G.induce (S : Set V)).connectedSpanningAlternatingSum *
          Polynomial.X ^ (S.card - 1) *
          (G.induce ((W \ S : Finset V) : Set V)).reducedChromaticPolynomial := by
    rw [reducedChromaticPolynomial_induce_eq_sum G W, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rcases Finset.mem_filter.mp hS with ⟨hSW_pow, huS⟩
    have hSW : S ⊆ W := Finset.mem_powerset.mp hSW_pow
    let P₁ := {F₁ ∈ (induceEdgeFinset G S).powerset | subCompCount S F₁ = 1}
    let P₂ := (induceEdgeFinset G (W \ S)).powerset
    have hdisj_edges : Disjoint (induceEdgeFinset G S) (induceEdgeFinset G (W \ S)) :=
      Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        induction e using Sym2.ind with | _ a b =>
        exact (Finset.mem_sdiff.mp ((mem_induceEdgeFinset.mp he₂).2 a (Sym2.mem_mk_left a b))).2
          ((mem_induceEdgeFinset.mp he₁).2 a (Sym2.mem_mk_left a b))
    have hbij : (∑ F ∈ (induceEdgeFinset G W).powerset with compOf F = S,
        (-1 : Polynomial ℤ) ^ F.card * Polynomial.X ^ (W.card - subCompCount W F)) =
        ∑ p ∈ P₁ ×ˢ P₂,
          (Polynomial.C ((-1 : ℤ) ^ p.1.card) * Polynomial.X ^ (S.card - 1)) *
            ((-1 : Polynomial ℤ) ^ p.2.card *
              Polynomial.X ^ ((W \ S).card - subCompCount (W \ S) p.2)) := by
      symm
      refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
      · rintro ⟨F₁, F₂⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hF₁_mem, hF₂_mem⟩
        rcases Finset.mem_filter.mp hF₁_mem with ⟨hF₁_sub, hF₁_conn⟩
        rw [Finset.mem_powerset] at hF₁_sub hF₂_mem
        have hF₁_supp : ∀ e ∈ F₁, ∀ v ∈ e, v ∈ S :=
          fun e he ↦ (mem_induceEdgeFinset.mp (hF₁_sub he)).2
        have hF₂_supp : ∀ e ∈ F₂, ∀ v ∈ e, v ∈ W \ S :=
          fun e he ↦ (mem_induceEdgeFinset.mp (hF₂_mem he)).2
        have hF₂_notS : ∀ e ∈ F₂, ∀ v ∈ e, v ∉ S :=
          fun e he v hv ↦ (Finset.mem_sdiff.mp (hF₂_supp e he v hv)).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he ↦ ?_, ?_⟩
        · rw [mem_induceEdgeFinset]
          rcases Finset.mem_union.mp he with h1 | h2
          · exact ⟨(mem_induceEdgeFinset.mp (hF₁_sub h1)).1,
              fun v hv ↦ hSW (hF₁_supp e h1 v hv)⟩
          · exact ⟨(mem_induceEdgeFinset.mp (hF₂_mem h2)).1,
              fun v hv ↦ (Finset.mem_sdiff.mp (hF₂_supp e h2 v hv)).1⟩
        · ext v; simp only [compOf, Finset.mem_filter]
          rw [reachable_union_iff_of_sep hF₁_supp hF₂_notS huS v]
          have hall₁ := (subCompCount_eq_one_iff huS hF₁_supp).mp hF₁_conn
          exact ⟨fun ⟨_, hvS, _⟩ ↦ hvS, fun hvS ↦ ⟨hSW hvS, hvS, hall₁ v hvS⟩⟩
      · rintro ⟨F₁, F₂⟩ hp ⟨F₁', F₂'⟩ hp' heq
        have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
        have h2 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
        have h1' := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp').1).1
        have h2' := Finset.mem_powerset.mp (Finset.mem_product.mp hp').2
        have hd12 : ∀ e, e ∈ induceEdgeFinset G S → e ∈ induceEdgeFinset G (W \ S) → False :=
          fun e hs hws ↦ Finset.disjoint_left.mp hdisj_edges hs hws
        refine Prod.ext (Finset.ext fun e ↦ ?_) (Finset.ext fun e ↦ ?_)
        · have heq_e := congrArg (e ∈ ·) heq; simp only [Finset.mem_union] at heq_e
          exact ⟨fun h ↦ (heq_e.mp (Or.inl h)).resolve_right fun h' ↦ hd12 e (h1 h) (h2' h'),
            fun h ↦ (heq_e.mpr (Or.inl h)).resolve_right fun h' ↦ hd12 e (h1' h) (h2 h')⟩
        · have heq_e := congrArg (e ∈ ·) heq; simp only [Finset.mem_union] at heq_e
          exact ⟨fun h ↦ (heq_e.mp (Or.inr h)).resolve_left fun h' ↦ hd12 e (h1' h') (h2 h),
            fun h ↦ (heq_e.mpr (Or.inr h)).resolve_left fun h' ↦ hd12 e (h1 h') (h2' h)⟩
      · intro F hF
        rcases Finset.mem_filter.mp hF with ⟨hFW_pow, hcomp_eq⟩
        have hFW := Finset.mem_powerset.mp hFW_pow
        let F₁ := F ∩ induceEdgeFinset G S
        let F₂ := F ∩ induceEdgeFinset G (W \ S)
        have hunion : F₁ ∪ F₂ = F := by
          refine Finset.Subset.antisymm
            (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) fun e heF ↦ ?_
          rcases mem_induceEdgeFinset.mp (hFW heF) with ⟨heG, heW⟩
          induction e using Sym2.ind with | _ a b =>
          have hadj_F : (fromEdgeSet (F : Set (Sym2 V))).Adj a b :=
            (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr heF, (G.mem_edgeSet.mp heG).ne⟩
          have haW := heW a (Sym2.mem_mk_left a b)
          have hbW := heW b (Sym2.mem_mk_right a b)
          by_cases haS : a ∈ S
          · have hbS : b ∈ S := by
              rw [← hcomp_eq] at haS ⊢
              exact Finset.mem_filter.mpr ⟨hbW,
                (Finset.mem_filter.mp haS).2.trans hadj_F.reachable⟩
            refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heF,
              mem_induceEdgeFinset.mpr ⟨heG, fun v hv ↦ ?_⟩⟩)
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
          · have hb_notS : b ∉ S := fun hbS ↦ haS (by
              rw [← hcomp_eq] at hbS ⊢
              exact Finset.mem_filter.mpr ⟨haW,
                (Finset.mem_filter.mp hbS).2.trans hadj_F.symm.reachable⟩)
            refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨heF,
              mem_induceEdgeFinset.mpr ⟨heG, fun v hv ↦ ?_⟩⟩)
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨haW, haS⟩
            · exact Finset.mem_sdiff.mpr ⟨hbW, hb_notS⟩
        have hF₁_supp : ∀ e ∈ F₁, ∀ v ∈ e, v ∈ S :=
          fun e he ↦ (mem_induceEdgeFinset.mp (Finset.mem_inter.mp he).2).2
        have hF₂_notS : ∀ e ∈ F₂, ∀ v ∈ e, v ∉ S := fun e he v hv ↦
          (Finset.mem_sdiff.mp ((mem_induceEdgeFinset.mp (Finset.mem_inter.mp he).2).2 v hv)).2
        have hF₁_conn : subCompCount S F₁ = 1 := by
          rw [subCompCount_eq_one_iff huS hF₁_supp]
          intro v hvS
          have hrF := (Finset.mem_filter.mp (hcomp_eq ▸ hvS)).2
          rw [← hunion] at hrF
          exact ((reachable_union_iff_of_sep hF₁_supp hF₂_notS huS v).mp hrF).2
        exact ⟨(F₁, F₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hF₁_conn⟩,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩, hunion⟩
      · rintro ⟨F₁, F₂⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hF₁_mem, hF₂_mem⟩
        rcases Finset.mem_filter.mp hF₁_mem with ⟨hF₁_sub, hF₁_conn⟩
        rw [Finset.mem_powerset] at hF₁_sub hF₂_mem
        have hF₁_supp : ∀ e ∈ F₁, ∀ v ∈ e, v ∈ S :=
          fun e he ↦ (mem_induceEdgeFinset.mp (hF₁_sub he)).2
        have hF₂_supp : ∀ e ∈ F₂, ∀ v ∈ e, v ∈ W \ S :=
          fun e he ↦ (mem_induceEdgeFinset.mp (hF₂_mem he)).2
        rw [Finset.card_union_of_disjoint (hdisj_edges.mono hF₁_sub hF₂_mem),
          subCompCount_union_eq hSW huS hF₁_supp hF₂_supp hF₁_conn]
        have hW_card := Finset.card_sdiff_add_card_eq_card hSW
        have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨u, huS⟩
        have hc₂_le : subCompCount (W \ S) F₂ ≤ (W \ S).card := by
          unfold subCompCount
          let G₀ := (fromEdgeSet (F₂ : Set (Sym2 V))).induce ((W \ S : Finset V) : Set V)
          have hle := Nat.card_le_card_of_surjective G₀.connectedComponentMk fun c ↦ c.exists_rep
          have hc_ws : Nat.card ((W \ S : Finset V) : Set V) = (W \ S).card :=
            Nat.card_eq_fintype_card.trans (Fintype.card_coe (W \ S))
          exact hle.trans_eq hc_ws
        have hexp : W.card - (1 + subCompCount (W \ S) F₂) =
            (S.card - 1) + ((W \ S).card - subCompCount (W \ S) F₂) := by omega
        have hC₁ : Polynomial.C ((-1 : ℤ) ^ F₁.card) = (-1 : Polynomial ℤ) ^ F₁.card := by simp
        rw [hexp, hC₁, pow_add, pow_add]; ring
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have hsum₁ : (∑ x ∈ P₁, Polynomial.C ((-1 : ℤ) ^ x.card) * Polynomial.X ^ (S.card - 1)) =
        Polynomial.C (G.induce (S : Set V)).connectedSpanningAlternatingSum *
          Polynomial.X ^ (S.card - 1) := by
      rw [← Finset.sum_mul, connectedSpanningAlternatingSum_induce_eq_sum, map_sum]
    rw [hsum₁, ← reducedChromaticPolynomial_induce_eq_sum G (W \ S)]
  rw [hfull]
  have hu_mem : ({u} : Finset V) ∈ {S ∈ W.powerset | u ∈ S} :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu),
      Finset.mem_singleton_self u⟩
  have herase_eq : {S ∈ W.powerset | u ∈ S ∧ 2 ≤ S.card} =
      ({S ∈ W.powerset | u ∈ S}).erase {u} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨hSW, huS, h2⟩ ↦ ⟨?_, hSW, huS⟩, fun ⟨hne, hSW, huS⟩ ↦ ⟨hSW, huS, ?_⟩⟩
    · rintro rfl; simp at h2
    · by_contra hlt
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨u, huS⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      subst hw; exact hne (by rw [Finset.mem_singleton.mp huS])
  have huniq : Unique (({u} : Finset V) : Set V) :=
    ⟨⟨⟨u, by simp⟩⟩, fun ⟨v, hv⟩ ↦ Subtype.ext (by simpa using hv)⟩
  rw [← Finset.add_sum_erase _ _ hu_mem, ← herase_eq, connectedSpanningAlternatingSum_of_unique,
    Finset.card_singleton, Finset.sdiff_singleton_eq_erase]
  simp

end RootComponentRecurrence

/-! ### 3. Sokal–Borgs Ratio Bound and Bounded-Degree Zero-Free Disk -/

section ZeroFreeDisk

private def induceFinsetUnivIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private lemma card_neighborSet_toFinset_le_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) (v : V) :
    (G.neighborSet v).toFinite.toFinset.card ≤ Δ := by
  classical
  have hnbhd : (G.neighborSet v).toFinite.toFinset = G.neighborFinset v := by ext w; simp
  rw [hnbhd, G.card_neighborFinset_eq_degree v]
  exact (G.degree_le_maxDegree v).trans hdeg

private noncomputable def evalReducedInduce {V : Type*} (G : SimpleGraph V) (W : Finset V)
    (z : ℂ) : ℂ :=
  Polynomial.aeval z (G.induce (W : Set V)).reducedChromaticPolynomial

private lemma evalReducedInduce_empty {V : Type*} (G : SimpleGraph V) (z : ℂ) :
    evalReducedInduce G ∅ z = 1 := by
  unfold evalReducedInduce
  rw [@reducedChromaticPolynomial_of_isEmpty _ _ ⟨fun x ↦ Finset.notMem_empty x.val x.property⟩ _,
    map_one]

private lemma evalReducedInduce_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (z : ℂ) :
    evalReducedInduce G Finset.univ z = Polynomial.aeval z G.reducedChromaticPolynomial := by
  unfold evalReducedInduce
  rw [(induceFinsetUnivIso G).reducedChromaticPolynomial_eq]

private lemma evalReducedInduce_at_zero {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    evalReducedInduce G W 0 = 1 := by
  unfold evalReducedInduce
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, coeff_reducedChromaticPolynomial_zero,
    map_one]

private lemma evalReducedInduce_recurrence {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (W : Finset V) {u : V} (hu : u ∈ W) (z : ℂ) :
    evalReducedInduce G W z =
      evalReducedInduce G (W.erase u) z +
        ∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
          ((G.induce (S : Set V)).connectedSpanningAlternatingSum : ℂ) *
            z ^ (S.card - 1) * evalReducedInduce G (W \ S) z := by
  unfold evalReducedInduce
  rw [reducedChromaticPolynomial_induce_eq_add_sum G W hu, map_add, map_sum]
  congr 1; refine Finset.sum_congr rfl fun S _ ↦ by simp

private lemma four_sevenths_le_norm_of_sub_one_le {r : ℂ} (hr : ‖r - 1‖ ≤ 3 / 7) :
    (4 / 7 : ℝ) ≤ ‖r‖ := by
  have htri := norm_add_le r (1 - r)
  rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
  linarith

private lemma one_add_mul_pow_le_ten_sevenths {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ℕ} (hd : d ≤ Δ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / (5 * (Δ : ℝ))) :
    (1 + (10 / 7 : ℝ) * x) ^ d ≤ 10 / 7 := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_le : (d : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr hd
  have hmul : (d : ℝ) * ((10 / 7 : ℝ) * x) ≤ 2 / 7 := by
    calc (d : ℝ) * ((10 / 7 : ℝ) * x)
        ≤ (Δ : ℝ) * ((10 / 7 : ℝ) * (1 / (5 * (Δ : ℝ)))) := by gcongr
      _ = 2 / 7 := by field_simp; norm_num
  have hexp_neg : (5 / 7 : ℝ) ≤ Real.exp (-(2 / 7 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(2 / 7 : ℝ))]
  rw [Real.exp_neg] at hexp_neg
  have hexp_le : Real.exp (2 / 7 : ℝ) ≤ 7 / 5 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 7) hexp_neg
    rwa [inv_inv, show (5 / 7 : ℝ)⁻¹ = 7 / 5 by norm_num] at hinv
  calc (1 + (10 / 7 : ℝ) * x) ^ d
      ≤ (Real.exp ((10 / 7 : ℝ) * x)) ^ d :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp ((10 / 7 : ℝ) * x)]) d
    _ = Real.exp ((d : ℝ) * ((10 / 7 : ℝ) * x)) := (Real.exp_natCast_mul d _).symm
    _ ≤ Real.exp (2 / 7 : ℝ) := Real.exp_le_exp.mpr hmul
    _ ≤ 10 / 7 := hexp_le.trans (by norm_num)

private lemma evalReducedInduce_ratio_bound_aux {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    {z : ℂ} (hz : ‖z‖ ≤ 4 / (35 * (Δ : ℝ))) :
    ∀ n : ℕ, ∀ W : Finset V, W.card ≤ n →
      evalReducedInduce G W z ≠ 0 ∧
        ∀ u ∈ W, ‖evalReducedInduce G W z / evalReducedInduce G (W.erase u) z - 1‖ ≤ 3 / 7 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hWn
    have hstep_sdiff : ∀ (T U : Finset V), U.card < n → T ⊆ U →
        ‖evalReducedInduce G (U \ T) z‖ ≤
          (7 / 4 : ℝ) ^ T.card * ‖evalReducedInduce G U z‖ := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro U _ _; simp [Finset.sdiff_empty]
      | @insert w T' hwT' ihT =>
        intro U hUn hTU
        have hwU : w ∈ U := hTU (Finset.mem_insert_self w T')
        have hT'U : T' ⊆ U.erase w := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxw ↦ hwT' (hxw ▸ hx), hTU (Finset.mem_insert_of_mem hx)⟩
        have herase_lt : (U.erase w).card < n := (Finset.card_erase_lt_of_mem hwU).trans hUn
        have hsdiff_eq : U \ insert w T' = (U.erase w) \ T' := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsdiff_eq, Finset.card_insert_of_notMem hwT']
        have h_er_pos : 0 < ‖evalReducedInduce G (U.erase w) z‖ :=
          norm_pos_iff.mpr (ih (U.erase w).card herase_lt (U.erase w) le_rfl).1
        have h_ge : (4 / 7 : ℝ) ≤
            ‖evalReducedInduce G U z‖ / ‖evalReducedInduce G (U.erase w) z‖ := by
          rw [← norm_div]
          exact four_sevenths_le_norm_of_sub_one_le ((ih U.card hUn U le_rfl).2 w hwU)
        have h_le : ‖evalReducedInduce G (U.erase w) z‖ ≤
            (7 / 4 : ℝ) * ‖evalReducedInduce G U z‖ := by
          linarith [(le_div_iff₀ h_er_pos).mp h_ge]
        calc ‖evalReducedInduce G ((U.erase w) \ T') z‖
            ≤ (7 / 4 : ℝ) ^ T'.card * ‖evalReducedInduce G (U.erase w) z‖ :=
              ihT (U.erase w) herase_lt hT'U
          _ ≤ (7 / 4 : ℝ) ^ T'.card * ((7 / 4 : ℝ) * ‖evalReducedInduce G U z‖) :=
              mul_le_mul_of_nonneg_left h_le (by positivity)
          _ = (7 / 4 : ℝ) ^ (T'.card + 1) * ‖evalReducedInduce G U z‖ := by rw [pow_succ]; ring
    have hratio_all : ∀ u ∈ W,
        ‖evalReducedInduce G W z / evalReducedInduce G (W.erase u) z - 1‖ ≤ 3 / 7 := by
      intro u huW
      have herase_lt : (W.erase u).card < n := (Finset.card_erase_lt_of_mem huW).trans_le hWn
      have hQ_er_ne : evalReducedInduce G (W.erase u) z ≠ 0 :=
        (ih (W.erase u).card herase_lt (W.erase u) le_rfl).1
      have hQ_er_pos : 0 < ‖evalReducedInduce G (W.erase u) z‖ := norm_pos_iff.mpr hQ_er_ne
      have hdiv_eq : evalReducedInduce G W z / evalReducedInduce G (W.erase u) z - 1 =
          ∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
            ((G.induce (S : Set V)).connectedSpanningAlternatingSum : ℂ) *
              z ^ (S.card - 1) *
              (evalReducedInduce G (W \ S) z / evalReducedInduce G (W.erase u) z) := by
        rw [evalReducedInduce_recurrence G W huW z, add_div, div_self hQ_er_ne,
          add_sub_cancel_left,
          Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdiv_eq]
      let x : ℝ := (7 / 4 : ℝ) * ‖z‖
      have hx0 : 0 ≤ x := by positivity
      have hx_le : x ≤ 1 / (5 * (Δ : ℝ)) := by
        calc (7 / 4 : ℝ) * ‖z‖
            ≤ (7 / 4 : ℝ) * (4 / (35 * (Δ : ℝ))) := by gcongr
          _ = 1 / (5 * (Δ : ℝ)) := by ring
      calc ‖∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
              ((G.induce (S : Set V)).connectedSpanningAlternatingSum : ℂ) *
                z ^ (S.card - 1) *
                (evalReducedInduce G (W \ S) z / evalReducedInduce G (W.erase u) z)‖
          ≤ ∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
              ‖((G.induce (S : Set V)).connectedSpanningAlternatingSum : ℂ) *
                z ^ (S.card - 1) *
                (evalReducedInduce G (W \ S) z / evalReducedInduce G (W.erase u) z)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
              ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1) := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            rcases Finset.mem_filter.mp hS with ⟨hSW_pow, huS, _⟩
            have hSW : S ⊆ W := Finset.mem_powerset.mp hSW_pow
            rw [norm_mul, norm_mul, norm_pow, norm_div]
            have hμ : ‖((G.induce (S : Set V)).connectedSpanningAlternatingSum : ℂ)‖ ≤
                ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) := by
              rw [Complex.norm_intCast]
              exact_mod_cast
                abs_connectedSpanningAlternatingSum_le_card_spanningTreeEdgeFinset
                  (G.induce (S : Set V))
            have hsdiff_er : (W.erase u) \ (S.erase u) = W \ S := by
              ext v; simp only [Finset.mem_sdiff, Finset.mem_erase]
              exact ⟨fun ⟨⟨hvu, hvW⟩, hnot⟩ ↦ ⟨hvW, fun hvS ↦ hnot ⟨hvu, hvS⟩⟩,
                fun ⟨hvW, hvnotS⟩ ↦ ⟨⟨fun hvu ↦ hvnotS (hvu ▸ huS), hvW⟩,
                  fun ⟨_, hvS⟩ ↦ hvnotS hvS⟩⟩
            have htel := hstep_sdiff (S.erase u) (W.erase u) herase_lt
              (Finset.erase_subset_erase u hSW)
            rw [hsdiff_er, Finset.card_erase_of_mem huS] at htel
            have hdiv_le := (div_le_iff₀ hQ_er_pos).mpr htel
            calc ‖((G.induce (S : Set V)).connectedSpanningAlternatingSum : ℂ)‖ *
                  ‖z‖ ^ (S.card - 1) *
                  (‖evalReducedInduce G (W \ S) z‖ / ‖evalReducedInduce G (W.erase u) z‖)
                ≤ ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) *
                    ‖z‖ ^ (S.card - 1) * (7 / 4 : ℝ) ^ (S.card - 1) := by gcongr
              _ = ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) *
                    x ^ (S.card - 1) := by
                  simp only [x, mul_pow]; ring
        _ ≤ 3 / 7 :=
            (PaperLib.SimpleGraph.sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le
              G hdeg W huW (B := 10 / 7) (by norm_num) hx0
              (one_add_mul_pow_le_ten_sevenths hΔ le_rfl hx0 hx_le)).trans_eq (by norm_num)
    refine ⟨?_, hratio_all⟩
    by_cases hW0 : W = ∅
    · subst hW0; rw [evalReducedInduce_empty]; exact one_ne_zero
    · obtain ⟨u₀, hu₀⟩ := Finset.ne_empty_iff_nonempty.mp hW0
      have hge := four_sevenths_le_norm_of_sub_one_le (hratio_all u₀ hu₀)
      intro hzero; rw [hzero, zero_div, norm_zero] at hge; linarith

/-- **Zero-free disk for `SimpleGraph.reducedChromaticPolynomial`** under vertex-neighborhood
degree bound `Δ ≥ 1`: `Q_G(z) ≠ 0` whenever `‖z‖ ≤ 4 / (35 * Δ)`. -/
theorem aeval_reducedChromaticPolynomial_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    {z : ℂ} (hz : ‖z‖ ≤ 4 / (35 * (Δ : ℝ))) :
    Polynomial.aeval z G.reducedChromaticPolynomial ≠ 0 := by
  classical
  rw [← evalReducedInduce_univ G z]
  exact (evalReducedInduce_ratio_bound_aux G hΔ hdeg hz (Finset.univ : Finset V).card
    Finset.univ le_rfl).1

/-- Specialization of `aeval_reducedChromaticPolynomial_ne_zero` under `G.maxDegree ≤ Δ`. -/
theorem aeval_reducedChromaticPolynomial_ne_zero_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    {z : ℂ} (hz : ‖z‖ ≤ 4 / (35 * (Δ : ℝ))) :
    Polynomial.aeval z G.reducedChromaticPolynomial ≠ 0 :=
  aeval_reducedChromaticPolynomial_ne_zero G hΔ
    (card_neighborSet_toFinset_le_of_maxDegree_le G hdeg) hz

/-- **Sokal–Borgs complex zero-free exterior disk** under vertex-neighborhood degree bound
`Δ ≥ 1`: `P_G(q) ≠ 0` for every `q : ℂ` with `(35 / 4) * Δ ≤ ‖q‖`. -/
theorem aeval_chromaticPolynomial_ne_zero {V : Type*} [Finite V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    {q : ℂ} (hq : (35 / 4 : ℝ) * (Δ : ℝ) ≤ ‖q‖) :
    Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) ≠ 0 := by
  let _ := Fintype.ofFinite V
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h35_pos : (0 : ℝ) < (35 / 4 : ℝ) * (Δ : ℝ) := mul_pos (by norm_num) hΔ_pos
  have hq_ne : q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h35_pos hq)
  have hz_le : ‖q⁻¹‖ ≤ 4 / (35 * (Δ : ℝ)) := by
    rw [norm_inv]
    calc ‖q‖⁻¹
        ≤ ((35 / 4 : ℝ) * (Δ : ℝ))⁻¹ := inv_anti₀ h35_pos hq
      _ = 4 / (35 * (Δ : ℝ)) := by field_simp
  rw [aeval_chromaticPolynomial_eq_pow_mul_aeval_inv G hq_ne]
  exact mul_ne_zero (pow_ne_zero _ hq_ne) (aeval_reducedChromaticPolynomial_ne_zero G hΔ hdeg
    hz_le)

/-- **Sokal–Borgs complex zero-free exterior disk**: for any finite simple graph `G` with
`G.maxDegree ≤ Δ` and `1 ≤ Δ`, `P_G(q) ≠ 0` for all `q : ℂ` satisfying `(35 / 4) * Δ ≤ ‖q‖`. -/
theorem aeval_chromaticPolynomial_ne_zero_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    {q : ℂ} (hq : (35 / 4 : ℝ) * (Δ : ℝ) ≤ ‖q‖) :
    Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) ≠ 0 :=
  aeval_chromaticPolynomial_ne_zero G hΔ
    (card_neighborSet_toFinset_le_of_maxDegree_le G hdeg) hq

private lemma aeval_real_to_complex (P : Polynomial ℤ) (x : ℝ) :
    ((Polynomial.aeval x P : ℝ) : ℂ) = Polynomial.aeval (x : ℂ) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval₂_eq_sum_range]
  push_cast; rfl

private lemma aeval_reducedChromaticPolynomial_induce_real_pos {V : Type*} [Finite V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    {x : ℝ} (hx : |x| ≤ 4 / (35 * (Δ : ℝ))) (W : Finset V) :
    0 < Polynomial.aeval x (G.induce (W : Set V)).reducedChromaticPolynomial := by
  classical
  have hz : ‖(x : ℂ)‖ ≤ 4 / (35 * (Δ : ℝ)) := by simpa [Complex.norm_real] using hx
  induction W using Finset.induction_on with
  | empty =>
    rw [@reducedChromaticPolynomial_of_isEmpty _ _
      ⟨fun v ↦ Finset.notMem_empty v.val v.property⟩ _, map_one]
    exact zero_lt_one
  | @insert u W' huW' ih =>
    have hratio := (evalReducedInduce_ratio_bound_aux G hΔ hdeg hz (insert u W').card
      (insert u W') le_rfl).2 u (Finset.mem_insert_self u W')
    rw [Finset.erase_insert huW'] at hratio
    let num : ℝ :=
      Polynomial.aeval x (G.induce ((insert u W' : Finset V) : Set V)).reducedChromaticPolynomial
    let den : ℝ := Polynomial.aeval x (G.induce (W' : Set V)).reducedChromaticPolynomial
    have hcast : (((num / den - 1 : ℝ)) : ℂ) =
        evalReducedInduce G (insert u W') (x : ℂ) / evalReducedInduce G W' (x : ℂ) - 1 := by
      simp only [num, den, evalReducedInduce, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_one, aeval_real_to_complex]
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs] at hratio
    have hge : (4 / 7 : ℝ) ≤ num / den := by linarith [(abs_le.mp hratio).1]
    linarith [(le_div_iff₀ ih).mp hge]

/-- **Real positivity of `PaperLib.Combinatorics.chromaticPolynomial`** under vertex-neighborhood
degree bound
`Δ ≥ 1`: `0 < P_G(q)` for every real `q ≥ (35 / 4) * Δ`. -/
theorem aeval_chromaticPolynomial_pos {V : Type*} [Finite V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    {q : ℝ} (hq : (35 / 4 : ℝ) * (Δ : ℝ) ≤ q) :
    0 < Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) := by
  let _ := Fintype.ofFinite V
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h35_pos : (0 : ℝ) < (35 / 4 : ℝ) * (Δ : ℝ) := mul_pos (by norm_num) hΔ_pos
  have hq_pos : 0 < q := lt_of_lt_of_le h35_pos hq
  have hx : |q⁻¹| ≤ 4 / (35 * (Δ : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr hq_pos)]
    calc q⁻¹
        ≤ ((35 / 4 : ℝ) * (Δ : ℝ))⁻¹ := inv_anti₀ h35_pos hq
      _ = 4 / (35 * (Δ : ℝ)) := by field_simp
  rw [aeval_chromaticPolynomial_eq_pow_mul_aeval_inv G hq_pos.ne',
    ← (induceFinsetUnivIso G).reducedChromaticPolynomial_eq]
  exact mul_pos (pow_pos hq_pos _) (aeval_reducedChromaticPolynomial_induce_real_pos G hΔ hdeg
    hx _)

/-- **Real positivity of `PaperLib.Combinatorics.chromaticPolynomial`**: for any finite simple
  graph
`G` with
`G.maxDegree ≤ Δ` and `1 ≤ Δ`, `0 < P_G(q)` for all real `q ≥ (35 / 4) * Δ`. -/
theorem aeval_chromaticPolynomial_pos_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    {q : ℝ} (hq : (35 / 4 : ℝ) * (Δ : ℝ) ≤ q) :
    0 < Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) :=
  aeval_chromaticPolynomial_pos G hΔ
    (card_neighborSet_toFinset_le_of_maxDegree_le G hdeg) hq

end ZeroFreeDisk

/-! ### 4. Holomorphic Log Telescoping and Fadnavis's Second-Order Expansion -/

section FadnavisExpansion

private lemma two_mul_choose_two_eq (n : ℕ) :
    2 * (n.choose 2 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]
    push_cast; ring

private lemma eq_zero_of_le_mul_pos {x B δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → x ≤ B * t) : x = 0 := by
  by_contra hne
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  let t : ℝ := min δ (x / (2 * (B + 1)))
  have ht_pos : 0 < t := lt_min hδ (by positivity)
  have hBt : B * t ≤ x / 2 := by
    calc B * t
        ≤ (B + 1) * (x / (2 * (B + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) ht_pos.le (by positivity)
      _ = x / 2 := by field_simp
  linarith [h t ht_pos (min_le_left _ _)]

private lemma eq_zero_of_norm_linear_quad_le_cube {a₁ a₂ : ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → ‖a₁ * (t : ℂ) + a₂ * (t : ℂ) ^ 2‖ ≤ C * t ^ 3) :
    a₁ = 0 ∧ a₂ = 0 := by
  have ha₁ : a₁ = 0 := by
    rw [← norm_eq_zero]
    refine eq_zero_of_le_mul_pos (B := ‖a₂‖ + C) (norm_nonneg a₁) (lt_min hδ zero_lt_one)
      (by positivity) (fun t ht ht_le ↦ ?_)
    have ht_δ : t ≤ δ := ht_le.trans (min_le_left _ _)
    have ht_1 : t ≤ 1 := ht_le.trans (min_le_right _ _)
    have hbd := h t ht ht_δ
    have htri := norm_add_le (a₁ * (t : ℂ) + a₂ * (t : ℂ) ^ 2) (-(a₂ * (t : ℂ) ^ 2))
    rw [add_neg_cancel_right, norm_neg] at htri
    have hn1 : ‖a₁ * (t : ℂ)‖ = ‖a₁‖ * t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hn2 : ‖a₂ * (t : ℂ) ^ 2‖ = ‖a₂‖ * t ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have ht32 : t ^ 3 ≤ t ^ 2 := by
      have : t ^ 2 ≤ t := by nlinarith
      nlinarith
    have hcube : C * t ^ 3 ≤ C * t ^ 2 := mul_le_mul_of_nonneg_left ht32 hC
    exact le_of_mul_le_mul_right (by linarith : ‖a₁‖ * t ≤ ((‖a₂‖ + C) * t) * t) ht
  refine ⟨ha₁, ?_⟩
  rw [← norm_eq_zero]
  refine eq_zero_of_le_mul_pos (B := C) (norm_nonneg a₂) hδ hC (fun t ht ht_δ ↦ ?_)
  have hbd := h t ht ht_δ
  rw [ha₁, zero_mul, zero_add, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht.le] at hbd
  exact le_of_mul_le_mul_right (by linarith : ‖a₂‖ * t ^ 2 ≤ (C * t) * t ^ 2) (sq_pos_of_pos ht)

private lemma poly_aeval_sub_quadratic_bound (P : Polynomial ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖Polynomial.aeval z P -
          ((P.coeff 0 : ℂ) + (P.coeff 1 : ℂ) * z + (P.coeff 2 : ℂ) * z ^ 2)‖ ≤ K * ‖z‖ ^ 3 := by
  let N := max 3 (P.natDegree + 1)
  refine ⟨∑ k ∈ Finset.Ico 3 N, ‖(P.coeff k : ℂ)‖,
    Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _), fun z hz1 ↦ ?_⟩
  have hdeg : P.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have haeval : Polynomial.aeval z P = ∑ k ∈ Finset.range N, (P.coeff k : ℂ) * z ^ k := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ) hdeg]; simp
  rw [haeval, ← Finset.sum_range_add_sum_Ico (fun k ↦ (P.coeff k : ℂ) * z ^ k) (le_max_left 3 _)]
  have hr3 : ∑ k ∈ Finset.range 3, (P.coeff k : ℂ) * z ^ k =
      (P.coeff 0 : ℂ) + (P.coeff 1 : ℂ) * z + (P.coeff 2 : ℂ) * z ^ 2 := by
    simp [Finset.sum_range_succ]
  rw [hr3, add_sub_cancel_left, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg z) hz1 (Finset.mem_Ico.mp hk).1) (norm_nonneg _)

private lemma differentiableAt_evalReducedInduce {V : Type*} (G : SimpleGraph V) (W : Finset V)
    (z : ℂ) : DifferentiableAt ℂ (evalReducedInduce G W) z := by
  let P := (G.induce (W : Set V)).reducedChromaticPolynomial
  have heq : evalReducedInduce G W =
      fun w ↦ ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℂ) * w ^ k := by
    ext w; simp [evalReducedInduce, P, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  rw [heq]; fun_prop

/-- **Fadnavis's second-order logarithmic cluster expansion of the chromatic polynomial**:
for any finite simple graph `G` with `G.maxDegree ≤ Δ` and `1 ≤ Δ`, and every real `q ≥ 18 * Δ`,
\[
  \left|\log\frac{P_G(q)}{q^{|V|}} - \left(-\frac{|E(G)|}{q}
    - \frac{|E(G)| / 2 + |\mathcal{K}_3(G)|}{q^2}\right)\right|
  \le \frac{1458\,\Delta^3\,|V|}{q^3}.
\] -/
theorem abs_log_aeval_chromaticPolynomial_div_pow_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : G.maxDegree ≤ Δ) {q : ℝ} (hq : 18 * (Δ : ℝ) ≤ q) :
    |Real.log
      (Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) / q ^ Fintype.card V) -
        (-(G.edgeFinset.card : ℝ) / q -
          ((G.edgeFinset.card : ℝ) / 2 + ((G.cliqueFinset 3).card : ℝ)) / q ^ 2)| ≤
      1458 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) / q ^ 3 := by
  have hdeg_nbhd := card_neighborSet_toFinset_le_of_maxDegree_le G hdeg
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  let v := Fintype.card V
  let eV : Fin v ≃ V := (Fintype.equivFin V).symm
  let W_seq (k : ℕ) : Finset V :=
    (Finset.univ.filter (fun i : Fin v ↦ (i : ℕ) < k)).map eV.toEmbedding
  have hW_zero : W_seq 0 = ∅ := by ext x; simp [W_seq]
  have hW_univ : W_seq v = Finset.univ := by
    ext x; simp only [W_seq, Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
    exact ⟨fun _ ↦ Finset.mem_univ x,
      fun _ ↦ ⟨eV.symm x, ⟨Finset.mem_univ _, (eV.symm x).isLt⟩, by simp⟩⟩
  have hW_succ : ∀ i : Fin v,
      W_seq ((i : ℕ) + 1) = insert (eV i) (W_seq (i : ℕ)) ∧ eV i ∉ W_seq (i : ℕ) := fun i ↦ by
    refine ⟨Finset.ext fun x ↦ ?_, ?_⟩
    · simp only [W_seq, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.toEmbedding_apply]
      refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hlt ↦ Or.inr ⟨j, hlt, hx⟩)
          (fun heq ↦ Or.inl (hx.symm.trans (congrArg eV (Fin.ext heq))))
      · rcases h with rfl | ⟨j, hj, rfl⟩
        · exact ⟨i, Nat.lt_succ_self _, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · simp only [W_seq, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq]
      rintro ⟨j, hj, rfl⟩; exact Nat.lt_irrefl _ hj
  let ratio (i : Fin v) (z : ℂ) : ℂ :=
    evalReducedInduce G (W_seq ((i : ℕ) + 1)) z / evalReducedInduce G (W_seq (i : ℕ)) z
  let L_G (z : ℂ) : ℂ := ∑ i : Fin v, Complex.log (ratio i z)
  let r₀ : ℝ := 1 / (9 * (Δ : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  let R₀ : NNReal := ⟨r₀, hr₀_pos.le⟩
  have hr₀_le_disk : ∀ {z : ℂ}, ‖z‖ ≤ r₀ → ‖z‖ ≤ 4 / (35 * (Δ : ℝ)) := fun hz ↦ by
    refine hz.trans ?_
    change 1 / (9 * (Δ : ℝ)) ≤ 4 / (35 * (Δ : ℝ))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hratio_props : ∀ {z : ℂ}, ‖z‖ ≤ 4 / (35 * (Δ : ℝ)) → ∀ i : Fin v,
      evalReducedInduce G (W_seq (i : ℕ)) z ≠ 0 ∧ ‖ratio i z - 1‖ ≤ 3 / 7 ∧
      ratio i z ∈ Complex.slitPlane ∧ ‖Complex.log (ratio i z)‖ ≤ 1 := fun {z} hz i ↦ by
    rcases hW_succ i with ⟨hins, hnot⟩
    have hden_ne := (evalReducedInduce_ratio_bound_aux G hΔ hdeg_nbhd hz (W_seq (i : ℕ)).card
      (W_seq (i : ℕ)) le_rfl).1
    have hrat_bd : ‖ratio i z - 1‖ ≤ 3 / 7 := by
      have hb := (evalReducedInduce_ratio_bound_aux G hΔ hdeg_nbhd hz
        (W_seq ((i : ℕ) + 1)).card (W_seq ((i : ℕ) + 1)) le_rfl).2 (eV i)
        (by rw [hins]; exact Finset.mem_insert_self _ _)
      rwa [hins, Finset.erase_insert hnot, ← hins] at hb
    have hslit : ratio i z ∈ Complex.slitPlane := by
      simpa using Complex.mem_slitPlane_of_norm_lt_one (by linarith : ‖ratio i z - 1‖ < 1)
    have hlog_bd : ‖Complex.log (ratio i z)‖ ≤ 1 := by
      have h1 := Complex.norm_log_one_add_half_le_self (z := ratio i z - 1) (by linarith)
      rw [add_sub_cancel] at h1; linarith
    exact ⟨hden_ne, hrat_bd, hslit, hlog_bd⟩
  have hL_zero : L_G 0 = 0 := by
    simp [L_G, ratio, evalReducedInduce_at_zero]
  have hprod_ratio : ∀ {z : ℂ}, ‖z‖ ≤ 4 / (35 * (Δ : ℝ)) →
      (∏ i : Fin v, ratio i z) = Polynomial.aeval z G.reducedChromaticPolynomial := fun {z} hz ↦ by
    have htel : ∀ m : ℕ, m ≤ v →
        (∏ i ∈ Finset.univ.filter (fun i : Fin v ↦ (i : ℕ) < m), ratio i z) =
          evalReducedInduce G (W_seq m) z := by
      intro m hm; induction m with
      | zero =>
        have hf0 : Finset.univ.filter (fun i : Fin v ↦ (i : ℕ) < 0) = ∅ := by ext i; simp
        rw [hf0, Finset.prod_empty, hW_zero, evalReducedInduce_empty]
      | succ m ihm =>
        let im : Fin v := ⟨m, hm⟩
        have hflt : Finset.univ.filter (fun i : Fin v ↦ (i : ℕ) < m + 1) =
            insert im (Finset.univ.filter (fun i : Fin v ↦ (i : ℕ) < m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, im]
          exact ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).symm.imp Fin.ext id,
            fun h ↦ h.elim (fun heq ↦ heq ▸ Nat.lt_succ_self m) Nat.lt_succ_of_lt⟩
        have hnot_m : im ∉ Finset.univ.filter (fun i : Fin v ↦ (i : ℕ) < m) := by simp [im]
        rw [hflt, Finset.prod_insert hnot_m, ihm (Nat.le_of_succ_le hm),
          div_mul_cancel₀ _ (hratio_props hz im).1]
    have hflt_v : Finset.univ.filter (fun i : Fin v ↦ (i : ℕ) < v) = Finset.univ := by ext j; simp
    simpa [hflt_v, hW_univ, evalReducedInduce_univ] using htel v le_rfl
  have hL_exp : ∀ {z : ℂ}, ‖z‖ ≤ 4 / (35 * (Δ : ℝ)) →
      Complex.exp (L_G z) = Polynomial.aeval z G.reducedChromaticPolynomial := fun {z} hz ↦ by
    simp only [L_G, Complex.exp_sum]
    rw [Finset.prod_congr rfl fun i _ ↦
      Complex.exp_log (Complex.slitPlane_ne_zero (hratio_props hz i).2.2.1), hprod_ratio hz]
  have hL_norm : ∀ {z : ℂ}, ‖z‖ ≤ 4 / (35 * (Δ : ℝ)) → ‖L_G z‖ ≤ (v : ℝ) := fun {z} hz ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (hratio_props hz i).2.2.2).trans
      (by simp [v]))
  have hL_diff : DifferentiableOn ℂ L_G (Metric.closedBall (0 : ℂ) R₀) := fun z hz ↦ by
    have hz_r₀ : ‖z‖ ≤ r₀ := by rw [Metric.mem_closedBall, dist_zero_right] at hz; exact hz
    have hz_disk := hr₀_le_disk hz_r₀
    have hL_eq : L_G = ∑ i : Fin v, fun w ↦ Complex.log (ratio i w) := by ext w; simp [L_G]
    rw [hL_eq]
    refine (DifferentiableAt.sum fun i _ ↦ ?_).differentiableWithinAt
    exact ((differentiableAt_evalReducedInduce G _ z).div
      (differentiableAt_evalReducedInduce G _ z) (hratio_props hz_disk i).1).clog
      (hratio_props hz_disk i).2.2.1
  have hp_ball : HasFPowerSeriesOnBall L_G (cauchyPowerSeries L_G 0 r₀) 0 R₀ :=
    hL_diff.hasFPowerSeriesOnBall hr₀_pos
  let p := cauchyPowerSeries L_G 0 r₀
  let c (n : ℕ) : ℂ := p n (fun _ ↦ 1)
  have hp_apply : ∀ (n : ℕ) (z : ℂ), p n (fun _ ↦ z) = c n * z ^ n := fun n z ↦ by
    have hsmul : (fun _ : Fin n ↦ z) = (fun _ : Fin n ↦ z • (1 : ℂ)) := by ext; simp
    rw [hsmul, (p n).map_smul_univ]; simp [c, mul_comm]
  have hsphere_bd : ∀ z ∈ Metric.sphere (0 : ℂ) r₀, ‖L_G z‖ ≤ (v : ℝ) := fun z hz ↦ by
    have hz_eq : ‖z‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    exact hL_norm (hr₀_le_disk hz_eq.le)
  have htail_bd : ∀ {z : ℂ}, ‖z‖ ≤ r₀ / 2 →
      ‖(c 0 + c 1 * z + c 2 * z ^ 2) - L_G z‖ ≤ 2 * (v : ℝ) * (‖z‖ / r₀) ^ 3 := fun {z} hz ↦ by
    have hz_lt : ‖z‖ < r₀ := by linarith
    have hz_eball : z ∈ Metric.eball (0 : ℂ) R₀ := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]; exact hz_lt
    have hhasSum : HasSum (fun n ↦ p n (fun _ ↦ z)) (L_G z) := by
      simpa using hp_ball.hasSum hz_eball
    have hterm_bd : ∀ n : ℕ, ‖p n (fun _ ↦ z)‖ ≤ (v : ℝ) * (‖z‖ / r₀) ^ n := fun n ↦ by
      simpa using TauCeti.norm_cauchyPowerSeries_apply_le_of_bound hr₀_pos hsphere_bd
        (by simp [Metric.mem_closedBall] : z ∈ Metric.closedBall (0 : ℂ) ‖z‖) n
    have hr_half : ‖z‖ / r₀ ≤ 1 / 2 := (div_le_iff₀ hr₀_pos).mpr (by linarith)
    have hsub := norm_sub_le_of_geometric_bound_of_hasSum (by linarith : ‖z‖ / r₀ < 1)
      hterm_bd hhasSum 3
    have hr3 : ∑ n ∈ Finset.range 3, p n (fun _ ↦ z) = c 0 + c 1 * z + c 2 * z ^ 2 := by
      simp [Finset.sum_range_succ, hp_apply]
    rw [hr3] at hsub
    exact hsub.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith)).trans_eq (by ring))
  have hc0 : c 0 = 0 := by
    simpa [hL_zero] using htail_bd (z := 0) (by rw [norm_zero]; positivity)
  let e_cnt : ℕ := G.edgeFinset.card
  let T_cnt : ℕ := (G.cliqueFinset 3).card
  have hc12 : c 1 = -(e_cnt : ℂ) ∧ c 2 = -((e_cnt : ℂ) / 2 + (T_cnt : ℂ)) := by
    obtain ⟨K_P, hK_P0, hK_P⟩ := poly_aeval_sub_quadratic_bound G.reducedChromaticPolynomial
    let K₁ : ℝ := 2 * (v : ℝ) / r₀ ^ 3
    have hK₁_0 : 0 ≤ K₁ := by positivity
    let M₁ : ℝ := ‖c 1‖ + ‖c 2‖ + K₁
    let δ : ℝ := min (min (r₀ / 2) 1) ((M₁ + 1)⁻¹)
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) zero_lt_one) (by positivity)
    let q₁ : ℂ := (G.reducedChromaticPolynomial.coeff 1 : ℂ)
    let q₂ : ℂ := (G.reducedChromaticPolynomial.coeff 2 : ℂ)
    let C_tot : ℝ := K_P + M₁ ^ 3 + 2 * K₁ + (‖c 1‖ * ‖c 2‖ + ‖c 2‖ ^ 2)
    have hC_tot_0 : 0 ≤ C_tot := by positivity
    have hlin_quad : ∀ t : ℝ, 0 < t → t ≤ δ →
        ‖(c 1 - q₁) * (t : ℂ) + (c 2 + c 1 ^ 2 / 2 - q₂) * (t : ℂ) ^ 2‖ ≤ C_tot * t ^ 3 := by
      intro t ht ht_δ
      let z : ℂ := (t : ℂ)
      have hz_norm : ‖z‖ = t := by simp [z, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have ht_r₀2 : t ≤ r₀ / 2 := ht_δ.trans ((min_le_left _ _).trans (min_le_left _ _))
      have ht_1 : t ≤ 1 := ht_δ.trans ((min_le_left _ _).trans (min_le_right _ _))
      have ht_inv : t ≤ (M₁ + 1)⁻¹ := ht_δ.trans (min_le_right _ _)
      have ht2_le : t ^ 2 ≤ t := by nlinarith
      have ht3_le : t ^ 3 ≤ t := by nlinarith
      let P₂ : ℂ := c 1 * z + c 2 * z ^ 2
      have hdiff_bd : ‖L_G z - P₂‖ ≤ K₁ * t ^ 3 := by
        have hb := htail_bd (z := z) (by rwa [hz_norm])
        rw [hc0, zero_add, norm_sub_rev, hz_norm, div_pow] at hb
        simpa [P₂, K₁, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hb
      have hP₂_t : ‖P₂‖ ≤ (‖c 1‖ + ‖c 2‖) * t := by
        have h1 := norm_add_le (c 1 * z) (c 2 * z ^ 2)
        rw [norm_mul, norm_mul, norm_pow, hz_norm] at h1
        linarith [mul_le_mul_of_nonneg_left ht2_le (norm_nonneg (c 2))]
      have hP₂_le_one : ‖P₂‖ ≤ 1 :=
        (hP₂_t.trans (mul_le_mul (by simp only [M₁]; linarith) ht_inv ht.le
          (by positivity))).trans_eq (mul_inv_cancel₀ (by positivity))
      have hLz_bd : ‖L_G z‖ ≤ M₁ * t := by
        have h1 : ‖L_G z‖ ≤ ‖P₂‖ + ‖L_G z - P₂‖ := by simpa using norm_add_le P₂ (L_G z - P₂)
        have hK₁_t : K₁ * t ^ 3 ≤ K₁ * t := mul_le_mul_of_nonneg_left ht3_le hK₁_0
        have hsum_M : (‖c 1‖ + ‖c 2‖) * t + K₁ * t = M₁ * t := by simp only [M₁]; ring
        linarith
      have hLz_le_one : ‖L_G z‖ ≤ 1 :=
        (hLz_bd.trans (mul_le_mul (by linarith) ht_inv ht.le (by positivity))).trans_eq
          (mul_inv_cancel₀ (by positivity))
      have hexp_bd : ‖Complex.exp (L_G z) - (1 + L_G z + (L_G z) ^ 2 / 2)‖ ≤ M₁ ^ 3 * t ^ 3 := by
        have hb := Complex.exp_bound' (x := L_G z) (n := 3) (by linarith : ‖L_G z‖ / 4 ≤ 1 / 2)
        have hr3 : ∑ m ∈ Finset.range 3, (L_G z) ^ m / (m.factorial : ℂ) =
            1 + L_G z + (L_G z) ^ 2 / 2 := by simp [Finset.sum_range_succ, Nat.factorial]
        have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
        rw [hr3, hfac] at hb
        calc ‖Complex.exp (L_G z) - (1 + L_G z + (L_G z) ^ 2 / 2)‖
            ≤ ‖L_G z‖ ^ 3 := by linarith [pow_nonneg (norm_nonneg (L_G z)) 3]
          _ ≤ (M₁ * t) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hLz_bd 3
          _ = M₁ ^ 3 * t ^ 3 := by ring
      have hexp_Q := hL_exp (hr₀_le_disk (by linarith : ‖z‖ ≤ r₀))
      have hQ_bd : ‖Polynomial.aeval z G.reducedChromaticPolynomial -
          (1 + q₁ * z + q₂ * z ^ 2)‖ ≤ K_P * t ^ 3 := by
        have hb := hK_P z (by rwa [hz_norm])
        rwa [coeff_reducedChromaticPolynomial_zero, Int.cast_one, hz_norm] at hb
      have hquad_diff : ‖(1 + L_G z + (L_G z) ^ 2 / 2) - (1 + P₂ + P₂ ^ 2 / 2)‖ ≤
          2 * K₁ * t ^ 3 := by
        have hfac_eq : (1 + L_G z + (L_G z) ^ 2 / 2) - (1 + P₂ + P₂ ^ 2 / 2) =
            (L_G z - P₂) * (1 + (L_G z + P₂) / 2) := by ring
        have h2_le : ‖(1 : ℂ) + (L_G z + P₂) / 2‖ ≤ 2 := by
          have h1 := norm_add_le (1 : ℂ) ((L_G z + P₂) / 2)
          have h2 := norm_add_le (L_G z) P₂
          rw [norm_one, norm_div, Complex.norm_ofNat] at h1; linarith
        rw [hfac_eq, norm_mul]
        calc ‖L_G z - P₂‖ * ‖(1 : ℂ) + (L_G z + P₂) / 2‖
            ≤ (K₁ * t ^ 3) * 2 := mul_le_mul hdiff_bd h2_le (norm_nonneg _) (by positivity)
          _ = 2 * K₁ * t ^ 3 := by ring
      have hP₂_tail : ‖(1 + P₂ + P₂ ^ 2 / 2) - (1 + c 1 * z + (c 2 + c 1 ^ 2 / 2) * z ^ 2)‖ ≤
          (‖c 1‖ * ‖c 2‖ + ‖c 2‖ ^ 2) * t ^ 3 := by
        have hid : (1 + P₂ + P₂ ^ 2 / 2) - (1 + c 1 * z + (c 2 + c 1 ^ 2 / 2) * z ^ 2) =
            (c 1 * c 2 + c 2 ^ 2 * z / 2) * z ^ 3 := by simp only [P₂]; ring
        rw [hid, norm_mul, norm_pow, hz_norm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 := norm_add_le (c 1 * c 2) (c 2 ^ 2 * z / 2)
        rw [norm_mul, norm_div, Complex.norm_ofNat, norm_mul, norm_pow, hz_norm] at h1
        nlinarith [norm_nonneg (c 2)]
      have hdecomp : (c 1 - q₁) * z + (c 2 + c 1 ^ 2 / 2 - q₂) * z ^ 2 =
          (Polynomial.aeval z G.reducedChromaticPolynomial - (1 + q₁ * z + q₂ * z ^ 2)) -
          (Complex.exp (L_G z) - (1 + L_G z + (L_G z) ^ 2 / 2)) -
          ((1 + L_G z + (L_G z) ^ 2 / 2) - (1 + P₂ + P₂ ^ 2 / 2)) -
          ((1 + P₂ + P₂ ^ 2 / 2) - (1 + c 1 * z + (c 2 + c 1 ^ 2 / 2) * z ^ 2)) := by
        rw [hexp_Q]; ring
      rw [show (t : ℂ) = z from rfl, hdecomp]
      set A := Polynomial.aeval z G.reducedChromaticPolynomial - (1 + q₁ * z + q₂ * z ^ 2)
      set B := Complex.exp (L_G z) - (1 + L_G z + (L_G z) ^ 2 / 2)
      set D₁ := (1 + L_G z + (L_G z) ^ 2 / 2) - (1 + P₂ + P₂ ^ 2 / 2)
      set D₂ := (1 + P₂ + P₂ ^ 2 / 2) - (1 + c 1 * z + (c 2 + c 1 ^ 2 / 2) * z ^ 2)
      have ht_tri1 := norm_sub_le (A - B - D₁) D₂
      have ht_tri2 := norm_sub_le (A - B) D₁
      have ht_tri3 := norm_sub_le A B
      have hsum_C : K_P * t ^ 3 + M₁ ^ 3 * t ^ 3 + 2 * K₁ * t ^ 3 +
          (‖c 1‖ * ‖c 2‖ + ‖c 2‖ ^ 2) * t ^ 3 = C_tot * t ^ 3 := by simp only [C_tot]; ring
      linarith
    rcases eq_zero_of_norm_linear_quad_le_cube hδ_pos hC_tot_0 hlin_quad with ⟨ha₁, ha₂⟩
    have hq₁_val : q₁ = -(e_cnt : ℂ) := by simp [q₁, e_cnt, coeff_reducedChromaticPolynomial_one]
    have hq₂_val : q₂ = (e_cnt : ℂ) * ((e_cnt : ℂ) - 1) / 2 - (T_cnt : ℂ) := by
      have h2 := two_mul_choose_two_eq e_cnt
      simp only [q₂, coeff_reducedChromaticPolynomial_two G, Int.cast_sub, Int.cast_natCast,
        e_cnt, T_cnt]
      linear_combination (1 / 2 : ℂ) * h2
    have hc1 : c 1 = -(e_cnt : ℂ) := by linear_combination ha₁ + hq₁_val
    refine ⟨hc1, ?_⟩
    rw [hc1, hq₂_val] at ha₂
    linear_combination ha₂
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq
  let x : ℝ := q⁻¹
  have hx_pos : 0 < x := inv_pos.mpr hq_pos
  have hx_le_r02 : x ≤ r₀ / 2 := by
    have h1 : x ≤ (18 * (Δ : ℝ))⁻¹ := inv_anti₀ (by positivity) hq
    have h2 : (18 * (Δ : ℝ))⁻¹ = r₀ / 2 := by simp only [r₀]; field_simp; ring
    linarith
  let z : ℂ := (x : ℂ)
  have hz_norm : ‖z‖ = x := by simp [z, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have hz_r02 : ‖z‖ ≤ r₀ / 2 := by rwa [hz_norm]
  have hz_r0 : ‖z‖ ≤ r₀ := hz_r02.trans (by linarith)
  have hx_abs_disk : |x| ≤ 4 / (35 * (Δ : ℝ)) := by
    rw [abs_of_pos hx_pos, ← hz_norm]; exact hr₀_le_disk hz_r0
  let ratioR (i : Fin v) : ℝ :=
    Polynomial.aeval x (G.induce (W_seq ((i : ℕ) + 1) : Set V)).reducedChromaticPolynomial /
      Polynomial.aeval x (G.induce (W_seq (i : ℕ) : Set V)).reducedChromaticPolynomial
  have hratioR_pos : ∀ i : Fin v, 0 < ratioR i := fun i ↦
    div_pos (aeval_reducedChromaticPolynomial_induce_real_pos G hΔ hdeg_nbhd hx_abs_disk _)
      (aeval_reducedChromaticPolynomial_induce_real_pos G hΔ hdeg_nbhd hx_abs_disk _)
  have hL_real_cast : L_G z =
      ((Real.log
        (Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) / q ^ v) : ℝ) : ℂ) := by
    have hsum_log : L_G z = ∑ i : Fin v, ((Real.log (ratioR i) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hcast_r : ((ratioR i : ℝ) : ℂ) = ratio i z := by
          simp [ratioR, ratio, z, evalReducedInduce, Complex.ofReal_div, aeval_real_to_complex]
        rw [Complex.ofReal_log (hratioR_pos i).le, hcast_r]
    rw [hsum_log, ← Complex.ofReal_sum, ← Real.log_prod (fun i _ ↦ (hratioR_pos i).ne')]
    have hprod_cast : (((∏ i : Fin v, ratioR i : ℝ)) : ℂ) =
        Polynomial.aeval z G.reducedChromaticPolynomial := by
      rw [Complex.ofReal_prod]
      refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans (hprod_ratio (hr₀_le_disk hz_r0))
      simp [ratioR, ratio, z, evalReducedInduce, Complex.ofReal_div, aeval_real_to_complex]
    have hprod_eq : (∏ i : Fin v, ratioR i) = Polynomial.aeval x G.reducedChromaticPolynomial :=
      Complex.ofReal_injective (hprod_cast.trans (aeval_real_to_complex _ x).symm)
    rw [hprod_eq, aeval_chromaticPolynomial_eq_pow_mul_aeval_inv G hq_pos.ne',
      mul_div_cancel_left₀ _ (pow_ne_zero v hq_pos.ne')]
  have hmain_c := htail_bd hz_r02
  rw [hc0, zero_add, hc12.1, hc12.2, hL_real_cast, norm_sub_rev, hz_norm] at hmain_c
  have hlhs_cast : (((Real.log (Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) /
    q ^ v) -
      (-(e_cnt : ℝ) / q - ((e_cnt : ℝ) / 2 + (T_cnt : ℝ)) / q ^ 2) : ℝ)) : ℂ) =
      ((Real.log
        (Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) / q ^ v) : ℝ) : ℂ) -
        (-(e_cnt : ℂ) * z + -((e_cnt : ℂ) / 2 + (T_cnt : ℂ)) * z ^ 2) := by
    simp only [z, x, div_eq_mul_inv]; push_cast; ring
  rw [← hlhs_cast, Complex.norm_real, Real.norm_eq_abs] at hmain_c
  have hrhs_eq : 2 * (v : ℝ) * (x / r₀) ^ 3 = 1458 * (Δ : ℝ) ^ 3 * (v : ℝ) / q ^ 3 := by
    simp only [x, r₀]; field_simp; ring
  rwa [hrhs_eq] at hmain_c

/-- Exact multiplicative form of Fadnavis's second-order cluster expansion with explicit remainder
bounded in absolute value by `1458 * Δ ^ 3 * |V| / q ^ 3`. -/
theorem exists_aeval_chromaticPolynomial_eq_pow_mul_exp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : G.maxDegree ≤ Δ) {q : ℝ} (hq : 18 * (Δ : ℝ) ≤ q) :
    ∃ r : ℝ, |r| ≤ 1458 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) / q ^ 3 ∧
      Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) =
        q ^ Fintype.card V *
          Real.exp (-(G.edgeFinset.card : ℝ) / q -
            ((G.edgeFinset.card : ℝ) / 2 + ((G.cliqueFinset 3).card : ℝ)) / q ^ 2 + r) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hdiv_pos : 0 < Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) / q ^
    Fintype.card V :=
    div_pos (aeval_chromaticPolynomial_pos_of_maxDegree_le G hΔ hdeg (by linarith))
      (pow_pos hq_pos _)
  refine ⟨_, abs_log_aeval_chromaticPolynomial_div_pow_sub_le G hΔ hdeg hq, ?_⟩
  rw [add_sub_cancel, Real.exp_log hdiv_pos, mul_div_cancel₀ _ (pow_ne_zero _ hq_pos.ne')]

/-- Multiplicative upper bound on `P_G(q)` for `q ≥ 18 * Δ` from Fadnavis's second-order cluster
expansion. -/
theorem aeval_chromaticPolynomial_le_pow_mul_exp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : G.maxDegree ≤ Δ) {q : ℝ} (hq : 18 * (Δ : ℝ) ≤ q) :
    Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) ≤
      q ^ Fintype.card V *
        Real.exp (-(G.edgeFinset.card : ℝ) / q -
          ((G.edgeFinset.card : ℝ) / 2 + ((G.cliqueFinset 3).card : ℝ)) / q ^ 2 +
          1458 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) / q ^ 3) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq
  obtain ⟨r, hr, heq⟩ := exists_aeval_chromaticPolynomial_eq_pow_mul_exp G hΔ hdeg hq
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [le_abs_self r])) (pow_nonneg hq_pos.le _)

/-- Multiplicative lower bound on `P_G(q)` for `q ≥ 18 * Δ` from Fadnavis's second-order cluster
expansion. -/
theorem pow_mul_exp_le_aeval_chromaticPolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : G.maxDegree ≤ Δ) {q : ℝ} (hq : 18 * (Δ : ℝ) ≤ q) :
    q ^ Fintype.card V *
        Real.exp (-(G.edgeFinset.card : ℝ) / q -
          ((G.edgeFinset.card : ℝ) / 2 + ((G.cliqueFinset 3).card : ℝ)) / q ^ 2 -
          1458 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) / q ^ 3) ≤
      Polynomial.aeval q (PaperLib.Combinatorics.chromaticPolynomial G) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq
  obtain ⟨r, hr, heq⟩ := exists_aeval_chromaticPolynomial_eq_pow_mul_exp G hΔ hdeg hq
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hr).1])) (pow_nonneg hq_pos.le _)

end FadnavisExpansion

/-! ### 5. Three-Vertex Evaluations and Separation Witnesses on `Fin 3` -/

section Witnesses

private lemma reducedChromaticPolynomial_fin_three_eq_quad (G : SimpleGraph (Fin 3)) :
    G.reducedChromaticPolynomial =
      1 + Polynomial.C (G.reducedChromaticPolynomial.coeff 1) * Polynomial.X +
        Polynomial.C (G.reducedChromaticPolynomial.coeff 2) * Polynomial.X ^ 2 := by
  have hc0 := coeff_reducedChromaticPolynomial_zero G
  have hc3 : G.reducedChromaticPolynomial.coeff 3 = 0 := by
    have h := coeff_reducedChromaticPolynomial_of_le G (k := 3) (by simp)
    rw [Fintype.card_fin, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero] at h
    simpa using h.trans (eval_chromaticPolynomial_natCast G 0)
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X]
  match k with
  | 0 => simp [hc0]
  | 1 => simp
  | 2 => simp
  | 3 => simp [hc3]
  | k + 4 =>
    rw [coeff_reducedChromaticPolynomial_of_gt G (by rw [Fintype.card_fin]; omega)]
    split_ifs <;> first | contradiction | omega

/-- Closed form of `SimpleGraph.reducedChromaticPolynomial` on the complete graph $K_3$ (`Fin 3`):
$Q_{K_3}(Z) = (1 - Z)(1 - 2Z) = 1 - 3Z + 2Z^2$. -/
theorem reducedChromaticPolynomial_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).reducedChromaticPolynomial =
      (1 - Polynomial.X) * (1 - 2 * Polynomial.X) := by
  rw [reducedChromaticPolynomial_fin_three_eq_quad, coeff_reducedChromaticPolynomial_one,
    coeff_reducedChromaticPolynomial_two]
  have hedges : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hcliques : ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).card = 1 := by decide
  rw [hedges, hcliques]; norm_num; ring

/-- Closed form of `SimpleGraph.reducedChromaticPolynomial` on the path graph $P_3$ (`pathGraph
  3`):
$Q_{P_3}(Z) = (1 - Z)^2 = 1 - 2Z + Z^2$. -/
theorem reducedChromaticPolynomial_pathGraph_three :
    (pathGraph 3).reducedChromaticPolynomial = (1 - Polynomial.X) ^ 2 := by
  rw [reducedChromaticPolynomial_fin_three_eq_quad, coeff_reducedChromaticPolynomial_one,
    coeff_reducedChromaticPolynomial_two]
  have hedges : (pathGraph 3).edgeFinset.card = 2 := by decide
  have hcliques : ((pathGraph 3).cliqueFinset 3).card = 0 := by decide
  rw [hedges, hcliques]; norm_num; ring

/-- Non-vacuity and separation witness at the Fadnavis threshold $q = 18\Delta = 36$ ($\Delta = 2$)
on `Fin 3`: both $K_3$ and $P_3$ satisfy `maxDegree ≤ 2` and `0 < P_{K_3}(36) < P_{P_3}(36)`. -/
theorem aeval_chromaticPolynomial_top_lt_pathGraph_three_at_36 :
    (⊤ : SimpleGraph (Fin 3)).maxDegree ≤ 2 ∧
      (pathGraph 3).maxDegree ≤ 2 ∧
      0 < Polynomial.aeval (36 : ℝ) (PaperLib.Combinatorics.chromaticPolynomial (⊤ :
        SimpleGraph (Fin 3))) ∧
      Polynomial.aeval (36 : ℝ) (PaperLib.Combinatorics.chromaticPolynomial (⊤ : SimpleGraph
        (Fin 3))) <
        Polynomial.aeval (36 : ℝ) (PaperLib.Combinatorics.chromaticPolynomial (pathGraph 3)) := by
  have hd_top : (⊤ : SimpleGraph (Fin 3)).maxDegree ≤ 2 := by decide
  have hd_path : (pathGraph 3).maxDegree ≤ 2 := by decide
  refine ⟨hd_top, hd_path,
    aeval_chromaticPolynomial_pos_of_maxDegree_le _ (by omega) hd_top (by norm_num), ?_⟩
  rw [chromaticPolynomial_top_fin_three, chromaticPolynomial_pathGraph_three]
  simp only [map_mul, map_sub, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
  norm_num

end Witnesses

end SimpleGraph
