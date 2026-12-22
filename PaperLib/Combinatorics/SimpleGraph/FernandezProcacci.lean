module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import PaperLib.Probability.Combinatorics.ShearerMeasure.Defs
public import Mathlib.Analysis.Complex.Norm

import TauCeti.Data.Finset.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Multivariate Independence Polynomial, Smallest Real Root, and the Fernández–Procacci Criterion

This module develops three foundational, paper-independent tools for the independence polynomial of
finite simple graphs on canonical `SimpleGraph` carriers:

1. **Multivariate independence polynomial (`SimpleGraph.mvIndependenceEval`,
   `SimpleGraph.mvIndepSum`)**: the partition function
   $Z_G(\mathbf{z}) = \sum_{I \in \mathcal{I}(G)} \prod_{v \in I} z_v$ of the abstract hard-core
   polymer gas over any commutative semiring, together with its restriction $Z_W(\mathbf{z})$ to
   vertex subsets $W \subseteq V$, exact specialization to `SimpleGraph.independencePolynomial` and
   `ProbabilityTheory.shearerFunction`, and the exact closed-neighborhood inclusion-exclusion
   identity
   $$Z_{W \setminus A}(\mathbf{z})
     = \sum_{\substack{S \subseteq A \\ S \in \mathcal{I}(G)}}
       \Bigl(\prod_{u \in S} (-z_u)\Bigr) Z_{W \setminus N^+_W[S]}(\mathbf{z}).$$
2. **Real root closest to the origin (`SimpleGraph.smallestRealIndepRoot`)**: defined via
   `ProbabilityTheory.shearerFinThreshold` as $\lambda_1(G) := p_{\mathrm{Sh}}(G) - 1$, proved to
   be the unique largest (closest-to-origin) real root of `G.independencePolynomial` on every
   nonempty finite simple graph, invariant under graph isomorphism, and satisfying
   $\lambda_1(G \oplus H) = \max(\lambda_1(G), \lambda_1(H))$.
3. **Fernández–Procacci zero-free polydisc criterion (Fernández–Procacci 2007, *Comm. Math. Phys.*
   274, 123–140)**: for any nonnegative weights $\mu : V \to \mathbb{R}_{\ge 0}$, setting
   $\varphi_v(\mu) = \sum_{S \subseteq N(v),\, S \in \mathcal{I}(G)} \prod_{u \in S} \mu_u$ and
   $r^*_v(\mu) = \mu_v / (\mu_v + \varphi_v(\mu))$, every complex activity vector $\mathbf{z}$ in
   the closed polydisc $|z_v| \le r^*_v(\mu)$ satisfies
   $|Z_G(\mathbf{z})| \ge \prod_{v \in V} (1 + \mu_v)^{-1} > 0$, hence $Z_G(\mathbf{z}) \ne 0$ and
   $Z_G(-\mathbf{r}^*) > 0$.

## Main declarations

- `SimpleGraph.mvIndepSum`, `SimpleGraph.mvIndependenceEval`,
  `SimpleGraph.mvIndependenceEval_const`, `SimpleGraph.mvIndepSum_sdiff_eq_sum_indep`.
- `SimpleGraph.smallestRealIndepRoot`, `SimpleGraph.smallestRealIndepRoot_neg`,
  `SimpleGraph.aeval_smallestRealIndepRoot_eq_zero`,
  `SimpleGraph.aeval_independencePolynomial_pos_of_gt_smallestRealIndepRoot`,
  `SimpleGraph.le_smallestRealIndepRoot_of_aeval_eq_zero`,
  `SimpleGraph.smallestRealIndepRoot_eq_sSup`,
  `SimpleGraph.smallestRealIndepRoot_le_neg_of_zeroFree_open`,
  `SimpleGraph.smallestRealIndepRoot_lt_neg_of_zeroFree_closed`,
  `SimpleGraph.Iso.smallestRealIndepRoot_eq`, `SimpleGraph.smallestRealIndepRoot_sum`.
- `SimpleGraph.fpNeighborhoodSum`, `SimpleGraph.fpRadius`,
  `SimpleGraph.norm_mvIndependenceEval_ge_of_norm_le_fpRadius`,
  `SimpleGraph.mvIndependenceEval_ne_zero_of_norm_le_fpRadius`,
  `SimpleGraph.mvIndependenceEval_neg_fpRadius_pos`.
- Concrete witnesses on $K_2$ (`⊤ : SimpleGraph (Fin 2)`) and $P_3$ (`pathGraph 3`).

## References

* Paula M. S. Fialho, Aldo Procacci, *On the independent set polynomial of graphs and claw-free
  graphs*, arXiv:2505.22766 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Multivariate Independence Polynomial and Subset Inclusion-Exclusion -/

section MultivariateIndep

variable {V R : Type*}

/-- The multivariate independence sum restricted to a finite vertex subset `W`:
$Z_W(\mathbf{z}) = \sum_{I \subseteq W,\, I \in \mathcal{I}(G)} \prod_{v \in I} z_v$. -/
noncomputable def mvIndepSum [CommSemiring R] (G : SimpleGraph V) (W : Finset V) (z : V → R) : R :=
  by
    classical
    exact ∑ I ∈ W.powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)), ∏ v ∈ I, z v

/-- Definitional unfolding of `SimpleGraph.mvIndepSum`. -/
lemma mvIndepSum_def [CommSemiring R] (G : SimpleGraph V) (W : Finset V) (z : V → R)
    [DecidablePred fun I : Finset V ↦ G.IsIndepSet (I : Set V)] :
    G.mvIndepSum W z =
      ∑ I ∈ W.powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)), ∏ v ∈ I, z v := by
  unfold mvIndepSum
  congr 1
  ext I
  simp

/-- The multivariate independence polynomial evaluated at vertex activities `z : V → R`:
$Z_G(\mathbf{z}) = \sum_{I \in \mathcal{I}(G)} \prod_{v \in I} z_v$. -/
noncomputable def mvIndependenceEval [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (z : V → R) : R :=
  ∑ I ∈ G.indepFinsets, ∏ v ∈ I, z v

/-- Definitional unfolding of `SimpleGraph.mvIndependenceEval`. -/
lemma mvIndependenceEval_def [Fintype V] [CommSemiring R] (G : SimpleGraph V) (z : V → R) :
    G.mvIndependenceEval z = ∑ I ∈ G.indepFinsets, ∏ v ∈ I, z v := by
  unfold mvIndependenceEval
  rfl

/-- `mvIndepSum G Finset.univ z` coincides with `G.mvIndependenceEval z`. -/
@[simp]
theorem mvIndepSum_univ [Fintype V] [CommSemiring R] (G : SimpleGraph V) (z : V → R) :
    G.mvIndepSum Finset.univ z = G.mvIndependenceEval z := by
  classical
  rw [mvIndepSum_def, mvIndependenceEval_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext I
  simp [mem_indepFinsets]

/-- On the empty vertex set, `mvIndepSum` equals `1`. -/
@[simp]
theorem mvIndepSum_empty [CommSemiring R] (G : SimpleGraph V) (z : V → R) :
    G.mvIndepSum ∅ z = 1 := by
  classical
  rw [mvIndepSum_def]
  have h : (∅ : Finset V).powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)) = {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
    exact ⟨And.left, fun hI ↦ ⟨hI, by subst hI; simp [isIndepSet_iff]⟩⟩
  rw [h]
  simp

/-- At the zero activity vector, `mvIndepSum` equals `1`. -/
@[simp]
theorem mvIndepSum_zero [CommSemiring R] (G : SimpleGraph V) (W : Finset V) :
    G.mvIndepSum W (0 : V → R) = 1 := by
  classical
  rw [mvIndepSum_def, Finset.sum_eq_single ∅]
  · simp
  · intro I _ hne
    obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hne
    exact Finset.prod_eq_zero hv rfl
  · intro hmem
    exact absurd (Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset W, by simp [isIndepSet_iff]⟩) hmem

/-- At the zero activity vector, `mvIndependenceEval` equals `1`. -/
@[simp]
theorem mvIndependenceEval_zero [Fintype V] [CommSemiring R] (G : SimpleGraph V) :
    G.mvIndependenceEval (0 : V → R) = 1 := by
  rw [← mvIndepSum_univ, mvIndepSum_zero]

/-- Evaluating `mvIndependenceEval` at a constant activity `fun _ ↦ x` yields the univariate
independence polynomial `Polynomial.aeval x G.independencePolynomial`. -/
@[simp]
theorem mvIndependenceEval_const [Fintype V] [CommRing R] (G : SimpleGraph V) (x : R) :
    G.mvIndependenceEval (fun _ ↦ x) = Polynomial.aeval x G.independencePolynomial := by
  rw [mvIndependenceEval_def, independencePolynomial_def, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp

/-- Evaluating `mvIndepSum` at the constant real activity `-(1 - p)` recovers
`ProbabilityTheory.shearerFunction`. -/
theorem mvIndepSum_const_neg_one_sub (G : SimpleGraph V) (W : Finset V) (p : ℝ) :
    G.mvIndepSum W (fun _ ↦ -(1 - p)) = ProbabilityTheory.shearerFunction G W p := by
  classical
  rw [mvIndepSum_def, ProbabilityTheory.shearerFunction_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp

/-- Closed neighborhood of a finset `S` inside a finset `W`:
$N^+_W[S] = \{w \in W \mid w \in S \lor \exists u \in S,\ G.\mathrm{Adj}\ u\ w\}$. -/
private noncomputable def closedNbhdIn (G : SimpleGraph V) (W S : Finset V) : Finset V := by
  classical
  exact W.filter fun w ↦ w ∈ S ∨ ∃ u ∈ S, G.Adj u w

private lemma mem_closedNbhdIn {G : SimpleGraph V} {W S : Finset V} {w : V} :
    w ∈ closedNbhdIn G W S ↔ w ∈ W ∧ (w ∈ S ∨ ∃ u ∈ S, G.Adj u w) := by
  classical
  simp [closedNbhdIn]

private lemma closedNbhdIn_empty (G : SimpleGraph V) (W : Finset V) :
    closedNbhdIn G W ∅ = ∅ := by
  ext w
  simp [mem_closedNbhdIn]

private lemma closedNbhdIn_insert [DecidableEq V] (G : SimpleGraph V) (W S : Finset V) (u : V) :
    closedNbhdIn G W (insert u S) = closedNbhdIn G W {u} ∪ closedNbhdIn G W S := by
  ext w
  simp only [mem_closedNbhdIn, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, (rfl | hS) | ⟨x, rfl | hx, hadj⟩⟩
    · exact Or.inl ⟨hw, Or.inl rfl⟩
    · exact Or.inr ⟨hw, Or.inl hS⟩
    · exact Or.inl ⟨hw, Or.inr ⟨x, rfl, hadj⟩⟩
    · exact Or.inr ⟨hw, Or.inr ⟨x, hx, hadj⟩⟩
  · rintro (⟨hw, rfl | ⟨x, rfl, hadj⟩⟩ | ⟨hw, hS | ⟨x, hx, hadj⟩⟩)
    · exact ⟨hw, Or.inl (Or.inl rfl)⟩
    · exact ⟨hw, Or.inr ⟨x, Or.inl rfl, hadj⟩⟩
    · exact ⟨hw, Or.inl (Or.inr hS)⟩
    · exact ⟨hw, Or.inr ⟨x, Or.inr hx, hadj⟩⟩

private lemma sdiff_closedNbhdIn_insert [DecidableEq V] (G : SimpleGraph V)
    (W S : Finset V) (u : V) :
    W \ closedNbhdIn G W (insert u S) =
      (W \ closedNbhdIn G W {u}) \ closedNbhdIn G (W \ closedNbhdIn G W {u}) S := by
  ext w
  simp only [Finset.mem_sdiff, closedNbhdIn_insert, Finset.mem_union, mem_closedNbhdIn]
  constructor
  · rintro ⟨hw, hnot⟩
    refine ⟨⟨hw, fun h ↦ hnot (Or.inl h)⟩, ?_⟩
    rintro ⟨_, hS⟩
    exact hnot (Or.inr ⟨hw, hS⟩)
  · rintro ⟨⟨hw, hnu⟩, hnS⟩
    refine ⟨hw, ?_⟩
    rintro (hu | ⟨_, hS⟩)
    · exact hnu hu
    · exact hnS ⟨⟨hw, hnu⟩, hS⟩

/-- Single-vertex deletion recurrence for `mvIndepSum`:
$Z_W(\mathbf{z}) = Z_{W \setminus \{v\}}(\mathbf{z}) + z_v Z_{W \setminus N^+_W[v]}(\mathbf{z})$
for any $v \in W$. -/
theorem mvIndepSum_eq_erase_add_mul [DecidableEq V] [CommSemiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {W : Finset V} {v : V} (hv : v ∈ W) (z : V → R) :
    G.mvIndepSum W z =
      G.mvIndepSum (W.erase v) z +
        z v * G.mvIndepSum (W.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w) z := by
  classical
  let P := W.powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V))
  have hpart :
      ∑ I ∈ P, ∏ x ∈ I, z x =
        (∑ I ∈ P.filter (fun I ↦ v ∉ I), ∏ x ∈ I, z x) +
          ∑ I ∈ P.filter (fun I ↦ v ∈ I), ∏ x ∈ I, z x := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun I ↦ v ∉ I)]
    congr 1
    refine Finset.sum_congr (by ext I; simp) fun _ _ ↦ rfl
  rw [mvIndepSum_def, hpart]
  congr 1
  · rw [mvIndepSum_def]
    congr 1
    ext I
    simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase]
    exact ⟨fun ⟨⟨hsub, hind⟩, hnv⟩ ↦ ⟨fun x hx ↦ ⟨fun hxv ↦ hnv (hxv ▸ hx), hsub hx⟩, hind⟩,
      fun ⟨hsub, hind⟩ ↦ ⟨⟨fun x hx ↦ (hsub hx).2, hind⟩, fun hvI ↦ (hsub hvI).1 rfl⟩⟩
  · rw [mvIndepSum_def, Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun J ↦ insert v J) ?_ ?_ ?_ ?_
    · intro J hJ
      have hJ' : J ⊆ W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w) ∧ G.IsIndepSet (J : Set V) := by
        simpa only [Finset.mem_filter, Finset.mem_powerset] using hJ
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hv, hJ'.1.trans (Finset.filter_subset _ W)⟩, ?_⟩,
        Finset.mem_insert_self v J⟩
      intro x hx y hy hxy hadj
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxJ <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyJ
      · exact hxy rfl
      · exact (Finset.mem_filter.mp (hJ'.1 hyJ)).2.2 hadj
      · exact (Finset.mem_filter.mp (hJ'.1 hxJ)).2.2 hadj.symm
      · exact hJ'.2 hxJ hyJ hxy hadj
    · intro J₁ hJ₁ J₂ hJ₂ heq
      have hJ₁' : J₁ ⊆ W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hJ₁)).1
      have hJ₂' : J₂ ⊆ W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hJ₂)).1
      have hv1 : v ∉ J₁ := fun h ↦ (Finset.mem_filter.mp (hJ₁' h)).2.1 rfl
      have hv2 : v ∉ J₂ := fun h ↦ (Finset.mem_filter.mp (hJ₂' h)).2.1 rfl
      simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using
        congrArg (fun S ↦ S.erase v) heq
    · intro I hI
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hI
      refine ⟨I.erase v, ?_, Finset.insert_erase hI.2⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun w hw ↦ Finset.mem_filter.mpr ⟨hI.1.1 (Finset.mem_of_mem_erase hw),
        (Finset.mem_erase.mp hw).1, fun hadj ↦
          hI.1.2 hI.2 (Finset.mem_of_mem_erase hw) (Ne.symm (Finset.mem_erase.mp hw).1) hadj⟩,
        hI.1.2.mono (Finset.coe_subset.mpr (Finset.erase_subset v I))⟩
    · intro J hJ
      have hJ' : J ⊆ W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).1
      have hvJ : v ∉ J := fun h ↦ (Finset.mem_filter.mp (hJ' h)).2.1 rfl
      rw [Finset.prod_insert hvJ]

/-- Exact closed-neighborhood inclusion-exclusion identity for `mvIndepSum` over any commutative
ring `R`: for every $A \subseteq W$,
$$Z_{W \setminus A}(\mathbf{z})
  = \sum_{\substack{S \subseteq A \\ S \in \mathcal{I}(G)}}
    \Bigl(\prod_{u \in S} (-z_u)\Bigr)
    Z_{\{w \in W \mid w \notin S \land
      \forall u \in S,\, \neg G.\mathrm{Adj}\ u\ w\}}(\mathbf{z}).$$
-/
theorem mvIndepSum_sdiff_eq_sum_indep [DecidableEq V] [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {W A : Finset V} (hAW : A ⊆ W) (z : V → R)
    [DecidablePred fun S : Finset V ↦ G.IsIndepSet (S : Set V)] :
    G.mvIndepSum (W \ A) z =
      ∑ S ∈ A.powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V)),
        (∏ u ∈ S, (-z u)) *
          G.mvIndepSum (W.filter fun w ↦ w ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u w) z := by
  classical
  let indW := W.powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V))
  let indA := A.powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V))
  let rem (S : Finset V) := W.filter fun w ↦ w ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u w
  let indRem (S : Finset V) :=
    (rem S).powerset.filter (fun J : Finset V ↦ G.IsIndepSet (J : Set V))
  have hrhs :
      (∑ S ∈ indA, (∏ u ∈ S, (-z u)) * G.mvIndepSum (rem S) z) =
        ∑ I ∈ indW, (∑ S ∈ (I ∩ A).powerset, (-1 : R) ^ S.card) * ∏ x ∈ I, z x := by
    have h1 :
        (∑ S ∈ indA, (∏ u ∈ S, (-z u)) * G.mvIndepSum (rem S) z) =
          ∑ p ∈ indA.sigma indRem,
            (-1 : R) ^ p.1.card * (∏ u ∈ p.1, z u) * ∏ x ∈ p.2, z x := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [mvIndepSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hneg : ∏ u ∈ S, (-z u) = (-1 : R) ^ S.card * ∏ u ∈ S, z u := by
        simp [Finset.prod_neg]
      rw [hneg]
    have h2 :
        (∑ I ∈ indW, (∑ S ∈ (I ∩ A).powerset, (-1 : R) ^ S.card) * ∏ x ∈ I, z x) =
          ∑ q ∈ indW.sigma (fun I ↦ (I ∩ A).powerset),
            (-1 : R) ^ q.2.card * ∏ x ∈ q.1, z x := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_mul]
    rw [h1, h2]
    refine Finset.sum_nbij (fun p ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨S, J⟩ hp
      simp only [Finset.mem_sigma, indA, indRem, indW, rem, Finset.mem_filter,
        Finset.mem_powerset] at hp ⊢
      obtain ⟨⟨hSA, hSind⟩, ⟨hJrem, hJind⟩⟩ := hp
      refine ⟨⟨Finset.union_subset (hSA.trans hAW)
        (hJrem.trans (Finset.filter_subset _ W)), ?_⟩,
        Finset.subset_inter Finset.subset_union_left hSA⟩
      intro x hx y hy hxy hadj
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxS | hxJ <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyS | hyJ
      · exact hSind hxS hyS hxy hadj
      · exact (Finset.mem_filter.mp (hJrem hyJ)).2.2 x hxS hadj
      · exact (Finset.mem_filter.mp (hJrem hxJ)).2.2 y hyS hadj.symm
      · exact hJind hxJ hyJ hxy hadj
    · rintro ⟨S₁, J₁⟩ hp₁ ⟨S₂, J₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, indA, indRem, rem, Finset.mem_filter,
        Finset.mem_powerset] at hp₁ hp₂
      have hS : S₁ = S₂ := congrArg Sigma.snd heq
      have hU : S₁ ∪ J₁ = S₂ ∪ J₂ := congrArg Sigma.fst heq
      subst hS
      have hd1 : Disjoint S₁ J₁ := Finset.disjoint_left.mpr fun x hxS hxJ ↦
        (Finset.mem_filter.mp (hp₁.2.1 hxJ)).2.1 hxS
      have hd2 : Disjoint S₁ J₂ := Finset.disjoint_left.mpr fun x hxS hxJ ↦
        (Finset.mem_filter.mp (hp₂.2.1 hxJ)).2.1 hxS
      have hJ : J₁ = J₂ := by
        simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using
          congrArg (fun X ↦ X \ S₁) hU
      subst hJ
      rfl
    · rintro ⟨I, S⟩ hq
      simp only [Finset.mem_coe, Finset.mem_sigma, indW, Finset.mem_filter,
        Finset.mem_powerset] at hq
      obtain ⟨⟨hIW, hIind⟩, hSIA⟩ := hq
      have hSI : S ⊆ I := hSIA.trans Finset.inter_subset_left
      have hSA : S ⊆ A := hSIA.trans Finset.inter_subset_right
      refine ⟨⟨S, I \ S⟩, ?_, Sigma.ext (Finset.union_sdiff_of_subset hSI) (heq_of_eq rfl)⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, indA, indRem, rem, Finset.mem_filter,
        Finset.mem_powerset]
      refine ⟨⟨hSA, hIind.mono (Finset.coe_subset.mpr hSI)⟩,
        ⟨fun w hw ↦ ?_, hIind.mono (Finset.coe_subset.mpr Finset.sdiff_subset)⟩⟩
      obtain ⟨hwI, hwS⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_filter.mpr ⟨hIW hwI, hwS, fun u hu hadj ↦
        hIind (hSI hu) hwI (fun h ↦ hwS (h ▸ hu)) hadj⟩
    · rintro ⟨S, J⟩ hp
      simp only [Finset.mem_sigma, indRem, rem, Finset.mem_filter, Finset.mem_powerset] at hp
      have hd : Disjoint S J := Finset.disjoint_left.mpr fun x hxS hxJ ↦
        (Finset.mem_filter.mp (hp.2.1 hxJ)).2.1 hxS
      rw [mul_assoc, Finset.prod_union hd]
  have hmid :
      G.mvIndepSum (W \ A) z =
        ∑ I ∈ indW, (if I ∩ A = ∅ then (1 : R) else 0) * ∏ x ∈ I, z x := by
    rw [mvIndepSum_def]
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext I
    simp only [indW, Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff,
      Finset.disjoint_iff_inter_eq_empty]
    tauto
  calc G.mvIndepSum (W \ A) z
      = ∑ I ∈ indW, (if I ∩ A = ∅ then (1 : R) else 0) * ∏ x ∈ I, z x := hmid
    _ = ∑ I ∈ indW, (∑ S ∈ (I ∩ A).powerset, (-1 : R) ^ S.card) * ∏ x ∈ I, z x := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.sum_powerset_neg_one_pow_card_of_ring]
    _ = ∑ S ∈ indA, (∏ u ∈ S, (-z u)) * G.mvIndepSum (rem S) z := hrhs.symm
    _ = ∑ S ∈ A.powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V)),
          (∏ u ∈ S, (-z u)) *
            G.mvIndepSum (W.filter fun w ↦ w ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u w) z := by
        refine Finset.sum_congr (by ext S; simp [indA]) fun S _ ↦ ?_
        congr 2

end MultivariateIndep

/-! ### 2. Real Root Closest to the Origin (`smallestRealIndepRoot`) -/

section SmallestRealRoot

variable {V W : Type*}

/-- The real root of `G.independencePolynomial` closest to the origin, defined via the finite
Shearer critical threshold as $\lambda_1(G) := p_{\mathrm{Sh}}(G) - 1 \in [-1, 0)$. For every
nonempty finite simple graph `G`, `G.smallestRealIndepRoot` is strictly negative, is a root of
`G.independencePolynomial`, and is strictly larger than every other real root. -/
noncomputable def smallestRealIndepRoot (G : SimpleGraph V) : ℝ :=
  ProbabilityTheory.shearerFinThreshold G - 1

/-- Definitional unfolding of `SimpleGraph.smallestRealIndepRoot`. -/
lemma smallestRealIndepRoot_def (G : SimpleGraph V) :
    G.smallestRealIndepRoot = ProbabilityTheory.shearerFinThreshold G - 1 := by
  unfold smallestRealIndepRoot
  rfl

private lemma aeval_eq_shearerFunction [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    Polynomial.aeval x G.independencePolynomial =
      ProbabilityTheory.shearerFunction G Finset.univ (x + 1) := by
  rw [← mvIndependenceEval_const, ← mvIndepSum_univ,
    show (fun _ : V ↦ x) = (fun _ : V ↦ -(1 - (x + 1))) by funext _; ring,
    mvIndepSum_const_neg_one_sub]

private lemma aeval_ofReal_independencePolynomial [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    Polynomial.aeval (x : ℂ) G.independencePolynomial =
      ((Polynomial.aeval x G.independencePolynomial : ℝ) : ℂ) := by
  rw [← mvIndependenceEval_const, ← mvIndependenceEval_const, mvIndependenceEval_def,
    mvIndependenceEval_def]
  push_cast
  rfl

/-- `G.smallestRealIndepRoot` is always strictly negative on a finite graph. -/
theorem smallestRealIndepRoot_neg [Finite V] (G : SimpleGraph V) :
    G.smallestRealIndepRoot < 0 := by
  rw [smallestRealIndepRoot_def]
  linarith [(ProbabilityTheory.shearerFinThreshold_mem_Ico G).2]

/-- `G.smallestRealIndepRoot` always satisfies `-1 ≤ λ₁(G)`. -/
theorem neg_one_le_smallestRealIndepRoot (G : SimpleGraph V) :
    -1 ≤ G.smallestRealIndepRoot := by
  rw [smallestRealIndepRoot_def]
  linarith [ProbabilityTheory.shearerFinThreshold_nonneg G]

/-- On every nonempty finite simple graph, `G.smallestRealIndepRoot` is a root of
`G.independencePolynomial`. -/
theorem aeval_smallestRealIndepRoot_eq_zero [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    Polynomial.aeval G.smallestRealIndepRoot G.independencePolynomial = 0 := by
  rw [aeval_eq_shearerFunction, smallestRealIndepRoot_def, sub_add_cancel]
  exact ProbabilityTheory.shearerFunction_univ_shearerFinThreshold_eq_zero G

/-- Strictly to the right of `G.smallestRealIndepRoot`, the real independence polynomial is
strictly positive. -/
theorem aeval_independencePolynomial_pos_of_gt_smallestRealIndepRoot [Fintype V]
    (G : SimpleGraph V) {x : ℝ} (hx : G.smallestRealIndepRoot < x) :
    0 < Polynomial.aeval x G.independencePolynomial := by
  by_cases h0 : 0 ≤ x
  · exact aeval_independencePolynomial_pos G h0
  · push Not at h0
    rw [aeval_eq_shearerFunction]
    rw [smallestRealIndepRoot_def] at hx
    exact ProbabilityTheory.shearerFunction_pos_of_shearerFinThreshold_lt G
      (by linarith) (by linarith) Finset.univ

/-- Every real root of `G.independencePolynomial` is at most `G.smallestRealIndepRoot`. -/
theorem le_smallestRealIndepRoot_of_aeval_eq_zero [Fintype V] (G : SimpleGraph V) {x : ℝ}
    (hx : Polynomial.aeval x G.independencePolynomial = 0) :
    x ≤ G.smallestRealIndepRoot := by
  by_contra hgt
  push Not at hgt
  linarith [G.aeval_independencePolynomial_pos_of_gt_smallestRealIndepRoot hgt]

/-- On every nonempty finite simple graph, `G.smallestRealIndepRoot` equals the supremum of all
real roots of `G.independencePolynomial`. -/
theorem smallestRealIndepRoot_eq_sSup [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.smallestRealIndepRoot =
      sSup {x : ℝ | Polynomial.aeval x G.independencePolynomial = 0} := by
  have hmem : G.smallestRealIndepRoot ∈
      {x : ℝ | Polynomial.aeval x G.independencePolynomial = 0} :=
    G.aeval_smallestRealIndepRoot_eq_zero
  have hbdd : BddAbove {x : ℝ | Polynomial.aeval x G.independencePolynomial = 0} :=
    ⟨G.smallestRealIndepRoot, fun _ hx ↦ G.le_smallestRealIndepRoot_of_aeval_eq_zero hx⟩
  exact le_antisymm (le_csSup hbdd hmem)
    (csSup_le ⟨G.smallestRealIndepRoot, hmem⟩ fun _ hx ↦
      G.le_smallestRealIndepRoot_of_aeval_eq_zero hx)

/-- If the complex independence polynomial has no zeros in the open disk `‖z‖ < R`, then on any
nonempty finite simple graph `λ₁(G) ≤ -R`. -/
theorem smallestRealIndepRoot_le_neg_of_zeroFree_open [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {R : ℝ}
    (hfree : ∀ z : ℂ, ‖z‖ < R → Polynomial.aeval z G.independencePolynomial ≠ 0) :
    G.smallestRealIndepRoot ≤ -R := by
  by_contra hgt
  push Not at hgt
  have hlt : ‖(G.smallestRealIndepRoot : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg G.smallestRealIndepRoot_neg]
    linarith
  have hzero : Polynomial.aeval (G.smallestRealIndepRoot : ℂ) G.independencePolynomial = 0 := by
    rw [aeval_ofReal_independencePolynomial, G.aeval_smallestRealIndepRoot_eq_zero,
      Complex.ofReal_zero]
  exact hfree _ hlt hzero

/-- If the complex independence polynomial has no zeros in the closed disk `‖z‖ ≤ R`, then on any
nonempty finite simple graph `λ₁(G) < -R`. -/
theorem smallestRealIndepRoot_lt_neg_of_zeroFree_closed [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {R : ℝ}
    (hfree : ∀ z : ℂ, ‖z‖ ≤ R → Polynomial.aeval z G.independencePolynomial ≠ 0) :
    G.smallestRealIndepRoot < -R := by
  by_contra hge
  push Not at hge
  have hle : ‖(G.smallestRealIndepRoot : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg G.smallestRealIndepRoot_neg]
    linarith
  have hzero : Polynomial.aeval (G.smallestRealIndepRoot : ℂ) G.independencePolynomial = 0 := by
    rw [aeval_ofReal_independencePolynomial, G.aeval_smallestRealIndepRoot_eq_zero,
      Complex.ofReal_zero]
  exact hfree _ hle hzero

/-- Isomorphism invariance of `SimpleGraph.smallestRealIndepRoot`. -/
theorem Iso.smallestRealIndepRoot_eq {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.smallestRealIndepRoot = H.smallestRealIndepRoot := by
  rw [smallestRealIndepRoot_def, smallestRealIndepRoot_def]
  have h1 := ProbabilityTheory.shearerFinThreshold_mono_embedding e.toEmbedding
  have h2 := ProbabilityTheory.shearerFinThreshold_mono_embedding e.symm.toEmbedding
  linarith

/-- On a disjoint union `G ⊕g H` of nonempty finite simple graphs,
`λ₁(G ⊕g H) = max (λ₁(G)) (λ₁(H))`. -/
theorem smallestRealIndepRoot_sum [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).smallestRealIndepRoot = max G.smallestRealIndepRoot H.smallestRealIndepRoot := by
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  have hge : max G.smallestRealIndepRoot H.smallestRealIndepRoot ≤
      (G ⊕g H).smallestRealIndepRoot := by
    refine max_le ?_ ?_
    · refine (G ⊕g H).le_smallestRealIndepRoot_of_aeval_eq_zero ?_
      rw [independencePolynomial_sum, map_mul, G.aeval_smallestRealIndepRoot_eq_zero, zero_mul]
    · refine (G ⊕g H).le_smallestRealIndepRoot_of_aeval_eq_zero ?_
      rw [independencePolynomial_sum, map_mul, H.aeval_smallestRealIndepRoot_eq_zero, mul_zero]
  refine le_antisymm ?_ hge
  by_contra hgt
  push Not at hgt
  have hG : 0 < Polynomial.aeval (G ⊕g H).smallestRealIndepRoot G.independencePolynomial :=
    G.aeval_independencePolynomial_pos_of_gt_smallestRealIndepRoot ((le_max_left _ _).trans_lt hgt)
  have hH : 0 < Polynomial.aeval (G ⊕g H).smallestRealIndepRoot H.independencePolynomial :=
    H.aeval_independencePolynomial_pos_of_gt_smallestRealIndepRoot ((le_max_right _ _).trans_lt hgt)
  have hprod :
      0 < Polynomial.aeval (G ⊕g H).smallestRealIndepRoot (G ⊕g H).independencePolynomial := by
    rw [independencePolynomial_sum, map_mul]
    exact mul_pos hG hH
  linarith [(G ⊕g H).aeval_smallestRealIndepRoot_eq_zero]

end SmallestRealRoot

/-! ### 3. The Fernández–Procacci Criterion -/

section FernandezProcacci

variable {V : Type*}

/-- The Fernández–Procacci neighborhood independent-set weight sum at vertex `v`:
$\varphi_v(\mu) = \sum_{S \subseteq \Gamma_G(v),\, S \in \mathcal{I}(G)} \prod_{u \in S} \mu_u$. -/
noncomputable def fpNeighborhoodSum [Fintype V] (G : SimpleGraph V) (μ : V → ℝ) (v : V) : ℝ := by
  classical
  exact G.mvIndepSum (G.neighborFinset v) μ

/-- Definitional unfolding of `SimpleGraph.fpNeighborhoodSum`. -/
lemma fpNeighborhoodSum_def [Fintype V] (G : SimpleGraph V) (μ : V → ℝ) (v : V)
    [DecidableRel G.Adj] [DecidablePred fun S : Finset V ↦ G.IsIndepSet (S : Set V)] :
    G.fpNeighborhoodSum μ v =
      ∑ S ∈ (G.neighborFinset v).powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V)),
        ∏ u ∈ S, μ u := by
  classical
  unfold fpNeighborhoodSum
  rw [mvIndepSum_def]
  congr 1
  ext S
  simp [Finset.subset_iff]

/-- At constant weight `fun _ ↦ c`, `fpNeighborhoodSum` equals
$\sum_{S \subseteq \Gamma_G(v),\, S \in \mathcal{I}(G)} c^{|S|}$. -/
theorem fpNeighborhoodSum_const [Fintype V] (G : SimpleGraph V) (c : ℝ) (v : V)
    [DecidableRel G.Adj] [DecidablePred fun S : Finset V ↦ G.IsIndepSet (S : Set V)] :
    G.fpNeighborhoodSum (fun _ ↦ c) v =
      ∑ S ∈ (G.neighborFinset v).powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V)),
        c ^ S.card := by
  rw [fpNeighborhoodSum_def]
  refine Finset.sum_congr rfl fun S _ ↦ by simp

/-- For nonnegative weights `μ`, `1 ≤ G.fpNeighborhoodSum μ v` (since `∅` contributes `1`). -/
theorem one_le_fpNeighborhoodSum [Fintype V] (G : SimpleGraph V) {μ : V → ℝ}
    (hμ : ∀ u, 0 ≤ μ u) (v : V) : 1 ≤ G.fpNeighborhoodSum μ v := by
  classical
  rw [fpNeighborhoodSum_def]
  have hmem : (∅ : Finset V) ∈
      (G.neighborFinset v).powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V)) :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [isIndepSet_iff]⟩
  calc (1 : ℝ) = ∏ u ∈ (∅ : Finset V), μ u := by simp
    _ ≤ ∑ S ∈ (G.neighborFinset v).powerset.filter
          (fun S : Finset V ↦ G.IsIndepSet (S : Set V)), ∏ u ∈ S, μ u :=
        Finset.single_le_sum (f := fun S : Finset V ↦ ∏ u ∈ S, μ u)
          (fun S _ ↦ Finset.prod_nonneg fun u _ ↦ hμ u) hmem

/-- For nonnegative weights `μ`, `0 < G.fpNeighborhoodSum μ v`. -/
theorem fpNeighborhoodSum_pos [Fintype V] (G : SimpleGraph V) {μ : V → ℝ}
    (hμ : ∀ u, 0 ≤ μ u) (v : V) : 0 < G.fpNeighborhoodSum μ v :=
  lt_of_lt_of_le zero_lt_one (G.one_le_fpNeighborhoodSum hμ v)

/-- The Fernández–Procacci convergence radius at vertex `v`:
$r^*_v(\mu) = \dfrac{\mu_v}{\mu_v + \varphi_v(\mu)}$. -/
noncomputable def fpRadius [Fintype V] (G : SimpleGraph V) (μ : V → ℝ) (v : V) : ℝ :=
  μ v / (μ v + G.fpNeighborhoodSum μ v)

/-- Definitional unfolding of `SimpleGraph.fpRadius`. -/
lemma fpRadius_def [Fintype V] (G : SimpleGraph V) (μ : V → ℝ) (v : V) :
    G.fpRadius μ v = μ v / (μ v + G.fpNeighborhoodSum μ v) := by
  unfold fpRadius
  rfl

/-- For nonnegative weights `μ`, `0 ≤ G.fpRadius μ v`. -/
theorem fpRadius_nonneg [Fintype V] (G : SimpleGraph V) {μ : V → ℝ}
    (hμ : ∀ u, 0 ≤ μ u) (v : V) : 0 ≤ G.fpRadius μ v := by
  rw [fpRadius_def]
  exact div_nonneg (hμ v) (by linarith [hμ v, G.fpNeighborhoodSum_pos hμ v])

/-- For nonnegative weights `μ`, `G.fpRadius μ v < 1`. -/
theorem fpRadius_lt_one [Fintype V] (G : SimpleGraph V) {μ : V → ℝ}
    (hμ : ∀ u, 0 ≤ μ u) (v : V) : G.fpRadius μ v < 1 := by
  rw [fpRadius_def, div_lt_one (by linarith [hμ v, G.fpNeighborhoodSum_pos hμ v])]
  linarith [G.fpNeighborhoodSum_pos hμ v]

/-- Sum over independent subsets of the closed neighborhood `{v} ∪ Γ_G(v)` equals
`μ v + φ_v(μ)`. -/
private lemma sum_indep_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : V → ℝ) (v : V) :
    (∑ S ∈ (insert v (G.neighborFinset v)).powerset.filter
      (fun S : Finset V ↦ G.IsIndepSet (S : Set V)), ∏ u ∈ S, μ u) =
      μ v + G.fpNeighborhoodSum μ v := by
  classical
  let P := (insert v (G.neighborFinset v)).powerset.filter
    (fun S : Finset V ↦ G.IsIndepSet (S : Set V))
  have hsplit :
      (∑ S ∈ P, ∏ u ∈ S, μ u) =
        (∑ S ∈ P.filter (fun S ↦ v ∈ S), ∏ u ∈ S, μ u) +
          ∑ S ∈ P.filter (fun S ↦ v ∉ S), ∏ u ∈ S, μ u :=
    (Finset.sum_filter_add_sum_filter_not P (fun S ↦ v ∈ S) _).symm
  rw [hsplit]
  congr 1
  · have hsing : P.filter (fun S ↦ v ∈ S) = {{v}} := by
      ext S
      simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hsub, hind⟩, hvS⟩
        ext u
        simp only [Finset.mem_singleton]
        refine ⟨fun huS ↦ ?_, fun h ↦ h ▸ hvS⟩
        rcases Finset.mem_insert.mp (hsub huS) with rfl | huN
        · rfl
        · exfalso
          have hadj := (G.mem_neighborFinset v u).mp huN
          exact hind hvS huS hadj.ne hadj
      · rintro rfl
        exact ⟨⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
          by simp [isIndepSet_iff]⟩, Finset.mem_singleton_self v⟩
    rw [hsing]
    simp
  · rw [fpNeighborhoodSum_def]
    congr 1
    ext S
    simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_insert]
    exact ⟨fun ⟨⟨hsub, hind⟩, hnv⟩ ↦ ⟨fun u hu ↦ (hsub hu).resolve_left (fun h ↦ hnv (h ▸ hu)),
        hind⟩,
      fun ⟨hsub, hind⟩ ↦ ⟨⟨fun u hu ↦ Or.inr (hsub hu), hind⟩,
        fun hvS ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (hsub hvS))⟩⟩

private lemma continuous_mvIndepSum_scale (G : SimpleGraph V) (W : Finset V) (z : V → ℂ) :
    Continuous fun t : ℝ ↦ G.mvIndepSum W (fun v ↦ (t : ℂ) * z v) := by
  classical
  have hfun : (fun t : ℝ ↦ G.mvIndepSum W (fun v ↦ (t : ℂ) * z v)) =
      fun t : ℝ ↦ ∑ I ∈ W.powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)),
        ∏ v ∈ I, ((t : ℂ) * z v) :=
    funext fun t ↦ G.mvIndepSum_def W _
  rw [hfun]
  exact continuous_finsetSum _ fun I _ ↦
    continuous_finsetProd _ fun v _ ↦ Complex.continuous_ofReal.mul continuous_const

/-- Telescoping bound on `‖(∏ u ∈ S, -w u) * Z_{W \ N^+_W[S]}(w)‖` for an independent set `S`. -/
private lemma norm_prod_mul_mvIndepSum_sdiff_le [DecidableEq V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ u, 0 ≤ μ u) {w : V → ℂ}
    (hstep : ∀ (U : Finset V) (u : V), u ∈ U →
      ‖w u‖ * ‖G.mvIndepSum (U \ closedNbhdIn G U {u}) w‖ ≤ μ u * ‖G.mvIndepSum U w‖) :
    ∀ {S : Finset V}, G.IsIndepSet (S : Set V) → ∀ (W : Finset V), S ⊆ W →
      ‖(∏ u ∈ S, (-w u)) * G.mvIndepSum (W \ closedNbhdIn G W S) w‖ ≤
        (∏ u ∈ S, μ u) * ‖G.mvIndepSum W w‖ := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ W _
    simp [closedNbhdIn_empty]
  | @insert u S hu ih =>
    intro hind W hsub
    have hSind : G.IsIndepSet (S : Set V) :=
      hind.mono (Finset.coe_subset.mpr (Finset.subset_insert u S))
    have huW : u ∈ W := hsub (Finset.mem_insert_self u S)
    let W' := W \ closedNbhdIn G W {u}
    have hSW' : S ⊆ W' := fun x hx ↦ by
      refine Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_of_mem hx), fun hmem ↦ ?_⟩
      obtain ⟨_, hxu | ⟨y, hy, hadj⟩⟩ := mem_closedNbhdIn.mp hmem
      · exact hu ((Finset.mem_singleton.mp hxu) ▸ hx)
      · rw [Finset.mem_singleton] at hy
        subst hy
        have hux : y ≠ x := fun h ↦ hu (h ▸ hx)
        exact hind (Finset.mem_insert_self y S) (Finset.mem_insert_of_mem hx) hux hadj
    rw [Finset.prod_insert hu, Finset.prod_insert hu, sdiff_closedNbhdIn_insert]
    calc ‖(-w u * ∏ x ∈ S, (-w x)) * G.mvIndepSum (W' \ closedNbhdIn G W' S) w‖
        = ‖w u‖ * ‖(∏ x ∈ S, (-w x)) * G.mvIndepSum (W' \ closedNbhdIn G W' S) w‖ := by
          rw [mul_assoc, norm_mul, norm_neg]
      _ ≤ ‖w u‖ * ((∏ x ∈ S, μ x) * ‖G.mvIndepSum W' w‖) :=
          mul_le_mul_of_nonneg_left (ih hSind W' hSW') (norm_nonneg _)
      _ = (∏ x ∈ S, μ x) * (‖w u‖ * ‖G.mvIndepSum W' w‖) := by ring
      _ ≤ (∏ x ∈ S, μ x) * (μ u * ‖G.mvIndepSum W w‖) :=
          mul_le_mul_of_nonneg_left (hstep W u huW) (Finset.prod_nonneg fun x _ ↦ hμ x)
      _ = (μ u * ∏ x ∈ S, μ x) * ‖G.mvIndepSum W w‖ := by ring

/-- Pointwise bootstrap step: from `‖w u‖ * ‖Z_{U \ N^+[u]}(w)‖ ≤ μ u * ‖Z_U(w)‖`, deduce both
the uniform lower bound `∏_{v ∈ W} (1 + μ v)⁻¹ ≤ ‖Z_W(w)‖` and the closed-neighborhood ratio
bound `‖Z_{W \ N^+[v]}(w)‖ ≤ (μ v + φ_v(μ)) * ‖Z_W(w)‖`. -/
private lemma fp_bootstrap_step [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) {w : V → ℂ}
    (hstep : ∀ (U : Finset V) (u : V), u ∈ U →
      ‖w u‖ * ‖G.mvIndepSum (U \ closedNbhdIn G U {u}) w‖ ≤ μ u * ‖G.mvIndepSum U w‖) :
    (∀ W : Finset V, (∏ v ∈ W, (1 + μ v)⁻¹) ≤ ‖G.mvIndepSum W w‖) ∧
    (∀ (W : Finset V) (v : V), v ∈ W →
      ‖G.mvIndepSum (W \ closedNbhdIn G W {v}) w‖ ≤
        (μ v + G.fpNeighborhoodSum μ v) * ‖G.mvIndepSum W w‖) := by
  classical
  refine ⟨?_, ?_⟩
  · intro W
    induction W using Finset.induction_on with
    | empty => simp
    | @insert v U hv ih =>
      have hrec := G.mvIndepSum_eq_erase_add_mul (W := insert v U) (Finset.mem_insert_self v U) w
      have herase : (insert v U).erase v = U := Finset.erase_insert hv
      have hfilt : ((insert v U).filter fun x ↦ x ≠ v ∧ ¬ G.Adj v x) =
          (insert v U) \ closedNbhdIn G (insert v U) {v} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, mem_closedNbhdIn, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hne, hnadj⟩
          exact ⟨hx, fun ⟨_, h⟩ ↦ h.elim hne fun ⟨y, hy, ha⟩ ↦ hnadj (hy ▸ ha)⟩
        · rintro ⟨hx, hnot⟩
          exact ⟨hx, fun h ↦ hnot ⟨hx, Or.inl h⟩, fun ha ↦ hnot ⟨hx, Or.inr ⟨v, rfl, ha⟩⟩⟩
      rw [herase, hfilt] at hrec
      have hU_eq : G.mvIndepSum U w =
          G.mvIndepSum (insert v U) w -
            w v * G.mvIndepSum ((insert v U) \ closedNbhdIn G (insert v U) {v}) w := by
        linear_combination -hrec
      have hstep_v := hstep (insert v U) v (Finset.mem_insert_self v U)
      have hU_le : ‖G.mvIndepSum U w‖ ≤ (1 + μ v) * ‖G.mvIndepSum (insert v U) w‖ := by
        calc ‖G.mvIndepSum U w‖
            = ‖G.mvIndepSum (insert v U) w -
                w v * G.mvIndepSum ((insert v U) \ closedNbhdIn G (insert v U) {v}) w‖ :=
              congrArg norm hU_eq
          _ ≤ ‖G.mvIndepSum (insert v U) w‖ +
                ‖w v‖ * ‖G.mvIndepSum ((insert v U) \ closedNbhdIn G (insert v U) {v}) w‖ := by
              rw [← norm_mul]
              exact norm_sub_le _ _
          _ ≤ ‖G.mvIndepSum (insert v U) w‖ + μ v * ‖G.mvIndepSum (insert v U) w‖ := by linarith
          _ = (1 + μ v) * ‖G.mvIndepSum (insert v U) w‖ := by ring
      have h1μ : 0 < 1 + μ v := by linarith [hμ v]
      rw [Finset.prod_insert hv, inv_mul_le_iff₀ h1μ]
      exact ih.trans hU_le
  · intro W v _
    let A := closedNbhdIn G W {v}
    have hAW : A ⊆ W := fun x hx ↦ (mem_closedNbhdIn.mp hx).1
    have hid := G.mvIndepSum_sdiff_eq_sum_indep hAW w
    let indA := A.powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V))
    have htri : ‖G.mvIndepSum (W \ A) w‖ ≤
        ∑ S ∈ indA, (∏ u ∈ S, μ u) * ‖G.mvIndepSum W w‖ := by
      rw [hid]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S hS ↦ ?_)
      obtain ⟨hSA, hSind⟩ := Finset.mem_filter.mp hS
      convert norm_prod_mul_mvIndepSum_sdiff_le G hμ hstep hSind W
        ((Finset.mem_powerset.mp hSA).trans hAW) using 4
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_closedNbhdIn]
      push Not
      tauto
    have hAsub : A ⊆ insert v (G.neighborFinset v) := fun u hu ↦ by
      obtain ⟨_, huv | ⟨x, hx, hadj⟩⟩ := mem_closedNbhdIn.mp hu
      · rw [Finset.mem_singleton] at huv
        subst huv
        exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset x u).mpr hadj)
    have hsum_le : (∑ S ∈ indA, ∏ u ∈ S, μ u) ≤ μ v + G.fpNeighborhoodSum μ v := by
      rw [← sum_indep_closedNeighborFinset G μ v]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hAsub))
        fun S _ _ ↦ Finset.prod_nonneg fun u _ ↦ hμ u
    calc ‖G.mvIndepSum (W \ A) w‖
        ≤ ∑ S ∈ indA, (∏ u ∈ S, μ u) * ‖G.mvIndepSum W w‖ := htri
      _ = (∑ S ∈ indA, ∏ u ∈ S, μ u) * ‖G.mvIndepSum W w‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (μ v + G.fpNeighborhoodSum μ v) * ‖G.mvIndepSum W w‖ :=
          mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)

/-- Clopen homotopy bootstrap on `[0, s]` for any `0 ≤ s < 1`. -/
private lemma fp_bound_lt_one [Fintype V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) {z : V → ℂ} (hz : ∀ v, ‖z v‖ ≤ G.fpRadius μ v)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∀ W : Finset V, (∏ v ∈ W, (1 + μ v)⁻¹) ≤ ‖G.mvIndepSum W (fun v ↦ (s : ℂ) * z v)‖ := by
  classical
  let c : ℝ := (s + 1) / 2
  have hsc : s < c := by dsimp [c]; linarith
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  let D (v : V) : ℝ := μ v + G.fpNeighborhoodSum μ v
  have hDpos : ∀ v, 0 < D v := fun v ↦ by linarith [hμ v, G.fpNeighborhoodSum_pos hμ v]
  let low (W : Finset V) : ℝ := ∏ v ∈ W, (1 + μ v)⁻¹
  have hlow_pos : ∀ W : Finset V, 0 < low W := fun W ↦
    Finset.prod_pos fun v _ ↦ inv_pos.mpr (by linarith [hμ v])
  let P (t : ℝ) : Prop :=
    (∀ W : Finset V, low W / 2 ≤ ‖G.mvIndepSum W (fun v ↦ (t : ℂ) * z v)‖) ∧
    (∀ (W : Finset V) (v : V), v ∈ W →
      ‖G.mvIndepSum (W \ closedNbhdIn G W {v}) (fun u ↦ (t : ℂ) * z u)‖ ≤
        c⁻¹ * D v * ‖G.mvIndepSum W (fun u ↦ (t : ℂ) * z u)‖)
  have hsharp : ∀ t ∈ Set.Icc (0 : ℝ) s, P t →
      (∀ W : Finset V, low W ≤ ‖G.mvIndepSum W (fun v ↦ (t : ℂ) * z v)‖) ∧
      (∀ (W : Finset V) (v : V), v ∈ W →
        ‖G.mvIndepSum (W \ closedNbhdIn G W {v}) (fun u ↦ (t : ℂ) * z u)‖ ≤
          D v * ‖G.mvIndepSum W (fun u ↦ (t : ℂ) * z u)‖) := by
    intro t ht hPt
    refine fp_bootstrap_step G hμ (w := fun u ↦ (t : ℂ) * z u) fun U u hu ↦ ?_
    have hwu : ‖(t : ℂ) * z u‖ ≤ s * (μ u / D u) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_mul ht.2 (hz u) (norm_nonneg _) hs0
    have hmul : ‖(t : ℂ) * z u‖ *
          ‖G.mvIndepSum (U \ closedNbhdIn G U {u}) (fun x ↦ (t : ℂ) * z x)‖ ≤
        (s * (μ u / D u)) *
          (c⁻¹ * D u * ‖G.mvIndepSum U (fun x ↦ (t : ℂ) * z x)‖) :=
      mul_le_mul hwu (hPt.2 U u hu) (norm_nonneg _)
        (mul_nonneg hs0 (div_nonneg (hμ u) (hDpos u).le))
    have hcoeff : (s * (μ u / D u)) * (c⁻¹ * D u) = (s / c) * μ u := by
      field_simp [(hDpos u).ne', hc0.ne']
    have hsc1 : s / c ≤ 1 := (div_le_one hc0).mpr hsc.le
    calc ‖(t : ℂ) * z u‖ *
          ‖G.mvIndepSum (U \ closedNbhdIn G U {u}) (fun x ↦ (t : ℂ) * z x)‖
        ≤ ((s * (μ u / D u)) * (c⁻¹ * D u)) *
            ‖G.mvIndepSum U (fun x ↦ (t : ℂ) * z x)‖ := by linarith
      _ = (s / c) * μ u * ‖G.mvIndepSum U (fun x ↦ (t : ℂ) * z x)‖ := by rw [hcoeff]
      _ ≤ 1 * μ u * ‖G.mvIndepSum U (fun x ↦ (t : ℂ) * z x)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsc1 (hμ u)) (norm_nonneg _)
      _ = μ u * ‖G.mvIndepSum U (fun x ↦ (t : ℂ) * z x)‖ := by ring
  let S : Set (Set.Icc (0 : ℝ) s) := {x | P x.val}
  have h0mem : (⟨0, le_rfl, hs0⟩ : Set.Icc (0 : ℝ) s) ∈ S := by
    refine ⟨fun W ↦ ?_, fun W v _ ↦ ?_⟩
    · have h0 : (fun u : V ↦ ((0 : ℝ) : ℂ) * z u) = 0 := by funext _; simp
      rw [h0, mvIndepSum_zero, norm_one]
      have hlow1 : low W ≤ 1 := by
        dsimp [low]
        induction W using Finset.induction_on with
        | empty => simp
        | @insert a U ha ih =>
          rw [Finset.prod_insert ha]
          have h1 : (1 + μ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hμ a])
          have h0' : 0 ≤ ∏ v ∈ U, (1 + μ v)⁻¹ :=
            Finset.prod_nonneg fun v _ ↦ inv_nonneg.mpr (by linarith [hμ v])
          nlinarith
      linarith
    · have h0 : (fun u : V ↦ ((0 : ℝ) : ℂ) * z u) = 0 := by funext _; simp
      rw [h0, mvIndepSum_zero, mvIndepSum_zero, norm_one, mul_one]
      have hD1 : 1 ≤ D v := by linarith [hμ v, G.one_le_fpNeighborhoodSum hμ v]
      have hc_inv : 1 ≤ c⁻¹ := (one_le_inv₀ hc0).mpr hc1.le
      nlinarith
  have hclosed : IsClosed S := by
    have h1 : IsClosed {t : ℝ | ∀ W : Finset V,
        low W / 2 ≤ ‖G.mvIndepSum W (fun v ↦ (t : ℂ) * z v)‖} := by
      rw [show {t : ℝ | ∀ W : Finset V,
          low W / 2 ≤ ‖G.mvIndepSum W (fun v ↦ (t : ℂ) * z v)‖} =
          ⋂ W : Finset V, {t : ℝ |
            low W / 2 ≤ ‖G.mvIndepSum W (fun v ↦ (t : ℂ) * z v)‖} by ext t; simp]
      exact isClosed_iInter fun W ↦
        isClosed_le continuous_const (continuous_mvIndepSum_scale G W z).norm
    have h2 : IsClosed {t : ℝ | ∀ (W : Finset V) (v : V), v ∈ W →
        ‖G.mvIndepSum (W \ closedNbhdIn G W {v}) (fun u ↦ (t : ℂ) * z u)‖ ≤
          c⁻¹ * D v * ‖G.mvIndepSum W (fun u ↦ (t : ℂ) * z u)‖} := by
      rw [show {t : ℝ | ∀ (W : Finset V) (v : V), v ∈ W →
          ‖G.mvIndepSum (W \ closedNbhdIn G W {v}) (fun u ↦ (t : ℂ) * z u)‖ ≤
            c⁻¹ * D v * ‖G.mvIndepSum W (fun u ↦ (t : ℂ) * z u)‖} =
          ⋂ W : Finset V, ⋂ v : V, ⋂ _ : v ∈ W, {t : ℝ |
            ‖G.mvIndepSum (W \ closedNbhdIn G W {v}) (fun u ↦ (t : ℂ) * z u)‖ ≤
              c⁻¹ * D v * ‖G.mvIndepSum W (fun u ↦ (t : ℂ) * z u)‖} by ext t; simp]
      exact isClosed_iInter fun W ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_mvIndepSum_scale G _ z).norm
          (continuous_const.mul (continuous_mvIndepSum_scale G W z).norm)
    exact (h1.inter h2).preimage continuous_subtypeVal
  have hopen : IsOpen S := by
    let U : Set ℝ :=
      (⋂ W : Finset V, {t : ℝ | low W / 2 < ‖G.mvIndepSum W (fun v ↦ (t : ℂ) * z v)‖}) ∩
      (⋂ W : Finset V, ⋂ v : V, ⋂ _ : v ∈ W, {t : ℝ |
        ‖G.mvIndepSum (W \ closedNbhdIn G W {v}) (fun u ↦ (t : ℂ) * z u)‖ <
          c⁻¹ * D v * ‖G.mvIndepSum W (fun u ↦ (t : ℂ) * z u)‖})
    have hUopen : IsOpen U :=
      (isOpen_iInter_of_finite fun W ↦
        isOpen_lt continuous_const (continuous_mvIndepSum_scale G W z).norm).inter
        (isOpen_iInter_of_finite fun W ↦ isOpen_iInter_of_finite fun v ↦
          isOpen_iInter_of_finite fun _ ↦
            isOpen_lt (continuous_mvIndepSum_scale G _ z).norm
              (continuous_const.mul (continuous_mvIndepSum_scale G W z).norm))
    have heq : S = Subtype.val ⁻¹' U := Set.Subset.antisymm (fun x hx ↦ by
      have ⟨hlow, hD⟩ := hsharp x.val x.property hx
      refine ⟨Set.mem_iInter.mpr fun W ↦ ?_, Set.mem_iInter.mpr fun W ↦
        Set.mem_iInter.mpr fun v ↦ Set.mem_iInter.mpr fun hv ↦ ?_⟩
      · change low W / 2 < ‖G.mvIndepSum W (fun v ↦ (x.val : ℂ) * z v)‖
        linarith [hlow W, hlow_pos W]
      · change ‖G.mvIndepSum (W \ closedNbhdIn G W {v}) (fun u ↦ (x.val : ℂ) * z u)‖ <
          c⁻¹ * D v * ‖G.mvIndepSum W (fun u ↦ (x.val : ℂ) * z u)‖
        have hposW : 0 < ‖G.mvIndepSum W (fun u ↦ (x.val : ℂ) * z u)‖ :=
          lt_of_lt_of_le (hlow_pos W) (hlow W)
        have h1c : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr hc1
        have hltD : D v < c⁻¹ * D v := by nlinarith [hDpos v]
        exact lt_of_le_of_lt (hD W v hv) (mul_lt_mul_of_pos_right hltD hposW))
      (fun x hx ↦ ⟨fun W ↦ (Set.mem_iInter.mp hx.1 W).le, fun W v hv ↦
        (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx.2 W) v) hv).le⟩)
    rw [heq]
    exact hUopen.preimage continuous_subtypeVal
  have _ : PreconnectedSpace (Set.Icc (0 : ℝ) s) := Subtype.preconnectedSpace isPreconnected_Icc
  have hSuniv : S = Set.univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨⟨0, le_rfl, hs0⟩, h0mem⟩)
  have hs_mem : (⟨s, hs0, le_rfl⟩ : Set.Icc (0 : ℝ) s) ∈ S := by rw [hSuniv]; trivial
  exact (hsharp s ⟨hs0, le_rfl⟩ hs_mem).1

/-- **Fernández–Procacci lower bound** (Fernández–Procacci 2007, *Comm. Math. Phys.* 274,
123–140): for any finite simple graph `G`, nonnegative weights `μ : V → ℝ`, and complex activities
`z : V → ℂ` in the closed polydisc `‖z v‖ ≤ G.fpRadius μ v`, the multivariate independence
polynomial satisfies $|Z_G(\mathbf{z})| \ge \prod_{v \in V} (1 + \mu_v)^{-1} > 0$. -/
theorem norm_mvIndependenceEval_ge_of_norm_le_fpRadius [Fintype V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) {z : V → ℂ} (hz : ∀ v, ‖z v‖ ≤ G.fpRadius μ v) :
    (∏ v : V, (1 + μ v)⁻¹) ≤ ‖G.mvIndependenceEval z‖ := by
  classical
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
    simpa using tendsto_const_nhds.sub h0
  have hval : Filter.Tendsto
      (fun n : ℕ ↦
        ‖G.mvIndepSum Finset.univ
          (fun v ↦ (((1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z v)‖)
      Filter.atTop (nhds ‖G.mvIndependenceEval z‖) := by
    have h1 : G.mvIndepSum Finset.univ (fun v ↦ ((1 : ℝ) : ℂ) * z v) = G.mvIndependenceEval z := by
      simp [mvIndepSum_univ]
    rw [← h1]
    exact ((continuous_mvIndepSum_scale G Finset.univ z).norm.tendsto 1).comp hlim
  refine ge_of_tendsto hval (Filter.Eventually.of_forall fun n ↦ ?_)
  have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by linarith
  have hs0 : 0 ≤ (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
    have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    linarith
  have hs1 : (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := div_pos one_pos hpos
    linarith
  exact fp_bound_lt_one G hμ hz hs0 hs1 Finset.univ

/-- **Fernández–Procacci zero-free polydisc theorem** (Fernández–Procacci 2007, *Comm. Math. Phys.*
274, 123–140): if `μ : V → ℝ` is nonnegative and `‖z v‖ ≤ G.fpRadius μ v` for every vertex `v`,
then $Z_G(\mathbf{z}) \ne 0$. -/
theorem mvIndependenceEval_ne_zero_of_norm_le_fpRadius [Fintype V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) {z : V → ℂ} (hz : ∀ v, ‖z v‖ ≤ G.fpRadius μ v) :
    G.mvIndependenceEval z ≠ 0 := by
  have hpos : (0 : ℝ) < ∏ v : V, (1 + μ v)⁻¹ :=
    Finset.prod_pos fun v _ ↦ inv_pos.mpr (by linarith [hμ v])
  have hnorm : 0 < ‖G.mvIndependenceEval z‖ :=
    lt_of_lt_of_le hpos (G.norm_mvIndependenceEval_ge_of_norm_le_fpRadius hμ hz)
  exact norm_pos_iff.mp hnorm

/-- At the negative real corner `-G.fpRadius μ` of the Fernández–Procacci polydisc, the real
multivariate independence polynomial is strictly positive: $Z_G(-\mathbf{r}^*) > 0$. -/
theorem mvIndependenceEval_neg_fpRadius_pos [Fintype V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) :
    0 < G.mvIndependenceEval (fun v ↦ -G.fpRadius μ v) := by
  let f : ℝ → ℝ := fun t ↦ G.mvIndependenceEval (fun v ↦ -(t * G.fpRadius μ v))
  have hf_cont : Continuous f := by
    dsimp [f]
    have hfun : (fun t : ℝ ↦ G.mvIndependenceEval (fun v ↦ -(t * G.fpRadius μ v))) =
        fun t : ℝ ↦ ∑ I ∈ G.indepFinsets, ∏ v ∈ I, -(t * G.fpRadius μ v) :=
      funext fun t ↦ G.mvIndependenceEval_def _
    rw [hfun]
    exact continuous_finsetSum _ fun I _ ↦
      continuous_finsetProd _ fun v _ ↦ (continuous_id.mul continuous_const).neg
  have hf0 : f 0 = 1 := by
    dsimp [f]
    have h0 : (fun v : V ↦ -((0 : ℝ) * G.fpRadius μ v)) = 0 := by funext _; simp
    rw [h0, mvIndependenceEval_zero]
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hzero
    let z : V → ℂ := fun v ↦ ((-(t * G.fpRadius μ v) : ℝ) : ℂ)
    have hz : ∀ v, ‖z v‖ ≤ G.fpRadius μ v := fun v ↦ by
      dsimp [z]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg ht.1 (G.fpRadius_nonneg hμ v))]
      exact mul_le_of_le_one_left (G.fpRadius_nonneg hμ v) ht.2
    have hcz : G.mvIndependenceEval z = ((f t : ℝ) : ℂ) := by
      dsimp [f, z]
      rw [mvIndependenceEval_def, mvIndependenceEval_def]
      push_cast
      rfl
    exact G.mvIndependenceEval_ne_zero_of_norm_le_fpRadius hμ hz (by rw [hcz, hzero]; simp)
  by_contra hle
  push Not at hle
  have hf1 : f 1 ≤ 0 := by simpa [f] using hle
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf1, by linarith⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hf_cont.continuousOn hmem
  exact hf_ne t ht hft

end FernandezProcacci

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- On $K_2$ (`⊤ : SimpleGraph (Fin 2)`), `mvIndependenceEval` equals $1 + z_0 + z_1$. -/
theorem mvIndependenceEval_top_fin_two {R : Type*} [CommSemiring R] (z : Fin 2 → R) :
    (⊤ : SimpleGraph (Fin 2)).mvIndependenceEval z = 1 + z 0 + z 1 := by
  have hind : (⊤ : SimpleGraph (Fin 2)).indepFinsets = {∅, {0}, {1}} := by
    ext I
    rw [mem_indepFinsets]
    fin_cases I <;> decide
  rw [mvIndependenceEval_def, hind]
  simp [add_assoc]

/-- On $K_2$ with unit weights $\mu \equiv 1$, the Fernández–Procacci radius is $1/3$. -/
theorem fpRadius_top_fin_two_one (v : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).fpRadius (fun _ ↦ 1) v = 1 / 3 := by
  fin_cases v
  · change (⊤ : SimpleGraph (Fin 2)).fpRadius (fun _ ↦ 1) 0 = 1 / 3
    rw [fpRadius_def, fpNeighborhoodSum_const]
    have h : ((⊤ : SimpleGraph (Fin 2)).neighborFinset 0).powerset.filter
        (fun S : Finset (Fin 2) ↦ (⊤ : SimpleGraph (Fin 2)).IsIndepSet (S : Set (Fin 2))) =
        {∅, {1}} := by decide
    rw [h]
    norm_num
  · change (⊤ : SimpleGraph (Fin 2)).fpRadius (fun _ ↦ 1) 1 = 1 / 3
    rw [fpRadius_def, fpNeighborhoodSum_const]
    have h : ((⊤ : SimpleGraph (Fin 2)).neighborFinset 1).powerset.filter
        (fun S : Finset (Fin 2) ↦ (⊤ : SimpleGraph (Fin 2)).IsIndepSet (S : Set (Fin 2))) =
        {∅, {0}} := by decide
    rw [h]
    norm_num

/-- On $K_2$, the closest-to-origin real root of the independence polynomial is $-1/2$. -/
theorem smallestRealIndepRoot_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).smallestRealIndepRoot = -(1 / 2 : ℝ) := by
  have hiso : (⊤ : SimpleGraph (Fin 2)) ≃g pathGraph 2 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide }
  rw [hiso.smallestRealIndepRoot_eq, smallestRealIndepRoot_def,
    ProbabilityTheory.shearerFinThreshold_pathGraph_two]
  norm_num

/-- On the 3-vertex path $P_3$ (`pathGraph 3`) with unit weights $\mu \equiv 1$,
$Z_{P_3}(-1/3, -1/5, -1/3) = 11 / 45 > 0$, witnessing the asymmetric Fernández–Procacci
criterion on a non-regular graph. -/
theorem mvIndependenceEval_pathGraph_three_neg_fpRadius :
    (pathGraph 3).mvIndependenceEval (fun v ↦ -(pathGraph 3).fpRadius (fun _ ↦ 1) v) =
      11 / 45 := by
  have hr0 : (pathGraph 3).fpRadius (fun _ ↦ 1) 0 = 1 / 3 := by
    rw [fpRadius_def, fpNeighborhoodSum_const]
    have h : ((pathGraph 3).neighborFinset 0).powerset.filter
        (fun S : Finset (Fin 3) ↦ (pathGraph 3).IsIndepSet (S : Set (Fin 3))) =
        {∅, {1}} := by decide
    rw [h]
    norm_num
  have hr1 : (pathGraph 3).fpRadius (fun _ ↦ 1) 1 = 1 / 5 := by
    rw [fpRadius_def, fpNeighborhoodSum_const]
    have h : ((pathGraph 3).neighborFinset 1).powerset.filter
        (fun S : Finset (Fin 3) ↦ (pathGraph 3).IsIndepSet (S : Set (Fin 3))) =
        {∅, {0}, {2}, {0, 2}} := by decide
    have hcard : ({∅, {0}, {2}, {0, 2}} : Finset (Finset (Fin 3))).card = 4 := by decide
    rw [h]
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    norm_num
  have hr2 : (pathGraph 3).fpRadius (fun _ ↦ 1) 2 = 1 / 3 := by
    rw [fpRadius_def, fpNeighborhoodSum_const]
    have h : ((pathGraph 3).neighborFinset 2).powerset.filter
        (fun S : Finset (Fin 3) ↦ (pathGraph 3).IsIndepSet (S : Set (Fin 3))) =
        {∅, {1}} := by decide
    rw [h]
    norm_num
  have hind : (pathGraph 3).indepFinsets = {∅, {0}, {1}, {2}, {0, 2}} := by
    ext I
    rw [mem_indepFinsets]
    fin_cases I <;> decide
  rw [mvIndependenceEval_def, hind]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_pair (show (0 : Fin 3) ≠ 2 by decide), hr0, hr1, hr2]
  norm_num

end Witnesses

end SimpleGraph
