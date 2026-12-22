module

public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import PaperLib.RingTheory.GradedResolution.LinearQuotients
public import PaperLib.RingTheory.GradedResolution.Polarization
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Algebra.Category.GradedModuleCat.Shift

/-!
# Linear Presentation, Locally Connected Set-Family Graphs, and the Algebraic Hirsch Conjecture

This module develops reusable, universe-polymorphic foundations (under standard Lean axioms)
connecting commutative algebra (`MvPolynomial.IsLinearlyPresented`,
`MvPolynomial.squarefreeMonomialIdeal`) and subset-labeled graphs
(`SimpleGraph.IsInterLocallyConnected`, `SimpleGraph.IsSubsetLocallyConnected`,
`SimpleGraph.inCalGPrime`, `SimpleGraph.inCalG`, `SimpleGraph.generatorGraph`):

1. **Locally connected subset-labeled graphs (`SimpleGraph`)**:
   - `SimpleGraph.IsInterLocallyConnected` ($\mathcal{G}'(k, n)$) and
     `SimpleGraph.IsSubsetLocallyConnected` ($\mathcal{G}(d, n)$), path characterizations, and exact
     complement equivalence via `SimpleGraph.complLabel` (`SimpleGraph.inCalG_complLabel_iff`).
   - `SimpleGraph.generatorGraph` for a finite family `S` of `d`-element subsets as the induced
     subgraph of `SimpleGraph.johnsonGraph V d`, with complement duality
     (`SimpleGraph.generatorGraphComplIso`) and the degree-at-most-`2` Hirsch diameter bound
     `SimpleGraph.diam_generatorGraph_le_of_inCalG`.
   - Kalai's Abstract Polynomial Hirsch Conjecture (`SimpleGraph.KalaiAPHCConjecture`), the
     complement equivalence `SimpleGraph.kalaiAPHCConjecture_iff_inCalGPrime`, and the
     union-restriction reduction showing `KalaiAPHCConjecture` yields a `d`-only polynomial diameter
     bound on `SimpleGraph.generatorGraph` (`SimpleGraph.diam_generatorGraph_le_poly_of_kalaiAPHC`).
2. **Linear presentation and the monomial algebraic Hirsch conjecture (`MvPolynomial`)**:
   - `MvPolynomial.squarefreeMonomialIdeal` for equigenerated squarefree monomial ideals, minimal
     monomial exponents, single-degree generation, and the exact correspondence
     `MvPolynomial.exists_finset_eq_squarefreeMonomialIdeal`.
   - `MvPolynomial.IsLinearlyPresented` on `GradedModuleCat` (`polyBetti M i j = 0` for `i ≤ 1`,
     `j ≠ d + i`), monotonicity from `TauCeti.IsLinearResolution`, isomorphism invariance, and
     invariance under monomial polarization (`MvPolynomial.isLinearlyPresented_polarizeIdeal_iff`).
   - `MvPolynomial.MonomialLinearDiamPolyConjecture` and concrete positive and negative witnesses
     under standard Lean axioms.

## Main definitions

* `SimpleGraph.IsInterLocallyConnected`, `SimpleGraph.IsSubsetLocallyConnected`,
  `SimpleGraph.inCalGPrime`, `SimpleGraph.inCalG`, `SimpleGraph.complLabel`,
  `SimpleGraph.generatorGraph`, `SimpleGraph.generatorGraphComplIso`,
  `SimpleGraph.KalaiAPHCConjecture`.
* `MvPolynomial.squarefreeMonomialIdeal`, `MvPolynomial.IsLinearlyPresented`,
  `MvPolynomial.MonomialLinearDiamPolyConjecture`.

## Main results

* `SimpleGraph.inCalG_complLabel_iff`, `SimpleGraph.inCalGPrime_complLabel_iff`,
  `SimpleGraph.diam_generatorGraph_le_of_inCalG`, `SimpleGraph.kalaiAPHCConjecture_iff_inCalGPrime`,
  `SimpleGraph.diam_generatorGraph_le_poly_of_kalaiAPHC`.
* `MvPolynomial.exists_finset_eq_squarefreeMonomialIdeal`,
  `MvPolynomial.isLinearlyPresented_of_isLinearResolution`,
  `MvPolynomial.isLinearlyPresented_of_span_same_degree_iff`,
  `MvPolynomial.isLinearlyPresented_polarizeIdeal_iff`.

## References

* G. Kalai, *Linear programming, the simplex algorithm and simple polytopes*,
  Math. Program. 79 (1997), 217–233, `doi:10.1007/bf02614318`.
* F. Eisenbrand, N. Hähnle, A. Razborov, and T. Rothvoß, *Diameter of polyhedra: limits of
  abstraction*, Math. Oper. Res. 35 (2010), 786–794, `doi:10.1287/moor.1100.0470`.
* F. Santos, *A counterexample to the Hirsch Conjecture*, Ann. of Math. 176 (2012), 383–412,
  `doi:10.4007/annals.2012.176.1.7`.
* J. Herzog and T. Hibi, *Monomial Ideals*, Grad. Texts in Math. 260, Springer, 2011,
  `doi:10.1007/978-0-85729-106-6`.
* E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Grad. Texts in Math. 227,
  Springer, 2005, `doi:10.1007/b138602`.
* I. Peeva, *Graded Syzygies*, Algebra Appl. 14, Springer, 2011,
  `doi:10.1007/978-0-85729-177-6`.
* Giorgi Butbaia, Paul Orland, Coco Huang, Davide Passaro, Lucas Fagan, et al., *Hierarchical
  Reinforcement Learning for Sparse-Reward Search in Commutative Algebra*, arXiv:2606.22922
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### 1. Locally Connected Subset-Labeled Graphs and Kalai's APHC -/

namespace SimpleGraph

section LocallyConnectedGraphs

variable {U V : Type*} [DecidableEq V]

/-- A graph `G` with `Finset V`-labeled vertices is **intersection-locally connected** if every
pair of vertices `u, v` is joined by a walk whose vertices all contain `L u ∩ L v`. -/
def IsInterLocallyConnected (G : SimpleGraph U) (L : U → Finset V) : Prop :=
  ∀ u v : U, ∃ w : G.Walk u v, ∀ x ∈ w.support, L u ∩ L v ⊆ L x

/-- Definitional formula for `SimpleGraph.IsInterLocallyConnected`. -/
theorem isInterLocallyConnected_def (G : SimpleGraph U) (L : U → Finset V) :
    G.IsInterLocallyConnected L =
      ∀ u v : U, ∃ w : G.Walk u v, ∀ x ∈ w.support, L u ∩ L v ⊆ L x := (rfl)

/-- Characterization of `SimpleGraph.IsInterLocallyConnected`. -/
@[simp, grind =]
theorem isInterLocallyConnected_iff (G : SimpleGraph U) (L : U → Finset V) :
    G.IsInterLocallyConnected L ↔
      ∀ u v : U, ∃ w : G.Walk u v, ∀ x ∈ w.support, L u ∩ L v ⊆ L x := Iff.rfl

/-- `G.IsInterLocallyConnected L` holds iff every pair `u, v` is joined by a simple path whose
vertices all contain `L u ∩ L v`. -/
theorem isInterLocallyConnected_iff_isPath (G : SimpleGraph U) (L : U → Finset V) :
    G.IsInterLocallyConnected L ↔
      ∀ u v : U, ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, L u ∩ L v ⊆ L x := by
  classical
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ let ⟨p, _, hp⟩ := h u v; ⟨p, hp⟩⟩
  obtain ⟨w, hw⟩ := h u v
  exact ⟨w.toPath, w.toPath.isPath, fun x hx ↦ hw x (w.support_toPath_subset_support hx)⟩

/-- A graph `G` with `Finset V`-labeled vertices is **subset-locally connected** if any two
reachable vertices `u, v` are joined by a walk whose vertices all lie in `L u ∪ L v`. -/
def IsSubsetLocallyConnected (G : SimpleGraph U) (L : U → Finset V) : Prop :=
  ∀ u v : U, G.Reachable u v → ∃ w : G.Walk u v, ∀ x ∈ w.support, L x ⊆ L u ∪ L v

/-- Definitional formula for `SimpleGraph.IsSubsetLocallyConnected`. -/
theorem isSubsetLocallyConnected_def (G : SimpleGraph U) (L : U → Finset V) :
    G.IsSubsetLocallyConnected L =
      ∀ u v : U, G.Reachable u v → ∃ w : G.Walk u v, ∀ x ∈ w.support, L x ⊆ L u ∪ L v := (rfl)

/-- Characterization of `SimpleGraph.IsSubsetLocallyConnected`. -/
@[simp, grind =]
theorem isSubsetLocallyConnected_iff (G : SimpleGraph U) (L : U → Finset V) :
    G.IsSubsetLocallyConnected L ↔
      ∀ u v : U, G.Reachable u v → ∃ w : G.Walk u v, ∀ x ∈ w.support, L x ⊆ L u ∪ L v := Iff.rfl

/-- `G.IsSubsetLocallyConnected L` holds iff any two reachable vertices are joined by a simple
path whose vertices all lie in `L u ∪ L v`. -/
theorem isSubsetLocallyConnected_iff_isPath (G : SimpleGraph U) (L : U → Finset V) :
    G.IsSubsetLocallyConnected L ↔
      ∀ u v : U, G.Reachable u v →
        ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, L x ⊆ L u ∪ L v := by
  classical
  refine ⟨fun h u v hruv ↦ ?_, fun h u v hruv ↦ let ⟨p, _, hp⟩ := h u v hruv; ⟨p, hp⟩⟩
  obtain ⟨w, hw⟩ := h u v hruv
  exact ⟨w.toPath, w.toPath.isPath, fun x hx ↦ hw x (w.support_toPath_subset_support hx)⟩

/-- Membership in Kalai's class $\mathcal{G}'(k, n)$: `G` is connected, `L` assigns distinct
`k`-element subsets of `V` to distinct vertices, and every pair `(u, v)` is connected by a walk
whose labels contain `L u ∩ L v`. -/
def inCalGPrime {k : ℕ} (G : SimpleGraph U) (L : U → {s : Finset V // s.card = k}) : Prop :=
  G.Connected ∧ Function.Injective L ∧ G.IsInterLocallyConnected (fun u ↦ (L u).val)

/-- Definitional formula for `SimpleGraph.inCalGPrime`. -/
theorem inCalGPrime_def {k : ℕ} (G : SimpleGraph U) (L : U → {s : Finset V // s.card = k}) :
    inCalGPrime G L =
      (G.Connected ∧ Function.Injective L ∧ G.IsInterLocallyConnected (fun u ↦ (L u).val)) := (rfl)

/-- Characterization of `SimpleGraph.inCalGPrime`. -/
@[simp, grind =]
theorem inCalGPrime_iff {k : ℕ} (G : SimpleGraph U) (L : U → {s : Finset V // s.card = k}) :
    inCalGPrime G L ↔
      G.Connected ∧ Function.Injective L ∧ G.IsInterLocallyConnected (fun u ↦ (L u).val) := Iff.rfl

/-- Membership in the dual class $\mathcal{G}(d, n)$: `G` is connected, `L` assigns distinct
`d`-element subsets of `V` to distinct vertices, and every pair `(u, v)` is connected by a walk
whose labels lie inside `L u ∪ L v`. -/
def inCalG {d : ℕ} (G : SimpleGraph U) (L : U → {s : Finset V // s.card = d}) : Prop :=
  G.Connected ∧ Function.Injective L ∧ G.IsSubsetLocallyConnected (fun u ↦ (L u).val)

/-- Definitional formula for `SimpleGraph.inCalG`. -/
theorem inCalG_def {d : ℕ} (G : SimpleGraph U) (L : U → {s : Finset V // s.card = d}) :
    inCalG G L =
      (G.Connected ∧ Function.Injective L ∧ G.IsSubsetLocallyConnected (fun u ↦ (L u).val)) := (rfl)

/-- Characterization of `SimpleGraph.inCalG`. -/
@[simp, grind =]
theorem inCalG_iff {d : ℕ} (G : SimpleGraph U) (L : U → {s : Finset V // s.card = d}) :
    inCalG G L ↔
      G.Connected ∧ Function.Injective L ∧ G.IsSubsetLocallyConnected (fun u ↦ (L u).val) := Iff.rfl

end LocallyConnectedGraphs

section ComplementDuality

variable {U V : Type*} [Fintype V] [DecidableEq V]

/-- Complement relabeling sending a `k`-subset label `L u` to `Finset.univ \ (L u).1` of
cardinality `Fintype.card V - k`. -/
def complLabel {k : ℕ} (L : U → {s : Finset V // s.card = k}) (u : U) :
    {s : Finset V // s.card = Fintype.card V - k} :=
  ⟨Finset.univ \ (L u).val, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, (L u).property]⟩

/-- Definitional formula for `SimpleGraph.complLabel`. -/
theorem complLabel_def {k : ℕ} (L : U → {s : Finset V // s.card = k}) (u : U) :
    complLabel L u = ⟨Finset.univ \ (L u).val, by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          (L u).property]⟩ := (rfl)

/-- Underlying finset of `SimpleGraph.complLabel L u`. -/
@[simp, grind =]
theorem complLabel_apply_val {k : ℕ} (L : U → {s : Finset V // s.card = k}) (u : U) :
    (complLabel L u).val = Finset.univ \ (L u).val := (rfl)

/-- Double complementation of `Finset.univ \ ·` restores the original label. -/
theorem complLabel_complLabel_val {k : ℕ} (L : U → {s : Finset V // s.card = k}) (u : U) :
    (complLabel (complLabel L) u).val = (L u).val := by
  ext x; simp

/-- Complementation `complLabel` preserves and reflects injectivity of labelings. -/
@[simp, grind =]
theorem complLabel_injective_iff {k : ℕ} (L : U → {s : Finset V // s.card = k}) :
    Function.Injective (complLabel L) ↔ Function.Injective L := by
  refine ⟨fun h u v huv ↦ h (Subtype.ext ?_), fun h u v huv ↦ h (Subtype.ext ?_)⟩
  · simp [huv]
  · have hval := Finset.ext_iff.mp (congrArg Subtype.val huv)
    ext x
    simpa only [complLabel_apply_val, Finset.mem_sdiff, Finset.mem_univ, true_and,
      not_iff_not] using hval x

private lemma compl_subset_compl_union_iff (A B C : Finset V) :
    Finset.univ \ C ⊆ (Finset.univ \ A) ∪ (Finset.univ \ B) ↔ A ∩ B ⊆ C := by
  simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_inter]
  constructor
  · intro h x ⟨hxA, hxB⟩
    by_contra hxC
    rcases h hxC with hna | hnb
    · exact hna hxA
    · exact hnb hxB
  · intro h x hxC
    by_cases hxA : x ∈ A
    · right; intro hxB; exact hxC (h ⟨hxA, hxB⟩)
    · left; exact hxA

/-- Complement relabeling puts `G` in $\mathcal{G}(n - k, n)$ iff the original labeling puts `G`
in $\mathcal{G}'(k, n)$. -/
theorem inCalG_complLabel_iff {k : ℕ} (G : SimpleGraph U)
    (L : U → {s : Finset V // s.card = k}) :
    inCalG G (complLabel L) ↔ inCalGPrime G L := by
  rw [inCalG_iff, inCalGPrime_iff, complLabel_injective_iff]
  refine and_congr_right fun hconn ↦ and_congr_right fun _ ↦ ?_
  simp only [isSubsetLocallyConnected_iff, isInterLocallyConnected_iff, complLabel_apply_val,
    compl_subset_compl_union_iff]
  exact ⟨fun h u v ↦ h u v (hconn.preconnected u v), fun h u v _ ↦ h u v⟩

/-- Complement relabeling puts `G` in $\mathcal{G}'(n - d, n)$ iff the original labeling puts `G`
in $\mathcal{G}(d, n)$. -/
theorem inCalGPrime_complLabel_iff {d : ℕ} (G : SimpleGraph U)
    (L : U → {s : Finset V // s.card = d}) :
    inCalGPrime G (complLabel L) ↔ inCalG G L := by
  rw [inCalGPrime_iff, inCalG_iff, complLabel_injective_iff]
  refine and_congr_right fun hconn ↦ and_congr_right fun _ ↦ ?_
  simp only [isInterLocallyConnected_iff, isSubsetLocallyConnected_iff, complLabel_apply_val]
  have hiff : ∀ A B C : Finset V,
      (Finset.univ \ A) ∩ (Finset.univ \ B) ⊆ Finset.univ \ C ↔ C ⊆ A ∪ B := by
    intro A B C
    simpa [compl_subset_compl_union_iff] using
      (compl_subset_compl_union_iff (Finset.univ \ A) (Finset.univ \ B) (Finset.univ \ C)).symm
  simp_rw [hiff]
  exact ⟨fun h u v _ ↦ h u v, fun h u v ↦ h u v (hconn.preconnected u v)⟩

end ComplementDuality

section GeneratorGraph

variable {V : Type*} [DecidableEq V]

/-- The **generator graph** $G_I$ associated to a finite set `S` of `d`-element subsets of `V`,
defined as the induced subgraph of the Johnson graph `SimpleGraph.johnsonGraph V d` on `S`. -/
def generatorGraph {d : ℕ} (S : Finset {s : Finset V // s.card = d}) : SimpleGraph S :=
  (johnsonGraph V d).induce (S : Set {s : Finset V // s.card = d})

/-- Definitional formula for `SimpleGraph.generatorGraph`. -/
theorem generatorGraph_def {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    generatorGraph S = (johnsonGraph V d).induce (S : Set {s : Finset V // s.card = d}) := (rfl)

/-- Adjacency in `SimpleGraph.generatorGraph S` holds iff the two `d`-subsets intersect in
`d - 1` elements (`(u.1.1 ∩ v.1.1).card + 1 = d`). -/
@[simp, grind =]
theorem generatorGraph_adj {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (u v : S) :
    (generatorGraph S).Adj u v ↔ (u.val.val ∩ v.val.val).card + 1 = d := Iff.rfl

/-- Decidable adjacency on `SimpleGraph.generatorGraph S`. -/
instance instDecidableRelGeneratorGraphAdj {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : DecidableRel (generatorGraph S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val.val ∩ v.val.val).card + 1 = d))

/-- Equivalent union-cardinality characterization of adjacency in `SimpleGraph.generatorGraph S`. -/
theorem generatorGraph_adj_iff_card_union {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) :
    (generatorGraph S).Adj u v ↔ (u.val.val ∪ v.val.val).card = d + 1 :=
  johnsonGraph_adj_iff_card_union d u.val v.val

/-- Canonical isomorphism between `generatorGraph S` and the generator graph of the complement
family `Finset.univ \ ·`. -/
def generatorGraphComplIso [Fintype V] {d : ℕ} (hd : d ≤ Fintype.card V)
    (S : Finset {s : Finset V // s.card = d}) :
    generatorGraph S ≃g
      generatorGraph (S.map ⟨(johnsonGraphComplIso hd).toEquiv,
        (johnsonGraphComplIso hd).injective⟩) where
  toEquiv :=
    { toFun := fun u ↦ ⟨(johnsonGraphComplIso hd) u.val,
        Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
      invFun := fun v ↦ ⟨(johnsonGraphComplIso hd).symm v.val, by
        obtain ⟨u, hu, hu_eq⟩ := Finset.mem_map.mp v.property
        have h : (johnsonGraphComplIso hd).symm v.val = u :=
          (johnsonGraphComplIso hd).symm_apply_eq.mpr hu_eq.symm
        exact h ▸ hu⟩
      left_inv := fun u ↦ Subtype.ext ((johnsonGraphComplIso hd).symm_apply_apply u.val)
      right_inv := fun v ↦ Subtype.ext ((johnsonGraphComplIso hd).apply_symm_apply v.val) }
  map_rel_iff' {u v} := by
    change (johnsonGraph V (Fintype.card V - d)).Adj (johnsonGraphComplIso hd u.val)
        (johnsonGraphComplIso hd v.val) ↔ (johnsonGraph V d).Adj u.val v.val
    exact (johnsonGraphComplIso hd).map_rel_iff

/-- Underlying complement finset of `SimpleGraph.generatorGraphComplIso hd S u`. -/
@[grind =]
theorem generatorGraphComplIso_apply_val [Fintype V] {d : ℕ} (hd : d ≤ Fintype.card V)
    (S : Finset {s : Finset V // s.card = d}) (u : S) :
    ((generatorGraphComplIso hd S u).val).val = (u.val.val)ᶜ := (rfl)

/-- When `d ≤ 2`, any subset-locally connected generator graph `generatorGraph S` satisfies the
Hirsch bound `(generatorGraph S).diam ≤ d`. -/
theorem diam_generatorGraph_le_of_inCalG {d : ℕ} (hd : d ≤ 2)
    {S : Finset {s : Finset V // s.card = d}} (hG : inCalG (generatorGraph S) Subtype.val) :
    (generatorGraph S).diam ≤ d := by
  classical
  have hsub := (isSubsetLocallyConnected_iff_isPath _ _).mp hG.2.2
  have hconn := hG.1
  rw [SimpleGraph.diam]
  refine ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_)
  rcases eq_or_ne u v with rfl | huv
  · simp
  -- Step 1: Rule out `d = 0` and handle `d = 1` (distinct singletons are adjacent).
  rcases Nat.lt_or_eq_of_le hd with hd1 | rfl
  · have hd_ge1 : 1 ≤ d := by
      by_contra! h0
      have hd0 : d = 0 := by omega
      subst hd0
      exact huv (Subtype.ext (Subtype.ext ((Finset.card_eq_zero.mp u.val.property).trans
        (Finset.card_eq_zero.mp v.val.property).symm)))
    have hd1_eq : d = 1 := by omega
    subst hd1_eq
    have hinter0 : (u.val.val ∩ v.val.val).card = 0 := by
      by_contra! hpos
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
      have hu1 : u.val.val = {x} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(Finset.mem_inter.mp hx).1, fun y hy ↦ by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp u.val.property
          rw [hz, Finset.mem_singleton] at hy
          have hx' := (Finset.mem_inter.mp hx).1
          rw [hz, Finset.mem_singleton] at hx'
          exact hy.trans hx'.symm⟩
      have hv1 : v.val.val = {x} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(Finset.mem_inter.mp hx).2, fun y hy ↦ by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp v.val.property
          rw [hz, Finset.mem_singleton] at hy
          have hx' := (Finset.mem_inter.mp hx).2
          rw [hz, Finset.mem_singleton] at hx'
          exact hy.trans hx'.symm⟩
      exact huv (Subtype.ext (Subtype.ext (hu1.trans hv1.symm)))
    have hadj : (generatorGraph S).Adj u v := by rw [generatorGraph_adj, hinter0]
    exact (edist_le (Walk.cons hadj .nil)).trans (by simp)
  -- Step 2: For `d = 2`, distinct `u, v` share either `1` element (adjacent) or `0` elements.
  · have hle : (u.val.val ∩ v.val.val).card ≤ 1 := by
      by_contra! hge
      have hge2 : (u.val.val ∩ v.val.val).card = 2 := by
        have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := u.val.val) (s₂ :=
            v.val.val))
        rw [u.val.property] at h1
        omega
      have hu_eq : u.val.val ∩ v.val.val = u.val.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hge2, u.val.property])
      have hv_eq : u.val.val ∩ v.val.val = v.val.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hge2, v.val.property])
      exact huv (Subtype.ext (Subtype.ext (hu_eq.symm.trans hv_eq)))
    rcases Nat.eq_or_lt_of_le hle with hinter1 | hinter0
    · have hadj : (generatorGraph S).Adj u v := by rw [generatorGraph_adj, hinter1]
      exact (edist_le (Walk.cons hadj .nil)).trans (by simp)
    -- Step 3: When `u` and `v` are disjoint, the first neighbor `w` on a path is adjacent to `v`.
    · have hinter_empty : (u.val.val ∩ v.val.val).card = 0 := by omega
      have hdisj : Disjoint u.val.val v.val.val :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter_empty)
      obtain ⟨p, _, hpsub⟩ := hsub u v (hconn.preconnected u v)
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ w _ hadj_uw q =>
        have hw_mem : w ∈ (Walk.cons hadj_uw q).support := by simp
        have hw_sub : w.val.val ⊆ u.val.val ∪ v.val.val := hpsub w hw_mem
        have huw : (u.val.val ∩ w.val.val).card = 1 := by
          have := (generatorGraph_adj S u w).mp hadj_uw; omega
        have hwu_sdiff : (w.val.val \ u.val.val).card = 1 := by
          have h := Finset.card_sdiff_add_card_inter w.val.val u.val.val
          rw [w.val.property, Finset.inter_comm, huw] at h; omega
        have hinter_wv : w.val.val ∩ v.val.val = w.val.val \ u.val.val := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun ⟨hxw, hxv⟩ ↦ ⟨hxw, fun hxu ↦
              Finset.disjoint_left.mp hdisj hxu hxv⟩,
            fun ⟨hxw, hnxu⟩ ↦ ⟨hxw, (Finset.mem_union.mp (hw_sub hxw)).resolve_left hnxu⟩⟩
        have hadj_wv : (generatorGraph S).Adj w v := by
          rw [generatorGraph_adj, hinter_wv, hwu_sdiff]
        exact (edist_le (Walk.cons hadj_uw (Walk.cons hadj_wv .nil))).trans (by simp)

end GeneratorGraph

section KalaiConjecture

universe u

private lemma poly_mono_eval₂ (P : MvPolynomial (Fin 2) ℕ) {a b a' b' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') :
    P.eval ![a, b] ≤ P.eval ![a', b'] := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_le_sum fun m _ ↦
    Nat.mul_le_mul_left _ (Finset.prod_le_prod fun i _ ↦ ?_)
  fin_cases i
  · exact Nat.pow_le_pow_left ha _
  · exact Nat.pow_le_pow_left hb _

private lemma poly_eval_compl_bound (P : MvPolynomial (Fin 2) ℕ) (m n : ℕ) :
    P.eval ![n - m, n] ≤
      (MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 1, MvPolynomial.X 1] P).eval
        ![m, n] := by
  rw [MvPolynomial.eval_eval₂]
  have hvec :
      (fun i : Fin 2 ↦
        (MvPolynomial.eval ![m, n]) (![MvPolynomial.X 1, MvPolynomial.X 1] i)) = ![n, n] := by
    ext i; fin_cases i <;> simp
  have hid : RingHom.comp (MvPolynomial.eval ![m, n]) MvPolynomial.C = RingHom.id ℕ :=
    RingHom.ext fun _ ↦ by simp
  rw [hid, hvec]
  exact poly_mono_eval₂ P (Nat.sub_le _ _) le_rfl

/-- **Kalai's Abstract Polynomial Hirsch Conjecture (APHC)**: there exists a bivariate
polynomial `P : MvPolynomial (Fin 2) ℕ` such that every graph `G ∈ \mathcal{G}(d, n)` on
distinct `d`-subsets of a finite `n`-element set has diameter at most `P(d, n)`. -/
def KalaiAPHCConjecture : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℕ,
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (d : ℕ) (U : Type u)
      (G : SimpleGraph U) (L : U → {s : Finset V // s.card = d}),
      inCalG G L → G.diam ≤ P.eval ![d, Fintype.card V]

/-- Definitional formula for `SimpleGraph.KalaiAPHCConjecture`. -/
theorem kalaiAPHCConjecture_def :
    KalaiAPHCConjecture.{u} =
      ∃ P : MvPolynomial (Fin 2) ℕ,
        ∀ (V : Type u) [Fintype V] [DecidableEq V] (d : ℕ) (U : Type u)
          (G : SimpleGraph U) (L : U → {s : Finset V // s.card = d}),
          inCalG G L → G.diam ≤ P.eval ![d, Fintype.card V] := (rfl)

/-- Characterization of `SimpleGraph.KalaiAPHCConjecture`. -/
@[simp, grind =]
theorem kalaiAPHCConjecture_iff :
    KalaiAPHCConjecture.{u} ↔
      ∃ P : MvPolynomial (Fin 2) ℕ,
        ∀ (V : Type u) [Fintype V] [DecidableEq V] (d : ℕ) (U : Type u)
          (G : SimpleGraph U) (L : U → {s : Finset V // s.card = d}),
          inCalG G L → G.diam ≤ P.eval ![d, Fintype.card V] := Iff.rfl

/-- Equivalence between `SimpleGraph.KalaiAPHCConjecture` stated for $\mathcal{G}(d, n)$ and its
complement formulation for $\mathcal{G}'(k, n)$. -/
theorem kalaiAPHCConjecture_iff_inCalGPrime :
    KalaiAPHCConjecture.{u} ↔
      ∃ P : MvPolynomial (Fin 2) ℕ,
        ∀ (V : Type u) [Fintype V] [DecidableEq V] (k : ℕ) (U : Type u)
          (G : SimpleGraph U) (L : U → {s : Finset V // s.card = k}),
          inCalGPrime G L → G.diam ≤ P.eval ![k, Fintype.card V] := by
  classical
  constructor
  · rw [kalaiAPHCConjecture_iff]
    rintro ⟨P, hP⟩
    refine ⟨MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 1, MvPolynomial.X 1] P,
      fun V _ _ k U G L hL ↦ ?_⟩
    have hd := hP V (Fintype.card V - k) U G (complLabel L) ((inCalG_complLabel_iff G L).mpr hL)
    exact hd.trans (poly_eval_compl_bound P k (Fintype.card V))
  · rintro ⟨P, hP⟩
    rw [kalaiAPHCConjecture_iff]
    refine ⟨MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 1, MvPolynomial.X 1] P,
      fun V _ _ d U G L hL ↦ ?_⟩
    have hd := hP V (Fintype.card V - d) U G (complLabel L)
      ((inCalGPrime_complLabel_iff G L).mpr hL)
    exact hd.trans (poly_eval_compl_bound P d (Fintype.card V))

private def liftWalkToSubset {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (W : Finset V) :
    ∀ {a b : S} (p : (generatorGraph S).Walk a b) (ha : a.val.val ⊆ W) (hb : b.val.val ⊆ W),
      (∀ z ∈ p.support, z.val.val ⊆ W) →
      ((generatorGraph S).induce {w : S | w.val.val ⊆ W}).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := c) hadj q, _, hb, hmem =>
    have hc : c.val.val ⊆ W := hmem c (by simp)
    .cons (v := ⟨c, hc⟩) (SimpleGraph.induce_adj.mpr hadj)
      (liftWalkToSubset W q hc hb fun z hz ↦ hmem z (by simp [hz]))

private lemma support_liftWalkToSubset {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (W : Finset V) :
    ∀ {a b : S} (p : (generatorGraph S).Walk a b) (ha : a.val.val ⊆ W) (hb : b.val.val ⊆ W)
      (hmem : ∀ z ∈ p.support, z.val.val ⊆ W),
      ∀ z ∈ (liftWalkToSubset W p ha hb hmem).support, z.val ∈ p.support
  | _, _, .nil, _, _, _, _, hz => by
    simp only [liftWalkToSubset, Walk.support_nil, List.mem_singleton] at hz
    subst hz
    simp
  | _, _, .cons _ q, _, hb, hmem, z, hz => by
    simp only [liftWalkToSubset, Walk.support_cons, List.mem_cons] at hz ⊢
    rcases hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (support_liftWalkToSubset W q _ hb _ z hz)

/-- Conditional reduction via union restriction: assuming `KalaiAPHCConjecture.{u}`, there exists
a univariate polynomial `Q : Polynomial ℕ` in `d` alone bounding `(generatorGraph S).diam` for
every `S` whose generator graph belongs to $\mathcal{G}(d, n)$. -/
theorem diam_generatorGraph_le_poly_of_kalaiAPHC (hK : KalaiAPHCConjecture.{u}) :
    ∃ Q : Polynomial ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (d : ℕ)
        (S : Finset {s : Finset V // s.card = d}),
        inCalG (generatorGraph S) Subtype.val → (generatorGraph S).diam ≤ Q.eval d := by
  classical
  obtain ⟨P, hP⟩ := hK
  refine ⟨MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 2 * Polynomial.X] P, ?_⟩
  intro V _ _ d S hS
  have hconn := hS.1
  have hsub := hS.2.2
  rw [SimpleGraph.diam]
  refine ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_)
  -- Step 1: Restrict `generatorGraph S` to vertices supported in `W := u ∪ v` (size `≤ 2 * d`).
  let W : Finset V := u.val.val ∪ v.val.val
  let WType : Type u := {x : V // x ∈ W}
  let U₀ : Type u := {w : S // w.val.val ⊆ W}
  let G₀ : SimpleGraph U₀ := (generatorGraph S).induce {w : S | w.val.val ⊆ W}
  let L₀ : U₀ → {s : Finset WType // s.card = d} := fun w ↦
    ⟨w.val.val.val.subtype (· ∈ W), by
      rw [Finset.card_subtype, Finset.filter_true_of_mem
          (fun x hx ↦ w.property hx), w.val.val.property]⟩
  have hinj : Function.Injective L₀ := fun x y hxy ↦ by
    have hval := congrArg (fun t : {s : Finset WType // s.card = d} ↦ t.val) hxy
    refine Subtype.ext (Subtype.ext (Subtype.ext (Finset.ext fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩)))
    · have ha' : (⟨a, x.property ha⟩ : WType) ∈ (L₀ x).val := Finset.mem_subtype.mpr ha
      rw [hval] at ha'
      exact Finset.mem_subtype.mp ha'
    · have ha' : (⟨a, y.property ha⟩ : WType) ∈ (L₀ y).val := Finset.mem_subtype.mpr ha
      rw [← hval] at ha'
      exact Finset.mem_subtype.mp ha'
  -- Step 2: Lift subset-local paths into `G₀` so `(G₀, L₀) ∈ \mathcal{G}(d, |W|)`.
  have hwalk_in_W : ∀ x y : U₀,
      ∃ w : G₀.Walk x y, ∀ z ∈ w.support, (L₀ z).val ⊆ (L₀ x).val ∪ (L₀ y).val :=
    fun x y ↦ by
      obtain ⟨p, hp⟩ := hsub x.val y.val (hconn.preconnected x.val y.val)
      have hmem : ∀ z ∈ p.support, z.val.val ⊆ W := fun z hz ↦
        (hp z hz).trans (Finset.union_subset x.property y.property)
      refine ⟨liftWalkToSubset W p x.property y.property hmem, fun z hz a ha ↦ ?_⟩
      have ha_sub : a.val ∈ z.val.val.val := Finset.mem_subtype.mp ha
      have ha_union :=
          hp z.val (support_liftWalkToSubset W p x.property y.property hmem z hz) ha_sub
      rcases Finset.mem_union.mp ha_union with hax | hay
      · exact Finset.mem_union_left _ (Finset.mem_subtype.mpr hax)
      · exact Finset.mem_union_right _ (Finset.mem_subtype.mpr hay)
  have hpre₀ : G₀.Preconnected := fun x y ↦ ⟨(hwalk_in_W x y).choose⟩
  let u₀ : U₀ := ⟨u, Finset.subset_union_left⟩
  let v₀ : U₀ := ⟨v, Finset.subset_union_right⟩
  let _ : Nonempty U₀ := ⟨u₀⟩
  have hconn₀ : G₀.Connected := ⟨hpre₀⟩
  have hsub₀ : G₀.IsSubsetLocallyConnected (fun w ↦ (L₀ w).val) := fun x y _ ↦ hwalk_in_W x y
  have hG₀_in : inCalG G₀ L₀ := ⟨hconn₀, hinj, hsub₀⟩
  -- Step 3: Apply Kalai's APHC to `(G₀, L₀)` and bound `edist u v` via `G₀.diam`.
  have hdiam₀ : G₀.diam ≤ P.eval ![d, Fintype.card WType] := hP WType d U₀ G₀ L₀ hG₀_in
  have hcardW : Fintype.card WType ≤ 2 * d := by
    rw [Fintype.card_coe]
    exact (Finset.card_union_le u.val.val v.val.val).trans
        (by rw [u.val.property, v.val.property]; omega)
  have hPmono : P.eval ![d, Fintype.card WType] ≤ P.eval ![d, 2 * d] :=
    poly_mono_eval₂ P le_rfl hcardW
  have hQeval :
      (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 2 * Polynomial.X] P).eval d =
        P.eval ![d, 2 * d] := by
    change (Polynomial.evalRingHom d)
        (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 2 * Polynomial.X] P) =
      P.eval ![d, 2 * d]
    rw [MvPolynomial.hom_eval₂]
    have hid : RingHom.comp (Polynomial.evalRingHom d) Polynomial.C = RingHom.id ℕ :=
      RingHom.ext fun _ ↦ by simp
    have hvec : (fun i : Fin 2 ↦
        (Polynomial.evalRingHom d) (![Polynomial.X, 2 * Polynomial.X] i)) = ![d, 2 * d] := by
      ext i; fin_cases i <;> simp
    rw [hid, hvec]
    rfl
  have hed_le : (generatorGraph S).edist u v ≤ G₀.edist u₀ v₀ := by
    refine le_iInf fun w₀ ↦ ?_
    have hle := SimpleGraph.edist_le
      (w₀.map ⟨Subtype.val, fun hadj ↦ SimpleGraph.induce_adj.mp hadj⟩)
    rwa [Walk.length_map] at hle
  have hed₀_ne_top : G₀.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn₀
  have hed_coe : G₀.edist u₀ v₀ ≤ (G₀.diam : ℕ∞) := by
    refine edist_le_ediam.trans ?_
    rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr hed₀_ne_top]
  exact hed_le.trans (hed_coe.trans (Nat.cast_le.mpr (hdiam₀.trans (hPmono.trans_eq hQeval.symm))))

end KalaiConjecture

end SimpleGraph

/-! ### 2. Equigenerated Squarefree Monomial Ideals and Linear Presentation -/

namespace MvPolynomial

section SquarefreeMonomialIdeals

variable (R : Type*) [CommSemiring R] {V : Type*}

/-- The equigenerated squarefree monomial ideal generated by `{squarefreeMonomial R s.1 | s ∈ S}`
in `MvPolynomial V R`, for a finite family `S` of `d`-element subsets of `V`. -/
noncomputable def squarefreeMonomialIdeal {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : Ideal (MvPolynomial V R) :=
  Ideal.span (squarefreeMonomial R '' (Subtype.val '' (S : Set {s : Finset V // s.card = d})))

/-- Definitional formula for `MvPolynomial.squarefreeMonomialIdeal`. -/
theorem squarefreeMonomialIdeal_def {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    squarefreeMonomialIdeal R S =
      Ideal.span (squarefreeMonomial R ''
        (Subtype.val '' (S : Set {s : Finset V // s.card = d}))) := (rfl)

/-- Every generator `squarefreeMonomial R s.1` for `s ∈ S` belongs to
`squarefreeMonomialIdeal R S`. -/
theorem squarefreeMonomial_mem_squarefreeMonomialIdeal {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} {s : {s : Finset V // s.card = d}} (hs : s ∈ S) :
    squarefreeMonomial R s.val ∈ squarefreeMonomialIdeal R S :=
  Ideal.subset_span (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hs))

/-- Every equigenerated squarefree monomial ideal is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_squarefreeMonomialIdeal {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    IsSquarefreeMonomialIdeal (squarefreeMonomialIdeal R S) :=
  isSquarefreeMonomialIdeal_span_image _

/-- Every equigenerated squarefree monomial ideal is a monomial ideal. -/
theorem isMonomialIdeal_squarefreeMonomialIdeal {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    IsMonomialIdeal (squarefreeMonomialIdeal R S) :=
  (isSquarefreeMonomialIdeal_squarefreeMonomialIdeal R S).isMonomialIdeal

section GradedHomogeneous

universe u
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Over a field `k`, `squarefreeMonomialIdeal k S` is homogeneous for the standard `ℤ`-grading
`TauCeti.mvPolynomialGrade V k`. -/
theorem isHomogeneous_squarefreeMonomialIdeal {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    (squarefreeMonomialIdeal k S).IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (isMonomialIdeal_squarefreeMonomialIdeal k S)

end GradedHomogeneous

/-- The equigenerated squarefree monomial ideal of the empty family is `⊥`. -/
@[simp]
theorem squarefreeMonomialIdeal_empty {d : ℕ} :
    squarefreeMonomialIdeal R (∅ : Finset {s : Finset V // s.card = d}) = ⊥ := by
  simp [squarefreeMonomialIdeal_def]

private lemma squarefreeMonomialIdeal_eq_span_monomial {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    squarefreeMonomialIdeal R S =
      Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) ''
        ((fun s : {s : Finset V // s.card = d} ↦ s.val.sum fun i ↦ Finsupp.single i 1) ''
          (S : Set {s : Finset V // s.card = d}))) := by
  rw [squarefreeMonomialIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ by rw [squarefreeMonomial_eq_monomial]

private lemma degree_sum_single_one (s : Finset V) :
    (s.sum fun i ↦ Finsupp.single i (1 : ℕ)).degree = s.card := by
  classical
  simp [map_sum, Finsupp.degree_single]

/-- Over `[Nontrivial R]`, the minimal monomial exponents of `squarefreeMonomialIdeal R S` are the
indicator vectors `s.1.sum (fun i ↦ Finsupp.single i 1)` for `s ∈ S`. -/
theorem minimalMonomialExponents_squarefreeMonomialIdeal [Nontrivial R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    minimalMonomialExponents (squarefreeMonomialIdeal R S) =
      (fun s : {s : Finset V // s.card = d} ↦ s.val.sum fun i ↦ Finsupp.single i 1) ''
        (S : Set {s : Finset V // s.card = d}) := by
  refine minimalMonomialExponents_eq_of_span_same_degree (d := d)
    (squarefreeMonomialIdeal_eq_span_monomial R S) ?_
  rintro _ ⟨s, _, rfl⟩
  rw [degree_sum_single_one, s.property]

/-- Over `[Nontrivial R]`, `squarefreeMonomialIdeal R S` is generated in single degree `d`. -/
theorem isGeneratedInSingleDegree_squarefreeMonomialIdeal [Nontrivial R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    IsGeneratedInSingleDegree (squarefreeMonomialIdeal R S) d := by
  refine ⟨isMonomialIdeal_squarefreeMonomialIdeal R S, fun α hα ↦ ?_⟩
  rw [minimalMonomialExponents_squarefreeMonomialIdeal R S] at hα
  obtain ⟨s, _, rfl⟩ := hα
  rw [degree_sum_single_one, s.property]

/-- Over `[Nontrivial R]`, `squarefreeMonomial R t` lies in `squarefreeMonomialIdeal R S` iff some
`s ∈ S` is a subset of `t`. -/
theorem squarefreeMonomial_mem_squarefreeMonomialIdeal_iff_exists [Nontrivial R] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} {t : Finset V} :
    squarefreeMonomial R t ∈ squarefreeMonomialIdeal R S ↔ ∃ s ∈ S, s.val ⊆ t := by
  classical
  rw [squarefreeMonomialIdeal_eq_span_monomial R S, squarefreeMonomial_eq_monomial,
    mem_ideal_span_monomial_image]
  have hsupp :
      (monomial (t.sum fun i ↦ Finsupp.single i (1 : ℕ)) (1 : R)).support =
        {t.sum fun i ↦ Finsupp.single i 1} := by
    rw [support_monomial, ite_eq_right one_ne_zero]
  simp only [hsupp, Finset.mem_singleton, forall_eq, Set.mem_image, Finset.mem_coe,
    exists_exists_and_eq_and]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [finset_sum_single_one_le_iff, support_finset_sum_single_one, Finset.coe_subset]

/-- Over `[Nontrivial R]`, a `d`-subset `t` has
`squarefreeMonomial R t.1 ∈ squarefreeMonomialIdeal R S` iff `t ∈ S`. -/
@[simp]
theorem squarefreeMonomial_card_mem_squarefreeMonomialIdeal_iff [Nontrivial R] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} {t : {s : Finset V // s.card = d}} :
    squarefreeMonomial R t.val ∈ squarefreeMonomialIdeal R S ↔ t ∈ S := by
  rw [squarefreeMonomial_mem_squarefreeMonomialIdeal_iff_exists]
  refine ⟨?_, fun ht ↦ ⟨t, ht, Finset.Subset.rfl⟩⟩
  rintro ⟨s, hs, hsub⟩
  have heq : s = t :=
      Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.property, t.property]))
  exact heq ▸ hs

/-- Over `[Nontrivial R]`, `S ↦ squarefreeMonomialIdeal R S` is injective. -/
theorem squarefreeMonomialIdeal_inj [Nontrivial R] {d : ℕ}
    {S₁ S₂ : Finset {s : Finset V // s.card = d}} :
    squarefreeMonomialIdeal R S₁ = squarefreeMonomialIdeal R S₂ ↔ S₁ = S₂ := by
  refine ⟨fun h ↦ Finset.ext fun t ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← squarefreeMonomial_card_mem_squarefreeMonomialIdeal_iff (R := R) (S := S₁), h,
    squarefreeMonomial_card_mem_squarefreeMonomialIdeal_iff]

/-- Over `[Nontrivial R]` and `[Finite V]`, every squarefree monomial ideal generated in single
degree `d` equals `squarefreeMonomialIdeal R S` for a unique finite family `S` of `d`-element
subsets of `V`. -/
theorem exists_finset_eq_squarefreeMonomialIdeal [Finite V] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} {d : ℕ}
    (hsq : IsSquarefreeMonomialIdeal I) (hdeg : IsGeneratedInSingleDegree I d) :
    ∃! S : Finset {s : Finset V // s.card = d}, I = squarefreeMonomialIdeal R S := by
  classical
  obtain ⟨s, hs⟩ := isSquarefreeMonomialIdeal_iff.mp hsq
  -- Step 1: Every minimal monomial exponent of `I` is squarefree (`0/1` indicator of its support).
  have hmin_eq : ∀ α ∈ minimalMonomialExponents I,
      α = α.support.sum fun i ↦ Finsupp.single i 1 := fun α hα ↦ by
    let B : Set (V →₀ ℕ) := (fun σ : Finset V ↦ σ.sum fun i ↦ Finsupp.single i 1) '' s
    have hmem : monomial α (1 : R) ∈ Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : R)) '' B) := by
      have h' : I = Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : R)) '' B) := by
        rw [hs]
        congr 1
        ext p
        simp only [B, Set.mem_image, exists_exists_and_eq_and]
        exact exists_congr fun σ ↦ and_congr_right fun _ ↦ by rw [squarefreeMonomial_eq_monomial]
      exact h' ▸ (minimalMonomialExponents_subset_monomialUpperSet I hα)
    rw [mem_ideal_span_monomial_image] at hmem
    have hsuppα : α ∈ (monomial α (1 : R)).support := by
      rw [support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self α
    obtain ⟨β, ⟨σ, hσ, rfl⟩, hle⟩ := hmem α hsuppα
    have hβ_mem : (σ.sum fun i ↦ Finsupp.single i (1 : ℕ)) ∈ monomialUpperSet I := by
      rw [mem_monomialUpperSet_iff, hs, ← squarefreeMonomial_eq_monomial]
      exact Ideal.subset_span (Set.mem_image_of_mem _ hσ)
    have hβ_eq : (σ.sum fun i ↦ Finsupp.single i (1 : ℕ)) = α := hα.eq_of_le hβ_mem hle
    rw [← hβ_eq, support_finset_sum_single_one]
  -- Step 2: Single-degree generation forces each minimal exponent's support to have size `d`.
  have hcard : ∀ α ∈ minimalMonomialFinset I, α.support.card = d := fun α hα ↦ by
    have hα' := mem_minimalMonomialFinset_iff.mp hα
    have hdegα := hdeg.2 α hα'
    have hlin := congrArg Finsupp.degree (hmin_eq α hα')
    rw [hdegα, degree_sum_single_one] at hlin
    exact hlin.symm
  -- Step 3: Build `S` from the supports of `minimalMonomialFinset I` and deduce uniqueness.
  let S : Finset {s : Finset V // s.card = d} :=
    (minimalMonomialFinset I).attach.image fun α ↦ ⟨α.val.support, hcard α.val α.property⟩
  have hEq : I = squarefreeMonomialIdeal R S := by
    rw [hdeg.1.eq_span_minimalMonomialFinset, squarefreeMonomialIdeal_eq_span_monomial R S]
    congr 2
    ext α
    simp only [Finset.mem_coe, Set.mem_image]
    constructor
    · intro hα
      refine ⟨⟨α.support, hcard α hα⟩, Finset.mem_image.mpr ⟨⟨α, hα⟩,
        Finset.mem_attach _ _, rfl⟩, ?_⟩
      dsimp only
      exact (hmin_eq α (mem_minimalMonomialFinset_iff.mp hα)).symm
    · rintro ⟨s₀, hs₀, rfl⟩
      obtain ⟨⟨α, hα⟩, -, hseq⟩ := Finset.mem_image.mp hs₀
      have hsub : α.support = s₀.val := congrArg Subtype.val hseq
      rw [← hsub, ← hmin_eq α (mem_minimalMonomialFinset_iff.mp hα)]
      exact hα
  exact ⟨S, hEq, fun S' hS' ↦ (squarefreeMonomialIdeal_inj R).mp (hS'.symm.trans hEq)⟩

end SquarefreeMonomialIdeals

section LinearPresentation

open CategoryTheory CategoryTheory.Abelian

universe u
variable {V k : Type u} [Field k]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- A graded `MvPolynomial V k`-module `M` is **linearly presented** of degree `d : ℤ` if its
first two syzygy betti numbers satisfy `polyBetti M i j = 0` for all `i ≤ 1` and `j ≠ d + i`. -/
def IsLinearlyPresented
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (d : ℤ) : Prop :=
  ∀ (i : ℕ) (j : ℤ), i ≤ 1 → j ≠ d + i → TauCeti.polyBetti M i j = 0

/-- Definitional formula for `MvPolynomial.IsLinearlyPresented`. -/
theorem isLinearlyPresented_def
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (d : ℤ) :
    IsLinearlyPresented M d =
      (∀ (i : ℕ) (j : ℤ), i ≤ 1 → j ≠ d + i → TauCeti.polyBetti M i j = 0) := (rfl)

/-- Characterization of `MvPolynomial.IsLinearlyPresented`. -/
@[simp, grind =]
theorem isLinearlyPresented_iff
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (d : ℤ) :
    IsLinearlyPresented M d ↔
      ∀ (i : ℕ) (j : ℤ), i ≤ 1 → j ≠ d + i → TauCeti.polyBetti M i j = 0 := Iff.rfl

/-- Every graded module with a `d`-linear resolution is linearly presented of degree `d`. -/
theorem isLinearlyPresented_of_isLinearResolution
    {M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} {d : ℤ}
    (h : TauCeti.IsLinearResolution M d) : IsLinearlyPresented M d :=
  fun i j _ hij ↦ h i j hij

/-- Linear presentation is preserved by isomorphisms in `GradedModuleCat`. -/
theorem isLinearlyPresented_of_iso
    {M N : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)}
    (e : M ≅ N) {d : ℤ} (h : IsLinearlyPresented M d) : IsLinearlyPresented N d :=
  fun i j hi hij ↦ by rw [← TauCeti.polyBetti_of_iso e i j]; exact h i j hi hij

private lemma polyBetti_ofIdealObj_zero_eq_zero_of_span_degree
    {B : Set (V →₀ ℕ)} {d : ℕ} (hdeg : ∀ β ∈ B, β.degree = d)
    {J : Ideal (MvPolynomial V k)}
    (hJeq : J = Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : k)) '' B))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) {p : ℤ} (hp : p ≠ d) :
    TauCeti.polyBetti (TauCeti.ofIdealObj V k J hJ) 0 p = 0 := by
  let M := TauCeti.ofIdealObj V k J hJ
  let K := TauCeti.mvPolynomialResidueObj V k
  have hsubHom : Subsingleton (M ⟶ K.shiftObj p) :=
    subsingleton_of_forall_eq 0 fun φ ↦ TauCeti.GradedModuleCat.hom_ext <|
      LinearMap.ext fun ⟨x, hx⟩ ↦ by
        rw [TauCeti.GradedModuleCat.hom_zero, LinearMap.zero_apply]
        have hx' : x ∈ Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : k)) '' B) :=
          hJeq ▸ hx
        refine Submodule.span_induction (p := fun y hy ↦ φ.hom ⟨y, hJeq.symm ▸ hy⟩ = 0)
          (fun _ ⟨β, hβ, hβeq⟩ ↦ ?_) (by change φ.hom 0 = 0; exact map_zero _)
          (fun a b ha hb hfa hfb ↦ by
            change φ.hom (⟨a, hJeq.symm ▸ ha⟩ + ⟨b, hJeq.symm ▸ hb⟩) = 0
            rw [map_add, hfa, hfb, add_zero])
          (fun r a ha hfa ↦ by
            change φ.hom (r • (⟨a, hJeq.symm ▸ ha⟩ : M)) = 0
            rw [map_smul, hfa, smul_zero]) hx'
        subst hβeq
        have hmem : (⟨monomial β (1 : k),
            hJeq ▸ Ideal.subset_span ⟨β, hβ, rfl⟩⟩ : M) ∈ M.grading.piece (d : ℤ) := by
          rw [TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff, ← hdeg β hβ]
          exact TauCeti.monomial_mem_mvPolynomialGrade V k β 1
        have him := TauCeti.GradedModuleCat.map_mem φ hmem
        rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff] at him
        exact (Submodule.eq_bot_iff _).mp
          (TauCeti.mvPolynomialResidueObj_piece_eq_bot V k (sub_ne_zero.mpr hp.symm)) _ him
  let shiftF := (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k) ^ p).functor
  let eqv := (Ext.linearEquiv₀ (R := k) (X := M) (Y := shiftF.obj K)).trans
    (TauCeti.GradedModuleCat.homShiftPowEquiv (TauCeti.mvPolynomialGrade V k) M K p)
  have : Subsingleton (TauCeti.GradedExt.{u}
      (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k)) M K 0 p) :=
    ⟨fun a b ↦ eqv.injective (hsubHom.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

/-- For an ideal `J` generated by monomials of uniform degree `d`, linear presentation reduces to
vanishing of `polyBetti (ofIdealObj V k J hJ) 1 j` for `j ≠ d + 1`. -/
theorem isLinearlyPresented_of_span_same_degree_iff
    {B : Set (V →₀ ℕ)} {d : ℕ} (hdeg : ∀ β ∈ B, β.degree = d)
    {J : Ideal (MvPolynomial V k)}
    (hJeq : J = Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : k)) '' B))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    IsLinearlyPresented (TauCeti.ofIdealObj V k J hJ) d ↔
      ∀ j : ℤ, j ≠ (d : ℤ) + 1 → TauCeti.polyBetti (TauCeti.ofIdealObj V k J hJ) 1 j = 0 := by
  refine ⟨fun h j hj ↦ h 1 j (by omega) (by simpa using hj), fun h i j hi hij ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · exact polyBetti_ofIdealObj_zero_eq_zero_of_span_degree hdeg hJeq hJ (by simpa using hij)
  · exact h j (by simpa using hij)

/-- Monomial polarization preserves and reflects `IsLinearlyPresented`. -/
theorem isLinearlyPresented_polarizeIdeal_iff [Finite V] (b : V → ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (hb : ∀ α ∈ minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) (d : ℤ) :
    IsLinearlyPresented (TauCeti.ofIdealObj (PolarVar b) k (polarizeIdeal k b I)
        (TauCeti.isHomogeneous_polarizeIdeal b I)) d ↔
      IsLinearlyPresented (TauCeti.ofIdealObj V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) d := by
  simp only [isLinearlyPresented_iff, TauCeti.polyBetti_ofIdealObj_polarizeIdeal b hI hb]

/-- **Monomial Algebraic Hirsch Conjecture**: there exists a univariate polynomial
`P : Polynomial ℕ` such that every equigenerated squarefree monomial ideal
`squarefreeMonomialIdeal k S` of degree `d` with a linear presentation satisfies
`(SimpleGraph.generatorGraph S).diam ≤ P.eval d`. -/
def MonomialLinearDiamPolyConjecture : Prop :=
  ∃ P : Polynomial ℕ,
    ∀ (V k : Type u) [Finite V] [DecidableEq V] [Field k] (d : ℕ)
      (S : Finset {s : Finset V // s.card = d}),
      IsLinearlyPresented (TauCeti.ofIdealObj V k (squarefreeMonomialIdeal k S)
        (isHomogeneous_squarefreeMonomialIdeal k S)) d →
        (SimpleGraph.generatorGraph S).diam ≤ P.eval d

/-- Definitional formula for `MvPolynomial.MonomialLinearDiamPolyConjecture`. -/
theorem monomialLinearDiamPolyConjecture_def :
    MonomialLinearDiamPolyConjecture.{u} =
      ∃ P : Polynomial ℕ,
        ∀ (V k : Type u) [Finite V] [DecidableEq V] [Field k] (d : ℕ)
          (S : Finset {s : Finset V // s.card = d}),
          IsLinearlyPresented (TauCeti.ofIdealObj V k (squarefreeMonomialIdeal k S)
            (isHomogeneous_squarefreeMonomialIdeal k S)) d →
            (SimpleGraph.generatorGraph S).diam ≤ P.eval d := (rfl)

/-- Characterization of `MvPolynomial.MonomialLinearDiamPolyConjecture`. -/
@[simp, grind =]
theorem monomialLinearDiamPolyConjecture_iff :
    MonomialLinearDiamPolyConjecture.{u} ↔
      ∃ P : Polynomial ℕ,
        ∀ (V k : Type u) [Finite V] [DecidableEq V] [Field k] (d : ℕ)
          (S : Finset {s : Finset V // s.card = d}),
          IsLinearlyPresented (TauCeti.ofIdealObj V k (squarefreeMonomialIdeal k S)
            (isHomogeneous_squarefreeMonomialIdeal k S)) d →
            (SimpleGraph.generatorGraph S).diam ≤ P.eval d := Iff.rfl

end LinearPresentation

end MvPolynomial

/-! ### 3. Concrete Domain Witnesses -/

namespace SimpleGraph

private lemma walk_nil_support_subset {U V : Type*} [DecidableEq V] {G : SimpleGraph U}
    {L : U → Finset V} (u : U) : ∃ w : G.Walk u u, ∀ z ∈ w.support, L z ⊆ L u ∪ L u :=
  ⟨.nil, fun z hz ↦ by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact Finset.subset_union_left⟩

private lemma walk_edge_support_subset {U V : Type*} [DecidableEq V] {G : SimpleGraph U}
    {L : U → Finset V} {u v : U} (hadj : G.Adj u v) :
    ∃ w : G.Walk u v, ∀ z ∈ w.support, L z ⊆ L u ∪ L v :=
  ⟨Walk.cons hadj .nil, fun z hz ↦ by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right⟩

private lemma walk_two_edge_support_subset {U V : Type*} [DecidableEq V] {G : SimpleGraph U}
    {L : U → Finset V} {u m v : U} (h₁ : G.Adj u m) (h₂ : G.Adj m v) (hm : L m ⊆ L u ∪ L v) :
    ∃ w : G.Walk u v, ∀ z ∈ w.support, L z ⊆ L u ∪ L v :=
  ⟨Walk.cons h₁ (Walk.cons h₂ .nil), fun z hz ↦ by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.subset_union_left
    · exact hm
    · exact Finset.subset_union_right⟩

/-- Positive witness in $\mathcal{G}(2, 4)$: the path family `{{0, 1}, {1, 2}, {2, 3}}` has
subset-locally connected generator graph of diameter `2`. -/
theorem witness_inCalG_generatorGraph_fin_four_two :
    let s₀ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
    let s₁ : {s : Finset (Fin 4) // s.card = 2} := ⟨{1, 2}, by decide⟩
    let s₂ : {s : Finset (Fin 4) // s.card = 2} := ⟨{2, 3}, by decide⟩
    let S : Finset {s : Finset (Fin 4) // s.card = 2} := {s₀, s₁, s₂}
    inCalG (generatorGraph S) Subtype.val ∧ (generatorGraph S).diam = 2 := by
  intro s₀ s₁ s₂ S
  let v₀ : S := ⟨s₀, by simp [S]⟩
  let v₁ : S := ⟨s₁, by simp [S]⟩
  let v₂ : S := ⟨s₂, by simp [S]⟩
  let _ : Nonempty S := ⟨v₀⟩
  have hadj01 : (generatorGraph S).Adj v₀ v₁ := by
    rw [generatorGraph_adj]; decide
  have hadj12 : (generatorGraph S).Adj v₁ v₂ := by
    rw [generatorGraph_adj]; decide
  have hwalk02 : (generatorGraph S).Walk v₀ v₂ :=
    Walk.cons hadj01 (Walk.cons hadj12 .nil)
  have hmem : ∀ v : S, v = v₀ ∨ v = v₁ ∨ v = v₂ := fun v ↦ by
    have hv := v.property
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hpre : (generatorGraph S).Preconnected := fun x y ↦ by
    have hto : ∀ v : S, (generatorGraph S).Reachable v₀ v := fun v ↦ by
      rcases hmem v with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact ⟨Walk.cons hadj01 .nil⟩
      · exact ⟨hwalk02⟩
    exact (hto x).symm.trans (hto y)
  have hconn : (generatorGraph S).Connected := ⟨hpre⟩
  have hsub : (generatorGraph S).IsSubsetLocallyConnected (fun v : S ↦ v.val.val) := fun x y _ ↦ by
    rcases hmem x with rfl | rfl | rfl <;> rcases hmem y with rfl | rfl | rfl
    · exact walk_nil_support_subset v₀
    · exact walk_edge_support_subset hadj01
    · exact walk_two_edge_support_subset hadj01 hadj12 (by change s₁.val ⊆ s₀.val ∪ s₂.val; decide)
    · exact walk_edge_support_subset hadj01.symm
    · exact walk_nil_support_subset v₁
    · exact walk_edge_support_subset hadj12
    · exact walk_two_edge_support_subset hadj12.symm hadj01.symm
        (by change s₁.val ⊆ s₂.val ∪ s₀.val; decide)
    · exact walk_edge_support_subset hadj12.symm
    · exact walk_nil_support_subset v₂
  have hin : inCalG (generatorGraph S) Subtype.val :=
    ⟨hconn, Subtype.val_injective, hsub⟩
  refine ⟨hin, le_antisymm (diam_generatorGraph_le_of_inCalG le_rfl hin) ?_⟩
  have hnot_adj : ¬ (generatorGraph S).Adj v₀ v₂ := by
    rw [generatorGraph_adj]; decide
  have hge2 : 2 ≤ (generatorGraph S).dist v₀ v₂ := by
    by_contra! hlt
    have hd1 : (generatorGraph S).dist v₀ v₂ = 0 ∨ (generatorGraph S).dist v₀ v₂ = 1 := by omega
    rcases hd1 with h0 | h1
    · have heq := ((hconn.dist_eq_zero_iff).mp h0)
      have hv02 : v₀.val.val = v₂.val.val := congrArg (fun v : S ↦ v.val.val) heq
      revert hv02; decide
    · exact hnot_adj (dist_eq_one_iff_adj.mp h1)
  exact hge2.trans (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn))

/-- Negative witness: the disjoint pair `{{0, 1}, {2, 3}}` has disconnected generator graph and
therefore does not belong to $\mathcal{G}(2, 4)$. -/
theorem witness_not_inCalG_generatorGraph_fin_four_two :
    let t₀ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
    let t₁ : {s : Finset (Fin 4) // s.card = 2} := ⟨{2, 3}, by decide⟩
    let T : Finset {s : Finset (Fin 4) // s.card = 2} := {t₀, t₁}
    ¬ inCalG (generatorGraph T) Subtype.val := by
  intro t₀ t₁ T hT
  let u₀ : T := ⟨t₀, by simp [T]⟩
  let u₁ : T := ⟨t₁, by simp [T]⟩
  obtain ⟨w⟩ := hT.1.preconnected u₀ u₁
  generalize hu : u₁ = u₁' at w
  cases w with
  | nil =>
    have h01 : u₀.val.val = u₁.val.val := congrArg (fun x : T ↦ x.val.val) hu.symm
    revert h01; decide
  | @cons _ v _ hadj _ =>
    have hv := v.property
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv
    · have hself : u₀ = v := Subtype.ext hv.symm
      exact hadj.ne hself
    · have hv1 : v = u₁ := Subtype.ext hv
      rw [hv1, generatorGraph_adj] at hadj
      revert hadj; decide

end SimpleGraph

namespace MvPolynomial

section RatWitness

universe u
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma ofIdealObj_eq_of_eq {V k : Type u} [Field k]
    {I J : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) (h : I = J) :
    TauCeti.ofIdealObj V k I hI = TauCeti.ofIdealObj V k J hJ := by
  subst h; rfl

/-- Positive witness over `ℚ[X₀, X₁, X₂]`: `squarefreeMonomialIdeal ℚ {{0, 1}, {1, 2}}` is linearly
presented of degree `2`. -/
theorem witness_isLinearlyPresented_fin_three_rat :
    let p₀ : {s : Finset (Fin 3) // s.card = 2} := ⟨{0, 1}, by decide⟩
    let p₁ : {s : Finset (Fin 3) // s.card = 2} := ⟨{1, 2}, by decide⟩
    let S : Finset {s : Finset (Fin 3) // s.card = 2} := {p₀, p₁}
    IsLinearlyPresented (TauCeti.ofIdealObj (Fin 3) ℚ (squarefreeMonomialIdeal ℚ S)
      (isHomogeneous_squarefreeMonomialIdeal ℚ S)) 2 := by
  intro p₀ p₁ S
  have hw := TauCeti.witness_linearQuotients_finThree_rat
  dsimp only at hw
  let J : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {X 0 * X 1, X 1 * X 2}
  have hSJ : squarefreeMonomialIdeal ℚ S = J := by
    rw [squarefreeMonomialIdeal_def]
    congr 1
    ext q
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
      S, Finset.mem_insert, Finset.mem_singleton, Subtype.exists]
    constructor
    · rintro ⟨w, ⟨a, _, ha, rfl⟩, rfl⟩
      rcases ha with ha | ha
      · have h : a = {0, 1} := congrArg Subtype.val ha
        subst h
        left; rw [squarefreeMonomial_def, Finset.prod_pair (by decide)]
      · have h : a = {1, 2} := congrArg Subtype.val ha
        subst h
        right; rw [squarefreeMonomial_def, Finset.prod_pair (by decide)]
    · rintro (rfl | rfl)
      · refine ⟨{0, 1}, ⟨{0, 1}, by decide, Or.inl rfl, rfl⟩, ?_⟩
        rw [squarefreeMonomial_def, Finset.prod_pair (by decide)]
      · refine ⟨{1, 2}, ⟨{1, 2}, by decide, Or.inr rfl, rfl⟩, ?_⟩
        rw [squarefreeMonomial_def, Finset.prod_pair (by decide)]
  have hlinJ := hw.2.2.1
  have hlpJ := isLinearlyPresented_of_isLinearResolution hlinJ
  rwa [ofIdealObj_eq_of_eq (isHomogeneous_squarefreeMonomialIdeal ℚ S) _ hSJ]

end RatWitness

end MvPolynomial
