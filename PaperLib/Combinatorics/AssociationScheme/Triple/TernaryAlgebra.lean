module

public import PaperLib.Combinatorics.AssociationScheme.Triple.Defs
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# Ternary Adjacency Algebra of an Association Scheme on Triples

The ternary adjacency algebra (Mesner--Bhattacharya algebra) of a finite association scheme on
triples (AST), realized on order-$3$ hypermatrices `Hypermatrix 3 Ω S`: the $\{0, 1\}$-valued
adjacency hypermatrices $A_i = \mathrm{adjHypermatrix}\, R\, S\, i$, linear independence and
all-ones partition identity, the Mesner--Bhattacharya ternary product
$(ABC)_{x,y,z} = \sum_{w \in \Omega} A_{w,y,z} B_{x,w,z} C_{x,y,w}$, the structure-constant
expansion $A_i A_j A_k = \sum_{\ell=0}^m p_{ijk}^\ell A_\ell$, closure of the complex ternary
adjacency span $\mathcal{T}(R)$ and nontrivial span $\mathcal{T}_0(R) = \mathrm{span}\{A_i
\mid i \ge 4\}$ of dimensions $m + 1$ and $m - 3$, single-generator subalgebra and nilpotency
criteria, and concrete witnesses on the trivial schemes on `Fin 3` and `Fin 4`.

All results are proved under standard Lean axioms.

## Main declarations

* `AssociationScheme.Triple.adjHypermatrix`,
  `AssociationScheme.Triple.sum_adjHypermatrix_eq_allOnesTensor`,
  `AssociationScheme.Triple.linearIndependent_adjHypermatrix`,
  `AssociationScheme.Triple.adjHypermatrix_injective`: adjacency hypermatrices $A_i$, partition
  sum $J$, linear independence, and injectivity.
* `AssociationScheme.Triple.ternaryMul`, `AssociationScheme.Triple.ternaryMul_add_left`,
  `AssociationScheme.Triple.ternaryMul_add_mid`, `AssociationScheme.Triple.ternaryMul_add_right`,
  `AssociationScheme.Triple.ternaryMul_smul_left`, `AssociationScheme.Triple.ternaryMul_smul_mid`,
  `AssociationScheme.Triple.ternaryMul_smul_right`: ternary product on `Hypermatrix 3 Ω S` and
  its multilinearity laws.
* `AssociationScheme.Triple.ternaryMul_adjHypermatrix`,
  `AssociationScheme.Triple.ternaryMul_adjHypermatrix_of_four_le`: structure-constant formula
  $A_i A_j A_k = \sum_\ell p_{ijk}^\ell A_\ell$ and nontrivial reduction for $i, j, k \ge 4$.
* `AssociationScheme.Triple.ternarySpan`, `AssociationScheme.Triple.nontrivialTernarySpan`,
  `AssociationScheme.Triple.ternaryBasis`, `AssociationScheme.Triple.finrank_ternarySpan`,
  `AssociationScheme.Triple.finrank_nontrivialTernarySpan`,
  `AssociationScheme.Triple.ternaryMul_mem_ternarySpan`,
  `AssociationScheme.Triple.ternaryMul_mem_nontrivialTernarySpan`: the ternary adjacency algebra
  $\mathcal{T}(R)$ and its closed nontrivial subalgebra $\mathcal{T}_0(R)$.
* `AssociationScheme.Triple.ternaryMul_adjHypermatrix_mem_span_iff`,
  `AssociationScheme.Triple.ternaryMul_adjHypermatrix_self_mem_span_singleton_iff`,
  `AssociationScheme.Triple.span_singleton_closed_ternaryMul_iff`,
  `AssociationScheme.Triple.ternaryMul_adjHypermatrix_self_eq_smul_iff`,
  `AssociationScheme.Triple.ternaryMul_adjHypermatrix_self_eq_zero_iff`,
  `AssociationScheme.Triple.ternaryMul_adjHypermatrix_self_eq_zero_of_mem_span_singleton`,
  `AssociationScheme.Triple.ternaryMul_adjHypermatrix_self_notMem_span_singleton_of_ne_zero`:
  single-generator subalgebra and vanishing criteria.
* `AssociationScheme.Triple.trivialSchemeRel_intersectionNumber_four`,
  `AssociationScheme.Triple.ternaryMul_trivialSchemeRel_four`,
  `AssociationScheme.Triple.ternaryMul_trivialSchemeRel_finThree_four`,
  `AssociationScheme.Triple.ternaryMul_trivialSchemeRel_finFour_four`,
  `AssociationScheme.Triple.ternaryMul_adjHypermatrix_zero_notMem_nontrivialTernarySpan`:
  concrete witnesses on `trivialSchemeRel (Fin 3)` and `trivialSchemeRel (Fin 4)` and sharpness
  of the nontrivial span closure.

## References

* Jose Maria P. Balmaceda, Dom Vito A. Briones, Joris N. Buloron, *Association Scheme on Triples
  from the Unitary Group*, arXiv:2511.01604 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace AssociationScheme.Triple

private lemma vecCons_eq_tripleAt {Ω : Type*} (x y z : Ω) :
    ![x, y, z] = tripleAt (x, y, z) := by
  ext k; fin_cases k <;> simp

private lemma eq_tripleAt {Ω : Type*} (v : Fin 3 → Ω) :
    v = tripleAt (v 0, v 1, v 2) := by
  ext k; fin_cases k <;> simp

section AdjacencyHypermatrices

/-- The $\{0, 1\}$-valued adjacency hypermatrix $A_i \in S^{\Omega^3}$ of a ternary relation
$R_i \subseteq \Omega^3$. -/
noncomputable def adjHypermatrix {Ω ι : Type*} (R : ι → Set (Ω × Ω × Ω))
    (S : Type*) [Zero S] [One S] (i : ι) : Hypermatrix 3 Ω S := by
  classical exact fun v ↦ if (v 0, v 1, v 2) ∈ R i then 1 else 0

lemma adjHypermatrix_def {Ω ι : Type*} (R : ι → Set (Ω × Ω × Ω))
    (S : Type*) [Zero S] [One S] (i : ι) :
    adjHypermatrix R S i =
      (by classical exact fun v ↦ if (v 0, v 1, v 2) ∈ R i then 1 else 0) := by
  rfl

@[simp, grind =] lemma adjHypermatrix_apply {Ω ι : Type*} (R : ι → Set (Ω × Ω × Ω))
    (S : Type*) [Zero S] [One S] (i : ι) (v : Fin 3 → Ω) :
    adjHypermatrix R S i v =
      (by classical exact if (v 0, v 1, v 2) ∈ R i then 1 else 0) := by
  rfl

lemma adjHypermatrix_tripleAt {Ω ι : Type*} (R : ι → Set (Ω × Ω × Ω))
    (S : Type*) [Zero S] [One S] (i : ι) (x y z : Ω) :
    adjHypermatrix R S i (tripleAt (x, y, z)) =
      (by classical exact if (x, y, z) ∈ R i then 1 else 0) := by
  rw [adjHypermatrix_apply, tripleAt_zero, tripleAt_one, tripleAt_two]

lemma adjHypermatrix_apply_of_mem {Ω ι : Type*} {R : ι → Set (Ω × Ω × Ω)}
    (S : Type*) [Zero S] [One S] {i : ι} {v : Fin 3 → Ω} (hv : (v 0, v 1, v 2) ∈ R i) :
    adjHypermatrix R S i v = 1 := by
  simp [hv]

lemma adjHypermatrix_apply_of_notMem {Ω ι : Type*} {R : ι → Set (Ω × Ω × Ω)}
    (S : Type*) [Zero S] [One S] {i : ι} {v : Fin 3 → Ω} (hv : (v 0, v 1, v 2) ∉ R i) :
    adjHypermatrix R S i v = 0 := by
  simp [hv]

lemma adjHypermatrix_tripleAt_of_mem {Ω ι : Type*} {R : ι → Set (Ω × Ω × Ω)}
    (S : Type*) [Zero S] [One S] {i : ι} {x y z : Ω} (h : (x, y, z) ∈ R i) :
    adjHypermatrix R S i (tripleAt (x, y, z)) = 1 :=
  adjHypermatrix_apply_of_mem S (hv := by simpa using h)

lemma adjHypermatrix_tripleAt_of_notMem {Ω ι : Type*} {R : ι → Set (Ω × Ω × Ω)}
    (S : Type*) [Zero S] [One S] {i : ι} {x y z : Ω} (h : (x, y, z) ∉ R i) :
    adjHypermatrix R S i (tripleAt (x, y, z)) = 0 :=
  adjHypermatrix_apply_of_notMem S (hv := by simpa using h)

lemma adjHypermatrix_eq_one_iff {Ω ι : Type*} {R : ι → Set (Ω × Ω × Ω)}
    {S : Type*} [Zero S] [One S] [NeZero (1 : S)] {i : ι} {v : Fin 3 → Ω} :
    adjHypermatrix R S i v = 1 ↔ (v 0, v 1, v 2) ∈ R i := by
  classical
  rw [adjHypermatrix_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (NeZero.ne (1 : S)).symm h

lemma adjHypermatrix_eq_zero_iff {Ω ι : Type*} {R : ι → Set (Ω × Ω × Ω)}
    {S : Type*} [Zero S] [One S] [NeZero (1 : S)] {i : ι} {v : Fin 3 → Ω} :
    adjHypermatrix R S i v = 0 ↔ (v 0, v 1, v 2) ∉ R i := by
  classical
  rw [adjHypermatrix_apply]
  split_ifs with h
  · exact iff_of_false (NeZero.ne (1 : S)) (not_not.mpr h)
  · exact iff_of_true rfl h

lemma adjHypermatrix_eq_zero_or_one {Ω ι : Type*} (R : ι → Set (Ω × Ω × Ω))
    (S : Type*) [Zero S] [One S] (i : ι) (v : Fin 3 → Ω) :
    adjHypermatrix R S i v = 0 ∨ adjHypermatrix R S i v = 1 := by
  classical
  rw [adjHypermatrix_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every adjacency hypermatrix of a nonempty relation is nonzero when $1 \ne 0$ in `S`. -/
lemma adjHypermatrix_ne_zero {Ω ι : Type*} {R : ι → Set (Ω × Ω × Ω)}
    (S : Type*) [Zero S] [One S] [NeZero (1 : S)] {i : ι} (hi : (R i).Nonempty) :
    adjHypermatrix R S i ≠ 0 := by
  obtain ⟨⟨x, y, z⟩, hmem⟩ := hi
  intro hzero
  have h1 : adjHypermatrix R S i (tripleAt (x, y, z)) = 1 :=
    adjHypermatrix_tripleAt_of_mem S hmem
  have h0 : adjHypermatrix R S i (tripleAt (x, y, z)) = 0 := congr_fun hzero _
  exact NeZero.ne (1 : S) (h1.symm.trans h0)

/-- If a relation family partitions $\Omega^3$, its adjacency hypermatrices sum to the order-$3$
all-ones hypermatrix `Hypermatrix.allOnesTensor 3 Ω`. -/
theorem sum_adjHypermatrix_eq_allOnesTensor {Ω ι : Type*} [Fintype ι]
    {R : ι → Set (Ω × Ω × Ω)} (S : Type*) [AddCommMonoid S] [One S]
    (hpart : ∀ x y z : Ω, ∃! i : ι, (x, y, z) ∈ R i) :
    ∑ i : ι, adjHypermatrix R S i = Hypermatrix.allOnesTensor 3 Ω := by
  ext v
  obtain ⟨i₀, hi₀, huniq⟩ := hpart (v 0) (v 1) (v 2)
  rw [Finset.sum_apply, Hypermatrix.allOnesTensor_apply, Finset.sum_eq_single i₀]
  · exact adjHypermatrix_apply_of_mem S hi₀
  · intro i _ hne
    exact adjHypermatrix_apply_of_notMem S fun hmem ↦ hne (huniq i hmem)
  · intro habs
    exact False.elim (habs (Finset.mem_univ i₀))

/-- Adjacency hypermatrices of pairwise-disjoint nonempty relations partitioning $\Omega^3$ are
linearly independent over any semiring `S`. -/
theorem linearIndependent_adjHypermatrix {Ω ι : Type*} {R : ι → Set (Ω × Ω × Ω)}
    {S : Type*} [Semiring S]
    (hne : ∀ i : ι, (R i).Nonempty)
    (hpart : ∀ x y z : Ω, ∃! i : ι, (x, y, z) ∈ R i) :
    LinearIndependent S (adjHypermatrix R S) := by
  rw [linearIndependent_iff'ₛ]
  intro s f g hsum i hi
  obtain ⟨⟨x, y, z⟩, hmem⟩ := hne i
  have huniq := hpart x y z
  have heval := congr_fun hsum (tripleAt (x, y, z))
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i,
    Finset.sum_eq_single i] at heval
  · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      adjHypermatrix_tripleAt_of_mem S hmem, mul_one, mul_one] at heval
    exact heval
  · intro j _ hji
    rw [Pi.smul_apply, smul_eq_mul,
      adjHypermatrix_tripleAt_of_notMem S fun hm ↦ hji (huniq.unique hm hmem), mul_zero]
  · intro habs; exact False.elim (habs hi)
  · intro j _ hji
    rw [Pi.smul_apply, smul_eq_mul,
      adjHypermatrix_tripleAt_of_notMem S fun hm ↦ hji (huniq.unique hm hmem), mul_zero]
  · intro habs; exact False.elim (habs hi)

/-- Distinct nonempty classes in a partition of $\Omega^3$ determine distinct adjacency
hypermatrices when `S` is a nontrivial semiring. -/
theorem adjHypermatrix_injective {Ω ι : Type*} {R : ι → Set (Ω × Ω × Ω)}
    {S : Type*} [Semiring S] [Nontrivial S]
    (hne : ∀ i : ι, (R i).Nonempty)
    (hpart : ∀ x y z : Ω, ∃! i : ι, (x, y, z) ∈ R i) :
    Function.Injective (adjHypermatrix R S) :=
  (linearIndependent_adjHypermatrix hne hpart).injective

/-- In an AST, the adjacency hypermatrices sum to the order-$3$ all-ones hypermatrix. -/
lemma IsTripleAssociationScheme.sum_adjHypermatrix_eq_allOnesTensor {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (S : Type*) [AddCommMonoid S] [One S] :
    ∑ i : Fin (m + 1), adjHypermatrix R S i = Hypermatrix.allOnesTensor 3 Ω :=
  AssociationScheme.Triple.sum_adjHypermatrix_eq_allOnesTensor S hR.existsUnique

/-- In an AST, the adjacency hypermatrices are linearly independent over any semiring `S`. -/
lemma IsTripleAssociationScheme.linearIndependent_adjHypermatrix {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (S : Type*) [Semiring S] :
    LinearIndependent S (adjHypermatrix R S) :=
  AssociationScheme.Triple.linearIndependent_adjHypermatrix hR.nonempty hR.existsUnique

end AdjacencyHypermatrices

section TernaryProduct

/-- The Mesner--Bhattacharya ternary product of three order-$3$ hypermatrices on a finite vertex
set $\Omega$, defined by $(ABC)_{x,y,z} = \sum_{w \in \Omega} A_{w,y,z} B_{x,w,z} C_{x,y,w}$. -/
def ternaryMul {Ω S : Type*} [Fintype Ω] [AddCommMonoid S] [Mul S]
    (A B C : Hypermatrix 3 Ω S) : Hypermatrix 3 Ω S :=
  fun v ↦ ∑ w : Ω, A ![w, v 1, v 2] * B ![v 0, w, v 2] * C ![v 0, v 1, w]

lemma ternaryMul_def {Ω S : Type*} [Fintype Ω] [AddCommMonoid S] [Mul S]
    (A B C : Hypermatrix 3 Ω S) :
    ternaryMul A B C =
      fun v ↦ ∑ w : Ω, A ![w, v 1, v 2] * B ![v 0, w, v 2] * C ![v 0, v 1, w] := by
  rfl

@[simp, grind =] lemma ternaryMul_apply {Ω S : Type*} [Fintype Ω] [AddCommMonoid S] [Mul S]
    (A B C : Hypermatrix 3 Ω S) (v : Fin 3 → Ω) :
    ternaryMul A B C v = ∑ w : Ω, A ![w, v 1, v 2] * B ![v 0, w, v 2] * C ![v 0, v 1, w] := by
  rfl

lemma ternaryMul_tripleAt {Ω S : Type*} [Fintype Ω] [AddCommMonoid S] [Mul S]
    (A B C : Hypermatrix 3 Ω S) (x y z : Ω) :
    ternaryMul A B C (tripleAt (x, y, z)) =
      ∑ w : Ω, A (tripleAt (w, y, z)) * B (tripleAt (x, w, z)) * C (tripleAt (x, y, w)) := by
  simp only [ternaryMul_apply, tripleAt_zero, tripleAt_one, tripleAt_two, vecCons_eq_tripleAt]

section Multilinearity
variable {Ω S : Type*} [Fintype Ω]

@[simp] lemma ternaryMul_zero_left [Semiring S] (B C : Hypermatrix 3 Ω S) :
    ternaryMul 0 B C = 0 := by
  ext v; simp

@[simp] lemma ternaryMul_zero_mid [Semiring S] (A C : Hypermatrix 3 Ω S) :
    ternaryMul A 0 C = 0 := by
  ext v; simp

@[simp] lemma ternaryMul_zero_right [Semiring S] (A B : Hypermatrix 3 Ω S) :
    ternaryMul A B 0 = 0 := by
  ext v; simp

lemma ternaryMul_add_left [Semiring S] (A₁ A₂ B C : Hypermatrix 3 Ω S) :
    ternaryMul (A₁ + A₂) B C = ternaryMul A₁ B C + ternaryMul A₂ B C := by
  ext v
  simp only [ternaryMul_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma ternaryMul_add_mid [Semiring S] (A B₁ B₂ C : Hypermatrix 3 Ω S) :
    ternaryMul A (B₁ + B₂) C = ternaryMul A B₁ C + ternaryMul A B₂ C := by
  ext v
  simp only [ternaryMul_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma ternaryMul_add_right [Semiring S] (A B C₁ C₂ : Hypermatrix 3 Ω S) :
    ternaryMul A B (C₁ + C₂) = ternaryMul A B C₁ + ternaryMul A B C₂ := by
  ext v
  simp only [ternaryMul_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ternaryMul_smul_left [CommSemiring S] (r : S) (A B C : Hypermatrix 3 Ω S) :
    ternaryMul (r • A) B C = r • ternaryMul A B C := by
  ext v
  simp only [ternaryMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma ternaryMul_smul_mid [CommSemiring S] (r : S) (A B C : Hypermatrix 3 Ω S) :
    ternaryMul A (r • B) C = r • ternaryMul A B C := by
  ext v
  simp only [ternaryMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [mul_assoc, mul_left_comm]

lemma ternaryMul_smul_right [CommSemiring S] (r : S) (A B C : Hypermatrix 3 Ω S) :
    ternaryMul A B (r • C) = r • ternaryMul A B C := by
  ext v
  simp only [ternaryMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [mul_assoc, mul_left_comm]

lemma ternaryMul_sum_left [Semiring S] {ι : Type*} (s : Finset ι)
    (f : ι → Hypermatrix 3 Ω S) (B C : Hypermatrix 3 Ω S) :
    ternaryMul (∑ i ∈ s, f i) B C = ∑ i ∈ s, ternaryMul (f i) B C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ternaryMul_add_left, ih]

lemma ternaryMul_sum_mid [Semiring S] {ι : Type*} (A : Hypermatrix 3 Ω S) (s : Finset ι)
    (g : ι → Hypermatrix 3 Ω S) (C : Hypermatrix 3 Ω S) :
    ternaryMul A (∑ j ∈ s, g j) C = ∑ j ∈ s, ternaryMul A (g j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ternaryMul_add_mid, ih]

lemma ternaryMul_sum_right [Semiring S] {ι : Type*} (A B : Hypermatrix 3 Ω S) (s : Finset ι)
    (h : ι → Hypermatrix 3 Ω S) :
    ternaryMul A B (∑ k ∈ s, h k) = ∑ k ∈ s, ternaryMul A B (h k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ternaryMul_add_right, ih]

end Multilinearity

end TernaryProduct

section StructureConstantsAndSpans

/-- Entrywise evaluation of the ternary product $A_i A_j A_k$ on any triple $(x, y, z) \in R_\ell$
equals the intersection number $p_{ijk}^\ell$. -/
theorem ternaryMul_adjHypermatrix_tripleAt_of_mem {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (S : Type*) [Semiring S] {i j k l : Fin (m + 1)} {x y z : Ω}
    (hmem : (x, y, z) ∈ R l) :
    ternaryMul (adjHypermatrix R S i) (adjHypermatrix R S j) (adjHypermatrix R S k)
        (tripleAt (x, y, z)) =
      (intersectionNumber R i j k l : S) := by
  classical
  rw [ternaryMul_tripleAt, hR.intersectionNumber_eq_card_filter i j k l hmem]
  have hterm : ∀ w : Ω,
      adjHypermatrix R S i (tripleAt (w, y, z)) *
          adjHypermatrix R S j (tripleAt (x, w, z)) *
          adjHypermatrix R S k (tripleAt (x, y, w)) =
        if (w, y, z) ∈ R i ∧ (x, w, z) ∈ R j ∧ (x, y, w) ∈ R k then 1 else 0 := by
    intro w
    by_cases hi : (w, y, z) ∈ R i <;>
      by_cases hj : (x, w, z) ∈ R j <;>
      by_cases hk : (x, y, w) ∈ R k <;>
      simp [hi, hj, hk]
  simp_rw [hterm]
  simp

/-- Mesner--Bhattacharya structure-constant identity: in any AST,
$A_i A_j A_k = \sum_{\ell=0}^m p_{ijk}^\ell A_\ell$. -/
theorem ternaryMul_adjHypermatrix {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (S : Type*) [Semiring S] (i j k : Fin (m + 1)) :
    ternaryMul (adjHypermatrix R S i) (adjHypermatrix R S j) (adjHypermatrix R S k) =
      ∑ l : Fin (m + 1), (intersectionNumber R i j k l : S) • adjHypermatrix R S l := by
  ext v
  obtain ⟨l₀, hl₀, huniq⟩ := hR.existsUnique (v 0) (v 1) (v 2)
  rw [eq_tripleAt v, ternaryMul_adjHypermatrix_tripleAt_of_mem hR S hl₀,
    Finset.sum_apply, Finset.sum_eq_single l₀]
  · rw [Pi.smul_apply, smul_eq_mul, adjHypermatrix_tripleAt_of_mem S hl₀, mul_one]
  · intro l _ hl
    rw [Pi.smul_apply, smul_eq_mul,
      adjHypermatrix_tripleAt_of_notMem S fun hm ↦ hl (huniq l hm), mul_zero]
  · intro habs
    exact False.elim (habs (Finset.mem_univ l₀))

/-- For nontrivial relations $i, j, k \ge 4$, the ternary product $A_i A_j A_k$ restricts to the
nontrivial stratum $\ell \ge 4$. -/
theorem ternaryMul_adjHypermatrix_of_four_le {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (S : Type*) [Semiring S] {i j k : Fin (m + 1)}
    (hi : 4 ≤ i.val) (hj : 4 ≤ j.val) (hk : 4 ≤ k.val) :
    ternaryMul (adjHypermatrix R S i) (adjHypermatrix R S j) (adjHypermatrix R S k) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ 4 ≤ l.val),
        (intersectionNumber R i j k l : S) • adjHypermatrix R S l := by
  rw [ternaryMul_adjHypermatrix hR S i j k, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun l : Fin (m + 1) ↦ 4 ≤ l.val)]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ ¬ 4 ≤ l.val),
      (intersectionNumber R i j k l : S) • adjHypermatrix R S l = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlt : l.val < 4 := Nat.lt_of_not_le (Finset.mem_filter.mp hl).2
    simp [hR.intersectionNumber_lt_four_of_four_le hi hj hk hlt]
  rw [hzero, add_zero]

/-- The full complex ternary adjacency span $\mathcal{T}(R) = \mathrm{span}_{\mathbb{C}}\{A_i
\mid 0 \le i \le m\}$. -/
noncomputable def ternarySpan {Ω : Type*} {m : ℕ} (R : Fin (m + 1) → Set (Ω × Ω × Ω)) :
    Submodule ℂ (Hypermatrix 3 Ω ℂ) :=
  Submodule.span ℂ (Set.range (adjHypermatrix R ℂ))

lemma ternarySpan_def {Ω : Type*} {m : ℕ} (R : Fin (m + 1) → Set (Ω × Ω × Ω)) :
    ternarySpan R = Submodule.span ℂ (Set.range (adjHypermatrix R ℂ)) := by
  rfl

@[simp, grind =] lemma mem_ternarySpan_iff {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} {A : Hypermatrix 3 Ω ℂ} :
    A ∈ ternarySpan R ↔ ∃ c : Fin (m + 1) → ℂ,
      A = ∑ i : Fin (m + 1), c i • adjHypermatrix R ℂ i := by
  rw [ternarySpan_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun _ ↦ eq_comm

/-- Every adjacency hypermatrix $A_i$ lies in `ternarySpan R`. -/
lemma adjHypermatrix_mem_ternarySpan {Ω : Type*} {m : ℕ}
    (R : Fin (m + 1) → Set (Ω × Ω × Ω)) (i : Fin (m + 1)) :
    adjHypermatrix R ℂ i ∈ ternarySpan R :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The all-ones order-$3$ hypermatrix lies in `ternarySpan R` whenever `R` partitions
$\Omega^3$. -/
lemma allOnesTensor_mem_ternarySpan {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)}
    (hpart : ∀ x y z : Ω, ∃! i : Fin (m + 1), (x, y, z) ∈ R i) :
    (Hypermatrix.allOnesTensor 3 Ω : Hypermatrix 3 Ω ℂ) ∈ ternarySpan R :=
  mem_ternarySpan_iff.mpr
    ⟨fun _ ↦ 1, by simp [sum_adjHypermatrix_eq_allOnesTensor ℂ hpart]⟩

/-- The nontrivial complex ternary adjacency span $\mathcal{T}_0(R) = \mathrm{span}_{\mathbb{C}}
\{A_i \mid i \ge 4\}$. -/
noncomputable def nontrivialTernarySpan {Ω : Type*} {m : ℕ}
    (R : Fin (m + 1) → Set (Ω × Ω × Ω)) : Submodule ℂ (Hypermatrix 3 Ω ℂ) :=
  Submodule.span ℂ (adjHypermatrix R ℂ '' {i : Fin (m + 1) | 4 ≤ i.val})

lemma nontrivialTernarySpan_def {Ω : Type*} {m : ℕ} (R : Fin (m + 1) → Set (Ω × Ω × Ω)) :
    nontrivialTernarySpan R =
      Submodule.span ℂ (adjHypermatrix R ℂ '' {i : Fin (m + 1) | 4 ≤ i.val}) := by
  rfl

private lemma mem_span_image_iff {Ω : Type*} {m : ℕ}
    (R : Fin (m + 1) → Set (Ω × Ω × Ω)) (s : Set (Fin (m + 1))) (A : Hypermatrix 3 Ω ℂ) :
    A ∈ Submodule.span ℂ (adjHypermatrix R ℂ '' s) ↔
      ∃ c : Fin (m + 1) → ℂ, (∀ i : Fin (m + 1), i ∉ s → c i = 0) ∧
        A = ∑ i : Fin (m + 1), c i • adjHypermatrix R ℂ i := by
  classical
  constructor
  · intro hA
    rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at hA
    obtain ⟨d, rfl⟩ := hA
    refine ⟨fun i ↦ if h : i ∈ s then d ⟨i, h⟩ else 0, fun i hi ↦ by simp [hi], ?_⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 1) ↦ i ∈ s)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ∉ s),
        (if h : i ∈ s then d ⟨i, h⟩ else 0) • adjHypermatrix R ℂ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun (i : s) _ ↦ i.val)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [i.property])
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [hc i hi]

@[simp, grind =] lemma mem_nontrivialTernarySpan_iff {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} {A : Hypermatrix 3 Ω ℂ} :
    A ∈ nontrivialTernarySpan R ↔
      ∃ c : Fin (m + 1) → ℂ, (∀ i : Fin (m + 1), i.val < 4 → c i = 0) ∧
        A = ∑ i : Fin (m + 1), c i • adjHypermatrix R ℂ i := by
  rw [nontrivialTernarySpan_def, mem_span_image_iff]
  simp only [Set.mem_ofPred_eq, Nat.not_le]

/-- Every nontrivial adjacency hypermatrix $A_i$ ($i \ge 4$) lies in `nontrivialTernarySpan R`. -/
lemma adjHypermatrix_mem_nontrivialTernarySpan {Ω : Type*} {m : ℕ}
    (R : Fin (m + 1) → Set (Ω × Ω × Ω)) {i : Fin (m + 1)} (hi : 4 ≤ i.val) :
    adjHypermatrix R ℂ i ∈ nontrivialTernarySpan R :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- The nontrivial ternary span is contained in the full ternary span:
$\mathcal{T}_0(R) \le \mathcal{T}(R)$. -/
theorem nontrivialTernarySpan_le_ternarySpan {Ω : Type*} {m : ℕ}
    (R : Fin (m + 1) → Set (Ω × Ω × Ω)) :
    nontrivialTernarySpan R ≤ ternarySpan R :=
  Submodule.span_mono (Set.image_subset_range _ _)

/-- The canonical $\mathbb{C}$-basis $(A_i)_{i=0}^m$ of `ternarySpan R`. -/
noncomputable def ternaryBasis {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) :
    Module.Basis (Fin (m + 1)) ℂ (ternarySpan R) :=
  Module.Basis.span (hR.linearIndependent_adjHypermatrix ℂ)

@[simp, grind =] lemma coe_ternaryBasis {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) (i : Fin (m + 1)) :
    (ternaryBasis hR i : Hypermatrix 3 Ω ℂ) = adjHypermatrix R ℂ i :=
  congrArg Subtype.val (Module.Basis.span_apply (hR.linearIndependent_adjHypermatrix ℂ) i)

/-- The full ternary adjacency span of an AST with $m + 1$ classes has complex dimension
$m + 1$. -/
theorem finrank_ternarySpan {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) :
    Module.finrank ℂ (ternarySpan R) = m + 1 := by
  rw [ternarySpan_def, finrank_span_eq_card (hR.linearIndependent_adjHypermatrix ℂ),
    Fintype.card_fin]

private def nontrivialIdxEquiv (m : ℕ) :
    Fin (m - 3) ≃ {i : Fin (m + 1) | 4 ≤ i.val} where
  toFun k := ⟨⟨k.val + 4, by omega⟩, by simp⟩
  invFun i := ⟨i.val.val - 4, by
    have h4 : 4 ≤ i.val.val := i.property
    have hlt := i.val.isLt
    omega⟩
  left_inv k := Fin.ext (by simp)
  right_inv i := Subtype.ext (Fin.ext (by have h4 : 4 ≤ i.val.val := i.property; dsimp; omega))

/-- The nontrivial ternary adjacency span of an AST with $m + 1$ classes has complex dimension
$m - 3$. -/
theorem finrank_nontrivialTernarySpan {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) :
    Module.finrank ℂ (nontrivialTernarySpan R) = m - 3 := by
  have hlin : LinearIndependent ℂ
      (fun i : {i : Fin (m + 1) | 4 ≤ i.val} ↦ adjHypermatrix R ℂ i.val) :=
    (hR.linearIndependent_adjHypermatrix ℂ).comp Subtype.val Subtype.val_injective
  have hcard := finrank_span_eq_card hlin
  rw [nontrivialTernarySpan_def, Set.image_eq_range]
  exact hcard.trans (by rw [← Fintype.card_congr (nontrivialIdxEquiv m), Fintype.card_fin])

/-- Closure of the full ternary adjacency span $\mathcal{T}(R)$ under the ternary product. -/
theorem ternaryMul_mem_ternarySpan {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    {A B C : Hypermatrix 3 Ω ℂ} (hA : A ∈ ternarySpan R) (hB : B ∈ ternarySpan R)
    (hC : C ∈ ternarySpan R) : ternaryMul A B C ∈ ternarySpan R := by
  obtain ⟨a, rfl⟩ := mem_ternarySpan_iff.mp hA
  obtain ⟨b, rfl⟩ := mem_ternarySpan_iff.mp hB
  obtain ⟨c, rfl⟩ := mem_ternarySpan_iff.mp hC
  rw [ternaryMul_sum_left]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [ternaryMul_smul_left, ternaryMul_sum_mid]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
  rw [ternaryMul_smul_mid, ternaryMul_sum_right]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_)
  rw [ternaryMul_smul_right, ternaryMul_adjHypermatrix hR]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (adjHypermatrix_mem_ternarySpan R l))

/-- For $i, j, k \ge 4$, the ternary product $A_i A_j A_k$ lies in `nontrivialTernarySpan R`. -/
lemma ternaryMul_adjHypermatrix_mem_nontrivialTernarySpan {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    {i j k : Fin (m + 1)} (hi : 4 ≤ i.val) (hj : 4 ≤ j.val) (hk : 4 ≤ k.val) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ j) (adjHypermatrix R ℂ k) ∈
      nontrivialTernarySpan R := by
  rw [ternaryMul_adjHypermatrix_of_four_le hR ℂ hi hj hk]
  exact Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _
    (adjHypermatrix_mem_nontrivialTernarySpan R (Finset.mem_filter.mp hl).2)

/-- Mesner--Bhattacharya closure theorem for the nontrivial ternary span: $\mathcal{T}_0(R)$ is
closed under the ternary product. -/
theorem ternaryMul_mem_nontrivialTernarySpan {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    {A B C : Hypermatrix 3 Ω ℂ} (hA : A ∈ nontrivialTernarySpan R)
    (hB : B ∈ nontrivialTernarySpan R) (hC : C ∈ nontrivialTernarySpan R) :
    ternaryMul A B C ∈ nontrivialTernarySpan R := by
  obtain ⟨a, ha, rfl⟩ := mem_nontrivialTernarySpan_iff.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_nontrivialTernarySpan_iff.mp hB
  obtain ⟨c, hc, rfl⟩ := mem_nontrivialTernarySpan_iff.mp hC
  rw [ternaryMul_sum_left]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : i.val < 4
  · simp [ha i hi]
  · rw [ternaryMul_smul_left, ternaryMul_sum_mid]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    by_cases hj : j.val < 4
    · simp [hb j hj]
    · rw [ternaryMul_smul_mid, ternaryMul_sum_right]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_)
      by_cases hk : k.val < 4
      · simp [hc k hk]
      · rw [ternaryMul_smul_right]
        exact Submodule.smul_mem _ _
          (ternaryMul_adjHypermatrix_mem_nontrivialTernarySpan hR
            (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hj) (Nat.le_of_not_lt hk))

end StructureConstantsAndSpans

section SingleGeneratorSubalgebras

/-- A ternary product $A_i A_j A_k$ lies in $\mathrm{span}_{\mathbb{C}}\{A_\ell \mid \ell \in s\}$
if and only if $p_{ijk}^\ell = 0$ for every $\ell \notin s$. -/
theorem ternaryMul_adjHypermatrix_mem_span_iff {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (s : Set (Fin (m + 1))) (i j k : Fin (m + 1)) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ j) (adjHypermatrix R ℂ k) ∈
        Submodule.span ℂ (adjHypermatrix R ℂ '' s) ↔
      ∀ l : Fin (m + 1), l ∉ s → intersectionNumber R i j k l = 0 := by
  rw [mem_span_image_iff]
  constructor
  · rintro ⟨c, hc, heq⟩ l hl
    rw [ternaryMul_adjHypermatrix hR ℂ i j k] at heq
    have hcoeff := (Fintype.linearIndependent_iffₛ.mp
      (hR.linearIndependent_adjHypermatrix ℂ))
      (fun r ↦ (intersectionNumber R i j k r : ℂ)) c heq l
    exact Nat.cast_eq_zero.mp (hcoeff.trans (hc l hl))
  · intro hzero
    refine ⟨fun l ↦ (intersectionNumber R i j k l : ℂ), fun l hl ↦ by simp [hzero l hl],
      ternaryMul_adjHypermatrix hR ℂ i j k⟩

/-- A ternary product $A_i A_j A_k$ lies in $\mathbb{C} A_r$ iff $p_{ijk}^\ell = 0$ for all
$\ell \ne r$. -/
theorem ternaryMul_adjHypermatrix_mem_span_singleton_iff {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (i j k r : Fin (m + 1)) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ j) (adjHypermatrix R ℂ k) ∈
        Submodule.span ℂ {adjHypermatrix R ℂ r} ↔
      ∀ l : Fin (m + 1), l ≠ r → intersectionNumber R i j k l = 0 := by
  simpa only [Set.image_singleton, Set.mem_singleton_iff] using
    ternaryMul_adjHypermatrix_mem_span_iff hR {r} i j k

/-- Single-generator containment criterion: $A_i^3 \in \mathbb{C} A_i$ if and only if
$p_{iii}^\ell = 0$ for all $\ell \ne i$. -/
theorem ternaryMul_adjHypermatrix_self_mem_span_singleton_iff {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) (i : Fin (m + 1)) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) ∈
        Submodule.span ℂ {adjHypermatrix R ℂ i} ↔
      ∀ l : Fin (m + 1), l ≠ i → intersectionNumber R i i i l = 0 :=
  ternaryMul_adjHypermatrix_mem_span_singleton_iff hR i i i i

/-- The complex line $\mathbb{C} A_i$ is closed under the ternary product if and only if
$p_{iii}^\ell = 0$ for all $\ell \ne i$. -/
theorem span_singleton_closed_ternaryMul_iff {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) (i : Fin (m + 1)) :
    (∀ A ∈ Submodule.span ℂ {adjHypermatrix R ℂ i},
      ∀ B ∈ Submodule.span ℂ {adjHypermatrix R ℂ i},
      ∀ C ∈ Submodule.span ℂ {adjHypermatrix R ℂ i},
      ternaryMul A B C ∈ Submodule.span ℂ {adjHypermatrix R ℂ i}) ↔
      ∀ l : Fin (m + 1), l ≠ i → intersectionNumber R i i i l = 0 := by
  rw [← ternaryMul_adjHypermatrix_self_mem_span_singleton_iff hR i]
  constructor
  · intro hclosed
    have hi : adjHypermatrix R ℂ i ∈ Submodule.span ℂ {adjHypermatrix R ℂ i} :=
      Submodule.subset_span rfl
    exact hclosed _ hi _ hi _ hi
  · intro hmem A hA B hB C hC
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hA
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hB
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hC
    rw [ternaryMul_smul_left, ternaryMul_smul_mid, ternaryMul_smul_right]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem))

/-- The self ternary product satisfies $A_i A_i A_i = p_{iii}^i A_i$ if and only if
$p_{iii}^\ell = 0$ for all $\ell \ne i$. -/
theorem ternaryMul_adjHypermatrix_self_eq_smul_iff {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) (i : Fin (m + 1)) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) =
        (intersectionNumber R i i i i : ℂ) • adjHypermatrix R ℂ i ↔
      ∀ l : Fin (m + 1), l ≠ i → intersectionNumber R i i i l = 0 := by
  constructor
  · intro heq
    exact (ternaryMul_adjHypermatrix_self_mem_span_singleton_iff hR i).mp
      (heq ▸ Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  · intro hzero
    rw [ternaryMul_adjHypermatrix hR ℂ i i i, Finset.sum_eq_single i]
    · intro l _ hl
      simp [hzero l hl]
    · intro habs
      exact False.elim (habs (Finset.mem_univ i))

/-- The self ternary product $A_i A_i A_i$ vanishes over $\mathbb{C}$ iff $p_{iii}^\ell = 0$
for every $\ell \in \{0, \dots, m\}$. -/
theorem ternaryMul_adjHypermatrix_self_eq_zero_iff {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) (i : Fin (m + 1)) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) = 0 ↔
      ∀ l : Fin (m + 1), intersectionNumber R i i i l = 0 := by
  constructor
  · intro hzero l
    rw [ternaryMul_adjHypermatrix hR ℂ i i i] at hzero
    have hcoeff := (Fintype.linearIndependent_iff.mp
      (hR.linearIndependent_adjHypermatrix ℂ))
      (fun r ↦ (intersectionNumber R i i i r : ℂ)) hzero l
    exact Nat.cast_eq_zero.mp hcoeff
  · intro hzero
    rw [ternaryMul_adjHypermatrix hR ℂ i i i]
    exact Finset.sum_eq_zero fun l _ ↦ by simp [hzero l]

/-- If $A_i A_i A_i \in \mathbb{C} A_i$ and $p_{iii}^i = 0$, then $A_i A_i A_i = 0$. -/
theorem ternaryMul_adjHypermatrix_self_eq_zero_of_mem_span_singleton {Ω : Type*} [Fintype Ω]
    {m : ℕ} {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    {i : Fin (m + 1)}
    (hmem : ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) ∈
      Submodule.span ℂ {adjHypermatrix R ℂ i})
    (hzero : intersectionNumber R i i i i = 0) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) = 0 := by
  have hoff := (ternaryMul_adjHypermatrix_self_mem_span_singleton_iff hR i).mp hmem
  rw [(ternaryMul_adjHypermatrix_self_eq_smul_iff hR i).mpr hoff, hzero, Nat.cast_zero, zero_smul]

/-- Non-subalgebra criterion: if $p_{iii}^i = 0$ yet $A_i A_i A_i \ne 0$, then
$A_i A_i A_i \notin \mathbb{C} A_i$ (so $\mathbb{C} A_i$ is not a ternary subalgebra). -/
theorem ternaryMul_adjHypermatrix_self_notMem_span_singleton_of_ne_zero {Ω : Type*} [Fintype Ω]
    {m : ℕ} {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    {i : Fin (m + 1)} (hzero : intersectionNumber R i i i i = 0)
    (hne : ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) ≠ 0) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) ∉
      Submodule.span ℂ {adjHypermatrix R ℂ i} :=
  fun hmem ↦ hne (ternaryMul_adjHypermatrix_self_eq_zero_of_mem_span_singleton hR hmem hzero)

/-- In a $5$-relation AST ($m = 4$), the unique nontrivial adjacency hypermatrix $A_4$ always
generates a $1$-dimensional ternary subalgebra $\mathbb{C} A_4$. -/
theorem ternaryMul_adjHypermatrix_self_mem_span_singleton_of_m_eq_four {Ω : Type*} [Fintype Ω]
    {R : Fin 5 → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    {i : Fin 5} (hi : 4 ≤ i.val) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) ∈
      Submodule.span ℂ {adjHypermatrix R ℂ i} := by
  refine (ternaryMul_adjHypermatrix_self_mem_span_singleton_iff hR i).mpr fun l hl ↦ ?_
  have hl4 : l.val < 4 := by
    have : i.val = 4 := by omega
    have : l.val ≠ i.val := fun h ↦ hl (Fin.ext h)
    omega
  exact hR.intersectionNumber_lt_four_of_four_le hi hi hi hl4

/-- In a $5$-relation AST ($m = 4$), if $p_{444}^4 = 0$ then $A_4 A_4 A_4 = 0$. -/
theorem ternaryMul_adjHypermatrix_self_eq_zero_of_m_eq_four {Ω : Type*} [Fintype Ω]
    {R : Fin 5 → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    {i : Fin 5} (hi : 4 ≤ i.val) (hzero : intersectionNumber R i i i i = 0) :
    ternaryMul (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) (adjHypermatrix R ℂ i) = 0 :=
  ternaryMul_adjHypermatrix_self_eq_zero_of_mem_span_singleton hR
    (ternaryMul_adjHypermatrix_self_mem_span_singleton_of_m_eq_four hR hi) hzero

end SingleGeneratorSubalgebras

section Witnesses

/-- In the $5$-relation trivial AST on a finite vertex set $\Omega$ with $|\Omega| \ge 3$,
the self-intersection number of the nontrivial class satisfies $p_{444}^4 = |\Omega| - 3$. -/
lemma trivialSchemeRel_intersectionNumber_four {Ω : Type*} [Fintype Ω]
    (hΩ : 3 ≤ Fintype.card Ω) :
    intersectionNumber (trivialSchemeRel Ω) 4 4 4 4 = Fintype.card Ω - 3 := by
  classical
  have hR := isTripleAssociationScheme_trivialSchemeRel (Ω := Ω) (by simpa using hΩ)
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := hR.exists_triple_ne
  have hmem : (x, y, z) ∈ trivialSchemeRel Ω 4 := by
    rw [trivialSchemeRel_four]; exact ⟨hxy, hyz, hxz⟩
  rw [hR.intersectionNumber_eq_card_filter 4 4 4 4 hmem]
  have hfilt : Finset.univ.filter (fun w : Ω ↦
      (w, y, z) ∈ trivialSchemeRel Ω 4 ∧
      (x, w, z) ∈ trivialSchemeRel Ω 4 ∧
      (x, y, w) ∈ trivialSchemeRel Ω 4) = ({x, y, z} : Finset Ω)ᶜ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton, trivialSchemeRel_four, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hwy, _, hwz⟩, ⟨hxw, _, _⟩, _⟩ (rfl | rfl | rfl)
      · exact hxw rfl
      · exact hwy rfl
      · exact hwz rfl
    · intro hnot
      push Not at hnot
      rcases hnot with ⟨hwx, hwy, hwz⟩
      exact ⟨⟨hwy, hyz, hwz⟩, ⟨Ne.symm hwx, hwz, hxz⟩, ⟨hxy, Ne.symm hwy, Ne.symm hwx⟩⟩
  have hcard : ({x, y, z} : Finset Ω).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
  rw [hfilt, Finset.card_compl, hcard]

/-- In `trivialSchemeRel Ω` ($|\Omega| \ge 3$), $A_4 A_4 A_4 = (|\Omega| - 3) A_4$. -/
theorem ternaryMul_trivialSchemeRel_four {Ω : Type*} [Fintype Ω]
    (hΩ : 3 ≤ Fintype.card Ω) (S : Type*) [Semiring S] :
    ternaryMul (adjHypermatrix (trivialSchemeRel Ω) S 4)
        (adjHypermatrix (trivialSchemeRel Ω) S 4)
        (adjHypermatrix (trivialSchemeRel Ω) S 4) =
      ((Fintype.card Ω - 3 : ℕ) : S) • adjHypermatrix (trivialSchemeRel Ω) S 4 := by
  have hR := isTripleAssociationScheme_trivialSchemeRel (Ω := Ω) (by simpa using hΩ)
  rw [ternaryMul_adjHypermatrix hR S 4 4 4, Finset.sum_eq_single 4]
  · rw [trivialSchemeRel_intersectionNumber_four hΩ]
  · intro l _ hl
    have hl4 : l.val < 4 := by fin_cases l <;> simp_all
    have h4 : 4 ≤ (4 : Fin 5).val := by decide
    simp [hR.intersectionNumber_lt_four_of_four_le h4 h4 h4 hl4]
  · intro habs
    exact False.elim (habs (Finset.mem_univ 4))

/-- Concrete witness on `Fin 3`: in `trivialSchemeRel (Fin 3)`, $A_4 A_4 A_4 = 0$. -/
theorem ternaryMul_trivialSchemeRel_finThree_four :
    ternaryMul (adjHypermatrix (trivialSchemeRel (Fin 3)) ℂ 4)
      (adjHypermatrix (trivialSchemeRel (Fin 3)) ℂ 4)
      (adjHypermatrix (trivialSchemeRel (Fin 3)) ℂ 4) = 0 := by
  rw [ternaryMul_trivialSchemeRel_four (Ω := Fin 3) (by simp) ℂ]
  simp

/-- Concrete witness on `Fin 3`: `ternarySpan (trivialSchemeRel (Fin 3))` has complex dimension
$5$. -/
theorem finrank_ternarySpan_trivialSchemeRel_finThree :
    Module.finrank ℂ (ternarySpan (trivialSchemeRel (Fin 3))) = 5 :=
  finrank_ternarySpan isTripleAssociationScheme_trivialSchemeRel_finThree

/-- Concrete witness on `Fin 3`: `nontrivialTernarySpan (trivialSchemeRel (Fin 3))` has complex
dimension $1$. -/
theorem finrank_nontrivialTernarySpan_trivialSchemeRel_finThree :
    Module.finrank ℂ (nontrivialTernarySpan (trivialSchemeRel (Fin 3))) = 1 :=
  finrank_nontrivialTernarySpan isTripleAssociationScheme_trivialSchemeRel_finThree

/-- Concrete witness on `Fin 4`: in `trivialSchemeRel (Fin 4)`, $A_4 A_4 A_4 = A_4$. -/
theorem ternaryMul_trivialSchemeRel_finFour_four :
    ternaryMul (adjHypermatrix (trivialSchemeRel (Fin 4)) ℂ 4)
        (adjHypermatrix (trivialSchemeRel (Fin 4)) ℂ 4)
        (adjHypermatrix (trivialSchemeRel (Fin 4)) ℂ 4) =
      adjHypermatrix (trivialSchemeRel (Fin 4)) ℂ 4 := by
  rw [ternaryMul_trivialSchemeRel_four (Ω := Fin 4) (by simp) ℂ]
  simp

/-- Concrete witness on `Fin 4`: $A_4 \ne 0$, so $A_4 A_4 A_4 = A_4$ is nonzero. -/
theorem adjHypermatrix_trivialSchemeRel_finFour_four_ne_zero :
    adjHypermatrix (trivialSchemeRel (Fin 4)) ℂ 4 ≠ 0 :=
  adjHypermatrix_ne_zero ℂ
    ((isTripleAssociationScheme_trivialSchemeRel (Ω := Fin 4) (by simp)).nonempty 4)

/-- Concrete witness on `Fin 4`: `ternarySpan (trivialSchemeRel (Fin 4))` has complex dimension
$5$. -/
theorem finrank_ternarySpan_trivialSchemeRel_finFour :
    Module.finrank ℂ (ternarySpan (trivialSchemeRel (Fin 4))) = 5 :=
  finrank_ternarySpan (isTripleAssociationScheme_trivialSchemeRel (Ω := Fin 4) (by simp))

/-- Concrete witness on `Fin 4`: `nontrivialTernarySpan (trivialSchemeRel (Fin 4))` has complex
dimension $1$. -/
theorem finrank_nontrivialTernarySpan_trivialSchemeRel_finFour :
    Module.finrank ℂ (nontrivialTernarySpan (trivialSchemeRel (Fin 4))) = 1 :=
  finrank_nontrivialTernarySpan
    (isTripleAssociationScheme_trivialSchemeRel (Ω := Fin 4) (by simp))

/-- In any AST, the diagonal adjacency hypermatrix satisfies $A_0 A_0 A_0 = A_0$. -/
theorem ternaryMul_adjHypermatrix_zero {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (S : Type*) [Semiring S] :
    ternaryMul (adjHypermatrix R S 0) (adjHypermatrix R S 0) (adjHypermatrix R S 0) =
      adjHypermatrix R S 0 := by
  classical
  rw [ternaryMul_adjHypermatrix hR S 0 0 0, Finset.sum_eq_single 0]
  · simp [hR.intersectionNumber_zero_zero_zero_zero]
  · intro l _ hl
    obtain ⟨⟨x, y, z⟩, hmem⟩ := hR.nonempty l
    rw [hR.intersectionNumber_eq_card_filter 0 0 0 l hmem]
    have hemp : Finset.univ.filter (fun w : Ω ↦
        (w, y, z) ∈ R 0 ∧ (x, w, z) ∈ R 0 ∧ (x, y, w) ∈ R 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ ⟨hw0, hxw0, _⟩
      rw [hR.mem_zero_iff] at hw0 hxw0
      exact hl (hR.eq_of_mem_of_mem hmem
        ((hR.mem_zero_iff x y z).mpr ⟨hxw0.1.trans hw0.1, hw0.2⟩))
    simp [hemp]
  · intro habs
    exact False.elim (habs (Finset.mem_univ 0))

/-- No degenerate adjacency hypermatrix $A_i$ ($i < 4$) lies in `nontrivialTernarySpan R`. -/
lemma adjHypermatrix_notMem_nontrivialTernarySpan_of_lt_four {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    {i : Fin (m + 1)} (hi : i.val < 4) :
    adjHypermatrix R ℂ i ∉ nontrivialTernarySpan R := by
  intro hmem
  obtain ⟨c, hc, heq⟩ := mem_nontrivialTernarySpan_iff.mp hmem
  have heq' : (∑ j : Fin (m + 1), (if j = i then (1 : ℂ) else 0) • adjHypermatrix R ℂ j) =
      ∑ j : Fin (m + 1), c j • adjHypermatrix R ℂ j := by
    simpa using heq
  have hcoeff := (Fintype.linearIndependent_iffₛ.mp
    (hR.linearIndependent_adjHypermatrix ℂ)) _ c heq' i
  simp only [↓reduceIte, hc i hi] at hcoeff
  exact one_ne_zero hcoeff

/-- Sharpness witness for nontrivial span closure: $A_0 A_0 A_0 \notin \mathcal{T}_0(R)$
(even on `trivialSchemeRel (Fin 3)`). -/
theorem ternaryMul_adjHypermatrix_zero_notMem_nontrivialTernarySpan :
    ternaryMul (adjHypermatrix (trivialSchemeRel (Fin 3)) ℂ 0)
        (adjHypermatrix (trivialSchemeRel (Fin 3)) ℂ 0)
        (adjHypermatrix (trivialSchemeRel (Fin 3)) ℂ 0) ∉
      nontrivialTernarySpan (trivialSchemeRel (Fin 3)) := by
  have hR := isTripleAssociationScheme_trivialSchemeRel_finThree
  rw [ternaryMul_adjHypermatrix_zero hR ℂ]
  exact adjHypermatrix_notMem_nontrivialTernarySpan_of_lt_four hR (by decide)

end Witnesses

end AssociationScheme.Triple
