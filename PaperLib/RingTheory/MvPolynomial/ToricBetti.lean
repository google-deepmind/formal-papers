module

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Data.Set.Card
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.FinCases

/-!
# Fiber Simplicial Complexes, Minimal Binomial Generating Sets, and Indispensable Monomials

Given a family `a : ι → M` in an additive commutative monoid `M` and a field `k`, the *fiber* of
`m : M` is `ToricIdeal.fiber a m = {u : ι →₀ ℕ | Finsupp.linearCombination ℕ a u = m}`, and its
*fiber simplicial precomplex* `ToricIdeal.fiberComplex a m` (Eliahou, 1983) has faces consisting of
all nonempty finite subsets `F` of `fiber a m` sharing a coordinate `i : ι` with `1 ≤ u.1 i` for
every `u ∈ F`. When `m ≠ 0`, every vertex lies in at least one coordinate and `fiberComplex a m`
upgrades to an abstract simplicial complex `ToricIdeal.fiberAbstractComplex a hm`.

Under cancellativity (`[IsCancelAdd M]`) and a positive grading `δ : M →+ ℕ` satisfying
`∀ i, 0 < δ (a i)`, this module proves:

1. **Fiber finiteness and minimal binomial generating sets**: every fiber `fiber a m` is finite
   when `ι` is finite, `fiber a 0 = {0}`, every binomial in `TauCeti.toricIdeal k a` has equal
   coefficients and equal `M`-degree on its two terms, and when `ι` is finite a finite minimal
   binomial generating set exists (and every minimal binomial generating set is finite).
2. **Eliahou's theorem** (`ToricIdeal.mem_bettiDegrees_of_isMinimalBinomialGenSet_iff`): for any
   minimal binomial generating set `Λ` of `TauCeti.toricIdeal k a` and any `m : M`, `m` appears as
   the `M`-degree of an element of `Λ` if and only if `ToricIdeal.IsBettiDegree a m`, i.e., `m ≠ 0`,
   `(fiber a m).Nonempty`, and `(fiberComplex a m).oneSkeleton` is not connected. Consequently the
   set of Betti degrees is independent of both `Λ` and the field `k`.
3. **Charalambous–Katsabekis–Thoma theorem** (`ToricIdeal.isIndispensableMonomial_iff`): an
   exponent `u : ι →₀ ℕ` lies in the support of some binomial in every minimal binomial generating
   set of `TauCeti.toricIdeal k a` if and only if its fiber `fiber a m` (`m = A u`) has cardinality
   at least `2` and `u` has support disjoint from every other exponent `v ∈ fiber a m`—equivalently,
   `IsBettiDegree a m` holds and `{u}` is an isolated singleton connected component of
   `(fiberComplex a m).oneSkeleton`.
4. **Concrete witness**: on the cusp configuration `a = ![2, 3] : Fin 2 → ℕ` over `ℚ`, the
   exponents `Finsupp.single 0 3` and `Finsupp.single 1 2` (corresponding to `X 0 ^ 3` and
   `X 1 ^ 2`) are indispensable, and `6` is the unique Betti degree.

## Main declarations

- `ToricIdeal.fiber`, `ToricIdeal.finite_fiber`, `ToricIdeal.fiber_zero`,
  `ToricIdeal.exists_nat_grading_of_isAffineAddMonoid`: fibers of the exponent evaluation map and
  positive-grading finiteness.
- `ToricIdeal.fiberComplex`, `ToricIdeal.fiberAbstractComplex`,
  `ToricIdeal.fiberComplex_oneSkeleton_adj_iff`: Eliahou's fiber simplicial complex and its
  `1`-skeleton.
- `ToricIdeal.IsBinomial`, `ToricIdeal.eq_of_isBinomial_mem_toricIdeal`,
  `ToricIdeal.IsHomogeneousBinomial`, `ToricIdeal.binomialDeg`: binomials and `M`-degrees.
- `ToricIdeal.IsMinimalBinomialGenSet`, `ToricIdeal.exists_isMinimalBinomialGenSet`: minimal
  binomial generating sets of `TauCeti.toricIdeal k a`.
- `ToricIdeal.IsBettiDegree`, `ToricIdeal.mem_bettiDegrees_of_isMinimalBinomialGenSet_iff`,
  `ToricIdeal.bettiDegrees_eq_setOf_isBettiDegree`,
  `ToricIdeal.bettiDegrees_eq_of_isMinimalBinomialGenSet`: Eliahou's characterization and
  invariance of Betti degrees.
- `ToricIdeal.IsIndispensableMonomial`, `ToricIdeal.isIndispensableMonomial_iff`,
  `ToricIdeal.isIndispensableMonomial_iff_isolated_component`: Charalambous–Katsabekis–Thoma
  characterization of indispensable monomials.
- `ToricIdeal.cusp_isMinimalBinomialGenSet`, `ToricIdeal.cusp_isIndispensableMonomial_fst`,
  `ToricIdeal.cusp_isIndispensableMonomial_snd`, `ToricIdeal.cusp_isBettiDegree_iff`: concrete
  cusp witnesses in `MvPolynomial (Fin 2) ℚ`.

## References

* I. García-Marco, R. Tapia-Ramos, A. Vigneron-Tenorio, *A note on strong affine semigroups*,
  arXiv:2606.28420 (2026) (source licensed under CC BY 4.0).
-/

public section

open AddMonoidAlgebra MvPolynomial

namespace ToricIdeal

/-! ### 1. Fibers and positive-grading finiteness -/

section Fiber

variable {ι M : Type*} [AddCommMonoid M]

/-- The fiber `ToricIdeal.fiber a m` of an element `m : M` under the exponent evaluation map
`u ↦ Finsupp.linearCombination ℕ a u`. -/
@[expose]
def fiber (a : ι → M) (m : M) : Set (ι →₀ ℕ) :=
  {u | Finsupp.linearCombination ℕ a u = m}

/-- Definitional unfolding of `ToricIdeal.fiber`. -/
lemma fiber_def (a : ι → M) (m : M) :
    fiber a m = {u | Finsupp.linearCombination ℕ a u = m} :=
  rfl

/-- Membership characterization for `ToricIdeal.fiber`. -/
@[simp, grind =]
lemma mem_fiber_iff {a : ι → M} {m : M} {u : ι →₀ ℕ} :
    u ∈ fiber a m ↔ Finsupp.linearCombination ℕ a u = m :=
  Iff.rfl

/-- Every exponent `u` belongs to the fiber of its own `M`-degree. -/
lemma mem_fiber_self (a : ι → M) (u : ι →₀ ℕ) :
    u ∈ fiber a (Finsupp.linearCombination ℕ a u) :=
  rfl

/-- Adding exponents adds their fiber degrees. -/
theorem fiber_add_mem {a : ι → M} {m₁ m₂ : M} {u v : ι →₀ ℕ}
    (hu : u ∈ fiber a m₁) (hv : v ∈ fiber a m₂) :
    u + v ∈ fiber a (m₁ + m₂) := by
  rw [mem_fiber_iff, map_add, mem_fiber_iff.mp hu, mem_fiber_iff.mp hv]

/-- The zero exponent belongs to the zero fiber `fiber a 0`. -/
theorem zero_mem_fiber_zero (a : ι → M) : (0 : ι →₀ ℕ) ∈ fiber a 0 :=
  map_zero (Finsupp.linearCombination ℕ a)

/-- Any pointed affine additive monoid `N` and family `b : ι → N` of nonzero elements admit a
strictly positive `ℕ`-grading `δ : N →+ ℕ` on `b`. -/
theorem exists_nat_grading_of_isAffineAddMonoid {N : Type*} [AddCommMonoid N]
    [IsAffineAddMonoid N] [Subsingleton (AddUnits N)] {b : ι → N} (hb : ∀ i, b i ≠ 0) :
    ∃ δ : N →+ ℕ, ∀ i, 0 < δ (b i) := by
  obtain ⟨δ, hδ⟩ :=
    (AffineAddMonoid.subsingleton_addUnits_iff_exists_nat_grading N).mp inferInstance
  refine ⟨δ, fun i ↦ Nat.pos_of_ne_zero fun hi ↦ hb i (hδ (b i) hi)⟩

private lemma degree_le_nat_grading_linearCombination {a : ι → M} (δ : M →+ ℕ)
    (hδ : ∀ i, 0 < δ (a i)) (u : ι →₀ ℕ) :
    u.degree ≤ δ (Finsupp.linearCombination ℕ a u) := by
  rw [Finsupp.degree_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_nsmul, smul_eq_mul]
  exact Nat.le_mul_of_pos_right (u i) (hδ i)

/-- Under a positive grading `δ : M →+ ℕ` on `a`, `Finsupp.linearCombination ℕ a u = 0` holds if
and only if `u = 0`. -/
theorem linearCombination_eq_zero_iff_of_pos_grading {a : ι → M} (δ : M →+ ℕ)
    (hδ : ∀ i, 0 < δ (a i)) {u : ι →₀ ℕ} :
    Finsupp.linearCombination ℕ a u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
  have hdeg : u.degree ≤ 0 := by
    simpa [hu] using degree_le_nat_grading_linearCombination δ hδ u
  exact (Finsupp.degree_eq_zero_iff u).mp (Nat.eq_zero_of_le_zero hdeg)

/-- Under a positive grading `δ : M →+ ℕ` on `a`, the zero fiber `fiber a 0` is `{0}`. -/
theorem fiber_zero {a : ι → M} (δ : M →+ ℕ) (hδ : ∀ i, 0 < δ (a i)) :
    fiber a 0 = {0} := by
  ext u
  rw [mem_fiber_iff, Set.mem_singleton_iff]
  exact linearCombination_eq_zero_iff_of_pos_grading δ hδ

/-- Under a positive grading `δ : M →+ ℕ` on `a`, every exponent in `fiber a m` has total degree
at most `δ m`. -/
theorem degree_le_of_mem_fiber {a : ι → M} (δ : M →+ ℕ) (hδ : ∀ i, 0 < δ (a i)) {m : M}
    {u : ι →₀ ℕ} (hu : u ∈ fiber a m) : u.degree ≤ δ m := by
  simpa [mem_fiber_iff.mp hu] using degree_le_nat_grading_linearCombination δ hδ u

/-- When `ι` is finite and `a` admits a positive grading `δ : M →+ ℕ`, every fiber `fiber a m`
is finite. -/
theorem finite_fiber [Finite ι] {a : ι → M} (δ : M →+ ℕ) (hδ : ∀ i, 0 < δ (a i)) (m : M) :
    (fiber a m).Finite :=
  (Finsupp.finite_of_degree_le (δ m)).subset fun _ hu ↦ degree_le_of_mem_fiber δ hδ hu

end Fiber

/-! ### 2. Fiber simplicial complexes and their one-skeleta -/

section FiberComplex

variable {ι M : Type*} [AddCommMonoid M]

/-- The fiber simplicial precomplex `ToricIdeal.fiberComplex a m` on `fiber a m`: a nonempty
finite subset `F` of `fiber a m` is a face iff all vertices in `F` share a common positive
coordinate `i : ι`. -/
def fiberComplex (a : ι → M) (m : M) : PreAbstractSimplicialComplex (fiber a m) where
  faces := {F : Finset (fiber a m) | F.Nonempty ∧ ∃ i : ι, ∀ u ∈ F, 1 ≤ u.val i}
  isRelLowerSet_faces := fun {_} ⟨hFne, i, hi⟩ ↦
    ⟨hFne, fun _ hGF hGne ↦ ⟨hGne, i, fun u hu ↦ hi u (hGF hu)⟩⟩

/-- Definitional unfolding of `ToricIdeal.fiberComplex`. -/
lemma fiberComplex_def (a : ι → M) (m : M) :
    fiberComplex a m =
      { faces := {F : Finset (fiber a m) | F.Nonempty ∧ ∃ i : ι, ∀ u ∈ F, 1 ≤ u.val i}
        isRelLowerSet_faces := fun {_} ⟨hFne, i, hi⟩ ↦
          ⟨hFne, fun _ hGF hGne ↦ ⟨hGne, i, fun u hu ↦ hi u (hGF hu)⟩⟩ } := by
  rw [fiberComplex]

/-- Membership characterization for faces of `ToricIdeal.fiberComplex`. -/
@[simp, grind =]
lemma mem_fiberComplex_iff {a : ι → M} {m : M} {F : Finset (fiber a m)} :
    F ∈ fiberComplex a m ↔ F.Nonempty ∧ ∃ i : ι, ∀ u ∈ F, 1 ≤ u.val i := by
  rw [fiberComplex_def]
  rfl

/-- For any `m ≠ 0`, every vertex in `fiber a m` is a nonzero exponent, so `fiberComplex a m`
contains all singletons and defines an `AbstractSimplicialComplex` on `fiber a m`. -/
def fiberAbstractComplex (a : ι → M) {m : M} (hm : m ≠ 0) :
    AbstractSimplicialComplex (fiber a m) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (fiber a m) (fiberComplex a m)
    fun v ↦ by
      refine mem_fiberComplex_iff.mpr ⟨Finset.singleton_nonempty v, ?_⟩
      have hv0 : v.val ≠ 0 := fun h0 ↦
        hm (by simpa [h0] using (mem_fiber_iff.mp v.property).symm)
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hv0
      exact ⟨i, fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact Nat.pos_of_ne_zero hi⟩

/-- Definitional unfolding of `ToricIdeal.fiberAbstractComplex`. -/
lemma fiberAbstractComplex_def (a : ι → M) {m : M} (hm : m ≠ 0) :
    fiberAbstractComplex a hm =
      PreAbstractSimplicialComplex.toAbstractSimplicialComplex (fiber a m) (fiberComplex a m)
        fun v ↦ by
          refine mem_fiberComplex_iff.mpr ⟨Finset.singleton_nonempty v, ?_⟩
          have hv0 : v.val ≠ 0 := fun h0 ↦
            hm (by simpa [h0] using (mem_fiber_iff.mp v.property).symm)
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hv0
          exact ⟨i, fun u hu ↦ by
            rw [Finset.mem_singleton.mp hu]; exact Nat.pos_of_ne_zero hi⟩ := by
  rw [fiberAbstractComplex]

/-- Membership characterization for faces of `ToricIdeal.fiberAbstractComplex`. -/
@[simp, grind =]
lemma mem_fiberAbstractComplex_iff {a : ι → M} {m : M} (hm : m ≠ 0)
    {F : Finset (fiber a m)} :
    F ∈ fiberAbstractComplex a hm ↔ F.Nonempty ∧ ∃ i : ι, ∀ u ∈ F, 1 ≤ u.val i := by
  rw [fiberAbstractComplex_def]
  exact mem_fiberComplex_iff

/-- The `1`-skeleton of `fiberAbstractComplex a hm` equals the `1`-skeleton of
`fiberComplex a m`. -/
@[simp]
theorem oneSkeleton_fiberAbstractComplex (a : ι → M) {m : M} (hm : m ≠ 0) :
    (fiberAbstractComplex a hm).oneSkeleton = (fiberComplex a m).oneSkeleton := by
  rw [AbstractSimplicialComplex.oneSkeleton_def, fiberAbstractComplex_def]
  rfl

/-- Two vertices `u, v : fiber a m` are adjacent in `(fiberComplex a m).oneSkeleton` if and only
if `u.1 ≠ v.1` and their supports are not disjoint. -/
theorem fiberComplex_oneSkeleton_adj_iff {a : ι → M} {m : M} {u v : fiber a m} :
    (fiberComplex a m).oneSkeleton.Adj u v ↔
      u.val ≠ v.val ∧ ¬ Disjoint u.val.support v.val.support := by
  classical
  rw [PreAbstractSimplicialComplex.oneSkeleton_adj, mem_fiberComplex_iff]
  refine ⟨fun ⟨hne, _, i, hi⟩ ↦ ⟨Subtype.coe_ne_coe.mpr hne, ?_⟩, fun ⟨hne, hnd⟩ ↦ ?_⟩
  · refine Finset.not_disjoint_iff.mpr ⟨i, ?_, ?_⟩
    · exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (hi u (Finset.mem_insert_self u {v})))
    · exact Finsupp.mem_support_iff.mpr
        (Nat.ne_of_gt (hi v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))))
  · refine ⟨Subtype.coe_ne_coe.mp hne, Finset.insert_nonempty u {v}, ?_⟩
    obtain ⟨i, hiu, hiv⟩ := Finset.not_disjoint_iff.mp hnd
    refine ⟨i, fun w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hiu)
    · rw [Finset.mem_singleton.mp hw]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hiv)

/-- Two vertices `u, v : fiber a m` are adjacent in `(fiberComplex a m).oneSkeleton` if and only
if `u.1 ≠ v.1` and they share a positive coordinate `i : ι`. -/
theorem fiberComplex_oneSkeleton_adj_iff_exists {a : ι → M} {m : M} {u v : fiber a m} :
    (fiberComplex a m).oneSkeleton.Adj u v ↔
      u.val ≠ v.val ∧ ∃ i : ι, 1 ≤ u.val i ∧ 1 ≤ v.val i := by
  rw [fiberComplex_oneSkeleton_adj_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Finset.not_disjoint_iff]
  simp only [Finsupp.mem_support_iff, Nat.one_le_iff_ne_zero]

end FiberComplex

/-! ### 3. Binomials, homogeneous binomials, and minimal binomial generating sets -/

section Binomials

variable {k ι M : Type*} [CommRing k] [AddCommMonoid M]

/-- A polynomial `f : MvPolynomial ι k` is a *binomial* (specifically a nonzero pure difference of
two distinct monomials) if `f = monomial u c₁ - monomial v c₂` with `c₁ ≠ 0`, `c₂ ≠ 0`, and
`u ≠ v`. -/
def IsBinomial (f : MvPolynomial ι k) : Prop :=
  ∃ (u v : ι →₀ ℕ) (c₁ c₂ : k), c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ u ≠ v ∧ f = monomial u c₁ - monomial v c₂

/-- Definitional unfolding of `ToricIdeal.IsBinomial`. -/
lemma isBinomial_def (f : MvPolynomial ι k) :
    IsBinomial f =
      (∃ (u v : ι →₀ ℕ) (c₁ c₂ : k),
        c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ u ≠ v ∧ f = monomial u c₁ - monomial v c₂) := by
  rw [IsBinomial]

/-- Equivalence characterization for `ToricIdeal.IsBinomial`. -/
lemma isBinomial_iff {f : MvPolynomial ι k} :
    IsBinomial f ↔
      ∃ (u v : ι →₀ ℕ) (c₁ c₂ : k),
        c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ u ≠ v ∧ f = monomial u c₁ - monomial v c₂ := by
  rw [isBinomial_def]

/-- Negating a binomial produces a binomial. -/
theorem IsBinomial.neg {f : MvPolynomial ι k} (hf : IsBinomial f) : IsBinomial (-f) := by
  rw [isBinomial_iff] at hf ⊢
  obtain ⟨u, v, c₁, c₂, hc₁, hc₂, huv, hf_eq⟩ := hf
  exact ⟨v, u, c₂, c₁, hc₂, hc₁, huv.symm, by rw [hf_eq, neg_sub]⟩

/-- Any difference `monomial u c₁ - monomial v c₂` with `c₁ ≠ 0` lying in
`TauCeti.toricIdeal k a` has equal coefficients `c₁ = c₂` and equal `M`-degrees
`Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v`. -/
theorem eq_of_monomial_sub_mem_toricIdeal {a : ι → M} {u v : ι →₀ ℕ} {c₁ c₂ : k}
    (hc₁ : c₁ ≠ 0) (hmem : monomial u c₁ - monomial v c₂ ∈ TauCeti.toricIdeal k a) :
    Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v ∧ c₁ = c₂ := by
  classical
  rw [TauCeti.mem_toricIdeal_iff, map_sub, TauCeti.aeval_single_monomial,
    TauCeti.aeval_single_monomial, sub_eq_zero] at hmem
  have hcoeff := congrArg
    (fun q : AddMonoidAlgebra k M ↦ q.coeff (Finsupp.linearCombination ℕ a u)) hmem
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    at hcoeff
  by_cases heq : Finsupp.linearCombination ℕ a v = Finsupp.linearCombination ℕ a u
  · rw [heq, Finsupp.single_eq_same] at hcoeff
    exact ⟨heq.symm, hcoeff⟩
  · rw [Finsupp.single_eq_of_ne (Ne.symm heq)] at hcoeff
    exact (hc₁ hcoeff).elim

/-- Any binomial `f` belonging to `TauCeti.toricIdeal k a` has the form
`monomial u c - monomial v c` with `c ≠ 0`, `u ≠ v`, and equal `M`-degrees
`Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v`. -/
theorem eq_of_isBinomial_mem_toricIdeal {a : ι → M} {f : MvPolynomial ι k} (hf : IsBinomial f)
    (hmem : f ∈ TauCeti.toricIdeal k a) :
    ∃ (u v : ι →₀ ℕ) (c : k), c ≠ 0 ∧ u ≠ v ∧
      Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v ∧
      f = monomial u c - monomial v c := by
  rw [isBinomial_iff] at hf
  obtain ⟨u, v, c₁, c₂, hc₁, _, huv, rfl⟩ := hf
  obtain ⟨hdeg, rfl⟩ := eq_of_monomial_sub_mem_toricIdeal hc₁ hmem
  exact ⟨u, v, c₁, hc₁, huv, hdeg, rfl⟩

/-- Support membership for `monomial u c₁ - monomial v c₂` when `c₁ ≠ 0`, `c₂ ≠ 0`, and
`u ≠ v`. -/
theorem mem_support_monomial_sub_monomial_iff {u v w : ι →₀ ℕ} {c₁ c₂ : k}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (huv : u ≠ v) :
    w ∈ (monomial u c₁ - monomial v c₂).support ↔ w = u ∨ w = v := by
  classical
  rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_monomial, coeff_monomial]
  by_cases hwu : w = u
  · subst hwu
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_right_iff.mpr fun h ↦ (huv h).elim, sub_zero]
    simp [hc₁]
  · by_cases hwv : w = v
    · subst hwv
      rw [ite_eq_right_iff.mpr fun h ↦ (hwu h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, zero_sub]
      simp [hc₂]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hwu h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hwv h).elim, sub_zero]
      simp [hwu, hwv]

end Binomials

section HomogeneousBinomials

/-- Predicate asserting that `f : MvPolynomial ι k` is a homogeneous toric binomial of `M`-degree
`m : M`: `f = monomial u c - monomial v c` with `c ≠ 0`, `u ≠ v`, and both `u, v ∈ fiber a m`. -/
def IsHomogeneousBinomial (k : Type*) [CommRing k] {ι M : Type*} [AddCommMonoid M]
    (a : ι → M) (f : MvPolynomial ι k) (m : M) : Prop :=
  ∃ (u v : ι →₀ ℕ) (c : k), c ≠ 0 ∧ u ≠ v ∧
    Finsupp.linearCombination ℕ a u = m ∧
    Finsupp.linearCombination ℕ a v = m ∧
    f = monomial u c - monomial v c

/-- Definitional unfolding of `ToricIdeal.IsHomogeneousBinomial`. -/
lemma isHomogeneousBinomial_def (k : Type*) [CommRing k] {ι M : Type*} [AddCommMonoid M]
    (a : ι → M) (f : MvPolynomial ι k) (m : M) :
    IsHomogeneousBinomial k a f m =
      (∃ (u v : ι →₀ ℕ) (c : k), c ≠ 0 ∧ u ≠ v ∧
        Finsupp.linearCombination ℕ a u = m ∧
        Finsupp.linearCombination ℕ a v = m ∧
        f = monomial u c - monomial v c) := by
  rw [IsHomogeneousBinomial]

variable {k ι M : Type*} [CommRing k] [AddCommMonoid M]

/-- Equivalence characterization for `ToricIdeal.IsHomogeneousBinomial`. -/
lemma isHomogeneousBinomial_iff {a : ι → M} {f : MvPolynomial ι k} {m : M} :
    IsHomogeneousBinomial k a f m ↔
      ∃ (u v : ι →₀ ℕ) (c : k), c ≠ 0 ∧ u ≠ v ∧
        Finsupp.linearCombination ℕ a u = m ∧
        Finsupp.linearCombination ℕ a v = m ∧
        f = monomial u c - monomial v c := by
  rw [isHomogeneousBinomial_def]

/-- Every homogeneous toric binomial is a binomial. -/
theorem IsHomogeneousBinomial.isBinomial {a : ι → M} {f : MvPolynomial ι k} {m : M}
    (hf : IsHomogeneousBinomial k a f m) : IsBinomial f := by
  rw [isHomogeneousBinomial_iff] at hf
  rw [isBinomial_iff]
  obtain ⟨u, v, c, hc, huv, _, _, rfl⟩ := hf
  exact ⟨u, v, c, c, hc, hc, huv, rfl⟩

/-- Every homogeneous toric binomial belongs to `TauCeti.toricIdeal k a`. -/
theorem IsHomogeneousBinomial.mem_toricIdeal {a : ι → M} {f : MvPolynomial ι k} {m : M}
    (hf : IsHomogeneousBinomial k a f m) : f ∈ TauCeti.toricIdeal k a := by
  rw [isHomogeneousBinomial_iff] at hf
  obtain ⟨u, v, c, _, _, hu, hv, rfl⟩ := hf
  have hmul : monomial u c - monomial v c = C c * (monomial u 1 - monomial v 1) := by
    simp [mul_sub, C_mul_monomial]
  rw [hmul]
  exact Ideal.mul_mem_left _ _ (TauCeti.monomial_sub_monomial_mem_toricIdeal (hu.trans hv.symm))

/-- The `M`-degree of a homogeneous toric binomial is unique. -/
theorem IsHomogeneousBinomial.unique {a : ι → M} {f : MvPolynomial ι k} {m₁ m₂ : M}
    (h₁ : IsHomogeneousBinomial k a f m₁) (h₂ : IsHomogeneousBinomial k a f m₂) : m₁ = m₂ := by
  rw [isHomogeneousBinomial_iff] at h₁ h₂
  obtain ⟨u₁, v₁, c₁, hc₁, hu₁v₁, hu₁m, _, hf₁⟩ := h₁
  obtain ⟨u₂, v₂, c₂, hc₂, hu₂v₂, hu₂m, hv₂m, hf₂⟩ := h₂
  have hu₁_supp : u₁ ∈ f.support := by
    rw [hf₁, mem_support_monomial_sub_monomial_iff hc₁ hc₁ hu₁v₁]
    exact Or.inl rfl
  rw [hf₂, mem_support_monomial_sub_monomial_iff hc₂ hc₂ hu₂v₂] at hu₁_supp
  rcases hu₁_supp with h | h
  · rw [← hu₁m, h, hu₂m]
  · rw [← hu₁m, h, hv₂m]

/-- Any binomial `f ∈ TauCeti.toricIdeal k a` is a homogeneous toric binomial of some `M`-degree.
-/
theorem exists_isHomogeneousBinomial_of_mem_toricIdeal {a : ι → M} {f : MvPolynomial ι k}
    (hf : IsBinomial f) (hmem : f ∈ TauCeti.toricIdeal k a) :
    ∃ m : M, IsHomogeneousBinomial k a f m := by
  obtain ⟨u, v, c, hc, huv, hdeg, rfl⟩ := eq_of_isBinomial_mem_toricIdeal hf hmem
  exact ⟨Finsupp.linearCombination ℕ a u, isHomogeneousBinomial_iff.mpr
    ⟨u, v, c, hc, huv, rfl, hdeg.symm, rfl⟩⟩

/-- The `M`-degree `ToricIdeal.binomialDeg a f` of a homogeneous toric binomial `f`, returning
`0` if `f` is not a homogeneous toric binomial. -/
noncomputable def binomialDeg (a : ι → M) (f : MvPolynomial ι k) : M := by
  classical
  exact if h : ∃ m : M, IsHomogeneousBinomial k a f m then h.choose else 0

/-- Definitional unfolding of `ToricIdeal.binomialDeg`. -/
lemma binomialDeg_def (a : ι → M) (f : MvPolynomial ι k) :
    binomialDeg a f =
      let _ := Classical.propDecidable
      if h : ∃ m : M, IsHomogeneousBinomial k a f m then h.choose else 0 := by
  rw [binomialDeg]

/-- If `f` is a homogeneous toric binomial of `M`-degree `m`, then `binomialDeg a f = m`. -/
theorem binomialDeg_eq_of_isHomogeneousBinomial {a : ι → M} {f : MvPolynomial ι k} {m : M}
    (hf : IsHomogeneousBinomial k a f m) : binomialDeg a f = m := by
  classical
  rw [binomialDeg]
  split_ifs with h
  · exact h.choose_spec.unique hf
  · exact (h ⟨m, hf⟩).elim

/-- Every exponent in the support of a binomial `f ∈ TauCeti.toricIdeal k a` has `M`-degree
equal to `binomialDeg a f`. -/
theorem linearCombination_eq_binomialDeg_of_mem_support {a : ι → M} {f : MvPolynomial ι k}
    (hf : IsBinomial f) (hmem : f ∈ TauCeti.toricIdeal k a) {u : ι →₀ ℕ}
    (hu : u ∈ f.support) :
    Finsupp.linearCombination ℕ a u = binomialDeg a f := by
  obtain ⟨u₀, v₀, c, hc, huv, hdeg, rfl⟩ := eq_of_isBinomial_mem_toricIdeal hf hmem
  have hhom : IsHomogeneousBinomial k a (monomial u₀ c - monomial v₀ c)
      (Finsupp.linearCombination ℕ a u₀) :=
    isHomogeneousBinomial_iff.mpr ⟨u₀, v₀, c, hc, huv, rfl, hdeg.symm, rfl⟩
  rw [binomialDeg_eq_of_isHomogeneousBinomial hhom]
  rw [mem_support_monomial_sub_monomial_iff hc hc huv] at hu
  rcases hu with rfl | rfl
  · rfl
  · exact hdeg.symm

end HomogeneousBinomials

section MinimalGenSet

/-- A set `Λ : Set (MvPolynomial ι k)` is a *minimal binomial generating set* of
`TauCeti.toricIdeal k a` if every `f ∈ Λ` is a binomial, `Ideal.span Λ = TauCeti.toricIdeal k a`,
and no proper subset `Λ' ⊂ Λ` generates `TauCeti.toricIdeal k a`. -/
def IsMinimalBinomialGenSet (k : Type*) [Field k] {ι M : Type*} [AddCommMonoid M]
    (a : ι → M) (Λ : Set (MvPolynomial ι k)) : Prop :=
  (∀ f ∈ Λ, IsBinomial f) ∧ Ideal.span Λ = TauCeti.toricIdeal k a ∧
    ∀ Λ' ⊂ Λ, Ideal.span Λ' ≠ TauCeti.toricIdeal k a

/-- Definitional unfolding of `ToricIdeal.IsMinimalBinomialGenSet`. -/
lemma isMinimalBinomialGenSet_def (k : Type*) [Field k] {ι M : Type*} [AddCommMonoid M]
    (a : ι → M) (Λ : Set (MvPolynomial ι k)) :
    IsMinimalBinomialGenSet k a Λ =
      ((∀ f ∈ Λ, IsBinomial f) ∧ Ideal.span Λ = TauCeti.toricIdeal k a ∧
        ∀ Λ' ⊂ Λ, Ideal.span Λ' ≠ TauCeti.toricIdeal k a) := by
  rw [IsMinimalBinomialGenSet]

variable {k ι M : Type*} [Field k] [AddCommMonoid M]

/-- Equivalence characterization for `ToricIdeal.IsMinimalBinomialGenSet`. -/
lemma isMinimalBinomialGenSet_iff {a : ι → M} {Λ : Set (MvPolynomial ι k)} :
    IsMinimalBinomialGenSet k a Λ ↔
      (∀ f ∈ Λ, IsBinomial f) ∧ Ideal.span Λ = TauCeti.toricIdeal k a ∧
        ∀ Λ' ⊂ Λ, Ideal.span Λ' ≠ TauCeti.toricIdeal k a := by
  rw [isMinimalBinomialGenSet_def]

/-- Minimality of a binomial generating set `Λ` is equivalent to irredundancy: no element `f ∈ Λ`
lies in `Ideal.span (Λ \ {f})`. -/
theorem isMinimalBinomialGenSet_iff_notMem_span_sdiff {a : ι → M}
    {Λ : Set (MvPolynomial ι k)} :
    IsMinimalBinomialGenSet k a Λ ↔
      (∀ f ∈ Λ, IsBinomial f) ∧ Ideal.span Λ = TauCeti.toricIdeal k a ∧
        ∀ f ∈ Λ, f ∉ Ideal.span (Λ \ {f}) := by
  rw [isMinimalBinomialGenSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hspan ↦ ⟨fun hmin f hf hmem ↦ ?_, ?_⟩
  · have hsub : Λ \ {f} ⊂ Λ := ⟨Set.sdiff_subset, fun h ↦ (h hf).2 rfl⟩
    apply hmin (Λ \ {f}) hsub
    refine le_antisymm (hspan ▸ Ideal.span_mono Set.sdiff_subset) ?_
    rw [← hspan, Ideal.span_le]
    intro g hg
    by_cases hgf : g = f
    · exact hgf ▸ hmem
    · exact Ideal.subset_span ⟨hg, hgf⟩
  · intro hirr Λ' hssub hspan'
    obtain ⟨f, hfΛ, hfΛ'⟩ := Set.exists_of_ssubset hssub
    apply hirr f hfΛ
    have hsub : Λ' ⊆ Λ \ {f} := fun g hg ↦ ⟨hssub.subset hg, fun hgf ↦ hfΛ' (hgf ▸ hg)⟩
    have hfI : f ∈ TauCeti.toricIdeal k a := hspan ▸ Ideal.subset_span hfΛ
    rw [← hspan'] at hfI
    exact Ideal.span_mono hsub hfI

/-- Every element of a minimal binomial generating set `Λ` of `TauCeti.toricIdeal k a` is a
homogeneous toric binomial of `M`-degree `binomialDeg a f`. -/
theorem IsMinimalBinomialGenSet.isHomogeneousBinomial {a : ι → M}
    {Λ : Set (MvPolynomial ι k)} (hΛ : IsMinimalBinomialGenSet k a Λ) {f : MvPolynomial ι k}
    (hf : f ∈ Λ) : IsHomogeneousBinomial k a f (binomialDeg a f) := by
  rw [isMinimalBinomialGenSet_iff] at hΛ
  have hfI : f ∈ TauCeti.toricIdeal k a := hΛ.2.1 ▸ Ideal.subset_span hf
  obtain ⟨m, hm⟩ := exists_isHomogeneousBinomial_of_mem_toricIdeal (hΛ.1 f hf) hfI
  rwa [binomialDeg_eq_of_isHomogeneousBinomial hm]

/-- When `ι` is finite, every minimal binomial generating set of `TauCeti.toricIdeal k a` is
finite. -/
theorem IsMinimalBinomialGenSet.finite [Finite ι] {a : ι → M} {Λ : Set (MvPolynomial ι k)}
    (hΛ : IsMinimalBinomialGenSet k a Λ) : Λ.Finite := by
  classical
  rw [isMinimalBinomialGenSet_iff] at hΛ
  obtain ⟨P, _, hspanP⟩ := TauCeti.exists_finset_toricIdeal_eq_span a
  have hfg : (TauCeti.toricIdeal k a).FG := by
    rw [hspanP k]
    exact ⟨P.image fun p ↦ monomial p.1 1 - monomial p.2 1, by simp⟩
  rw [← hΛ.2.1] at hfg
  obtain ⟨t, htΛ, hts⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  change Ideal.span Λ = Ideal.span (t : Set (MvPolynomial ι k)) at hts
  by_contra hinf
  have hssub : (t : Set (MvPolynomial ι k)) ⊂ Λ :=
    ⟨htΛ, fun h ↦ hinf (t.finite_toSet.subset h)⟩
  exact hΛ.2.2 t hssub (hts.symm.trans hΛ.2.1)

private lemma exists_isMinimalBinomialGenSet_subset_finset {a : ι → M}
    (S₀ : Finset (MvPolynomial ι k)) (hbin : ∀ f ∈ S₀, IsBinomial f)
    (hspan : Ideal.span (S₀ : Set (MvPolynomial ι k)) = TauCeti.toricIdeal k a) :
    ∃ Λ : Set (MvPolynomial ι k), Λ ⊆ S₀ ∧ Λ.Finite ∧ IsMinimalBinomialGenSet k a Λ := by
  classical
  let F : Finset (Finset (MvPolynomial ι k)) :=
    S₀.powerset.filter fun T ↦ Ideal.span (T : Set (MvPolynomial ι k)) = TauCeti.toricIdeal k a
  have hS₀ : S₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S₀, hspan⟩
  obtain ⟨T, hTF, hTmin⟩ := Finset.exists_min_image F Finset.card ⟨S₀, hS₀⟩
  have hTF' := Finset.mem_filter.mp hTF
  have hTS₀ : T ⊆ S₀ := Finset.mem_powerset.mp hTF'.1
  refine ⟨(T : Set (MvPolynomial ι k)), Finset.coe_subset.mpr hTS₀, T.finite_toSet, ?_⟩
  rw [isMinimalBinomialGenSet_iff]
  refine ⟨fun f hf ↦ hbin f (hTS₀ (Finset.mem_coe.mp hf)), hTF'.2, fun Λ' hssub hspan' ↦ ?_⟩
  let T' : Finset (MvPolynomial ι k) := T.filter (· ∈ Λ')
  have hT'eq : (T' : Set (MvPolynomial ι k)) = Λ' := by
    ext f
    simp only [T', Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun hf ↦ ⟨hssub.subset hf, hf⟩⟩
  have hT'ssub : T' ⊂ T := Finset.coe_ssubset.mp (hT'eq.symm ▸ hssub)
  have hT'F : T' ∈ F :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hTS₀), hT'eq.symm ▸ hspan'⟩
  have hle := hTmin T' hT'F
  have hlt := Finset.card_lt_card hT'ssub
  omega

end MinimalGenSet

/-- When `ι` is finite, `TauCeti.toricIdeal k a` admits a finite minimal binomial generating set.
-/
theorem exists_isMinimalBinomialGenSet (k : Type*) [Field k] {ι M : Type*} [Finite ι]
    [AddCommMonoid M] (a : ι → M) :
    ∃ Λ : Set (MvPolynomial ι k), Λ.Finite ∧ IsMinimalBinomialGenSet k a Λ := by
  classical
  obtain ⟨P, _, hspanP⟩ := TauCeti.exists_finset_toricIdeal_eq_span a
  let P₀ := P.filter fun p ↦ p.1 ≠ p.2
  let S₀ : Finset (MvPolynomial ι k) := P₀.image fun p ↦ monomial p.1 (1 : k) - monomial p.2 1
  have hspanS₀ : Ideal.span (S₀ : Set (MvPolynomial ι k)) = TauCeti.toricIdeal k a := by
    rw [hspanP k]
    refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
    · rw [Finset.coe_image]
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      by_cases hp12 : p.1 = p.2
      · simp [hp12]
      · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hp, hp12⟩, rfl⟩))
  have hbin : ∀ f ∈ S₀, IsBinomial f := by
    rintro f hf
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
    rw [isBinomial_iff]
    exact ⟨p.1, p.2, 1, 1, one_ne_zero, one_ne_zero, (Finset.mem_filter.mp hp).2, rfl⟩
  obtain ⟨Λ, _, hfin, hΛ⟩ := exists_isMinimalBinomialGenSet_subset_finset S₀ hbin hspanS₀
  exact ⟨Λ, hfin, hΛ⟩

/-! ### 4. Eliahou's theorem and invariance of Betti degrees -/

section Eliahou

private noncomputable def filterExp {k ι : Type*} [CommRing k] (P : (ι →₀ ℕ) → Prop)
    [DecidablePred P] : MvPolynomial ι k →+ MvPolynomial ι k :=
  (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ι →₀ ℕ)).symm.toAddMonoidHom.comp
    ((Finsupp.filterAddHom P).comp
      (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ι →₀ ℕ)).toAddMonoidHom)

private lemma coeff_filterExp {k ι : Type*} [CommRing k] (P : (ι →₀ ℕ) → Prop)
    [DecidablePred P] (p : MvPolynomial ι k) (u : ι →₀ ℕ) :
    (filterExp P p).coeff u = if P u then p.coeff u else 0 := by
  rw [filterExp]
  dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass, AddEquiv.coe_toAddMonoidHom]
  change ((AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ι →₀ ℕ))
    ((AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ι →₀ ℕ)).symm
      (Finsupp.filter P p.coeff))) u = _
  rw [AddEquiv.apply_symm_apply, Finsupp.filter_apply]

private lemma filterExp_monomial {k ι : Type*} [CommRing k] (P : (ι →₀ ℕ) → Prop)
    [DecidablePred P] (u : ι →₀ ℕ) (c : k) :
    filterExp P (monomial u c) = if P u then monomial u c else 0 := by
  classical
  ext v
  rw [coeff_filterExp]
  by_cases huv : v = u
  · subst huv
    by_cases hP : P v <;> simp [hP]
  · by_cases hP : P u <;> simp [hP, coeff_monomial, huv]

private lemma filterExp_mul_homogeneous_binomial {k ι M : Type*} [CommRing k] [AddCommMonoid M]
    {a : ι → M} (δ : M →+ ℕ) (n : ℕ) {g : MvPolynomial ι k} {m_g : M}
    (hg : IsHomogeneousBinomial k a g m_g) (q : MvPolynomial ι k) :
    filterExp (fun w ↦ δ (Finsupp.linearCombination ℕ a w) < n) (q * g) =
      filterExp (fun w ↦ δ (Finsupp.linearCombination ℕ a w) + δ m_g < n) q * g := by
  classical
  rw [isHomogeneousBinomial_iff] at hg
  obtain ⟨u, v, c, _, _, hum, hvm, rfl⟩ := hg
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  simp only [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mul_sub, monomial_mul_monomial, monomial_mul_monomial, map_sub, filterExp_monomial,
    filterExp_monomial, filterExp_monomial]
  have hwu : δ (Finsupp.linearCombination ℕ a (w + u)) =
      δ (Finsupp.linearCombination ℕ a w) + δ m_g := by rw [map_add, map_add, hum]
  have hwv : δ (Finsupp.linearCombination ℕ a (w + v)) =
      δ (Finsupp.linearCombination ℕ a w) + δ m_g := by rw [map_add, map_add, hvm]
  rw [hwu, hwv]
  split_ifs with h
  · simp [mul_sub, monomial_mul_monomial]
  · simp

private lemma adj_monomial_sub_mem_span_sdiff {k ι M : Type*} [Field k] [AddCommMonoid M]
    [IsCancelAdd M] {a : ι → M} (δ : M →+ ℕ) (hδ : ∀ i : ι, 0 < δ (a i))
    {Λ : Set (MvPolynomial ι k)} (hΛ : IsMinimalBinomialGenSet k a Λ)
    {f : MvPolynomial ι k} (hf : f ∈ Λ) {x y : fiber a (binomialDeg a f)}
    (hadj : (fiberComplex a (binomialDeg a f)).oneSkeleton.Adj x y) :
    monomial x.val (1 : k) - monomial y.val 1 ∈ Ideal.span (Λ \ {f}) := by
  classical
  rw [isMinimalBinomialGenSet_iff] at hΛ
  obtain ⟨_, i, hxi, hyi⟩ := fiberComplex_oneSkeleton_adj_iff_exists.mp hadj
  let x' := x.val - Finsupp.single i 1
  let y' := y.val - Finsupp.single i 1
  have hx_eq : x' + Finsupp.single i 1 = x.val :=
    Finsupp.sub_add_single_one_cancel (Nat.ne_of_gt hxi)
  have hy_eq : y' + Finsupp.single i 1 = y.val :=
    Finsupp.sub_add_single_one_cancel (Nat.ne_of_gt hyi)
  have hAx : Finsupp.linearCombination ℕ a x' = Finsupp.linearCombination ℕ a y' := by
    have h1 := congrArg (Finsupp.linearCombination ℕ a) hx_eq
    have h2 := congrArg (Finsupp.linearCombination ℕ a) hy_eq
    rw [map_add, mem_fiber_iff.mp x.property] at h1
    rw [map_add, mem_fiber_iff.mp y.property] at h2
    exact add_right_cancel (h1.trans h2.symm)
  obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp
    (hΛ.2.1 ▸ TauCeti.monomial_sub_monomial_mem_toricIdeal hAx :
      monomial x' (1 : k) - monomial y' 1 ∈ Ideal.span Λ)
  let n := δ (binomialDeg a f)
  have hdx' : δ (Finsupp.linearCombination ℕ a x') < n := by
    have h1 := congrArg (fun u ↦ δ (Finsupp.linearCombination ℕ a u)) hx_eq
    rw [map_add, map_add, mem_fiber_iff.mp x.property, Finsupp.linearCombination_single, one_smul]
        at h1
    have hpos := hδ i; omega
  have hdy' : δ (Finsupp.linearCombination ℕ a y') < n := hAx ▸ hdx'
  have hfilt_lhs : filterExp (fun w ↦ δ (Finsupp.linearCombination ℕ a w) < n)
      (monomial x' (1 : k) - monomial y' 1) = monomial x' 1 - monomial y' 1 := by
    rw [map_sub, filterExp_monomial, filterExp_monomial,
      ite_eq_left_iff.mpr fun h ↦ (h hdx').elim,
      ite_eq_left_iff.mpr fun h ↦ (h hdy').elim]
  have hfilt_rhs : filterExp (fun w ↦ δ (Finsupp.linearCombination ℕ a w) < n)
      (monomial x' (1 : k) - monomial y' 1) ∈ Ideal.span (Λ \ {f}) := by
    rw [← hc_sum, Finsupp.sum, map_sum]
    refine Ideal.sum_mem _ fun g hg ↦ ?_
    have hgΛ : g ∈ Λ := hc_supp hg
    change filterExp (fun w ↦ δ (Finsupp.linearCombination ℕ a w) < n) (c g * g) ∈
      Ideal.span (Λ \ {f})
    rw [filterExp_mul_homogeneous_binomial δ n
      ((isMinimalBinomialGenSet_iff.mpr hΛ).isHomogeneousBinomial hgΛ) (c g)]
    by_cases hgf : g = f
    · subst hgf
      have h0 : filterExp (fun w ↦ δ (Finsupp.linearCombination ℕ a w) + δ (binomialDeg a g) < n)
          (c g) = 0 := by
        ext w
        rw [coeff_filterExp, AddMonoidAlgebra.coeff_zero, zero_apply,
          ite_eq_right_iff.mpr fun h ↦ by dsimp only [n] at h; omega]
      rw [h0, zero_mul]
      exact Ideal.zero_mem _
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨hgΛ, hgf⟩)
  rw [hfilt_lhs] at hfilt_rhs
  have hmul : monomial x.val (1 : k) - monomial y.val 1 =
      X i * (monomial x' 1 - monomial y' 1) := by
    rw [X, mul_sub, monomial_mul_monomial, monomial_mul_monomial, one_mul,
      add_comm (Finsupp.single i 1) x', add_comm (Finsupp.single i 1) y', hx_eq, hy_eq]
  rw [hmul]
  exact Ideal.mul_mem_left _ _ hfilt_rhs

private lemma reachable_monomial_sub_mem_span_sdiff {k ι M : Type*} [Field k] [AddCommMonoid M]
    [IsCancelAdd M] {a : ι → M} (δ : M →+ ℕ) (hδ : ∀ i : ι, 0 < δ (a i))
    {Λ : Set (MvPolynomial ι k)} (hΛ : IsMinimalBinomialGenSet k a Λ)
    {f : MvPolynomial ι k} (hf : f ∈ Λ) {x y : fiber a (binomialDeg a f)}
    (hreach : (fiberComplex a (binomialDeg a f)).oneSkeleton.Reachable x y) :
    monomial x.val (1 : k) - monomial y.val 1 ∈ Ideal.span (Λ \ {f}) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => simp
  | @cons x z y hadj _ ih =>
    have hadd := Ideal.add_mem _ (adj_monomial_sub_mem_span_sdiff δ hδ hΛ hf hadj) ih
    simpa only [sub_add_sub_cancel] using hadd

private noncomputable def componentEval {k ι M : Type*} [CommRing k] [AddCommMonoid M]
    (a : ι → M) (m : M) (C : (fiberComplex a m).oneSkeleton.ConnectedComponent) :
    MvPolynomial ι k →+ k := by
  classical
  exact (Finsupp.liftAddHom fun w : ι →₀ ℕ ↦
    if h : w ∈ fiber a m then
      if (fiberComplex a m).oneSkeleton.connectedComponentMk ⟨w, h⟩ = C then
        AddMonoidHom.id k
      else 0
    else 0).comp
      (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ι →₀ ℕ)).toAddMonoidHom

private lemma componentEval_monomial_mem {k ι M : Type*} [CommRing k] [AddCommMonoid M]
    (a : ι → M) {m : M} (C : (fiberComplex a m).oneSkeleton.ConnectedComponent)
    {w : ι →₀ ℕ} (hw : w ∈ fiber a m) (c : k) :
    componentEval a m C (monomial w c) =
      let _ := Classical.propDecidable
      if (fiberComplex a m).oneSkeleton.connectedComponentMk ⟨w, hw⟩ = C then c else 0 := by
  classical
  have hsingle : (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ι →₀ ℕ)) (monomial w c) =
      Finsupp.single w c := by
    rw [AddMonoidAlgebra.coeffAddEquiv_apply, ← single_eq_monomial,
      AddMonoidAlgebra.coeff_single]
  rw [componentEval]
  change (Finsupp.liftAddHom _) ((AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ι →₀ ℕ))
    (monomial w c)) = _
  rw [hsingle, Finsupp.liftAddHom_apply, Finsupp.sum_single_index (by simp)]
  by_cases hC : (fiberComplex a m).oneSkeleton.connectedComponentMk ⟨w, hw⟩ = C
  · simp [hw, hC]
  · simp [hw, hC]

private lemma componentEval_monomial_notMem {k ι M : Type*} [CommRing k] [AddCommMonoid M]
    (a : ι → M) {m : M} (C : (fiberComplex a m).oneSkeleton.ConnectedComponent)
    {w : ι →₀ ℕ} (hw : w ∉ fiber a m) (c : k) :
    componentEval a m C (monomial w c) = 0 := by
  classical
  have hsingle : (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ι →₀ ℕ)) (monomial w c) =
      Finsupp.single w c := by
    rw [AddMonoidAlgebra.coeffAddEquiv_apply, ← single_eq_monomial,
      AddMonoidAlgebra.coeff_single]
  rw [componentEval]
  change (Finsupp.liftAddHom _) ((AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ι →₀ ℕ))
    (monomial w c)) = _
  rw [hsingle, Finsupp.liftAddHom_apply, Finsupp.sum_single_index (by simp),
    dite_eq_right_iff.mpr fun h ↦ (hw h).elim]
  rfl

private lemma componentEval_mul_homogeneous_binomial {k ι M : Type*} [CommRing k] [AddCommMonoid M]
    {a : ι → M} {m : M} (C : (fiberComplex a m).oneSkeleton.ConnectedComponent)
    {g : MvPolynomial ι k} {m_g : M} (hg : IsHomogeneousBinomial k a g m_g)
    (hm_ne : m_g ≠ m) (q : MvPolynomial ι k) :
    componentEval a m C (q * g) = 0 := by
  classical
  rw [isHomogeneousBinomial_iff] at hg
  obtain ⟨u, v, c, _, huv, hum, hvm, rfl⟩ := hg
  rw [q.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [mul_sub, monomial_mul_monomial, monomial_mul_monomial, map_sub]
  have hAu : Finsupp.linearCombination ℕ a (w + u) =
      Finsupp.linearCombination ℕ a w + m_g := by rw [map_add, hum]
  have hAv : Finsupp.linearCombination ℕ a (w + v) =
      Finsupp.linearCombination ℕ a w + m_g := by rw [map_add, hvm]
  by_cases hwm : Finsupp.linearCombination ℕ a w + m_g = m
  · have hw0 : w ≠ 0 := fun h0 ↦ hm_ne (by simpa [h0] using hwm)
    have hwu : w + u ∈ fiber a m := by rw [mem_fiber_iff, hAu, hwm]
    have hwv : w + v ∈ fiber a m := by rw [mem_fiber_iff, hAv, hwm]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hw0
    have hadj : (fiberComplex a m).oneSkeleton.Adj ⟨w + u, hwu⟩ ⟨w + v, hwv⟩ := by
      refine fiberComplex_oneSkeleton_adj_iff_exists.mpr
        ⟨fun h ↦ huv (add_left_cancel h), i, ?_, ?_⟩
      · have := Nat.pos_of_ne_zero hi; simp only [FunLike.coe_add, Pi.add_apply]; omega
      · have := Nat.pos_of_ne_zero hi; simp only [FunLike.coe_add, Pi.add_apply]; omega
    have hcc : (fiberComplex a m).oneSkeleton.connectedComponentMk ⟨w + u, hwu⟩ =
        (fiberComplex a m).oneSkeleton.connectedComponentMk ⟨w + v, hwv⟩ :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rw [componentEval_monomial_mem a C hwu, componentEval_monomial_mem a C hwv, hcc, sub_self]
  · have hwu : w + u ∉ fiber a m := by rw [mem_fiber_iff, hAu]; exact hwm
    have hwv : w + v ∉ fiber a m := by rw [mem_fiber_iff, hAv]; exact hwm
    rw [componentEval_monomial_notMem a C hwu, componentEval_monomial_notMem a C hwv, sub_self]

section PublicEliahou

variable {k ι M : Type*} [Field k] [AddCommMonoid M]

/-- An element `m : M` is a *Betti degree* of `a : ι → M` if `m ≠ 0`, `fiber a m` is nonempty,
and the `1`-skeleton `(fiberComplex a m).oneSkeleton` is disconnected. -/
def IsBettiDegree (a : ι → M) (m : M) : Prop :=
  m ≠ 0 ∧ (fiber a m).Nonempty ∧ ¬ (fiberComplex a m).oneSkeleton.Connected

/-- Definitional unfolding of `ToricIdeal.IsBettiDegree`. -/
lemma isBettiDegree_def (a : ι → M) (m : M) :
    IsBettiDegree a m =
      (m ≠ 0 ∧ (fiber a m).Nonempty ∧ ¬ (fiberComplex a m).oneSkeleton.Connected) := by
  rw [IsBettiDegree]

/-- Characterization of `ToricIdeal.IsBettiDegree`. -/
@[simp, grind =]
lemma isBettiDegree_iff {a : ι → M} {m : M} :
    IsBettiDegree a m ↔
      m ≠ 0 ∧ (fiber a m).Nonempty ∧ ¬ (fiberComplex a m).oneSkeleton.Connected := by
  rw [isBettiDegree_def]

/-- **Eliahou's theorem (1983).** Let `M` be a cancellative additive commutative monoid, `a : ι → M`
with positive grading `δ : M →+ ℕ`, and `Λ` a minimal binomial generating set of
`TauCeti.toricIdeal k a`. An element `m : M` occurs as the `M`-degree of some binomial in `Λ` if
and only if `m ≠ 0`, `fiber a m` is nonempty, and `(fiberComplex a m).oneSkeleton` is not
connected. -/
theorem mem_bettiDegrees_of_isMinimalBinomialGenSet_iff [IsCancelAdd M] {a : ι → M}
    (δ : M →+ ℕ) (hδ : ∀ i : ι, 0 < δ (a i)) {Λ : Set (MvPolynomial ι k)}
    (hΛ : IsMinimalBinomialGenSet k a Λ) (m : M) :
    (∃ f ∈ Λ, ∃ u ∈ f.support, Finsupp.linearCombination ℕ a u = m) ↔
      m ≠ 0 ∧ (fiber a m).Nonempty ∧ ¬ (fiberComplex a m).oneSkeleton.Connected := by
  classical
  have hΛ' := hΛ
  rw [isMinimalBinomialGenSet_iff] at hΛ'
  constructor
  · rintro ⟨f, hf, w, hw, rfl⟩
    have hfI : f ∈ TauCeti.toricIdeal k a := hΛ'.2.1 ▸ Ideal.subset_span hf
    obtain ⟨u, v, c, hc, huv, hdeg, hf_eq⟩ := eq_of_isBinomial_mem_toricIdeal (hΛ'.1 f hf) hfI
    have hw' : Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a u := by
      rw [hf_eq, mem_support_monomial_sub_monomial_iff hc hc huv] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact hdeg.symm
    have hbm : binomialDeg a f = Finsupp.linearCombination ℕ a u := by
      rw [hf_eq]
      exact binomialDeg_eq_of_isHomogeneousBinomial
        (isHomogeneousBinomial_iff.mpr ⟨u, v, c, hc, huv, rfl, hdeg.symm, rfl⟩)
    rw [hw']
    refine ⟨?_, ⟨u, rfl⟩, ?_⟩
    · intro h0
      have hu0 := (linearCombination_eq_zero_iff_of_pos_grading δ hδ).mp h0
      have hv0 := (linearCombination_eq_zero_iff_of_pos_grading δ hδ).mp (hdeg.symm.trans h0)
      exact huv (hu0.trans hv0.symm)
    · intro hconn
      have hu_mem : u ∈ fiber a (binomialDeg a f) := by rw [hbm]; rfl
      have hv_mem : v ∈ fiber a (binomialDeg a f) := by rw [hbm, mem_fiber_iff]; exact hdeg.symm
      have hconn' : (fiberComplex a (binomialDeg a f)).oneSkeleton.Connected := hbm.symm ▸ hconn
      have hspan_sub := reachable_monomial_sub_mem_span_sdiff δ hδ hΛ hf
        (hconn'.preconnected ⟨u, hu_mem⟩ ⟨v, hv_mem⟩)
      have hf_in : f ∈ Ideal.span (Λ \ {f}) := by
        have hmul : C c * (monomial u 1 - monomial v 1) = f := by
          rw [hf_eq]; simp [mul_sub, C_mul_monomial]
        exact hmul ▸ Ideal.mul_mem_left (Ideal.span (Λ \ {f})) (C c) hspan_sub
      exact (isMinimalBinomialGenSet_iff_notMem_span_sdiff.mp hΛ).2.2 f hf hf_in
  · rintro ⟨_, hne, hnconn⟩
    by_contra hnone
    push Not at hnone
    have hnot_pre : ¬ (fiberComplex a m).oneSkeleton.Preconnected := fun hpre ↦
      hnconn { preconnected := hpre, nonempty := hne.to_subtype }
    simp only [SimpleGraph.Preconnected, not_forall] at hnot_pre
    obtain ⟨u, v, hnr⟩ := hnot_pre
    have hmemI : monomial u.val (1 : k) - monomial v.val 1 ∈ Ideal.span Λ :=
      hΛ'.2.1 ▸ TauCeti.monomial_sub_monomial_mem_toricIdeal
        ((mem_fiber_iff.mp u.property).trans (mem_fiber_iff.mp v.property).symm)
    obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hmemI
    let C := (fiberComplex a m).oneSkeleton.connectedComponentMk u
    have heval_lhs : componentEval a m C (monomial u.val (1 : k) - monomial v.val 1) = 1 := by
      rw [map_sub, componentEval_monomial_mem a C u.property, componentEval_monomial_mem a C
          v.property]
      have hne_cc : (fiberComplex a m).oneSkeleton.connectedComponentMk v ≠ C := fun heq ↦
        hnr (SimpleGraph.ConnectedComponent.eq.mp heq.symm)
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne_cc h).elim, sub_zero]
    have heval_rhs : componentEval a m C (monomial u.val (1 : k) - monomial v.val 1) = 0 := by
      rw [← hc_sum, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hgΛ : g ∈ Λ := hc_supp hg
      have hg_hom := hΛ.isHomogeneousBinomial hgΛ
      have hgm : binomialDeg a g ≠ m := by
        intro heq
        rw [isHomogeneousBinomial_iff] at hg_hom
        obtain ⟨u_g, v_g, c_g, hc_g, hu_gv, hu_gm, _, hg_eq⟩ := hg_hom
        have hu_g_supp : u_g ∈ g.support := by
          rw [hg_eq, mem_support_monomial_sub_monomial_iff hc_g hc_g hu_gv]
          exact Or.inl rfl
        exact hnone g hgΛ u_g hu_g_supp (hu_gm.trans heq)
      exact componentEval_mul_homogeneous_binomial C hg_hom hgm (c g)
    exact one_ne_zero (heval_lhs.symm.trans heval_rhs)

/-- Convenience variant of Eliahou's theorem expressed in terms of `IsBettiDegree`. -/
theorem mem_bettiDegrees_of_isMinimalBinomialGenSet_iff' [IsCancelAdd M] {a : ι → M}
    (δ : M →+ ℕ) (hδ : ∀ i : ι, 0 < δ (a i)) {Λ : Set (MvPolynomial ι k)}
    (hΛ : IsMinimalBinomialGenSet k a Λ) (m : M) :
    (∃ f ∈ Λ, IsHomogeneousBinomial k a f m) ↔ IsBettiDegree a m := by
  have hΛ' := hΛ
  rw [isMinimalBinomialGenSet_iff] at hΛ'
  rw [isBettiDegree_iff, ← mem_bettiDegrees_of_isMinimalBinomialGenSet_iff δ hδ hΛ m]
  constructor
  · rintro ⟨f, hf, hf_hom⟩
    rw [isHomogeneousBinomial_iff] at hf_hom
    obtain ⟨u, v, c, hc, huv, hu, _, rfl⟩ := hf_hom
    refine ⟨_, hf, u, ?_, hu⟩
    rw [mem_support_monomial_sub_monomial_iff hc hc huv]
    exact Or.inl rfl
  · rintro ⟨f, hf, u, hu, hum⟩
    refine ⟨f, hf, ?_⟩
    have hdeg : binomialDeg a f = m :=
      (linearCombination_eq_binomialDeg_of_mem_support (hΛ'.1 f hf)
        (hΛ'.2.1 ▸ Ideal.subset_span hf) hu).symm.trans hum
    exact hdeg ▸ hΛ.isHomogeneousBinomial hf

/-- The set of `M`-degrees of any minimal binomial generating set `Λ` of `TauCeti.toricIdeal k a`
equals `{m | IsBettiDegree a m}`, independent of `Λ`. -/
theorem bettiDegrees_eq_setOf_isBettiDegree [IsCancelAdd M] {a : ι → M} (δ : M →+ ℕ)
    (hδ : ∀ i : ι, 0 < δ (a i)) {Λ : Set (MvPolynomial ι k)}
    (hΛ : IsMinimalBinomialGenSet k a Λ) :
    {m : M | ∃ f ∈ Λ, ∃ u ∈ f.support, Finsupp.linearCombination ℕ a u = m} =
      {m : M | IsBettiDegree a m} := by
  ext m
  exact mem_bettiDegrees_of_isMinimalBinomialGenSet_iff δ hδ hΛ m

/-- **Invariance of Betti degrees:** Any two minimal binomial generating sets `Λ₁` (over field
`k₁`) and `Λ₂` (over field `k₂`) of the toric ideal of `a` have the exact same set of `M`-degrees.
-/
theorem bettiDegrees_eq_of_isMinimalBinomialGenSet {k₁ k₂ : Type*} [Field k₁] [Field k₂]
    [IsCancelAdd M] {a : ι → M} (δ : M →+ ℕ) (hδ : ∀ i : ι, 0 < δ (a i))
    {Λ₁ : Set (MvPolynomial ι k₁)} {Λ₂ : Set (MvPolynomial ι k₂)}
    (hΛ₁ : IsMinimalBinomialGenSet k₁ a Λ₁) (hΛ₂ : IsMinimalBinomialGenSet k₂ a Λ₂) :
    {m : M | ∃ f ∈ Λ₁, ∃ u ∈ f.support, Finsupp.linearCombination ℕ a u = m} =
      {m : M | ∃ f ∈ Λ₂, ∃ u ∈ f.support, Finsupp.linearCombination ℕ a u = m} := by
  rw [bettiDegrees_eq_setOf_isBettiDegree δ hδ hΛ₁, bettiDegrees_eq_setOf_isBettiDegree δ hδ hΛ₂]

end PublicEliahou

end Eliahou

/-! ### 5. Charalambous–Katsabekis–Thoma indispensable monomial theorem -/

section CKT

/-- An exponent `u : ι →₀ ℕ` (equivalently the monomial `X^u`) is *indispensable* for
`TauCeti.toricIdeal k a` if every minimal binomial generating set `Λ` of `TauCeti.toricIdeal k a`
contains a binomial `f ∈ Λ` with `u ∈ f.support`. -/
def IsIndispensableMonomial (k : Type*) [Field k] {ι M : Type*} [AddCommMonoid M]
    (a : ι → M) (u : ι →₀ ℕ) : Prop :=
  ∀ Λ : Set (MvPolynomial ι k), IsMinimalBinomialGenSet k a Λ → ∃ f ∈ Λ, u ∈ f.support

/-- Definitional unfolding of `ToricIdeal.IsIndispensableMonomial`. -/
lemma isIndispensableMonomial_def (k : Type*) [Field k] {ι M : Type*} [AddCommMonoid M]
    (a : ι → M) (u : ι →₀ ℕ) :
    IsIndispensableMonomial k a u =
      (∀ Λ : Set (MvPolynomial ι k), IsMinimalBinomialGenSet k a Λ → ∃ f ∈ Λ, u ∈ f.support) := by
  rw [IsIndispensableMonomial]

variable {k ι M : Type*} [Field k] [AddCommMonoid M]

/-- Equivalence characterization for `ToricIdeal.IsIndispensableMonomial`. -/
lemma isIndispensableMonomial_iff_forall {a : ι → M} {u : ι →₀ ℕ} :
    IsIndispensableMonomial k a u ↔
      ∀ Λ : Set (MvPolynomial ι k), IsMinimalBinomialGenSet k a Λ → ∃ f ∈ Λ, u ∈ f.support := by
  rw [isIndispensableMonomial_def]

private lemma indispensable_forward_nonempty_diff {a : ι → M} (δ : M →+ ℕ)
    (hδ : ∀ i : ι, 0 < δ (a i)) [Finite ι] {u : ι →₀ ℕ}
    (hu : IsIndispensableMonomial k a u) :
    2 ≤ Set.ncard (fiber a (Finsupp.linearCombination ℕ a u)) := by
  rw [isIndispensableMonomial_iff_forall] at hu
  obtain ⟨Λ, _, hΛ⟩ := exists_isMinimalBinomialGenSet k a
  obtain ⟨f, hfΛ, huf⟩ := hu Λ hΛ
  have hΛ' := hΛ
  rw [isMinimalBinomialGenSet_iff] at hΛ'
  obtain ⟨u₁, v₁, c, hc, huv, hdeg, rfl⟩ :=
    eq_of_isBinomial_mem_toricIdeal (hΛ'.1 f hfΛ) (hΛ'.2.1 ▸ Ideal.subset_span hfΛ)
  rw [mem_support_monomial_sub_monomial_iff hc hc huv] at huf
  have hex : ∃ v ∈ fiber a (Finsupp.linearCombination ℕ a u), v ≠ u := by
    rcases huf with h | h
    · exact ⟨v₁, by rw [mem_fiber_iff, h, hdeg], h ▸ huv.symm⟩
    · exact ⟨u₁, by rw [mem_fiber_iff, h, hdeg], h ▸ huv⟩
  obtain ⟨v, hv, hvu⟩ := hex
  have hfin := finite_fiber δ hδ (Finsupp.linearCombination ℕ a u)
  exact (Set.one_lt_ncard hfin).mpr ⟨u, mem_fiber_self a u, v, hv, hvu.symm⟩

private lemma indispensable_forward_disjoint [Finite ι] [IsCancelAdd M] {a : ι → M}
    (δ : M →+ ℕ) (hδ : ∀ i : ι, 0 < δ (a i)) {u : ι →₀ ℕ}
    (hu : IsIndispensableMonomial k a u) :
    ∀ v ∈ fiber a (Finsupp.linearCombination ℕ a u), v ≠ u → Disjoint u.support v.support := by
  classical
  rw [isIndispensableMonomial_iff_forall] at hu
  intro v₀ hv₀ hv₀u
  by_contra hnd
  obtain ⟨i₀, hiu, hiv₀⟩ := Finset.not_disjoint_iff.mp hnd
  let u' := u - Finsupp.single i₀ 1
  let v₀' := v₀ - Finsupp.single i₀ 1
  have hu_eq : u' + Finsupp.single i₀ 1 = u :=
    Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hiu)
  have hv₀_eq : v₀' + Finsupp.single i₀ 1 = v₀ :=
    Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hiv₀)
  have hA' : Finsupp.linearCombination ℕ a u' = Finsupp.linearCombination ℕ a v₀' := by
    have h1 := congrArg (Finsupp.linearCombination ℕ a) hu_eq
    have h2 := congrArg (Finsupp.linearCombination ℕ a) hv₀_eq
    rw [map_add] at h1 h2
    rw [mem_fiber_iff.mp hv₀] at h2
    exact add_right_cancel (h1.trans h2.symm)
  have hu'v₀' : u' ≠ v₀' := fun heq ↦ hv₀u (hv₀_eq.symm.trans (heq ▸ hu_eq))
  have hdu' : δ (Finsupp.linearCombination ℕ a u') < δ (Finsupp.linearCombination ℕ a u) := by
    have h1 := congrArg (fun w ↦ δ (Finsupp.linearCombination ℕ a w)) hu_eq
    rw [map_add, map_add, Finsupp.linearCombination_single, one_smul] at h1
    have hpos := hδ i₀; omega
  have hu'_ne : u' ≠ u := fun heq ↦ by rw [heq] at hdu'; omega
  have hv₀'_ne : v₀' ≠ u := fun heq ↦ by rw [hA', heq] at hdu'; omega
  obtain ⟨P, hP, hspanP⟩ := TauCeti.exists_finset_toricIdeal_eq_span a
  let rep : (ι →₀ ℕ) × (ι →₀ ℕ) → (ι →₀ ℕ) × (ι →₀ ℕ) :=
    fun p ↦ (if p.1 = u then v₀ else p.1, if p.2 = u then v₀ else p.2)
  let P' : Finset ((ι →₀ ℕ) × (ι →₀ ℕ)) :=
    insert (u', v₀') ((P.image rep).filter fun q ↦ q.1 ≠ q.2)
  let S₁ : Finset (MvPolynomial ι k) := P'.image fun q ↦ monomial q.1 (1 : k) - monomial q.2 1
  have hP'_prop : ∀ q ∈ P', q.1 ≠ q.2 ∧ q.1 ≠ u ∧ q.2 ≠ u ∧
      Finsupp.linearCombination ℕ a q.1 = Finsupp.linearCombination ℕ a q.2 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hu'v₀', hu'_ne, hv₀'_ne, hA'⟩
    · obtain ⟨hq_mem, hq_ne⟩ := Finset.mem_filter.mp hq
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hq_mem
      have h1 : (rep p).1 ≠ u := by dsimp [rep]; split_ifs <;> simp_all
      have h2 : (rep p).2 ≠ u := by dsimp [rep]; split_ifs <;> simp_all
      have hdeg : Finsupp.linearCombination ℕ a (rep p).1 =
          Finsupp.linearCombination ℕ a (rep p).2 := by
        have hv₀A : Finsupp.linearCombination ℕ a v₀ = Finsupp.linearCombination ℕ a u :=
          mem_fiber_iff.mp hv₀
        have hpA := hP p hpP
        by_cases hp1 : p.1 = u <;> by_cases hp2 : p.2 = u <;>
          simp [rep, hp1, hp2] at hpA ⊢ <;> simp [hv₀A, hpA]
      exact ⟨hq_ne, h1, h2, hdeg⟩
  have hbinS₁ : ∀ g ∈ S₁, IsBinomial g := by
    rintro g hg
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg
    exact isBinomial_iff.mpr ⟨q.1, q.2, 1, 1, one_ne_zero, one_ne_zero, (hP'_prop q hq).1, rfl⟩
  have hspanS₁ : Ideal.span (S₁ : Set (MvPolynomial ι k)) = TauCeti.toricIdeal k a := by
    refine le_antisymm (Ideal.span_le.mpr fun g hg ↦ ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      exact TauCeti.monomial_sub_monomial_mem_toricIdeal (hP'_prop q hq).2.2.2
    · rw [hspanP k, Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      change monomial p.1 (1 : k) - monomial p.2 1 ∈ Ideal.span (S₁ : Set (MvPolynomial ι k))
      have huv₀_mem : monomial u (1 : k) - monomial v₀ 1 ∈
          Ideal.span (S₁ : Set (MvPolynomial ι k)) := by
        have hmul : monomial u (1 : k) - monomial v₀ 1 =
            X i₀ * (monomial u' 1 - monomial v₀' 1) := by
          rw [X, mul_sub, monomial_mul_monomial, monomial_mul_monomial, one_mul,
            add_comm (Finsupp.single i₀ 1) u', add_comm (Finsupp.single i₀ 1) v₀', hu_eq, hv₀_eq]
        rw [hmul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(u', v₀'), Finset.mem_insert_self _ _, rfl⟩)))
      have hterm : ∀ w : ι →₀ ℕ, monomial w (1 : k) -
          monomial (if w = u then v₀ else w) 1 ∈ Ideal.span (S₁ : Set (MvPolynomial ι k)) := by
        intro w
        split_ifs with hw
        · exact hw ▸ huv₀_mem
        · simp
      have hrep_mem : monomial (rep p).1 (1 : k) - monomial (rep p).2 1 ∈
          Ideal.span (S₁ : Set (MvPolynomial ι k)) := by
        by_cases hne : (rep p).1 = (rep p).2
        · simp [hne]
        · refine Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨rep p, ?_, rfl⟩))
          exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩, hne⟩)
      have hdecomp : monomial p.1 (1 : k) - monomial p.2 1 =
          (monomial p.1 1 - monomial (if p.1 = u then v₀ else p.1) 1) +
            ((monomial (rep p).1 1 - monomial (rep p).2 1) -
              (monomial p.2 1 - monomial (if p.2 = u then v₀ else p.2) 1)) := by
        dsimp [rep]; abel
      rw [hdecomp]
      exact Ideal.add_mem _ (hterm p.1) (Ideal.sub_mem _ hrep_mem (hterm p.2))
  obtain ⟨Λ, hΛsub, _, hΛ⟩ := exists_isMinimalBinomialGenSet_subset_finset S₁ hbinS₁ hspanS₁
  obtain ⟨f, hfΛ, huf⟩ := hu Λ hΛ
  obtain ⟨q, hqP', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hΛsub hfΛ))
  have hq := hP'_prop q hqP'
  rw [mem_support_monomial_sub_monomial_iff one_ne_zero one_ne_zero hq.1] at huf
  rcases huf with h | h
  · exact hq.2.1 h.symm
  · exact hq.2.2.1 h.symm

private lemma indispensable_backward [Finite ι] {a : ι → M} (δ : M →+ ℕ)
    (hδ : ∀ i : ι, 0 < δ (a i)) {u : ι →₀ ℕ}
    (hcard : 2 ≤ Set.ncard (fiber a (Finsupp.linearCombination ℕ a u)))
    (hdisj : ∀ v ∈ fiber a (Finsupp.linearCombination ℕ a u), v ≠ u →
      Disjoint u.support v.support) :
    IsIndispensableMonomial k a u := by
  classical
  rw [isIndispensableMonomial_iff_forall]
  intro Λ hΛ
  have hΛ' := hΛ
  rw [isMinimalBinomialGenSet_iff] at hΛ'
  have hfin := finite_fiber δ hδ (Finsupp.linearCombination ℕ a u)
  obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := (Set.one_lt_ncard hfin).mp (by omega)
  have hv_ne : ∃ v ∈ fiber a (Finsupp.linearCombination ℕ a u), v ≠ u := by
    by_cases hv₁u : v₁ = u
    · exact ⟨v₂, hv₂, fun h ↦ hv₁₂ (hv₁u.trans h.symm)⟩
    · exact ⟨v₁, hv₁, hv₁u⟩
  obtain ⟨v, hv, hvu⟩ := hv_ne
  obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp
    (hΛ'.2.1 ▸ TauCeti.monomial_sub_monomial_mem_toricIdeal (mem_fiber_iff.mp hv).symm :
      monomial u (1 : k) - monomial v 1 ∈ Ideal.span Λ)
  have hcoeff1 : (monomial u (1 : k) - monomial v 1).coeff u = 1 := by
    rw [AddMonoidAlgebra.coeff_sub_apply, coeff_monomial, coeff_monomial,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_right_iff.mpr fun h ↦ (hvu h.symm).elim, sub_zero]
  have hcoeff_sum : (c.sum fun mi r ↦ r • mi).coeff u =
      ∑ f ∈ c.support, (c f * f).coeff u := by
    rw [Finsupp.sum, MvPolynomial.coeff_sum]; simp only [smul_eq_mul]
  have hex_f : ∃ f ∈ c.support, (c f * f).coeff u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact one_ne_zero
      (hcoeff1.symm.trans (by rw [← hc_sum, hcoeff_sum]; exact Finset.sum_eq_zero hall))
  obtain ⟨f, hf_c, hf_coeff⟩ := hex_f
  have hfΛ : f ∈ Λ := hc_supp hf_c
  have hex_w : ∃ w ∈ (c f).support, (monomial w ((c f).coeff w) * f).coeff u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf_coeff
    rw [(c f).as_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero hall
  obtain ⟨w, _, hw_coeff⟩ := hex_w
  obtain ⟨u₁, v₁, d, hd, huv₁, hdeg₁, hf_eq⟩ :=
    eq_of_isBinomial_mem_toricIdeal (hΛ'.1 f hfΛ) (hΛ'.2.1 ▸ Ideal.subset_span hfΛ)
  rw [hf_eq, mul_sub, monomial_mul_monomial, monomial_mul_monomial,
    AddMonoidAlgebra.coeff_sub_apply, coeff_monomial, coeff_monomial] at hw_coeff
  have hdis_zero : ∀ x y : ι →₀ ℕ,
      Finsupp.linearCombination ℕ a x = Finsupp.linearCombination ℕ a y →
      x ≠ y → w + x = u → w = 0 := by
    intro x y hxy hne hwx
    by_contra hw_ne
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hw_ne
    have hy_fib : w + y ∈ fiber a (Finsupp.linearCombination ℕ a u) := by
      rw [mem_fiber_iff, map_add, ← hxy, ← map_add, hwx]
    have hy_ne : w + y ≠ u := fun h ↦ hne (add_left_cancel (hwx.trans h.symm))
    have hiu : i ∈ u.support := by
      rw [← hwx, Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply]
      have := Nat.pos_of_ne_zero hi; omega
    have hiy : i ∈ (w + y).support := by
      rw [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply]
      have := Nat.pos_of_ne_zero hi; omega
    exact Finset.disjoint_left.mp (hdisj (w + y) hy_fib hy_ne) hiu hiy
  have hw0 : w = 0 := by
    by_cases hwu₁ : w + u₁ = u
    · exact hdis_zero u₁ v₁ hdeg₁ huv₁ hwu₁
    · by_cases hwv₁ : w + v₁ = u
      · exact hdis_zero v₁ u₁ hdeg₁.symm huv₁.symm hwv₁
      · rw [ite_eq_right_iff.mpr fun h ↦ (hwu₁ h.symm).elim,
          ite_eq_right_iff.mpr fun h ↦ (hwv₁ h.symm).elim, sub_zero] at hw_coeff
        exact (hw_coeff rfl).elim
  subst hw0
  rw [zero_add, zero_add] at hw_coeff
  refine ⟨f, hfΛ, ?_⟩
  rw [hf_eq, mem_support_monomial_sub_monomial_iff hd hd huv₁]
  by_contra hnot
  push Not at hnot
  rw [ite_eq_right_iff.mpr fun h ↦ (hnot.1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hnot.2 h).elim, sub_zero] at hw_coeff
  exact hw_coeff rfl

/-- **Charalambous–Katsabekis–Thoma theorem (2007).** Over a finite index set `ι` and a
cancellative additive commutative monoid `M` with positive grading `δ : M →+ ℕ` on `a`, an
exponent `u : ι →₀ ℕ` is indispensable in `TauCeti.toricIdeal k a` if and only if its fiber has
cardinality at least `2` and `u` has support disjoint from every other exponent in its fiber. -/
theorem isIndispensableMonomial_iff [Finite ι] [IsCancelAdd M] {a : ι → M} (δ : M →+ ℕ)
    (hδ : ∀ i : ι, 0 < δ (a i)) (u : ι →₀ ℕ) :
    IsIndispensableMonomial k a u ↔
      2 ≤ Set.ncard (fiber a (Finsupp.linearCombination ℕ a u)) ∧
      ∀ v ∈ fiber a (Finsupp.linearCombination ℕ a u), v ≠ u → Disjoint u.support v.support :=
  ⟨fun hu ↦ ⟨indispensable_forward_nonempty_diff δ hδ hu,
      indispensable_forward_disjoint δ hδ hu⟩,
    fun ⟨hcard, hdisj⟩ ↦ indispensable_backward δ hδ hcard hdisj⟩

/-- **Isolated-component characterization of indispensable monomials.** Under the same hypotheses,
`u` is indispensable if and only if `m = Finsupp.linearCombination ℕ a u` is a Betti degree and
`{u}` forms an isolated connected component of `(fiberComplex a m).oneSkeleton`. -/
theorem isIndispensableMonomial_iff_isolated_component [Finite ι] [IsCancelAdd M] {a : ι → M}
    (δ : M →+ ℕ) (hδ : ∀ i : ι, 0 < δ (a i)) (u : ι →₀ ℕ) :
    IsIndispensableMonomial k a u ↔
      IsBettiDegree a (Finsupp.linearCombination ℕ a u) ∧
      ∀ v : fiber a (Finsupp.linearCombination ℕ a u),
        (fiberComplex a (Finsupp.linearCombination ℕ a u)).oneSkeleton.Reachable
          ⟨u, rfl⟩ v → v.val = u := by
  rw [isIndispensableMonomial_iff δ hδ u, isBettiDegree_iff]
  set m := Finsupp.linearCombination ℕ a u with hm_def
  have hfin := finite_fiber δ hδ m
  constructor
  · rintro ⟨hcard, hdisj⟩
    have hcard' : 2 ≤ (fiber a m).ncard := hm_def ▸ hcard
    have hiso : ∀ v : fiber a m,
        (fiberComplex a m).oneSkeleton.Reachable ⟨u, rfl⟩ v → v.val = u := by
      intro v hreach
      obtain ⟨w⟩ := hreach
      cases w with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        obtain ⟨hz_ne, hnd⟩ := fiberComplex_oneSkeleton_adj_iff.mp hadj
        exact (hnd (hdisj z.val z.property hz_ne.symm)).elim
    obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := (Set.one_lt_ncard hfin).mp (by omega)
    have hv_ne : ∃ v : fiber a m, v.val ≠ u := by
      by_cases hv₁u : v₁ = u
      · exact ⟨⟨v₂, hv₂⟩, fun h ↦ hv₁₂ (hv₁u.trans h.symm)⟩
      · exact ⟨⟨v₁, hv₁⟩, hv₁u⟩
    obtain ⟨v, hv⟩ := hv_ne
    have hnconn : ¬ (fiberComplex a m).oneSkeleton.Connected := fun hconn ↦
      hv (hiso v (hconn.preconnected ⟨u, rfl⟩ v))
    have hm0 : m ≠ 0 := by
      intro h0
      have hfz : fiber a m = {0} := h0 ▸ fiber_zero δ hδ
      rw [hfz, Set.ncard_singleton] at hcard'
      omega
    exact ⟨⟨hm0, ⟨u, rfl⟩, hnconn⟩, hiso⟩
  · rintro ⟨⟨_, _, hnconn⟩, hiso⟩
    refine ⟨?_, fun v hv hvu ↦ ?_⟩
    · have hnot_sub : ¬ Subsingleton (fiber a m) := fun _ ↦
        hnconn (@SimpleGraph.Connected.of_subsingleton _ _ ⟨⟨u, rfl⟩⟩ _)
      rw [not_subsingleton_iff_nontrivial] at hnot_sub
      obtain ⟨v₁, v₂, hv₁₂⟩ := hnot_sub
      change 2 ≤ (fiber a m).ncard
      exact (Set.one_lt_ncard hfin).mpr ⟨v₁.val, v₁.property, v₂.val, v₂.property,
          Subtype.coe_ne_coe.mpr hv₁₂⟩
    · by_contra hnd
      have hadj : (fiberComplex a m).oneSkeleton.Adj ⟨u, rfl⟩ ⟨v, hv⟩ :=
        fiberComplex_oneSkeleton_adj_iff.mpr ⟨hvu.symm, hnd⟩
      exact hvu (hiso ⟨v, hv⟩ hadj.reachable)

end CKT

/-! ### 6. Concrete cusp witness in `MvPolynomial (Fin 2) ℚ` -/

section CuspWitness

private lemma cusp_linearCombination (u : Fin 2 →₀ ℕ) :
    Finsupp.linearCombination ℕ (![2, 3] : Fin 2 → ℕ) u = 2 * u 0 + 3 * u 1 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp [Fin.sum_univ_two, mul_comm]

private lemma cusp_fiber_six_eq :
    fiber (![2, 3] : Fin 2 → ℕ) 6 = {Finsupp.single 0 3, Finsupp.single 1 2} := by
  ext u
  rw [mem_fiber_iff, cusp_linearCombination, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases (by omega : u 0 = 0 ∧ u 1 = 2 ∨ u 0 = 3 ∧ u 1 = 0) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · right; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl) <;> simp

/-- The singleton `{X 0 ^ 3 - X 1 ^ 2}` (written via `monomial`) is a minimal binomial
generating set of the cusp toric ideal `TauCeti.toricIdeal ℚ ![2, 3]`. -/
theorem cusp_isMinimalBinomialGenSet :
    IsMinimalBinomialGenSet ℚ (![2, 3] : Fin 2 → ℕ)
      {monomial (Finsupp.single 0 3) (1 : ℚ) - monomial (Finsupp.single 1 2) 1} := by
  rw [isMinimalBinomialGenSet_iff]
  let u₀ : Fin 2 →₀ ℕ := Finsupp.single 0 3
  let u₁ : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let f₀ : MvPolynomial (Fin 2) ℚ := monomial u₀ 1 - monomial u₁ 1
  have hu₀₁ : u₀ ≠ u₁ := fun h ↦ by
    have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h; simp [u₀, u₁] at h0
  have hf₀_bin : IsBinomial f₀ :=
    isBinomial_iff.mpr ⟨u₀, u₁, 1, 1, one_ne_zero, one_ne_zero, hu₀₁, rfl⟩
  have hf₀_mem : f₀ ∈ TauCeti.toricIdeal ℚ (![2, 3] : Fin 2 → ℕ) := by
    apply TauCeti.monomial_sub_monomial_mem_toricIdeal
    rw [cusp_linearCombination, cusp_linearCombination]; simp [u₀, u₁]
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff u₀) h0
    simp [f₀, hu₀₁] at hc
  have hspan : Ideal.span {f₀} = TauCeti.toricIdeal ℚ (![2, 3] : Fin 2 → ℕ) := by
    refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf₀_mem)) ?_
    rw [TauCeti.toricIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    rw [cusp_linearCombination, cusp_linearCombination] at huv
    have hmul1 (x y : Fin 2 →₀ ℕ) :
        monomial (x + y) (1 : ℚ) = monomial x 1 * monomial y 1 := by
      simp [monomial_mul_monomial]
    have hdiff : ∀ x y : Fin 2 →₀ ℕ,
        2 * x 0 + 3 * x 1 = 2 * y 0 + 3 * y 1 → y 0 ≤ x 0 →
        monomial x (1 : ℚ) - monomial y 1 ∈ Ideal.span {f₀} := by
      intro x y hxy hyx
      obtain ⟨k, hx0, hy1⟩ : ∃ k : ℕ, x 0 = y 0 + 3 * k ∧ y 1 = x 1 + 2 * k :=
        ⟨(x 0 - y 0) / 3, by omega, by omega⟩
      let w : Fin 2 →₀ ℕ := Finsupp.single 0 (y 0) + Finsupp.single 1 (x 1)
      have hx_eq : x = w + k • u₀ := by ext i; fin_cases i <;> simp [w, u₀, hx0, mul_comm]
      have hy_eq : y = w + k • u₁ := by ext i; fin_cases i <;> simp [w, u₁, hy1, mul_comm]
      have hpow : ∀ n : ℕ, monomial (n • u₀) (1 : ℚ) - monomial (n • u₁) 1 ∈
          Ideal.span {f₀} := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [succ_nsmul, succ_nsmul, hmul1, hmul1]
          have hid : monomial (n • u₀) (1 : ℚ) * monomial u₀ 1 -
              monomial (n • u₁) 1 * monomial u₁ 1 =
              monomial (n • u₀) 1 * f₀ +
                (monomial (n • u₀) 1 - monomial (n • u₁) 1) * monomial u₁ 1 := by
            simp only [f₀]; ring
          rw [hid]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f₀)))
            (Ideal.mul_mem_right _ _ ih)
      rw [hx_eq, hy_eq, hmul1 w (k • u₀), hmul1 w (k • u₁), ← mul_sub]
      exact Ideal.mul_mem_left _ _ (hpow k)
    rcases le_total (v 0) (u 0) with hvu | huv_le
    · exact hdiff u v huv hvu
    · have hmem := Submodule.neg_mem (Ideal.span {f₀}) (hdiff v u huv.symm huv_le)
      simpa only [neg_sub] using SetLike.mem_coe.mpr hmem
  refine ⟨fun f hf ↦ (Set.mem_singleton_iff.mp hf) ▸ hf₀_bin, hspan, fun Λ' hssub hspan' ↦ ?_⟩
  have hΛ'_empty : Λ' = ∅ := by
    ext f
    refine ⟨fun hf ↦ ?_, False.elim⟩
    have hf_eq : f = f₀ := Set.mem_singleton_iff.mp (hssub.subset hf)
    exact hssub.2 fun g hg ↦ by
      rw [Set.mem_singleton_iff.mp hg]
      change f₀ ∈ Λ'
      rw [← hf_eq]
      exact hf
  rw [hΛ'_empty, Ideal.span_empty] at hspan'
  exact hf₀_ne (Ideal.mem_bot.mp (hspan' ▸ hspan ▸ Ideal.subset_span (Set.mem_singleton f₀)))

/-- On the cusp `a = ![2, 3] : Fin 2 → ℕ` over `ℚ`, `Finsupp.single 0 3` (`X 0 ^ 3`) is an
indispensable exponent. -/
theorem cusp_isIndispensableMonomial_fst :
    IsIndispensableMonomial ℚ (![2, 3] : Fin 2 → ℕ) (Finsupp.single 0 3) := by
  refine (isIndispensableMonomial_iff (AddMonoidHom.id ℕ) (fun i ↦ by fin_cases i <;> decide)
    (Finsupp.single 0 3)).mpr ⟨?_, ?_⟩
  · have hA : Finsupp.linearCombination ℕ (![2, 3] : Fin 2 → ℕ) (Finsupp.single 0 3) = 6 := by
      rw [cusp_linearCombination]; simp
    rw [hA, cusp_fiber_six_eq, Set.ncard_pair]
    intro h; have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h; simp at h0
  · intro v hv hvu
    have hA : Finsupp.linearCombination ℕ (![2, 3] : Fin 2 → ℕ) (Finsupp.single 0 3) = 6 := by
      rw [cusp_linearCombination]; simp
    rw [hA, cusp_fiber_six_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact (hvu rfl).elim
    · simp

/-- On the cusp `a = ![2, 3] : Fin 2 → ℕ` over `ℚ`, `Finsupp.single 1 2` (`X 1 ^ 2`) is an
indispensable exponent. -/
theorem cusp_isIndispensableMonomial_snd :
    IsIndispensableMonomial ℚ (![2, 3] : Fin 2 → ℕ) (Finsupp.single 1 2) := by
  refine (isIndispensableMonomial_iff (AddMonoidHom.id ℕ) (fun i ↦ by fin_cases i <;> decide)
    (Finsupp.single 1 2)).mpr ⟨?_, ?_⟩
  · have hA : Finsupp.linearCombination ℕ (![2, 3] : Fin 2 → ℕ) (Finsupp.single 1 2) = 6 := by
      rw [cusp_linearCombination]; simp
    rw [hA, cusp_fiber_six_eq, Set.ncard_pair]
    intro h; have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h; simp at h0
  · intro v hv hvu
    have hA : Finsupp.linearCombination ℕ (![2, 3] : Fin 2 → ℕ) (Finsupp.single 1 2) = 6 := by
      rw [cusp_linearCombination]; simp
    rw [hA, cusp_fiber_six_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · simp
    · exact (hvu rfl).elim

/-- On the cusp `a = ![2, 3] : Fin 2 → ℕ` over `ℚ`, `6` is the unique Betti degree. -/
theorem cusp_isBettiDegree_iff (m : ℕ) :
    IsBettiDegree (![2, 3] : Fin 2 → ℕ) m ↔ m = 6 := by
  have hiff := mem_bettiDegrees_of_isMinimalBinomialGenSet_iff (AddMonoidHom.id ℕ)
    (fun i ↦ by fin_cases i <;> decide) cusp_isMinimalBinomialGenSet m
  rw [isBettiDegree_iff, ← hiff]
  have hu₀₁ : (Finsupp.single (0 : Fin 2) 3 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := fun h ↦ by
    have h0 := congrArg (fun w : Fin 2 →₀ ℕ ↦ w 0) h; simp at h0
  constructor
  · rintro ⟨f, hf, u, hu, rfl⟩
    rw [Set.mem_singleton_iff.mp hf,
      mem_support_monomial_sub_monomial_iff (one_ne_zero : (1 : ℚ) ≠ 0) one_ne_zero hu₀₁] at hu
    rcases hu with rfl | rfl <;> rw [cusp_linearCombination] <;> simp
  · rintro rfl
    refine ⟨_, Set.mem_singleton _, Finsupp.single 0 3, ?_, ?_⟩
    · rw [mem_support_monomial_sub_monomial_iff (one_ne_zero : (1 : ℚ) ≠ 0) one_ne_zero hu₀₁]
      exact Or.inl rfl
    · rw [cusp_linearCombination]; simp

end CuspWitness

end ToricIdeal
