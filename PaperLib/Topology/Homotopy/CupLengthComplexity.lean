module

public import PaperLib.Topology.Homotopy.SectionalCategory
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TauCeti.AlgebraicTopology.Sphere.Contractible
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength

/-!
# Zero-Divisors Cup-Length Bound and Topological Complexity of Spheres

This module develops Farber's zero-divisors cup-length lower bound for topological complexity and
computes the exact topological complexity of odd spheres together with the sharp lower bound for
even spheres.

## Main declarations

- `TopologicalComplexity.nilpotencyIndex`: the nilpotency index
  $\mathrm{nil}(S) \in \mathbb{N}\cup\{\infty\}$ of $S \subseteq A$, with
  `nilpotencyIndex_le_iff`, `natCast_add_one_le_nilpotencyIndex_iff`,
  `natCast_le_nilpotencyIndex_iff`, `nilpotencyIndex_eq_top_iff`, `nilpotencyIndex_mono`,
  `nilpotencyIndex_singleton_zero`, and `natCast_le_nilpotencyIndex_of_list_prod_ne_zero`.
- `TopologicalComplexity.diagMap`, `TopologicalComplexity.homotopic_subtypeVal_diag_comp_fst`,
  `TopologicalComplexity.IsZeroDivisorCupProduct`,
  `TopologicalComplexity.IsZeroDivisorCupProduct.exists_singularCohomologyπ_eq`, and
  `TopologicalComplexity.natCast_add_one_le_topologicalComplexityCount_of_singularCup_ne_zero`:
  Farber's cohomological lower bound in singular cohomology over any commutative ring $R$.
- `TopologicalComplexity.MultiplicativePairCohomologyTheory`,
  `TopologicalComplexity.singularPairCohomologyTheory`,
  `TopologicalComplexity.MultiplicativePairCohomologyTheory.CohomologyRing`,
  `TopologicalComplexity.zeroDivisors`, and
  `TopologicalComplexity.nilpotencyIndex_zeroDivisors_le_topologicalComplexityCount`: axiomatic
  multiplicative pair cohomology theories, singular cohomology instantiation, and
  $\mathrm{nil}(\ker \Delta^*) \le \mathrm{TC}_0(X)$.
- `TopologicalComplexity.topologicalComplexityCount_odd_sphere` and
  `TopologicalComplexity.three_le_topologicalComplexityCount_even_sphere`: Farber's exact
  $\mathrm{TC}_0(S^{2m-1}) = 2$ for $m \ge 1$ and sharp lower bound $\mathrm{TC}_0(S^{2k}) \ge 3$
  for $k \ge 1$.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Set TopologicalSpace ContinuousMap TauCeti
open scoped unitInterval DirectSum

universe u

namespace TopologicalComplexity

/-- The diagonal continuous map `Δ : X → X × X` sending `x ↦ (x, x)`. -/
def diagMap (X : Type*) [TopologicalSpace X] : C(X, X × X) where
  toFun x := (x, x)
  continuous_toFun := continuous_id.prodMk continuous_id

/-! ### 1. Nilpotency Index in a Semiring -/

section NilpotencyIndex

variable {A : Type*} [Semiring A]

/-- The *nilpotency index* `nilpotencyIndex S : ℕ∞` of a subset `S ⊆ A` of a semiring `A`: the
least `k : ℕ` such that every product of `k` elements from `S` equals `0`, or `⊤` if nonzero
products of elements of `S` exist of arbitrarily large length. -/
noncomputable def nilpotencyIndex (S : Set A) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∀ l : List A, l.length = k → (∀ x ∈ l, x ∈ S) → l.prod = 0), (k : ℕ∞)

/-- Definitional unfolding of `nilpotencyIndex S`. -/
theorem nilpotencyIndex_def (S : Set A) :
    nilpotencyIndex S =
      ⨅ (k : ℕ) (_ : ∀ l : List A, l.length = k → (∀ x ∈ l, x ∈ S) → l.prod = 0), (k : ℕ∞) :=
  rfl

/-- If every list of length `k` with entries in `S` has zero product, then `nilpotencyIndex S ≤ k`.
-/
theorem nilpotencyIndex_le_of_forall_list_prod_eq_zero {S : Set A} {k : ℕ}
    (hk : ∀ l : List A, l.length = k → (∀ x ∈ l, x ∈ S) → l.prod = 0) :
    nilpotencyIndex S ≤ k := iInf₂_le k hk

/-- `nilpotencyIndex S ≤ n` holds if and only if every product of `n` elements of `S` vanishes. -/
theorem nilpotencyIndex_le_iff {S : Set A} {n : ℕ} :
    nilpotencyIndex S ≤ n ↔ ∀ l : List A, l.length = n → (∀ x ∈ l, x ∈ S) → l.prod = 0 := by
  refine ⟨fun h l hlen hlS ↦ ?_, nilpotencyIndex_le_of_forall_list_prod_eq_zero⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (h.trans_lt (ENat.natCast_lt_top n)).ne
  have hmn : m ≤ n := by exact_mod_cast hm ▸ h
  have hm_prop : ∀ l' : List A, l'.length = m → (∀ x ∈ l', x ∈ S) → l'.prod = 0 := by
    have hinf := hm.symm
    rw [nilpotencyIndex_def, iInf_subtype'] at hinf
    cases isEmpty_or_nonempty
        {k : ℕ // ∀ l' : List A, l'.length = k → (∀ x ∈ l', x ∈ S) → l'.prod = 0} with
    | inl _ => simp at hinf
    | inr _ =>
      obtain ⟨⟨k, hk⟩, hk'⟩ :=
        ENat.exists_eq_iInf fun k :
          {k : ℕ // ∀ l' : List A, l'.length = k → (∀ x ∈ l', x ∈ S) → l'.prod = 0} ↦ (k.val : ℕ∞)
      obtain rfl : k = m := Nat.cast_inj.mp (hk'.trans hinf); exact hk
  have htake_prod : (l.take m).prod = 0 :=
    hm_prop (l.take m) (by simp [hlen, hmn]) fun x hx ↦ hlS x (List.mem_of_mem_take hx)
  rw [← List.take_append_drop m l, List.prod_append, htake_prod, zero_mul]

/-- `((n + 1 : ℕ) : ℕ∞) ≤ nilpotencyIndex S` iff some list of `n` elements of `S` has nonzero
product. -/
theorem natCast_add_one_le_nilpotencyIndex_iff {S : Set A} {n : ℕ} :
    ((n + 1 : ℕ) : ℕ∞) ≤ nilpotencyIndex S ↔
      ∃ l : List A, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod ≠ 0 := by
  rw [← not_lt]; push_cast
  rw [ENat.lt_natCast_add_one_iff, nilpotencyIndex_le_iff]; push Not; rfl

/-- For `n ≠ 0`, `(n : ℕ∞) ≤ nilpotencyIndex S` iff some list of `n - 1` elements of `S` has
nonzero product. -/
theorem natCast_le_nilpotencyIndex_iff {S : Set A} {n : ℕ} (hn : n ≠ 0) :
    (n : ℕ∞) ≤ nilpotencyIndex S ↔
      ∃ l : List A, l.length = n - 1 ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  simpa using natCast_add_one_le_nilpotencyIndex_iff

/-- If a list `l` of length `n` with entries in `S` has `l.prod ≠ 0`, then
`((n + 1 : ℕ) : ℕ∞) ≤ nilpotencyIndex S`. -/
theorem natCast_le_nilpotencyIndex_of_list_prod_ne_zero {S : Set A} {l : List A} {n : ℕ}
    (hlen : l.length = n) (hlS : ∀ x ∈ l, x ∈ S) (hprod : l.prod ≠ 0) :
    ((n + 1 : ℕ) : ℕ∞) ≤ nilpotencyIndex S :=
  natCast_add_one_le_nilpotencyIndex_iff.mpr ⟨l, hlen, hlS, hprod⟩

/-- `nilpotencyIndex S = ⊤` iff for every `n : ℕ`, there is a list of `n` elements of `S` with
nonzero product. -/
theorem nilpotencyIndex_eq_top_iff {S : Set A} :
    nilpotencyIndex S = ⊤ ↔
      ∀ n : ℕ, ∃ l : List A, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod ≠ 0 := by
  rw [ENat.eq_top_iff_forall_ge]
  refine ⟨fun h n ↦ natCast_add_one_le_nilpotencyIndex_iff.mp (h (n + 1)), fun h m ↦ ?_⟩
  rcases m with _ | n
  · exact zero_le
  · exact natCast_add_one_le_nilpotencyIndex_iff.mpr (h n)

/-- Monotonicity of `nilpotencyIndex`: `S ⊆ T` implies `nilpotencyIndex S ≤ nilpotencyIndex T`. -/
theorem nilpotencyIndex_mono {S T : Set A} (hST : S ⊆ T) :
    nilpotencyIndex S ≤ nilpotencyIndex T :=
  le_iInf₂ fun k hk ↦ iInf₂_le k fun l hlen hlS ↦ hk l hlen fun x hx ↦ hST (hlS x hx)

/-- In a nontrivial semiring, the singleton `{0}` has nilpotency index `1`. -/
@[simp, grind =] theorem nilpotencyIndex_singleton_zero [Nontrivial A] :
    nilpotencyIndex ({0} : Set A) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_one, nilpotencyIndex_le_iff]
    intro l hlen hl0
    cases l with
    | nil => simp at hlen
    | cons x xs => have hx : x = 0 := hl0 x (List.mem_cons_self ..); simp [hx]
  · rw [← Nat.cast_one]
    exact natCast_add_one_le_nilpotencyIndex_iff (n := 0).mpr ⟨[], rfl, by simp, one_ne_zero⟩

end NilpotencyIndex

/-! ### 2. Farber's Zero-Divisors Cup-Length Lower Bound -/

section SingularZeroDivisors

/-- **Geometric homotopy lemma**: if `U : Set (X × X)` admits a strict continuous section
`s : C(U, C(I, X))` of `freePathEndpoints X`, then the inclusion `subtypeVal U : C(U, X × X)` is
homotopic to `(diagMap X).comp (ContinuousMap.fst.comp (subtypeVal U))`. -/
theorem homotopic_subtypeVal_diag_comp_fst {X : Type*} [TopologicalSpace X] {U : Set (X × X)}
    (s : C(U, C(I, X))) (hs : ∀ q : U, s q 0 = q.val.1 ∧ s q 1 = q.val.2) :
    (ContinuousMap.subtypeVal U).Homotopic
      ((diagMap X).comp (ContinuousMap.fst.comp (ContinuousMap.subtypeVal U))) := by
  refine ⟨ContinuousMap.Homotopy.symm
    { toContinuousMap := ⟨fun p : I × U ↦ (p.2.val.1, s p.2 p.1), ?_⟩
      map_zero_left := fun q ↦ Prod.ext rfl (hs q).1
      map_one_left := fun q ↦ Prod.ext rfl (hs q).2 }⟩
  exact (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
    (continuous_eval.comp ((s.continuous.comp continuous_snd).prodMk continuous_fst))

/-- If `U : Set (X × X)` admits a homotopy section of `freePathEndpoints X`, then `subtypeVal U` is
homotopic to `(diagMap X).comp (ContinuousMap.fst.comp (subtypeVal U))`. -/
theorem homotopic_subtypeVal_diag_comp_fst_of_hasHomotopySectionOn {X : Type*} [TopologicalSpace X]
    {U : Set (X × X)} (hU : (freePathEndpoints X).HasHomotopySectionOn U) :
    (ContinuousMap.subtypeVal U).Homotopic
      ((diagMap X).comp (ContinuousMap.fst.comp (ContinuousMap.subtypeVal U))) := by
  obtain ⟨s, hs⟩ := hasHomotopySectionOn_freePathEndpoints_iff.mp hU
  exact homotopic_subtypeVal_diag_comp_fst s hs

/-- Any singular cohomology class on `X × X` lying in the kernel of `Δ^*` vanishes on every subset
`U ⊆ X × X` admitting a homotopy section of `freePathEndpoints X`. -/
theorem singularCohomologyMap_subtypeVal_eq_zero_of_mem_ker_diag {X : Type u} [TopologicalSpace X]
    {R : Type u} [CommRing R] {U : Set (X × X)}
    (hU : (freePathEndpoints X).HasHomotopySectionOn U) {p : ℕ}
    (a : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) p)
    (ha : TopCat.singularCohomologyMap (TopCat.ofHom (diagMap X)) p a = 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) p a = 0 := by
  obtain ⟨H⟩ := homotopic_subtypeVal_diag_comp_fst_of_hasHomotopySectionOn hU
  rw [TopCat.Homotopy.congr_singularCohomologyMap H (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) p]
  change TopCat.singularCohomologyMap
    (TopCat.ofHom (ContinuousMap.fst.comp (ContinuousMap.subtypeVal U)) ≫
      TopCat.ofHom (diagMap X)) p a = 0
  rw [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, ha, map_zero]
/-- Any singular cohomology class on `X × X` in `ker(Δ^*)` lifts to the cohomology of `X × X`
relative to any `U ⊆ X × X` admitting a homotopy section of `freePathEndpoints X`. -/
theorem exists_singularCohomologyπ_eq_of_hasHomotopySectionOn {X : Type u} [TopologicalSpace X]
    {R : Type u} [CommRing R] {U : Set (X × X)}
    (hU : (freePathEndpoints X).HasHomotopySectionOn U) {p : ℕ}
    (a : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) p)
    (ha : TopCat.singularCohomologyMap (TopCat.ofHom (diagMap X)) p a = 0) :
    ∃ z, (TopPair.ofSubset (X := TopCat.of (X × X)) U).singularCohomologyπ
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) p z = a := by
  let P := TopPair.ofSubset (X := TopCat.of (X × X)) U
  exact ((ShortComplex.moduleCat_exact_iff _).1
    (P.singularCohomology_exact_space (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) p)) a
    (singularCohomologyMap_subtypeVal_eq_zero_of_mem_ker_diag hU a ha)
/-- `IsZeroDivisorCupProduct X R n x`: the class `x ∈ Hᵈ(X × X; R)` is an `n`-fold cup product
`a₁ ⌣ (a₂ ⌣ ⋯ ⌣ aₙ)` of `n ≥ 1` classes `aᵢ ∈ H^{pᵢ}(X × X; R)` of positive degree `pᵢ ≠ 0`
lying in the kernel of the diagonal pullback `Δ^* : H^{pᵢ}(X × X; R) → H^{pᵢ}(X; R)`. -/
inductive IsZeroDivisorCupProduct (X : Type u) [TopologicalSpace X] (R : Type u) [CommRing R] :
    (n : ℕ) → {d : ℕ} →
      (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R)) d → Prop
  /-- A single positive-degree class in `ker(Δ^*)` is a zero-divisor cup product of length `1`. -/
  | single {p : ℕ} (hp : p ≠ 0)
      (a : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R)) p)
      (ha : TopCat.singularCohomologyMap (TopCat.ofHom (diagMap X)) p a = 0) :
      IsZeroDivisorCupProduct X R 1 a
  /-- A positive-degree class in `ker(Δ^*)` cupped with an `n`-fold zero-divisor cup product is an
  `(n + 1)`-fold zero-divisor cup product. -/
  | cup {n p q d : ℕ} (hp : p ≠ 0) (h : p + q = d)
      (a : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R)) p)
      (ha : TopCat.singularCohomologyMap (TopCat.ofHom (diagMap X)) p a = 0)
      {y : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R)) q}
      (hy : IsZeroDivisorCupProduct X R n y) :
      IsZeroDivisorCupProduct X R (n + 1)
        ((TopCat.of (X × X)).singularCup R (λ_ _).inv (λ_ _).hom p q d h a y)
namespace IsZeroDivisorCupProduct
variable {X : Type u} [TopologicalSpace X] {R : Type u} [CommRing R]
/-- A zero-divisor cup product has at least one factor. -/
theorem pos {n d : ℕ} {x : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
    (𝟙_ (ModuleCat.{u} R)) d} (hx : IsZeroDivisorCupProduct X R n x) : 0 < n := by
  cases hx <;> omega
/-- A zero-divisor cup product has positive degree. -/
theorem degree_ne_zero {n d : ℕ}
    {x : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) d}
    (hx : IsZeroDivisorCupProduct X R n x) : d ≠ 0 := by
  cases hx <;> omega
/-- Every `n`-fold zero-divisor cup product is in particular a product of `n` positive-degree
classes on `X × X`. -/
theorem toIsPositiveDegreeCupProduct {n d : ℕ}
    {x : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) d}
    (hx : IsZeroDivisorCupProduct X R n x) : IsPositiveDegreeCupProduct (X × X) R n x := by
  induction hx with
  | single hp a _ => exact .single hp a
  | cup hp h a _ _ ih => exact .cup hp h a ih
/-- **Relative lifting for zero-divisor cup products**: any `n`-fold cup product of classes in
`ker(Δ^*)` lifts to the cohomology of `X × X` relative to the union `U₁ ∪ ⋯ ∪ Uₙ` of any `n`
open subsets admitting homotopy sections of `freePathEndpoints X`. -/
theorem exists_singularCohomologyπ_eq {n d : ℕ}
    {x : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) d}
    (hx : IsZeroDivisorCupProduct X R n x) (U : Fin n → Opens (X × X))
    (hU : ∀ i, (freePathEndpoints X).HasHomotopySectionOn (U i : Set (X × X))) :
    ∃ z, (TopPair.ofSubset (X := TopCat.of (X × X)) (⋃ i, (U i : Set (X × X)))).singularCohomologyπ
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) d z = x := by
  have restrict {S S' : Set (TopCat.of (X × X))} (hS : S' ⊆ S) {e : ℕ}
      (z : (TopPair.ofSubset S).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R)) e) :
      ∃ z', (TopPair.ofSubset S').singularCohomologyπ (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R)) e z' =
          (TopPair.ofSubset S).singularCohomologyπ (𝟙_ (ModuleCat.{u} R)) R
            (𝟙_ (ModuleCat.{u} R)) e z :=
    ⟨_, ConcreteCategory.congr_hom
      (TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
        (fun _ hx ↦ hS hx) e) z⟩
  induction hx with
  | single _ a ha =>
    obtain ⟨z, rfl⟩ := exists_singularCohomologyπ_eq_of_hasHomotopySectionOn (hU 0) a ha
    exact restrict (iUnion_subset fun i ↦ by rw [Fin.fin_one_eq_zero i]) z
  | @cup n p q d _ h a ha y hy ih =>
    obtain ⟨za, rfl⟩ := exists_singularCohomologyπ_eq_of_hasHomotopySectionOn (hU 0) a ha
    obtain ⟨zy, rfl⟩ := ih (fun i ↦ U (Fin.succ i)) fun i ↦ hU (Fin.succ i)
    let V : Set (TopCat.of (X × X)) := ⋃ i, (U (Fin.succ i) : Set (X × X))
    have hU0 : IsOpen ((↑) ⁻¹' (U 0 : Set (X × X)) : Set ↥((U 0 : Set (X × X)) ∪ V)) :=
      (U 0).isOpen.preimage continuous_subtypeVal
    have hV : IsOpen ((↑) ⁻¹' V : Set ↥((U 0 : Set (X × X)) ∪ V)) :=
      (isOpen_iUnion fun i ↦ (U (Fin.succ i)).isOpen).preimage continuous_subtypeVal
    rw [← TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of (X × X)) R (λ_ _).inv
      (λ_ _).hom (U 0 : Set (X × X)) V hU0 hV p q d h za zy]
    refine restrict (iUnion_subset fun i ↦ ?_) _
    induction i using Fin.cases with
    | zero => exact subset_union_left
    | succ i =>
      exact (subset_iUnion (fun j ↦ (U (Fin.succ j) : Set (X × X))) i).trans subset_union_right
end IsZeroDivisorCupProduct
/-- **Farber's zero-divisors cup-length lower bound (singular cohomology)**: if a cup product of `n`
positive-degree classes in `ker(Δ^* : H^*(X × X; R) → H^*(X; R))` is nonzero, then
`((n + 1 : ℕ) : ℕ∞) ≤ topologicalComplexityCount X`. -/
theorem natCast_add_one_le_topologicalComplexityCount_of_singularCup_ne_zero {X : Type u}
    [TopologicalSpace X] {R : Type u} [CommRing R] {n d : ℕ}
    {x : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) d}
    (hx : IsZeroDivisorCupProduct X R n x) (hx0 : x ≠ 0) :
    ((n + 1 : ℕ) : ℕ∞) ≤ topologicalComplexityCount X := by
  cases htc : topologicalComplexityCount X with
  | top => exact le_top
  | coe r =>
    obtain ⟨c⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq htc
    by_contra! hlt
    have hlt' : r < n + 1 := by exact_mod_cast hlt
    let c' := c.pad (Order.le_of_lt_add_one hlt')
    have hcover : ⋃ i, (c'.opens i : Set (X × X)) = univ :=
      eq_univ_of_forall fun q ↦ c'.subset_iUnion (mem_univ q)
    have hlift := hx.exists_singularCohomologyπ_eq c'.opens c'.hasHomotopySection
    rw [hcover] at hlift
    obtain ⟨z, rfl⟩ := hlift
    exact hx0 (ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) z)

end SingularZeroDivisors
/-! ### 3. Axiomatic Multiplicative Pair Cohomology Theories -/
section AxiomaticCohomology
/-- An axiomatic *multiplicative pair cohomology theory* on topological spaces in universe `u`: a
graded abelian-group-valued contravariant functor `H Y A n` of topological pairs `(Y, A)` equipped
with a relative cup product on open pairs, multiplicative unit `1 ∈ H Y ∅ 0`, homotopy invariance on
absolute cohomology, exactness for open subspaces, and vanishing of `H Y univ n`. -/
structure MultiplicativePairCohomologyTheory where
  /-- Degree-`n` relative cohomology group `Hⁿ(Y, A)` of a topological pair `(Y, A)`. -/
  H : ∀ (Y : Type u) [TopologicalSpace Y], Set Y → ℕ → Type u
  /-- Additive commutative group structure on `Hⁿ(Y, A)`. -/
  addCommGroup : ∀ (Y : Type u) [TopologicalSpace Y] (A : Set Y) (n : ℕ), AddCommGroup (H Y A n)
  /-- Multiplicative unit `1 ∈ H⁰(Y, ∅)`. -/
  one : ∀ (Y : Type u) [TopologicalSpace Y], H Y ∅ 0
  /-- Relative cup product `Hᵖ(Y, A) × H^q(Y, B) → H^{p+q}(Y, A ∪ B)` for open subsets `A, B`. -/
  mul : ∀ {Y : Type u} [TopologicalSpace Y] {A B : Set Y}, IsOpen A → IsOpen B →
    ∀ {p q : ℕ}, H Y A p → H Y B q → H Y (A ∪ B) (p + q)
  /-- Right distributivity of `mul`. -/
  mul_add : ∀ {Y : Type u} [TopologicalSpace Y] {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    {p q : ℕ} (x₁ x₂ : H Y A p) (y : H Y B q),
    mul hA hB (x₁ + x₂) y = mul hA hB x₁ y + mul hA hB x₂ y
  /-- Left distributivity of `mul`. -/
  add_mul : ∀ {Y : Type u} [TopologicalSpace Y] {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    {p q : ℕ} (x : H Y A p) (y₁ y₂ : H Y B q),
    mul hA hB x (y₁ + y₂) = mul hA hB x y₁ + mul hA hB x y₂
  /-- Left unit law on `H*(Y, ∅)`. -/
  one_mul : ∀ {Y : Type u} [TopologicalSpace Y] {q : ℕ} (y : H Y ∅ q),
    mul isOpen_empty isOpen_empty (one Y) y =
      (by rw [empty_union, zero_add] : H Y (∅ ∪ ∅) (0 + q) = H Y ∅ q) ▸ y
  /-- Right unit law on `H*(Y, ∅)`. -/
  mul_one : ∀ {Y : Type u} [TopologicalSpace Y] {p : ℕ} (x : H Y ∅ p),
    mul isOpen_empty isOpen_empty x (one Y) =
      (by rw [empty_union, add_zero] : H Y (∅ ∪ ∅) (p + 0) = H Y ∅ p) ▸ x
  /-- Associativity of `mul` on `H*(Y, ∅)`. -/
  mul_assoc : ∀ {Y : Type u} [TopologicalSpace Y] {p q r : ℕ}
    (x : H Y ∅ p) (y : H Y ∅ q) (z : H Y ∅ r),
    mul isOpen_empty isOpen_empty
        ((by rw [empty_union] : H Y (∅ ∪ ∅) (p + q) = H Y ∅ (p + q)) ▸
          mul isOpen_empty isOpen_empty x y) z =
      (by rw [add_assoc] :
        H Y (∅ ∪ ∅) (p + (q + r)) = H Y (∅ ∪ ∅) ((p + q) + r)) ▸
        mul isOpen_empty isOpen_empty x
          ((by rw [empty_union] : H Y (∅ ∪ ∅) (q + r) = H Y ∅ (q + r)) ▸
            mul isOpen_empty isOpen_empty y z)
  /-- Contravariant functoriality `f^* : Hⁿ(Z, B) →+ Hⁿ(Y, A)` for maps of pairs. -/
  pullback : ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) {A : Set Y} {B : Set Z}, Set.MapsTo f A B →
    ∀ (n : ℕ), H Z B n →+ H Y A n
  /-- Identity functoriality for `pullback`. -/
  pullback_id : ∀ {Y : Type u} [TopologicalSpace Y] (A : Set Y) (n : ℕ),
    pullback (ContinuousMap.id Y) (Set.mapsTo_id A) n = AddMonoidHom.id (H Y A n)
  /-- Composition functoriality for `pullback`. -/
  pullback_comp : ∀ {W Y Z : Type u} [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(W, Y)) (g : C(Y, Z)) {A : Set W} {B : Set Y} {C : Set Z}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) (n : ℕ),
    pullback (g.comp f) (hg.comp hf) n = (pullback f hf n).comp (pullback g hg n)
  /-- Pullback preserves `1 ∈ H⁰(Z, ∅)`. -/
  pullback_one : ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)),
    pullback f (Set.mapsTo_empty f ∅) 0 (one Z) = one Y
  /-- Naturality of `mul` with respect to `pullback`. -/
  pullback_mul : ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {A₁ A₂ : Set Y} {B₁ B₂ : Set Z} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂) (hf₁ : Set.MapsTo f A₁ B₁) (hf₂ : Set.MapsTo f A₂ B₂)
    {p q : ℕ} (x : H Z B₁ p) (y : H Z B₂ q),
    pullback f (hf₁.union_union hf₂) (p + q) (mul hB₁ hB₂ x y) =
      mul hA₁ hA₂ (pullback f hf₁ p x) (pullback f hf₂ q y)
  /-- Homotopy invariance on absolute cohomology `Hⁿ(-, ∅)`. -/
  pullback_eq_of_homotopic : ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {f₀ f₁ : C(Y, Z)}, f₀.Homotopic f₁ →
    ∀ (n : ℕ), pullback f₀ (Set.mapsTo_empty f₀ ∅) n = pullback f₁ (Set.mapsTo_empty f₁ ∅) n
  /-- Exactness of `(Y, U)` for open `U`: any class in `Hⁿ(Y, ∅)` restricting to `0` on `U`
  lifts to `Hⁿ(Y, U)`. -/
  exists_pullback_eq_of_pullback_subtypeVal_eq_zero :
    ∀ {Y : Type u} [TopologicalSpace Y] {U : Set Y}, IsOpen U →
    ∀ (n : ℕ) (x : H Y ∅ n),
    pullback (ContinuousMap.subtypeVal U) (Set.mapsTo_empty _ ∅) n x = 0 →
      ∃ y : H Y U n, pullback (ContinuousMap.id Y) (Set.mapsTo_empty _ U) n y = x
  /-- Vanishing of `Hⁿ(Y, univ)`. -/
  subsingleton_univ : ∀ (Y : Type u) [TopologicalSpace Y] (n : ℕ), Subsingleton (H Y Set.univ n)

attribute [instance] MultiplicativePairCohomologyTheory.addCommGroup

namespace MultiplicativePairCohomologyTheory

variable (h : MultiplicativePairCohomologyTheory.{u})

private lemma h_eqRec_zero {Y : Type u} [TopologicalSpace Y] {S₁ S₂ : Set Y} (hS : S₁ = S₂)
    (n : ℕ) :
    ((congrArg (fun S ↦ h.H Y S n) hS) ▸ (0 : h.H Y S₁ n)) = (0 : h.H Y S₂ n) := by
  subst hS; rfl

private lemma h_eqRec_add {Y : Type u} [TopologicalSpace Y] {S₁ S₂ : Set Y} (hS : S₁ = S₂)
    (n : ℕ) (a b : h.H Y S₁ n) :
    ((congrArg (fun S ↦ h.H Y S n) hS) ▸ (a + b)) =
      ((congrArg (fun S ↦ h.H Y S n) hS) ▸ a) + ((congrArg (fun S ↦ h.H Y S n) hS) ▸ b) := by
  subst hS; rfl

private lemma eqRec_eqRec_self {α β : Type u} (h₁ : β = α) (h₂ : α = β) (x : α) :
    (h₁ ▸ (h₂ ▸ x)) = x := by subst h₂; rfl
private lemma eqRec_heq_left {α β : Type u} (hαβ : α = β) (x : α) :
    HEq (hαβ ▸ x) x := by subst hαβ; exact HEq.rfl
private lemma gradedMonoid_mk_eqRec {A : ℕ → Type u} {i j : ℕ} {α : Type u}
    (hα : α = A i) (hij : i = j) (x : α) (y : A j) (hxy : HEq x y) :
    GradedMonoid.mk i (hα ▸ x) = GradedMonoid.mk j y := by subst hα hij; cases hxy; rfl
private lemma pullback_heq_of_eq (h : MultiplicativePairCohomologyTheory.{u})
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {S₁ S₂ : Set Y} (hSY : S₁ = S₂) {T₁ T₂ : Set Z} (hSZ : T₁ = T₂)
    (h₁ : Set.MapsTo f S₁ T₁) (h₂ : Set.MapsTo f S₂ T₂) (n : ℕ)
    (z₁ : h.H Z T₁ n) (z₂ : h.H Z T₂ n) (hz : HEq z₁ z₂) :
    HEq (h.pullback f h₁ n z₁) (h.pullback f h₂ n z₂) := by subst hSY hSZ; cases hz; exact HEq.rfl

/-- Absolute multiplication on `H*(Y, ∅)` obtained from `h.mul` on `∅ ∪ ∅ = ∅`. -/
def absMul {Y : Type u} [TopologicalSpace Y] {p q : ℕ} (x : h.H Y ∅ p) (y : h.H Y ∅ q) :
    h.H Y ∅ (p + q) :=
  (by rw [empty_union] : h.H Y (∅ ∪ ∅) (p + q) = h.H Y ∅ (p + q)) ▸
    h.mul isOpen_empty isOpen_empty x y
lemma absMul_zero {Y : Type u} [TopologicalSpace Y] {p q : ℕ} (x : h.H Y ∅ p) :
    h.absMul x (0 : h.H Y ∅ q) = 0 := by
  have h0 : h.mul isOpen_empty isOpen_empty x (0 : h.H Y ∅ q) = 0 := by
    have hadd := h.add_mul isOpen_empty isOpen_empty x (0 : h.H Y ∅ q) 0
    rw [add_zero] at hadd; exact add_left_cancel (hadd.symm.trans (add_zero _).symm)
  unfold absMul; rw [h0]; exact h.h_eqRec_zero (empty_union (∅ : Set Y)) (p + q)
lemma zero_absMul {Y : Type u} [TopologicalSpace Y] {p q : ℕ} (y : h.H Y ∅ q) :
    h.absMul (0 : h.H Y ∅ p) y = 0 := by
  have h0 : h.mul isOpen_empty isOpen_empty (0 : h.H Y ∅ p) y = 0 := by
    have hadd := h.mul_add isOpen_empty isOpen_empty (0 : h.H Y ∅ p) 0 y
    rw [add_zero] at hadd; exact add_left_cancel (hadd.symm.trans (add_zero _).symm)
  unfold absMul; rw [h0]; exact h.h_eqRec_zero (empty_union (∅ : Set Y)) (p + q)
lemma absMul_add {Y : Type u} [TopologicalSpace Y] {p q : ℕ} (x : h.H Y ∅ p) (y₁ y₂ : h.H Y ∅ q) :
    h.absMul x (y₁ + y₂) = h.absMul x y₁ + h.absMul x y₂ := by
  unfold absMul; rw [h.add_mul isOpen_empty isOpen_empty x y₁ y₂]
  exact h.h_eqRec_add (empty_union (∅ : Set Y)) (p + q) _ _
lemma add_absMul {Y : Type u} [TopologicalSpace Y] {p q : ℕ} (x₁ x₂ : h.H Y ∅ p) (y : h.H Y ∅ q) :
    h.absMul (x₁ + x₂) y = h.absMul x₁ y + h.absMul x₂ y := by
  unfold absMul; rw [h.mul_add isOpen_empty isOpen_empty x₁ x₂ y]
  exact h.h_eqRec_add (empty_union (∅ : Set Y)) (p + q) _ _
lemma one_absMul {Y : Type u} [TopologicalSpace Y] {q : ℕ} (y : h.H Y ∅ q) :
    GradedMonoid.mk (0 + q) (h.absMul (h.one Y) y) = GradedMonoid.mk q y := by
  unfold absMul; rw [h.one_mul y]
  exact gradedMonoid_mk_eqRec _ (zero_add q) _ y (eqRec_heq_left _ y)
lemma absMul_one {Y : Type u} [TopologicalSpace Y] {p : ℕ} (x : h.H Y ∅ p) :
    GradedMonoid.mk (p + 0) (h.absMul x (h.one Y)) = GradedMonoid.mk p x := by
  unfold absMul; rw [h.mul_one x]
  exact gradedMonoid_mk_eqRec _ (add_zero p) _ x (eqRec_heq_left _ x)
lemma absMul_assoc {Y : Type u} [TopologicalSpace Y] {p q r : ℕ}
    (x : h.H Y ∅ p) (y : h.H Y ∅ q) (z : h.H Y ∅ r) :
    GradedMonoid.mk ((p + q) + r) (h.absMul (h.absMul x y) z) =
      GradedMonoid.mk (p + (q + r)) (h.absMul x (h.absMul y z)) := by
  have ha := h.mul_assoc x y z
  unfold absMul; rw [ha]
  exact gradedMonoid_mk_eqRec _ (add_assoc p q r) _ _
    ((eqRec_heq_left _ _).trans (eqRec_heq_left _ _).symm)
/-- The graded cohomology ring `⨁ n : ℕ, h.H Y ∅ n` of a space `Y`. -/
abbrev CohomologyRing (Y : Type u) [TopologicalSpace Y] : Type u := ⨁ n : ℕ, h.H Y ∅ n
instance instGOne (Y : Type u) [TopologicalSpace Y] :
    GradedMonoid.GOne (fun n : ℕ ↦ h.H Y ∅ n) where one := h.one Y
instance instGMul (Y : Type u) [TopologicalSpace Y] :
    GradedMonoid.GMul (fun n : ℕ ↦ h.H Y ∅ n) where mul x y := h.absMul x y
instance instGRing (Y : Type u) [TopologicalSpace Y] :
    DirectSum.GRing (fun n : ℕ ↦ h.H Y ∅ n) where
  mul_zero := h.absMul_zero; zero_mul := h.zero_absMul
  mul_add := h.absMul_add; add_mul := h.add_absMul
  one_mul := fun ⟨_, y⟩ ↦ h.one_absMul y; mul_one := fun ⟨_, x⟩ ↦ h.absMul_one x
  mul_assoc := fun ⟨_, x⟩ ⟨_, y⟩ ⟨_, z⟩ ↦ h.absMul_assoc x y z
  natCast n := n • h.one Y; natCast_zero := zero_smul ℕ (h.one Y)
  natCast_succ n := succ_nsmul (h.one Y) n; intCast z := z • h.one Y
  intCast_ofNat n := natCast_zsmul (h.one Y) n; intCast_negSucc_ofNat n := negSucc_zsmul (h.one Y) n

/-- The graded ring homomorphism `f^* : CohomologyRing Z →+* CohomologyRing Y` induced by `f`. -/
def pullbackRingHom {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) :
    h.CohomologyRing Z →+* h.CohomologyRing Y :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (fun m : ℕ ↦ h.H Y ∅ m) n).comp (h.pullback f (Set.mapsTo_empty f ∅) n))
    (by
      change DirectSum.of (fun m : ℕ ↦ h.H Y ∅ m) 0
          (h.pullback f (Set.mapsTo_empty f ∅) 0 (h.one Z)) =
        DirectSum.of (fun m : ℕ ↦ h.H Y ∅ m) 0 (h.one Y); rw [h.pullback_one])
    (fun {p q} x y ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply]
      change DirectSum.of (fun m : ℕ ↦ h.H Y ∅ m) (p + q)
          (h.pullback f (Set.mapsTo_empty f ∅) (p + q) (h.absMul x y)) =
        DirectSum.of (fun m : ℕ ↦ h.H Y ∅ m) p (h.pullback f (Set.mapsTo_empty f ∅) p x) *
          DirectSum.of (fun m : ℕ ↦ h.H Y ∅ m) q (h.pullback f (Set.mapsTo_empty f ∅) q y)
      have hmul : h.pullback f (Set.mapsTo_empty f ∅) (p + q) (h.absMul x y) =
          h.absMul (h.pullback f (Set.mapsTo_empty f ∅) p x)
            (h.pullback f (Set.mapsTo_empty f ∅) q y) := by
        unfold absMul
        refine eq_of_heq ((pullback_heq_of_eq h f (empty_union (∅ : Set Y)).symm
          (empty_union (∅ : Set Z)).symm (Set.mapsTo_empty f ∅)
          ((Set.mapsTo_empty f ∅).union_union (Set.mapsTo_empty f ∅)) (p + q) _ _
          (eqRec_heq_left _ _)).trans ?_)
        rw [h.pullback_mul f isOpen_empty isOpen_empty isOpen_empty isOpen_empty
          (Set.mapsTo_empty f ∅) (Set.mapsTo_empty f ∅) x y]
        exact (eqRec_heq_left _ _).symm
      rw [hmul]; exact (DirectSum.of_mul_of _ _).symm)

@[simp] theorem pullbackRingHom_of {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (n : ℕ) (x : h.H Z ∅ n) :
    h.pullbackRingHom f (DirectSum.of (fun m : ℕ ↦ h.H Z ∅ m) n x) =
      DirectSum.of (fun m : ℕ ↦ h.H Y ∅ m) n (h.pullback f (Set.mapsTo_empty f ∅) n x) :=
  DirectSum.toSemiring_of _ _ _ _ _
end MultiplicativePairCohomologyTheory
private lemma isIso_singularCohomologyπ_empty (Y : Type u) [TopologicalSpace Y]
    (R : Type u) [CommRing R] (n : ℕ) :
    IsIso ((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n) :=
  have : IsEmpty (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).snd :=
    Subtype.isEmpty_of_false fun _ h ↦ h
  TopPair.isIso_singularCohomologyπ_of_isEmpty _ _ _ _ n
private lemma isIso_singularCohomologyπ_empty_union (Y : Type u) [TopologicalSpace Y]
    (R : Type u) [CommRing R] (n : ℕ) :
    IsIso ((TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomologyπ
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n) :=
  have : IsEmpty (TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).snd :=
    Subtype.isEmpty_of_false (by simp)
  TopPair.isIso_singularCohomologyπ_of_isEmpty _ _ _ _ n
private lemma singularCohomologyπ_heq_of_eq_deg (X : TopCat.{u})
    (R : Type u) [CommRing R] {n₁ n₂ : ℕ} (hn : n₁ = n₂) {S₁ S₂ : Set X} (hS : S₁ = S₂)
    (w₁ : (TopPair.ofSubset S₁).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) n₁)
    (w₂ : (TopPair.ofSubset S₂).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) n₂)
    (hw : HEq w₁ w₂) :
    HEq ((TopPair.ofSubset S₁).singularCohomologyπ
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n₁ w₁)
      ((TopPair.ofSubset S₂).singularCohomologyπ
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n₂ w₂) := by
  subst hn hS; cases hw; exact HEq.rfl
private lemma singularCup_heq_of_deg {X : TopCat.{u}} (R : Type u) [CommRing R]
    {p q n₁ n₂ : ℕ} (h₁ : p + q = n₁) (h₂ : p + q = n₂)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) q) :
    HEq (X.singularCup R (λ_ (𝟙_ (ModuleCat.{u} R))).inv (λ_ (𝟙_ (ModuleCat.{u} R))).hom
        p q n₁ h₁ a b)
      (X.singularCup R (λ_ (𝟙_ (ModuleCat.{u} R))).inv (λ_ (𝟙_ (ModuleCat.{u} R))).hom
        p q n₂ h₂ a b) := by subst h₁ h₂; exact HEq.rfl
private lemma singularCup_heq_args {X : TopCat.{u}} (R : Type u) [CommRing R] {p q : ℕ}
    {a₁ : X.singularCohomology (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) p}
    (a₂ : X.singularCohomology (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) p)
    {b₁ : X.singularCohomology (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) q}
    (b₂ : X.singularCohomology (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) q)
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq (X.singularCup R (λ_ (𝟙_ (ModuleCat.{u} R))).inv (λ_ (𝟙_ (ModuleCat.{u} R))).hom
        p q (p + q) rfl a₁ b₁)
      (X.singularCup R (λ_ (𝟙_ (ModuleCat.{u} R))).inv (λ_ (𝟙_ (ModuleCat.{u} R))).hom
        p q (p + q) rfl a₂ b₂) := by cases ha; cases hb; exact HEq.rfl
private noncomputable def singularRelCupEmpty {Y : Type u} [TopologicalSpace Y] (R : Type u)
    [CommRing R] {a b : ℕ}
    (u : (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) a)
    (v : (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) b) :
    (TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (a + b) :=
  TopCat.singularRelativeCup (X := TopCat.of Y) R (λ_ _).inv (λ_ _).hom
    (∅ : Set Y) (∅ : Set Y) isOpen_empty isOpen_empty a b (a + b) rfl u v
private lemma singularCohomologyπ_singularRelCupEmpty {Y : Type u} [TopologicalSpace Y]
    (R : Type u) [CommRing R] {a b : ℕ}
    (u : (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) a)
    (v : (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) b) :
    (TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomologyπ
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (a + b) (singularRelCupEmpty R u v) =
      (TopCat.of Y).singularCup R (λ_ _).inv (λ_ _).hom a b (a + b) rfl
        ((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
          (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) a u)
        ((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
          (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) b v) :=
  TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of Y) R (λ_ _).inv (λ_ _).hom
    (∅ : Set Y) (∅ : Set Y) isOpen_empty isOpen_empty a b (a + b) rfl u v
private lemma singularCohomologyπ_cast_cup₀ {Y : Type u} [TopologicalSpace Y]
    (R : Type u) [CommRing R] {a b : ℕ}
    (e : (↑((TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomology
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (a + b)) : Type u) =
      ↑((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (a + b)))
    (u : (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) a)
    (v : (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) b) :
    HEq ((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (a + b) (e ▸ singularRelCupEmpty R u v))
      ((TopCat.of Y).singularCup R (λ_ _).inv (λ_ _).hom a b (a + b) rfl
        ((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
          (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) a u)
        ((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
          (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) b v)) :=
  (singularCohomologyπ_heq_of_eq_deg (TopCat.of Y) R rfl
    (empty_union (∅ : Set Y)).symm _ _ (eqRec_heq (φ := fun X ↦ X) e _)).trans
    (heq_of_eq (singularCohomologyπ_singularRelCupEmpty R u v))
private lemma singularCup_empty_assoc {X : TopCat.{u}} (R : Type u) [CommRing R] {p q r : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) q)
    (c : X.singularCohomology (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) r) :
    HEq (X.singularCup R (λ_ (𝟙_ (ModuleCat.{u} R))).inv (λ_ (𝟙_ (ModuleCat.{u} R))).hom
        (p + q) r ((p + q) + r) rfl
        (X.singularCup R (λ_ (𝟙_ (ModuleCat.{u} R))).inv (λ_ (𝟙_ (ModuleCat.{u} R))).hom
          p q (p + q) rfl a b) c)
      (X.singularCup R (λ_ (𝟙_ (ModuleCat.{u} R))).inv (λ_ (𝟙_ (ModuleCat.{u} R))).hom
        p (q + r) (p + (q + r)) rfl a
        (X.singularCup R (λ_ (𝟙_ (ModuleCat.{u} R))).inv (λ_ (𝟙_ (ModuleCat.{u} R))).hom
          q r (q + r) rfl b c)) := by
  have hu : (λ_ (𝟙_ (ModuleCat.{u} R))).inv ≫
      (λ_ (𝟙_ (ModuleCat.{u} R))).inv ▷ 𝟙_ (ModuleCat.{u} R) ≫
      (α_ (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R))).hom =
    (λ_ (𝟙_ (ModuleCat.{u} R))).inv ≫
      𝟙_ (ModuleCat.{u} R) ◁ (λ_ (𝟙_ (ModuleCat.{u} R))).inv := by
    monoidal_coherence
  have hμ : (λ_ (𝟙_ (ModuleCat.{u} R))).hom ▷ 𝟙_ (ModuleCat.{u} R) ≫
      (λ_ (𝟙_ (ModuleCat.{u} R))).hom =
    (α_ (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R))).hom ≫
      𝟙_ (ModuleCat.{u} R) ◁ (λ_ (𝟙_ (ModuleCat.{u} R))).hom ≫
        (λ_ (𝟙_ (ModuleCat.{u} R))).hom := by
    monoidal_coherence
  exact (heq_of_eq (TopCat.singularCup_assoc X R
    hu hμ rfl rfl rfl (add_assoc p q r).symm a b c)).trans
    (singularCup_heq_of_deg R (add_assoc p q r).symm rfl a
      (X.singularCup R (λ_ (𝟙_ (ModuleCat.{u} R))).inv (λ_ (𝟙_ (ModuleCat.{u} R))).hom
        q r (q + r) rfl b c))
private lemma singularPairCohomologyTheory_mul_assoc (R : Type u) [CommRing R]
    {Y : Type u} [TopologicalSpace Y] {p q r : ℕ}
    (e₁ : (↑((TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomology
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (p + q)) : Type u) =
      ↑((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (p + q)))
    (e₂ : (↑((TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomology
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (q + r)) : Type u) =
      ↑((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (q + r)))
    (e₃ : (↑((TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomology
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (p + (q + r))) : Type u) =
      ↑((TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomology
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) ((p + q) + r)))
    (x : (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) p)
    (y : (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) q)
    (z : (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomology
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) r) :
    singularRelCupEmpty R (e₁ ▸ singularRelCupEmpty R x y) z =
      e₃ ▸ singularRelCupEmpty R x (e₂ ▸ singularRelCupEmpty R y z) := by
  have := isIso_singularCohomologyπ_empty_union Y R ((p + q) + r)
  apply (ConcreteCategory.bijective_of_isIso
    ((TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomologyπ
      (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) ((p + q) + r))).1
  let π₀ (n : ℕ) := (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
    (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n
  refine eq_of_heq ((heq_of_eq (singularCohomologyπ_singularRelCupEmpty R _ z)).trans ?_)
  refine (singularCup_heq_args R ((TopCat.of Y).singularCup R (λ_ _).inv (λ_ _).hom
    p q (p + q) rfl (π₀ p x) (π₀ q y)) (π₀ r z)
    (singularCohomologyπ_cast_cup₀ R e₁ x y) HEq.rfl).trans ?_
  refine (singularCup_empty_assoc R (π₀ p x) (π₀ q y) (π₀ r z)).trans ?_
  refine (singularCup_heq_args R (π₀ p x) (π₀ (q + r) _) HEq.rfl
    (singularCohomologyπ_cast_cup₀ R e₂ y z).symm).trans ?_
  refine (heq_of_eq (singularCohomologyπ_singularRelCupEmpty R x _).symm).trans ?_
  refine singularCohomologyπ_heq_of_eq_deg (TopCat.of Y) R (add_assoc p q r).symm rfl _ _ ?_
  exact (eqRec_heq (φ := fun X ↦ X) e₃ _).symm
/-- **Instantiation on singular cohomology**: for any commutative ring `R`, singular cohomology
`Hⁿ(Y, A; R)` forms a `MultiplicativePairCohomologyTheory`. -/
noncomputable def singularPairCohomologyTheory (R : Type u) [CommRing R] :
    MultiplicativePairCohomologyTheory.{u} :=
  { H := fun Y _ A n ↦
      (TopPair.ofSubset (X := TopCat.of Y) A).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R)) n
    addCommGroup := fun _ _ _ _ ↦ inferInstance
    one := fun Y _ ↦
      have : IsEmpty (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).snd :=
        Subtype.isEmpty_of_false fun _ h ↦ h
      have := TopPair.isIso_singularCohomologyπ_of_isEmpty
        (R := 𝟙_ (ModuleCat.{u} R)) (k := R) (M := 𝟙_ (ModuleCat.{u} R))
        (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)) 0
      (asIso ((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) 0)).inv
        (((TopCat.of Y).singularCochainComplex (𝟙_ (ModuleCat.{u} R)) R
          (𝟙_ (ModuleCat.{u} R))).homologyπ 0 ((TopCat.of Y).constSingularCocycle R (𝟙 _)))
    mul := fun {Y _ A B} hA hB {p q} x y ↦
      TopCat.singularRelativeCup (X := TopCat.of Y) R (λ_ _).inv (λ_ _).hom A B
        (hA.preimage continuous_subtypeVal) (hB.preimage continuous_subtypeVal)
        p q (p + q) rfl x y
    mul_add := fun _ _ _ _ _ ↦ by simp [map_add]
    add_mul := fun _ _ _ _ _ ↦ by simp [map_add]
    one_mul := fun {Y _ q} y ↦ by
      have := isIso_singularCohomologyπ_empty_union Y R (0 + q)
      have h0 := isIso_singularCohomologyπ_empty Y R 0
      apply (ConcreteCategory.bijective_of_isIso
        ((TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomologyπ
          (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (0 + q))).1
      rw [TopCat.singularCohomologyπ_singularRelativeCup]
      let π0 := (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) 0
      let c0 := (((TopCat.of Y).singularCochainComplex (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R))).homologyπ 0 ((TopCat.of Y).constSingularCocycle R (𝟙 _)))
      have hinv : π0 ((asIso π0).inv c0) = c0 := Iso.inv_hom_id_apply (asIso π0) c0
      dsimp only [π0, c0] at hinv; rw [hinv]
      refine eq_of_heq ((singularCup_heq_of_deg R rfl (zero_add q) _ _).trans
        ((heq_of_eq (TopCat.singularCup_constSingularCocycle_left (TopCat.of Y) R
          (η := 𝟙 (𝟙_ (ModuleCat.{u} R))) (by simp [unitors_inv_equal]) (by simp)
          (zero_add q) _)).trans ?_))
      refine singularCohomologyπ_heq_of_eq_deg (TopCat.of Y) R (zero_add q).symm
        (empty_union (∅ : Set Y)).symm y _ ?_
      exact (eqRec_heq (φ := fun X ↦ X) _ y).symm
    mul_one := fun {Y _ p} x ↦ by
      have := isIso_singularCohomologyπ_empty_union Y R (p + 0)
      have h0 := isIso_singularCohomologyπ_empty Y R 0
      apply (ConcreteCategory.bijective_of_isIso
        ((TopPair.ofSubset (X := TopCat.of Y) ((∅ : Set Y) ∪ ∅)).singularCohomologyπ
          (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) (p + 0))).1
      rw [TopCat.singularCohomologyπ_singularRelativeCup]
      let π0 := (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) 0
      let c0 := (((TopCat.of Y).singularCochainComplex (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R))).homologyπ 0 ((TopCat.of Y).constSingularCocycle R (𝟙 _)))
      have hinv : π0 ((asIso π0).inv c0) = c0 := Iso.inv_hom_id_apply (asIso π0) c0
      dsimp only [π0, c0] at hinv; rw [hinv]
      refine eq_of_heq ((singularCup_heq_of_deg R rfl (add_zero p) _ _).trans
        ((heq_of_eq (TopCat.singularCup_constSingularCocycle_right (TopCat.of Y) R
          (η := 𝟙 (𝟙_ (ModuleCat.{u} R))) (by simp [unitors_inv_equal])
          (by simp [unitors_equal]) (add_zero p) _)).trans ?_))
      refine singularCohomologyπ_heq_of_eq_deg (TopCat.of Y) R (add_zero p).symm
        (empty_union (∅ : Set Y)).symm x _ ?_
      exact (eqRec_heq (φ := fun X ↦ X) _ x).symm
    mul_assoc := fun x y z ↦ by exact singularPairCohomologyTheory_mul_assoc R _ _ _ x y z
    pullback := fun {Y Z _ _} f {A B} hf n ↦
      { toFun := fun x ↦ (ConcreteCategory.hom (TopPair.singularCohomologyMap
          (R := 𝟙_ (ModuleCat.{u} R)) (k := R) (M := 𝟙_ (ModuleCat.{u} R))
          (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n)) x
        map_zero' := map_zero _
        map_add' := fun _ _ ↦ map_add _ _ _ }
    pullback_id := fun {Y _} A n ↦ by
      ext x
      have hid : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id Y)) (Set.mapsTo_id A) =
          𝟙 (TopPair.ofSubset (X := TopCat.of Y) A) := TopPair.ofSubsetMap_id _
      rw [hid, TopPair.singularCohomologyMap_id]; rfl
    pullback_comp := fun {Y Z W _ _ _} f g {A B C} hf hg n ↦ by
      ext x
      have hcomp : TopPair.ofSubsetMap (TopCat.ofHom (g.comp f)) (hg.comp hf) =
          TopPair.ofSubsetMap (TopCat.ofHom f) hf ≫ TopPair.ofSubsetMap (TopCat.ofHom g) hg :=
        (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
          (hB := hf) (hB' := hg) (h := hg.comp hf) (hg := rfl)).symm
      rw [hcomp]; exact TopPair.singularCohomologyMap_comp_apply _ _ n x
    pullback_one := fun {Y Z _ _} f ↦ by
      have := isIso_singularCohomologyπ_empty Y R 0
      have := isIso_singularCohomologyπ_empty Z R 0
      let πY := (TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) 0
      let πZ := (TopPair.ofSubset (X := TopCat.of Z) (∅ : Set Z)).singularCohomologyπ
        (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) 0
      let cZ := ((TopCat.of Z).singularCochainComplex (𝟙_ (ModuleCat.{u} R)) R
        (𝟙_ (ModuleCat.{u} R))).homologyπ 0 ((TopCat.of Z).constSingularCocycle R (𝟙 _))
      apply (ConcreteCategory.bijective_of_isIso πY).1
      have hnat := ConcreteCategory.congr_hom
        (TopPair.singularCohomologyπ_naturality (R := 𝟙_ (ModuleCat.{u} R)) (k := R)
          (M := 𝟙_ (ModuleCat.{u} R))
          (TopPair.ofSubsetMap (TopCat.ofHom f) (Set.mapsTo_empty f ∅)) 0) ((asIso πZ).inv cZ)
      simp only [ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst] at hnat
      dsimp only [πY, πZ, cZ]
      exact hnat.symm.trans ((congrArg _ (Iso.inv_hom_id_apply (asIso πZ) _)).trans
        ((TopCat.singularCohomologyMap_homologyπ_constSingularCocycle _ _ _).trans
          (Iso.inv_hom_id_apply (asIso πY) _).symm))
    pullback_mul := fun {Y Z _ _} f {A₁ A₂ B₁ B₂} hA₁ hA₂ hB₁ hB₂ hf₁ hf₂ {p q} x y ↦
      (TopCat.singularRelativeCup_naturality (k := R) (λ_ (𝟙_ (ModuleCat.{u} R))).inv
        (λ_ (𝟙_ (ModuleCat.{u} R))).hom
        (hA₁.preimage continuous_subtypeVal) (hA₂.preimage continuous_subtypeVal)
        (hB₁.preimage continuous_subtypeVal) (hB₂.preimage continuous_subtypeVal)
        (TopCat.ofHom f) hf₁ hf₂ _ _ _ rfl x y).symm
    pullback_eq_of_homotopic := fun {Y Z _ _ f₀ f₁} hhom n ↦ by
      obtain ⟨H⟩ := hhom; ext x
      have := isIso_singularCohomologyπ_empty Y R n
      apply (ConcreteCategory.bijective_of_isIso
        ((TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)).singularCohomologyπ
          (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n)).1
      have hnat₀ := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
        (R := 𝟙_ (ModuleCat.{u} R)) (k := R) (M := 𝟙_ (ModuleCat.{u} R))
        (TopPair.ofSubsetMap (TopCat.ofHom f₀) (Set.mapsTo_empty f₀ ∅)) n) x
      have hnat₁ := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
        (R := 𝟙_ (ModuleCat.{u} R)) (k := R) (M := 𝟙_ (ModuleCat.{u} R))
        (TopPair.ofSubsetMap (TopCat.ofHom f₁) (Set.mapsTo_empty f₁ ∅)) n) x
      simp only [ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst] at hnat₀ hnat₁
      let H' : TopCat.Homotopy (TopCat.ofHom f₀) (TopCat.ofHom f₁) := H
      exact hnat₀.symm.trans ((ConcreteCategory.congr_hom
        (TopCat.Homotopy.congr_singularCohomologyMap H'
          (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n) _).trans hnat₁)
    exists_pullback_eq_of_pullback_subtypeVal_eq_zero := fun {Y _ U} _ n x hx ↦ by
      have := isIso_singularCohomologyπ_empty Y R n
      let P := TopPair.ofSubset (X := TopCat.of Y) U
      let P₀ := TopPair.ofSubset (X := TopCat.of Y) (∅ : Set Y)
      let x' := P₀.singularCohomologyπ (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n x
      have hx' : TopCat.singularCohomologyMap P.map n x' = 0 := by
        have hnat := ConcreteCategory.congr_hom
          (TopPair.singularCohomologyπ_naturality (R := 𝟙_ (ModuleCat.{u} R)) (k := R)
            (M := 𝟙_ (ModuleCat.{u} R))
            (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal U))
              (Set.mapsTo_empty _ ∅)) n) x
        simp only [TopPair.ofSubsetMap_fst, ConcreteCategory.comp_apply] at hnat
        have hx0 : (ConcreteCategory.hom (TopPair.singularCohomologyMap
            (R := 𝟙_ (ModuleCat.{u} R)) (k := R) (M := 𝟙_ (ModuleCat.{u} R))
            (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal U))
              (Set.mapsTo_empty _ ∅)) n)) x = 0 := hx
        exact hnat.trans ((congrArg (ConcreteCategory.hom
          ((TopPair.ofSubset (X := TopCat.of U) (∅ : Set U)).singularCohomologyπ
            (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n)) hx0).trans (map_zero _))
      obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
        (P.singularCohomology_exact_space (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n) x' hx'
      refine ⟨y, ?_⟩
      apply (ConcreteCategory.bijective_of_isIso
        (P₀.singularCohomologyπ (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R)) n)).1
      have hfac := ConcreteCategory.congr_hom
        (TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
          (R := 𝟙_ (ModuleCat.{u} R)) (k := R) (M := 𝟙_ (ModuleCat.{u} R))
          (X := TopCat.of Y) (S := U) (S' := ∅) (Set.mapsTo_empty _ U) n) y
      simpa [P, P₀, x', ConcreteCategory.comp_apply] using hfac.trans hy
    subsingleton_univ := fun Y _ n ↦ by
      let P := TopPair.ofSubset (X := TopCat.of Y) (Set.univ : Set Y)
      let r : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun y ↦ ⟨y, Set.mem_univ y⟩, by fun_prop⟩
      have hr₁ : r ≫ P.map = 𝟙 P.fst := TopCat.ext fun _ ↦ rfl
      have hr₂ : P.map ≫ r = 𝟙 P.snd := TopCat.ext fun _ ↦ rfl
      have hiso : ∀ m, IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{u} R)) (k := R)
          (M := 𝟙_ (ModuleCat.{u} R)) P.map m) := fun m ↦ ⟨TopCat.singularCohomologyMap r m,
        by rw [← TopCat.singularCohomologyMap_comp r P.map m, hr₁, TopCat.singularCohomologyMap_id],
        by rw [← TopCat.singularCohomologyMap_comp P.map r m, hr₂, TopCat.singularCohomologyMap_id]⟩
      have hz : IsZero (P.singularCohomology (𝟙_ (ModuleCat.{u} R)) R
          (𝟙_ (ModuleCat.{u} R)) n) := by
        rcases n with _ | m
        · have hmono : Mono (P.singularCohomologyπ (𝟙_ (ModuleCat.{u} R)) R
              (𝟙_ (ModuleCat.{u} R)) 0) := inferInstance
          rw [IsZero.iff_id_eq_zero, ← cancel_mono (P.singularCohomologyπ (𝟙_ (ModuleCat.{u} R)) R
            (𝟙_ (ModuleCat.{u} R)) 0), TopPair.singularCohomologyπ_ofSubset_univ]; simp
        · have hδ : P.singularCohomologyδ (𝟙_ (ModuleCat.{u} R)) R (𝟙_ (ModuleCat.{u} R))
              m (m + 1) rfl = 0 := by
            have := hiso m
            rw [← cancel_epi (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{u} R)) (k := R)
              (M := 𝟙_ (ModuleCat.{u} R)) P.map m),
              P.singularCohomologyMap_comp_singularCohomologyδ (𝟙_ (ModuleCat.{u} R)) R
                (𝟙_ (ModuleCat.{u} R)) m (m + 1) rfl, Limits.comp_zero]
          exact (P.singularCohomology_exact_relative (𝟙_ (ModuleCat.{u} R)) R
            (𝟙_ (ModuleCat.{u} R)) m (m + 1) rfl).isZero_X₂ hδ
            (TopPair.singularCohomologyπ_ofSubset_univ _ _)
      exact ModuleCat.subsingleton_of_isZero hz }
/-- The ideal of *zero-divisors* of `X` with respect to a multiplicative pair cohomology theory
`h`: the kernel `ker(Δ^* : CohomologyRing (X × X) →+* CohomologyRing X)` of the diagonal pullback
on the cohomology ring of `X × X`. -/
def zeroDivisors (h : MultiplicativePairCohomologyTheory.{u}) (X : Type u) [TopologicalSpace X] :
    Set (h.CohomologyRing (X × X)) :=
  RingHom.ker (h.pullbackRingHom (diagMap X))
/-- A homogeneous element `DirectSum.of _ n x` lies in `zeroDivisors h X` if and only if
`h.pullback (diagMap X) (mapsTo_empty _ _) n x = 0`. -/
@[simp, grind =] theorem of_mem_zeroDivisors_iff (h : MultiplicativePairCohomologyTheory.{u})
    (X : Type u) [TopologicalSpace X] (n : ℕ) (x : h.H (X × X) ∅ n) :
    DirectSum.of (fun m : ℕ ↦ h.H (X × X) ∅ m) n x ∈ zeroDivisors h X ↔
      h.pullback (diagMap X) (Set.mapsTo_empty _ _) n x = 0 := by
  change h.pullbackRingHom (diagMap X) (DirectSum.of (fun m : ℕ ↦ h.H (X × X) ∅ m) n x) = 0 ↔ _
  rw [h.pullbackRingHom_of]
  exact ⟨fun h0 ↦ by simpa using congrArg (fun f ↦ f n) h0, fun h0 ↦ by rw [h0, map_zero]⟩
private lemma exists_lift_of_mem_ker_diag (h : MultiplicativePairCohomologyTheory.{u})
    {X : Type u} [TopologicalSpace X] {U : Set (X × X)} (hUopen : IsOpen U)
    (hU : (freePathEndpoints X).HasHomotopySectionOn U) {n : ℕ} (x : h.H (X × X) ∅ n)
    (hx : h.pullback (diagMap X) (Set.mapsTo_empty _ _) n x = 0) :
    ∃ y : h.H (X × X) U n,
      h.pullback (ContinuousMap.id (X × X)) (Set.mapsTo_empty _ U) n y = x := by
  refine h.exists_pullback_eq_of_pullback_subtypeVal_eq_zero hUopen n x ?_
  rw [h.pullback_eq_of_homotopic (homotopic_subtypeVal_diag_comp_fst_of_hasHomotopySectionOn hU) n,
    h.pullback_comp _ _ (Set.mapsTo_empty _ (∅ : Set X)) (Set.mapsTo_empty _ (∅ : Set (X × X))) n,
    AddMonoidHom.comp_apply, hx, map_zero]

private lemma exists_homogeneous_lift_prod (h : MultiplicativePairCohomologyTheory.{u})
    {X : Type u} [TopologicalSpace X] :
    ∀ (k : ℕ) (ds : Fin k → ℕ) (xs : ∀ i : Fin k, h.H (X × X) ∅ (ds i))
      (_ : ∀ i, h.pullback (diagMap X) (Set.mapsTo_empty _ _) (ds i) (xs i) = 0)
      (U : Fin k → Opens (X × X))
      (_ : ∀ i, (freePathEndpoints X).HasHomotopySectionOn (U i : Set (X × X))),
      ∃ (D : ℕ) (w : h.H (X × X) (⋃ i, (U i : Set (X × X))) D),
        (List.ofFn fun i : Fin k ↦ DirectSum.of (fun m : ℕ ↦ h.H (X × X) ∅ m) (ds i) (xs i)).prod =
          DirectSum.of (fun m : ℕ ↦ h.H (X × X) ∅ m) D
            (h.pullback (ContinuousMap.id (X × X))
              (Set.mapsTo_empty _ (⋃ i, (U i : Set (X × X)))) D w)
  | 0, _, _, _, U, _ => by
    rw [show (⋃ i : Fin 0, (U i : Set (X × X))) = ∅ by simp]
    refine ⟨0, h.one (X × X), ?_⟩
    simp only [List.ofFn_zero, List.prod_nil]
    have hid : h.pullback (ContinuousMap.id (X × X)) (Set.mapsTo_empty _ (∅ : Set (X × X))) 0
        (h.one (X × X)) = h.one (X × X) := by
      simpa using congrFun (congrArg DFunLike.coe (h.pullback_id (∅ : Set (X × X)) 0))
        (h.one (X × X))
    rw [hid]; rfl
  | k + 1, ds, xs, hxs, U, hU => by
    obtain ⟨w₀, hw₀⟩ := exists_lift_of_mem_ker_diag h (U 0).isOpen (hU 0) (xs 0) (hxs 0)
    obtain ⟨D', w', hw'⟩ := exists_homogeneous_lift_prod h k (fun i ↦ ds (Fin.succ i))
      (fun i ↦ xs (Fin.succ i)) (fun i ↦ hxs (Fin.succ i)) (fun i ↦ U (Fin.succ i))
      (fun i ↦ hU (Fin.succ i))
    let V : Set (X × X) := ⋃ i, (U (Fin.succ i) : Set (X × X))
    have hVopen : IsOpen V := isOpen_iUnion fun i ↦ (U (Fin.succ i)).isOpen
    let UAll : Set (X × X) := ⋃ i, (U i : Set (X × X))
    have hsub : Set.MapsTo (ContinuousMap.id (X × X)) UAll ((U 0 : Set (X × X)) ∪ V) := by
      intro q hq
      obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      induction i using Fin.cases with
      | zero => exact Or.inl hi
      | succ i => exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
    let w : h.H (X × X) UAll (ds 0 + D') :=
      h.pullback (ContinuousMap.id (X × X)) hsub (ds 0 + D') (h.mul (U 0).isOpen hVopen w₀ w')
    refine ⟨ds 0 + D', w, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, hw']
    have hpull : h.pullback (ContinuousMap.id (X × X)) (Set.mapsTo_empty _ UAll) (ds 0 + D') w =
        h.absMul (xs 0)
          (h.pullback (ContinuousMap.id (X × X)) (Set.mapsTo_empty _ V) D' w') := by
      have hcomp := congrFun (congrArg DFunLike.coe
        (h.pullback_comp (ContinuousMap.id (X × X)) (ContinuousMap.id (X × X))
          (Set.mapsTo_empty _ UAll) hsub (ds 0 + D')))
        (h.mul (U 0).isOpen hVopen w₀ w')
      simp only [AddMonoidHom.comp_apply] at hcomp
      have hnat := h.pullback_mul (ContinuousMap.id (X × X)) isOpen_empty isOpen_empty
        (U 0).isOpen hVopen (Set.mapsTo_empty _ (U 0 : Set (X × X)))
        (Set.mapsTo_empty _ V) w₀ w'
      rw [hw₀] at hnat
      have heq : h.pullback (ContinuousMap.id (X × X))
          (Set.mapsTo_empty _ UAll) (ds 0 + D') w =
          (by rw [empty_union] :
            h.H (X × X) (∅ ∪ ∅) (ds 0 + D') = h.H (X × X) ∅ (ds 0 + D')) ▸
            h.pullback (ContinuousMap.id (X × X))
              ((Set.mapsTo_empty _ (U 0 : Set (X × X))).union_union (Set.mapsTo_empty _ V))
              (ds 0 + D') (h.mul (U 0).isOpen hVopen w₀ w') := by
        dsimp only [w]; rw [← hcomp]
        have hdom : ∀ {S₁ S₂ : Set (X × X)} (hS : S₁ = S₂)
            (h₁ : Set.MapsTo (ContinuousMap.id (X × X)) S₁ ((U 0 : Set (X × X)) ∪ V))
            (h₂ : Set.MapsTo (ContinuousMap.id (X × X)) S₂ ((U 0 : Set (X × X)) ∪ V))
            (z : h.H (X × X) ((U 0 : Set (X × X)) ∪ V) (ds 0 + D')),
            h.pullback (ContinuousMap.id (X × X)) h₂ (ds 0 + D') z =
              ((congrArg (fun S ↦ h.H (X × X) S (ds 0 + D')) hS) ▸
                h.pullback (ContinuousMap.id (X × X)) h₁ (ds 0 + D') z) := by
          intro S₁ S₂ hS; subst hS; intros; rfl
        exact hdom (empty_union (∅ : Set (X × X))) _ _ _
      rw [heq, hnat]; rfl
    rw [hpull]
    exact DirectSum.of_mul_of (xs 0)
      (h.pullback (ContinuousMap.id (X × X)) (Set.mapsTo_empty _ V) D' w')

/-- **Farber's zero-divisors cup-length lower bound (axiomatic)**: for any multiplicative pair
cohomology theory `h` and any topological space `X`, the nilpotency index of the ideal of
zero-divisors `zeroDivisors h X` in `h.CohomologyRing (X × X)` is bounded above by
`topologicalComplexityCount X`. -/
theorem nilpotencyIndex_zeroDivisors_le_topologicalComplexityCount
    (h : MultiplicativePairCohomologyTheory.{u}) (X : Type u) [TopologicalSpace X] :
    nilpotencyIndex (zeroDivisors h X) ≤ topologicalComplexityCount X := by
  classical
  cases htc : topologicalComplexityCount X with
  | top => exact le_top
  | coe r =>
    obtain ⟨c⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq htc
    rw [nilpotencyIndex_le_iff]
    intro l hlen hl
    have hcover : (⋃ i, (c.opens i : Set (X × X))) = Set.univ :=
      eq_univ_of_forall fun q ↦ c.subset_iUnion (mem_univ q)
    have hhom_vanish : ∀ (ds : Fin r → ℕ) (xs : ∀ i : Fin r, h.H (X × X) ∅ (ds i)),
        (∀ i, h.pullback (diagMap X) (Set.mapsTo_empty _ _) (ds i) (xs i) = 0) →
        (List.ofFn fun i : Fin r ↦ DirectSum.of (fun m : ℕ ↦ h.H (X × X) ∅ m) (ds i) (xs i)).prod =
          0 := by
      intro ds xs hxs
      obtain ⟨D, w, hw⟩ :=
        exists_homogeneous_lift_prod h r ds xs hxs c.opens c.hasHomotopySection
      rw [hw]
      have hw0 : w = 0 := by
        have hsub : Subsingleton (h.H (X × X) (⋃ i, (c.opens i : Set (X × X))) D) := by
          rw [hcover]; exact h.subsingleton_univ (X × X) D
        exact Subsingleton.elim w 0
      rw [hw0, map_zero, map_zero]
    have hspan : ∀ (l' : List (h.CohomologyRing (X × X))), (∀ u ∈ l', u ∈ zeroDivisors h X) →
        l'.prod ∈ AddSubmonoid.closure {z : h.CohomologyRing (X × X) | ∃ (ds : Fin l'.length → ℕ)
          (xs : ∀ i : Fin l'.length, h.H (X × X) ∅ (ds i)),
          (∀ i, h.pullback (diagMap X) (Set.mapsTo_empty _ _) (ds i) (xs i) = 0) ∧
          z = (List.ofFn fun i : Fin l'.length ↦
            DirectSum.of (fun m : ℕ ↦ h.H (X × X) ∅ m) (ds i) (xs i)).prod} := by
      intro l' hl'
      induction l' with
      | nil =>
        simp only [List.prod_nil, List.length_nil]
        exact AddSubmonoid.subset_closure ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
      | cons u us ih =>
        rw [List.prod_cons]
        have hu : u ∈ zeroDivisors h X := hl' u (List.mem_cons_self ..)
        have hus := ih fun v hv ↦ hl' v (List.mem_cons_of_mem u hv)
        rw [← DirectSum.sum_support_of u, Finset.sum_mul]
        refine sum_mem fun d hd ↦ ?_
        have hd0 : h.pullback (diagMap X) (Set.mapsTo_empty _ _) d (u d) = 0 :=
          (of_mem_zeroDivisors_iff h X d (u d)).mp (by
            change h.pullbackRingHom (diagMap X)
              (DirectSum.of (fun m : ℕ ↦ h.H (X × X) ∅ m) d (u d)) = 0
            rw [h.pullbackRingHom_of]
            have hcomp : (h.pullbackRingHom (diagMap X) u) d = 0 := by
              rw [show h.pullbackRingHom (diagMap X) u = 0 from hu]; exact DirectSum.zero_apply d
            have hsupp : (h.pullbackRingHom (diagMap X) u) d =
                h.pullback (diagMap X) (Set.mapsTo_empty _ _) d (u d) := by
              conv_lhs => rw [← DirectSum.sum_support_of u]
              rw [map_sum]
              have hsum_eval : ∀ (s : Finset ℕ) (g : ℕ → h.CohomologyRing X),
                  (∑ i ∈ s, g i) d = ∑ i ∈ s, g i d := fun s g ↦ by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih => simp [Finset.sum_insert ha, ih]
              rw [hsum_eval]; simp only [h.pullbackRingHom_of]
              rw [Finset.sum_eq_single d (fun x _ hxd ↦ DirectSum.of_eq_of_ne x d _ hxd.symm)
                (fun hd' ↦ absurd hd hd'), DirectSum.of_eq_same]
            rw [hsupp] at hcomp; rw [hcomp, map_zero])
        refine AddSubmonoid.closure_induction
          (motive := fun y _ ↦ DirectSum.of (fun m : ℕ ↦ h.H (X × X) ∅ m) d (u d) * y ∈
            AddSubmonoid.closure _) ?_ (by simp) (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by
              rw [mul_add]; exact add_mem hy₁ hy₂) hus
        rintro _ ⟨ds, xs, hxs, rfl⟩
        refine AddSubmonoid.subset_closure ⟨Fin.cons d ds, Fin.cons (u d) xs, ?_, ?_⟩
        · intro i; induction i using Fin.cases with
          | zero => exact hd0
          | succ i => exact hxs i
        · rw [List.ofFn_succ]; rfl
    have hmem := hspan l hl; subst hlen
    refine AddSubmonoid.closure_induction (motive := fun y _ ↦ y = 0) ?_ rfl
      (fun _ _ _ _ hy₁ hy₂ ↦ by rw [hy₁, hy₂, add_zero]) hmem
    rintro _ ⟨ds, xs, hxs, rfl⟩; exact hhom_vanish ds xs hxs
end AxiomaticCohomology
/-! ### 4. Topological Complexity of Odd and Even Spheres -/
section Spheres
attribute [local instance 2000] ModuleCat.instLinear
local instance instMonoidalLinearIntModuleCat : MonoidalLinear ℤ (ModuleCat.{0} ℤ) where
  whiskerLeft_smul X _ _ r f := by ext; simp
  smul_whiskerRight r _ _ f X := by ext; simp
private def oddSphereSwapIdx (m : ℕ) (i : Fin (2 * m)) : Fin (2 * m) :=
  if h : (i : ℕ) % 2 = 0 then ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
  else ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

private noncomputable def oddSphereSwapLinear (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (2 * m) ↦
        if (i : ℕ) % 2 = 0 then -x (oddSphereSwapIdx m i) else x (oddSphereSwapIdx m i)
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by
        by_cases h : (i : ℕ) % 2 = 0 <;>
          simp only [h, ↓reduceIte, PiLp.add_apply, neg_add_rev]; exact add_comm _ _
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ by
        by_cases h : (i : ℕ) % 2 = 0 <;> simp [h] }

private theorem oddSphereSwapLinear_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m)))
    (i : Fin (2 * m)) :
    oddSphereSwapLinear m x i =
      if (i : ℕ) % 2 = 0 then -x (oddSphereSwapIdx m i) else x (oddSphereSwapIdx m i) := rfl
private lemma sum_fin_two_mul_eq_sum_range (m : ℕ) (g : Fin (2 * m) → ℝ) :
    ∑ i : Fin (2 * m), g i =
      ∑ i ∈ Finset.range (2 * m), if hi : i < 2 * m then g ⟨i, hi⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
private lemma sum_range_two_mul (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
private lemma norm_oddSphereSwapLinear (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    ‖oddSphereSwapLinear m x‖ = ‖x‖ := by
  have hsq : ‖oddSphereSwapLinear m x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [sum_fin_two_mul_eq_sum_range, sum_fin_two_mul_eq_sum_range,
      sum_range_two_mul, sum_range_two_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt₁ : 2 * k < 2 * m := by have := Finset.mem_range.mp hk; omega
    have hlt₂ : 2 * k + 1 < 2 * m := by have := Finset.mem_range.mp hk; omega
    simp only [hlt₁, hlt₂, ↓reduceDIte]
    change (oddSphereSwapLinear m x ⟨2 * k, hlt₁⟩) ^ 2 +
        (oddSphereSwapLinear m x ⟨2 * k + 1, hlt₂⟩) ^ 2 =
      (x ⟨2 * k, hlt₁⟩) ^ 2 + (x ⟨2 * k + 1, hlt₂⟩) ^ 2
    simp only [oddSphereSwapLinear_apply, oddSphereSwapIdx, show (2 * k) % 2 = 0 by omega,
      show ¬ ((2 * k + 1) % 2 = 0) by omega, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]; ring
  nlinarith [norm_nonneg (oddSphereSwapLinear m x), norm_nonneg x]
private lemma inner_oddSphereSwapLinear (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    @inner ℝ _ _ x (oddSphereSwapLinear m x) = 0 := by
  rw [PiLp.inner_apply, sum_fin_two_mul_eq_sum_range, sum_range_two_mul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hlt₁ : 2 * k < 2 * m := by have := Finset.mem_range.mp hk; omega
  have hlt₂ : 2 * k + 1 < 2 * m := by have := Finset.mem_range.mp hk; omega
  simp only [hlt₁, hlt₂, ↓reduceDIte]
  change @inner ℝ _ _ (x ⟨2 * k, hlt₁⟩) (oddSphereSwapLinear m x ⟨2 * k, hlt₁⟩) +
    @inner ℝ _ _ (x ⟨2 * k + 1, hlt₂⟩) (oddSphereSwapLinear m x ⟨2 * k + 1, hlt₂⟩) = 0
  simp only [oddSphereSwapLinear_apply, oddSphereSwapIdx, show (2 * k) % 2 = 0 by omega,
    show ¬ ((2 * k + 1) % 2 = 0) by omega, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel,
    RCLike.inner_apply, conj_trivial]; ring
/-- Non-vanishing continuous unit tangent vector field on the odd sphere
`S^{2m-1} ⊆ EuclideanSpace ℝ (Fin (2 * m))`, pairing coordinates `(x_{2k}, x_{2k+1})` to
`(-x_{2k+1}, x_{2k})`. -/
private noncomputable def oddSphereTangentField (m : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1) where
  toFun a := ⟨WithLp.toLp 2 fun i : Fin (2 * m) ↦
    if h : (i : ℕ) % 2 = 0 then
      -(a : EuclideanSpace ℝ (Fin (2 * m))) ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
    else (a : EuclideanSpace ℝ (Fin (2 * m))) ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩, by
    have heq : (WithLp.toLp 2 fun i : Fin (2 * m) ↦
        if h : (i : ℕ) % 2 = 0 then
          -(a : EuclideanSpace ℝ (Fin (2 * m))) ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
        else (a : EuclideanSpace ℝ (Fin (2 * m))) ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) =
        oddSphereSwapLinear m (a : EuclideanSpace ℝ (Fin (2 * m))) := by
      ext i; by_cases h : (i : ℕ) % 2 = 0 <;> simp [oddSphereSwapLinear, oddSphereSwapIdx, h]
    rw [heq, mem_sphere_zero_iff_norm, norm_oddSphereSwapLinear]
    exact mem_sphere_zero_iff_norm.mp a.property⟩
  continuous_toFun := by
    have hfun : (fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ↦
        (WithLp.toLp 2 fun i : Fin (2 * m) ↦
          if h : (i : ℕ) % 2 = 0 then
            -(a : EuclideanSpace ℝ (Fin (2 * m))) ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
          else (a : EuclideanSpace ℝ (Fin (2 * m))) ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩)) =
        fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ↦
          oddSphereSwapLinear m (a : EuclideanSpace ℝ (Fin (2 * m))) := by
      ext a i; by_cases h : (i : ℕ) % 2 = 0 <;> simp [oddSphereSwapLinear, oddSphereSwapIdx, h]
    have hcont : Continuous (fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ↦
        oddSphereSwapLinear m (a : EuclideanSpace ℝ (Fin (2 * m)))) :=
      (oddSphereSwapLinear m).continuous.comp continuous_subtypeVal
    exact (hfun ▸ hcont).subtype_mk _
/-- At every point `a` of `S^{2m-1}`, `oddSphereTangentField m a` is orthogonal to `a`. -/
private theorem inner_oddSphereTangentField_eq_zero (m : ℕ)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1) :
    @inner ℝ _ _ (a : EuclideanSpace ℝ (Fin (2 * m)))
      (oddSphereTangentField m a : EuclideanSpace ℝ (Fin (2 * m))) = 0 := by
  have heq : (oddSphereTangentField m a : EuclideanSpace ℝ (Fin (2 * m))) =
      oddSphereSwapLinear m (a : EuclideanSpace ℝ (Fin (2 * m))) := by
    ext i
    by_cases h : (i : ℕ) % 2 = 0 <;>
      simp [oddSphereTangentField, oddSphereSwapLinear, oddSphereSwapIdx, h]
  rw [heq]; exact inner_oddSphereSwapLinear m a
/-- First open set `U₁ = {(a, b) ∈ S^{2m-1} × S^{2m-1} | a ≠ -b}` of the canonical 2-set motion
planner on an odd sphere. -/
private def oddSphereOpen1 (m : ℕ) :
    Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1) where
  carrier := {p | p.1 ≠ -p.2}
  is_open' := isOpen_ne_fun continuous_fst (continuous_neg.comp continuous_snd)
/-- Second open set `U₂ = {(a, b) ∈ S^{2m-1} × S^{2m-1} | a ≠ b}` of the canonical 2-set motion
planner on an odd sphere. -/
private def oddSphereOpen2 (m : ℕ) :
    Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1) where
  carrier := {p | p.1 ≠ p.2}
  is_open' := isOpen_ne_fun continuous_fst continuous_snd
/-- Membership characterization for `oddSphereOpen1 m`. -/
private lemma mem_oddSphereOpen1_iff {m : ℕ}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1} :
    p ∈ oddSphereOpen1 m ↔ p.1 ≠ -p.2 := Iff.rfl
/-- Membership characterization for `oddSphereOpen2 m`. -/
private lemma mem_oddSphereOpen2_iff {m : ℕ}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1} :
    p ∈ oddSphereOpen2 m ↔ p.1 ≠ p.2 := Iff.rfl
/-- `oddSphereOpen1 m` and `oddSphereOpen2 m` cover `S^{2m-1} × S^{2m-1}`. -/
private theorem oddSphereOpen1_union_oddSphereOpen2 (m : ℕ) :
    (oddSphereOpen1 m : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1)) ∪
    (oddSphereOpen2 m : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1)) = univ := by
  ext p; simp only [mem_union, SetLike.mem_coe, mem_oddSphereOpen1_iff, mem_oddSphereOpen2_iff,
    mem_univ, iff_true]
  by_cases h : p.1 = p.2
  · left; rw [h]; exact ne_neg_of_mem_unit_sphere ℝ p.2
  · right; exact h
private lemma oddSphere_convex_ne_zero {m : ℕ}
    {a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1} (hab : a ≠ -b) (t : I) :
    (1 - (t : ℝ)) • (a : EuclideanSpace ℝ (Fin (2 * m))) +
      (t : ℝ) • (b : EuclideanSpace ℝ (Fin (2 * m))) ≠ 0 := by
  intro h0
  have ha : ‖(a : EuclideanSpace ℝ (Fin (2 * m)))‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  have hb : ‖(b : EuclideanSpace ℝ (Fin (2 * m)))‖ = 1 := mem_sphere_zero_iff_norm.mp b.property
  have heq : (1 - (t : ℝ)) • (a : EuclideanSpace ℝ (Fin (2 * m))) =
      (-(t : ℝ)) • (b : EuclideanSpace ℝ (Fin (2 * m))) := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
  have hnorm : |1 - (t : ℝ)| = |-(t : ℝ)| := by
    have hn := congrArg norm heq; simpa [norm_smul, ha, hb] using hn
  rw [abs_of_nonneg (sub_nonneg.mpr t.property.2), abs_neg, abs_of_nonneg t.property.1] at hnorm
  have ht : (t : ℝ) = 1 / 2 := by linarith
  rw [ht] at h0
  have hsum : (1 / 2 : ℝ) •
      ((a : EuclideanSpace ℝ (Fin (2 * m))) + (b : EuclideanSpace ℝ (Fin (2 * m)))) = 0 := by
    convert h0 using 1; module
  exact hab (Subtype.ext (eq_neg_of_add_eq_zero_left
    ((smul_eq_zero.mp hsum).resolve_left (by norm_num))))
/-- Normalized shortest-geodesic local motion planner on `oddSphereOpen1 m = {(a, b) | a ≠ -b}`. -/
private noncomputable def oddSphereLocalAlg1 (m : ℕ) :
    C(oddSphereOpen1 m, C(I, Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1)) where
  toFun q :=
    { toFun := fun t ↦
        ⟨‖(1 - (t : ℝ)) • (q.val.1 : EuclideanSpace ℝ (Fin (2 * m))) +
            (t : ℝ) • (q.val.2 : EuclideanSpace ℝ (Fin (2 * m)))‖⁻¹ •
          ((1 - (t : ℝ)) • (q.val.1 : EuclideanSpace ℝ (Fin (2 * m))) +
            (t : ℝ) • (q.val.2 : EuclideanSpace ℝ (Fin (2 * m)))), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
          exact inv_mul_cancel₀
            (norm_ne_zero_iff.mpr (oddSphere_convex_ne_zero
                (mem_oddSphereOpen1_iff.mp q.property) t))⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hcont : Continuous fun t : I ↦
            (1 - (t : ℝ)) • (q.val.1 : EuclideanSpace ℝ (Fin (2 * m))) +
              (t : ℝ) • (q.val.2 : EuclideanSpace ℝ (Fin (2 * m))) := by fun_prop
        exact (hcont.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr
          (oddSphere_convex_ne_zero (mem_oddSphereOpen1_iff.mp q.property) t)).smul hcont }
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk ?_ _)
    have hcont : Continuous fun p : oddSphereOpen1 m × I ↦
        (1 - (p.2 : ℝ)) • (p.1.val.1 : EuclideanSpace ℝ (Fin (2 * m))) +
          (p.2 : ℝ) • (p.1.val.2 : EuclideanSpace ℝ (Fin (2 * m))) := by fun_prop
    exact (hcont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr
      (oddSphere_convex_ne_zero (mem_oddSphereOpen1_iff.mp p.1.property) p.2)).smul hcont
private theorem oddSphereLocalAlg1_apply_zero (m : ℕ) (q : oddSphereOpen1 m) :
    oddSphereLocalAlg1 m q 0 = q.val.1 := by
  ext; simp [oddSphereLocalAlg1, mem_sphere_zero_iff_norm.mp q.val.1.property]
private theorem oddSphereLocalAlg1_apply_one (m : ℕ) (q : oddSphereOpen1 m) :
    oddSphereLocalAlg1 m q 1 = q.val.2 := by
  ext; simp [oddSphereLocalAlg1, mem_sphere_zero_iff_norm.mp q.val.2.property]
/-- Great-circle antipodal path `t ↦ cos(π t) a + sin(π t) w(a)` from `a` to `-a` on `S^{2m-1}`
using `oddSphereTangentField m`. -/
private noncomputable def oddSphereAntipodalPath (m : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1,
      C(I, Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1)) where
  toFun a :=
    { toFun := fun t ↦
        ⟨Real.cos (Real.pi * (t : ℝ)) • (a : EuclideanSpace ℝ (Fin (2 * m))) +
          Real.sin (Real.pi * (t : ℝ)) •
            (oddSphereTangentField m a : EuclideanSpace ℝ (Fin (2 * m))), by
          rw [mem_sphere_zero_iff_norm]
          have hsq : ‖Real.cos (Real.pi * (t : ℝ)) • (a : EuclideanSpace ℝ (Fin (2 * m))) +
              Real.sin (Real.pi * (t : ℝ)) •
                (oddSphereTangentField m a : EuclideanSpace ℝ (Fin (2 * m)))‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              mem_sphere_zero_iff_norm.mp a.property,
              mem_sphere_zero_iff_norm.mp (oddSphereTangentField m a).property,
              inner_smul_left, inner_smul_right, inner_oddSphereTangentField_eq_zero m a]
            simp only [mul_one, conj_trivial, mul_zero, sq_abs]
            linear_combination Real.cos_sq_add_sin_sq (Real.pi * (t : ℝ))
          nlinarith [norm_nonneg (Real.cos (Real.pi * (t : ℝ)) •
            (a : EuclideanSpace ℝ (Fin (2 * m))) + Real.sin (Real.pi * (t : ℝ)) •
              (oddSphereTangentField m a : EuclideanSpace ℝ (Fin (2 * m))))]⟩
      continuous_toFun := by refine Continuous.subtype_mk ?_ _; fun_prop }
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk ?_ _)
    fun_prop
private theorem oddSphereAntipodalPath_apply_zero (m : ℕ)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1) :
    oddSphereAntipodalPath m a 0 = a := by ext; simp [oddSphereAntipodalPath]
private theorem oddSphereAntipodalPath_apply_one (m : ℕ)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1) :
    oddSphereAntipodalPath m a 1 = -a := by ext; simp [oddSphereAntipodalPath]
private def oddSphereFirstHalf (t : I) : I :=
  ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.property.1]), min_le_left _ _⟩
private def oddSphereSecondHalf (t : I) : I :=
  ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.property.2])⟩
private lemma oddSphereFirstHalf_zero : oddSphereFirstHalf 0 = 0 := by
  ext; simp [oddSphereFirstHalf]
private lemma oddSphereSecondHalf_one : oddSphereSecondHalf 1 = 1 := by
  ext; norm_num [oddSphereSecondHalf]
private lemma oddSphereFirstHalf_half {t : I} (ht : (t : ℝ) = 1 / 2) :
    oddSphereFirstHalf t = 1 := by ext; simp [oddSphereFirstHalf, ht]
private lemma oddSphereSecondHalf_half {t : I} (ht : (t : ℝ) = 1 / 2) :
    oddSphereSecondHalf t = 0 := by ext; simp [oddSphereSecondHalf, ht]
private noncomputable def oddSphereLocalAlg2Uncurried (m : ℕ) :
    C(oddSphereOpen2 m × I, Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1) where
  toFun p :=
    let q' : oddSphereOpen1 m :=
      ⟨(-p.1.val.1, p.1.val.2), fun h ↦ mem_oddSphereOpen2_iff.mp p.1.property (neg_inj.mp h)⟩
    if (p.2 : ℝ) ≤ 1 / 2 then oddSphereAntipodalPath m p.1.val.1 (oddSphereFirstHalf p.2)
    else oddSphereLocalAlg1 m q' (oddSphereSecondHalf p.2)
  continuous_toFun := by
    let toOpen1 : C(oddSphereOpen2 m, oddSphereOpen1 m) :=
      ⟨fun q ↦ ⟨(-q.val.1, q.val.2), fun h ↦ mem_oddSphereOpen2_iff.mp q.property
          (neg_inj.mp h)⟩, by fun_prop⟩
    let val : oddSphereOpen2 m × I → EuclideanSpace ℝ (Fin (2 * m)) := fun p ↦
      if (p.2 : ℝ) ≤ 1 / 2 then
        (oddSphereAntipodalPath m p.1.val.1 (oddSphereFirstHalf p.2) : EuclideanSpace ℝ (Fin
            (2 * m)))
      else
        (oddSphereLocalAlg1 m (toOpen1 p.1) (oddSphereSecondHalf p.2) :
          EuclideanSpace ℝ (Fin (2 * m)))
    have hval_cont : Continuous val := by
      refine Continuous.if_le ?_ ?_ (continuous_subtypeVal.comp continuous_snd) continuous_const
        fun p hp ↦ ?_
      · exact continuous_subtypeVal.comp (continuous_eval.comp
          (((oddSphereAntipodalPath m).continuous.comp
            (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))).prodMk
            (Continuous.subtype_mk (continuous_const.min (continuous_const.mul
              (continuous_subtypeVal.comp continuous_snd))) _)))
      · exact continuous_subtypeVal.comp (continuous_eval.comp
          (((oddSphereLocalAlg1 m).continuous.comp
            (toOpen1.continuous.comp continuous_fst)).prodMk
            (Continuous.subtype_mk (continuous_const.max ((continuous_const.mul
              (continuous_subtypeVal.comp continuous_snd)).sub continuous_const)) _)))
      · rw [oddSphereFirstHalf_half hp, oddSphereSecondHalf_half hp,
          oddSphereAntipodalPath_apply_one, oddSphereLocalAlg1_apply_zero]; rfl
    have hfun : (fun p : oddSphereOpen2 m × I ↦
        let q' : oddSphereOpen1 m :=
          ⟨(-p.1.val.1, p.1.val.2), fun h ↦ mem_oddSphereOpen2_iff.mp p.1.property (neg_inj.mp h)⟩
        if (p.2 : ℝ) ≤ 1 / 2 then oddSphereAntipodalPath m p.1.val.1 (oddSphereFirstHalf p.2)
        else oddSphereLocalAlg1 m q' (oddSphereSecondHalf p.2)) =
        fun p ↦ ⟨val p, by dsimp only [val]; split_ifs <;> exact Subtype.prop _⟩ := by
      ext p; dsimp only [val, toOpen1]; split_ifs <;> rfl
    rw [hfun]; exact hval_cont.subtype_mk _
/-- Continuous local motion planner on `oddSphereOpen2 m = {(a, b) | a ≠ b}` obtained by moving `a`
to `-a` along `oddSphereAntipodalPath m` and then from `-a` to `b` via `oddSphereLocalAlg1 m`. -/
private noncomputable def oddSphereLocalAlg2 (m : ℕ) :
    C(oddSphereOpen2 m, C(I, Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1)) where
  toFun q :=
    { toFun := fun t ↦
        let q' : oddSphereOpen1 m :=
          ⟨(-q.val.1, q.val.2), fun h ↦ mem_oddSphereOpen2_iff.mp q.property (neg_inj.mp h)⟩
        let t1 : I :=
          ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.property.1]), min_le_left _ _⟩
        let t2 : I :=
          ⟨max 0 (2 * (t : ℝ) -
              1), le_max_left _ _, max_le zero_le_one (by linarith [t.property.2])⟩
        if (t : ℝ) ≤ 1 / 2 then oddSphereAntipodalPath m q.val.1 t1
        else oddSphereLocalAlg1 m q' t2
      continuous_toFun := by
        convert ((oddSphereLocalAlg2Uncurried m).curry q).continuous; ext; rfl }
  continuous_toFun := by
    convert (oddSphereLocalAlg2Uncurried m).curry.continuous; ext; rfl
private theorem oddSphereLocalAlg2_apply_zero (m : ℕ) (q : oddSphereOpen2 m) :
    oddSphereLocalAlg2 m q 0 = q.val.1 := by
  have heq : oddSphereLocalAlg2 m q 0 = oddSphereLocalAlg2Uncurried m (q, 0) := rfl
  rw [heq]; simp [oddSphereLocalAlg2Uncurried, oddSphereFirstHalf_zero,
    oddSphereAntipodalPath_apply_zero]
private theorem oddSphereLocalAlg2_apply_one (m : ℕ) (q : oddSphereOpen2 m) :
    oddSphereLocalAlg2 m q 1 = q.val.2 := by
  have heq : oddSphereLocalAlg2 m q 1 = oddSphereLocalAlg2Uncurried m (q, 1) := rfl
  rw [heq]; simp [oddSphereLocalAlg2Uncurried, oddSphereSecondHalf_one,
    oddSphereLocalAlg1_apply_one]; norm_num
/-- **Exact topological complexity of odd spheres**: for `m ≥ 1`, the unit sphere `S^{2m-1}` in
`EuclideanSpace ℝ (Fin (2 * m))` has unnormalized topological complexity count `2` (equivalently,
normalized topological complexity `1`). -/
theorem topologicalComplexityCount_odd_sphere {m : ℕ} (hm : 1 ≤ m) :
    topologicalComplexityCount (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1) = 2 := by
  let E := EuclideanSpace ℝ (Fin (2 * m))
  let S := Metric.sphere (0 : E) 1
  have hne_E : Nontrivial E := ⟨⟨WithLp.toLp 2 fun _ ↦ 0, WithLp.toLp 2 fun _ ↦ 1,
    fun h ↦ zero_ne_one (congrArg (fun v : E ↦ v ⟨0, by omega⟩) h)⟩⟩
  have : Nonempty S := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine le_antisymm ?_ ?_
  · refine le_trans (SectionalCover.sectionalCategoryCount_le (p := freePathEndpoints S) (n := 2)
      { opens := ![oddSphereOpen1 m, oddSphereOpen2 m]
        subset_iUnion := fun p _ ↦ by
          rcases (show p ∈ (oddSphereOpen1 m : Set _) ∪ (oddSphereOpen2 m : Set _) by
            rw [oddSphereOpen1_union_oddSphereOpen2]; exact mem_univ p) with h1 | h2
          · exact mem_iUnion.mpr ⟨0, h1⟩
          · exact mem_iUnion.mpr ⟨1, h2⟩
        hasHomotopySection := fun i : Fin 2 ↦ by
          rw [hasHomotopySectionOn_freePathEndpoints_iff]
          fin_cases i
          · exact ⟨oddSphereLocalAlg1 m, fun q ↦
              ⟨oddSphereLocalAlg1_apply_zero m q, oddSphereLocalAlg1_apply_one m q⟩⟩
          · exact ⟨oddSphereLocalAlg2 m, fun q ↦
              ⟨oddSphereLocalAlg2_apply_zero m q, oddSphereLocalAlg2_apply_one m q⟩⟩ }) le_rfl
  · have h1 : (1 : ℕ∞) ≤ topologicalComplexity S := by
      rw [Order.one_le_iff_pos, pos_iff_ne_zero, ne_eq, topologicalComplexity_eq_zero_iff]
      exact not_contractibleSpace_sphere (E := E)
    rw [topologicalComplexityCount_eq_topologicalComplexity_add_one]
    exact add_le_add_left h1 1
private lemma singularKronecker_singularCup_fst_snd_eq_one (X : TopCat.{0})
    (R : Type) [CommRing R] {p : ℕ}
    (θ : X.singularCohomology (𝟙_ (ModuleCat.{0} R)) R (𝟙_ (ModuleCat.{0} R)) p)
    (γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) p).obj
      (𝟙_ (ModuleCat.{0} R))).obj X)
    (hθγ : (ConcreteCategory.hom (X.singularKronecker (k := R) p θ)) γ = 1) :
    ∃ z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (p + p)).obj
        (𝟙_ (ModuleCat.{0} R))).obj (X ⊗ X),
      (ConcreteCategory.hom ((X ⊗ X).singularKronecker (k := R) (p + p)
        ((X ⊗ X).singularCup R (λ_ _).inv (λ_ _).hom p p (p + p) rfl
          (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) p θ)
          (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(X × X, X))) p θ))))
        z = 1 := by
  have hfst : (TopCat.ofHom (ContinuousMap.fst : C(X × X, X)) : X ⊗ X ⟶ X) =
      CartesianMonoidalCategory.fst X X := TopCat.ext fun _ ↦ rfl
  have hsnd : (TopCat.ofHom (ContinuousMap.snd : C(X × X, X)) : X ⊗ X ⟶ X) =
      CartesianMonoidalCategory.snd X X := TopCat.ext fun _ ↦ rfl
  refine ⟨((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (p + p)).map
      (λ_ (𝟙_ (ModuleCat.{0} R))).hom).app (X ⊗ X)
    (TopCat.singularHomologyCross X X (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))
      p p (p + p) rfl (γ ⊗ₜ γ)), ?_⟩
  rw [hfst, hsnd]
  exact (TopCat.singularKronecker_singularCup_fst_snd_singularHomologyCross X X rfl θ θ γ γ).trans
    (by rw [hθγ, mul_one])
/-- **Lower bound for topological complexity of even spheres**: for `k ≥ 1`, the unit sphere
`S^{2k}` in `EuclideanSpace ℝ (Fin (2 * k + 1))` has unnormalized topological complexity count at
least `3` (equivalently, normalized topological complexity at least `2`). -/
theorem three_le_topologicalComplexityCount_even_sphere {k : ℕ} (hk : 1 ≤ k) :
    3 ≤ topologicalComplexityCount (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) := by
  let n := 2 * k - 1
  have hn : n + 1 = 2 * k := by omega
  let X := TopCat.sphere.{0} (n + 1)
  have hulift :
      topologicalComplexityCount (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) =
        topologicalComplexityCount (TopCat.sphere.{0} (2 * k)) :=
    Homeomorph.ulift.toHomotopyEquiv.topologicalComplexityCount_eq.symm
  rw [hulift, congrArg TopCat.sphere.{0} hn.symm]
  let θ := singularCohomologyTopCatSphereGenerator ℤ n
  let a₁ := TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) (n + 1) θ
  let a₂ := TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(X × X, X))) (n + 1) θ
  let u := a₁ - a₂
  have hu : TopCat.singularCohomologyMap (TopCat.ofHom (diagMap X)) (n + 1) u = 0 := by
    have hdiag₁ : TopCat.ofHom (diagMap X) ≫
        TopCat.ofHom (ContinuousMap.fst : C(X × X, X)) = 𝟙 (TopCat.of X) := rfl
    have hdiag₂ : TopCat.ofHom (diagMap X) ≫
        TopCat.ofHom (ContinuousMap.snd : C(X × X, X)) = 𝟙 (TopCat.of X) := rfl
    dsimp only [u, a₁, a₂]
    rw [map_sub, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp,
      hdiag₁, hdiag₂, TopCat.singularCohomologyMap_id, sub_self]
  let cupProd {p q : ℕ} (x : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) p) (y : (TopCat.of (X × X)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q) :=
    (TopCat.of (X × X)).singularCup ℤ (λ_ _).inv (λ_ _).hom p q (p + q) rfl x y
  have hself : ∀ (f : C(X × X, X)),
      cupProd (TopCat.singularCohomologyMap (TopCat.ofHom f) (n + 1) θ)
        (TopCat.singularCohomologyMap (TopCat.ofHom f) (n + 1) θ) = 0 := by
    intro f; dsimp only [cupProd]; rw [TopCat.singularCup_naturality]
    have hsub : Subsingleton ((TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) ((n + 1) + (n + 1))) := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_topCatSphere_of_ne ℤ (ModuleCat.of ℤ ℤ) (n + 1)
        ((n + 1) + n) (by omega))
    rw [Subsingleton.elim ((TopCat.of X).singularCup ℤ (λ_ _).inv (λ_ _).hom
      (n + 1) (n + 1) ((n + 1) + (n + 1)) rfl θ θ) 0, map_zero]
  have hcomm : cupProd a₂ a₁ = cupProd a₁ a₂ := by
    dsimp only [cupProd]
    rw [TopCat.singularCup_gradedComm_tensorUnit (TopCat.of (X × X)) ℤ
      (by rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.id_comp])
      rfl a₁ a₂]
    have heven : Even ((n + 1) * (n + 1)) := by rw [hn]; exact ⟨2 * k * k, by ring⟩
    rw [heven.neg_one_pow, one_smul]
  have huSq_eq : cupProd u u = -((2 : ℤ) • cupProd a₁ a₂) := by
    dsimp only [u, cupProd]; rw [map_sub]; simp only [LinearMap.sub_apply, map_sub]
    change (cupProd a₁ a₁ - cupProd a₂ a₁) - (cupProd a₁ a₂ - cupProd a₂ a₂) =
      -((2 : ℤ) • cupProd a₁ a₂)
    rw [hself _, hself _, hcomm]; abel
  have huSq_ne : cupProd u u ≠ 0 := by
    obtain ⟨z, hz⟩ := singularKronecker_singularCup_fst_snd_eq_one X ℤ θ
      (singularHomologyTopCatSphereGenerator ℤ n)
      (singularKronecker_singularCohomologyTopCatSphereGenerator ℤ n)
    let evalZ : (TopCat.of (X × X)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) ((n + 1) + (n + 1)) → ℤ :=
      fun c ↦ (ConcreteCategory.hom ((TopCat.of (X × X)).singularKronecker (k := ℤ)
        ((n + 1) + (n + 1)) c)) z
    have h0_eval : evalZ 0 = 0 := by simp only [evalZ, LinearMap.map_zero, ModuleCat.hom_zero]; rfl
    have h2_eval : evalZ (-((2 : ℤ) • cupProd a₁ a₂)) =
        -(evalZ (cupProd a₁ a₂) + evalZ (cupProd a₁ a₂)) := by
      simp only [evalZ, LinearMap.map_neg, two_zsmul, LinearMap.map_add,
        ModuleCat.hom_neg, ModuleCat.hom_add]; rfl
    intro h0; have hk0 := congrArg evalZ (h0.symm.trans huSq_eq)
    rw [h0_eval, h2_eval, show evalZ (cupProd a₁ a₂) = 1 from hz] at hk0; norm_num at hk0
  exact natCast_add_one_le_topologicalComplexityCount_of_singularCup_ne_zero
    (.cup (by omega) rfl u hu (.single (by omega) u hu)) huSq_ne
end Spheres
end TopologicalComplexity
