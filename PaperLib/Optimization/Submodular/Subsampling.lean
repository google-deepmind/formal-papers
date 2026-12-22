module

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import PaperLib.Optimization.Combinatorial.LovaszExtension

/-!
# Submodular Subsampling, Ordered Marginal Gains, and Linear Set Functions

This module develops set-level marginal gains, ordered marginal sums along an enumeration, linear
(modular) set functions, and the Buchbinder–Feldman–Naor–Schwartz (BFNS14) subsampling lower bound
for nonnegative submodular set functions:

* **Set marginal gains and ordered marginal sums**: `PaperLib.Optimization.marginalSet` and its
  relation to `contractSetFn`, linearity and singleton identities,
  `PaperLib.Optimization.orderedMarginalSum` along an enumeration `u : Fin n → E`, disjoint union
  additivity, singleton evaluation, right-set antitonicity under submodularity, and the streaming
  comparison bound `PaperLib.Optimization.marginalSet_sdiff_le_orderedMarginalSum`.
* **Linear set functions**: `PaperLib.Optimization.IsLinearSetFn`, its additive characterization
  `PaperLib.Optimization.isLinearSetFn_iff_eq_const_add_sum`, modularity and submodularity, and
  exact marginal return and set-gain formulas.
* **BFNS14 subsampling lemma**: `PaperLib.Optimization.bfns_subsampling_isProbDist_ge` and
  `PaperLib.Optimization.bfns_subsampling_expectation_ge` proved via convexity of `lovaszExtension`,
  `PaperLib.Optimization.bfns_subsampling_expectation_ge_on` on an arbitrary finite subset
  `N : Finset E` (lifting via subtype `↥N`), the measure-integral versions
  `PaperLib.Optimization.bfns_subsampling_integral_ge` and
  `PaperLib.Optimization.bfns_subsampling_integral_ge_on`, and the `OPT`-union bounds
  `PaperLib.Optimization.bfns_subsampling_union_opt_ge` and
  `PaperLib.Optimization.bfns_subsampling_union_opt_ge_on`.
* **Tightness and sharpness witnesses on `Fin 2`**: a symmetric nonnegative submodular tightness
  witness achieving `(1 - q) * g ∅ = E[g(B)]` with `0 < q < 1` and `0 < g ∅`, together with
  counterexamples showing neither submodularity (via `cardSqFinTwo`) nor nonnegativity (via
  `1 - 2 * S.card`) can be dropped.

## Main declarations

* `PaperLib.Optimization.marginalSet`, `PaperLib.Optimization.marginalSet_def`,
  `PaperLib.Optimization.marginalSet_eq_contractSetFn`,
  `PaperLib.Optimization.marginalSet_empty_left`, `PaperLib.Optimization.marginalSet_singleton`,
  `PaperLib.Optimization.marginalSet_add`, `PaperLib.Optimization.marginalSet_neg`,
  `PaperLib.Optimization.marginalSet_smul`.
* `PaperLib.Optimization.orderedMarginalSum`, `PaperLib.Optimization.orderedMarginalSum_def`,
  `PaperLib.Optimization.orderedMarginalSum_empty_left`,
  `PaperLib.Optimization.orderedMarginalSum_union_of_disjoint`,
  `PaperLib.Optimization.orderedMarginalSum_singleton_of_eq`,
  `PaperLib.Optimization.orderedMarginalSum_mono_right`,
  `PaperLib.Optimization.marginalSet_sdiff_le_orderedMarginalSum`.
* `PaperLib.Optimization.IsLinearSetFn`, `PaperLib.Optimization.isLinearSetFn_def`,
  `PaperLib.Optimization.isLinearSetFn_iff`,
  `PaperLib.Optimization.isLinearSetFn_iff_eq_const_add_sum`,
  `PaperLib.Optimization.IsLinearSetFn.isSubmodular`,
  `PaperLib.Optimization.IsLinearSetFn.marginalReturn_eq`,
  `PaperLib.Optimization.IsLinearSetFn.marginalSet_eq`.
* `PaperLib.Optimization.bfns_subsampling_isProbDist_ge`,
  `PaperLib.Optimization.bfns_subsampling_isProbDist_ge_on`,
  `PaperLib.Optimization.bfns_subsampling_expectation_ge`,
  `PaperLib.Optimization.bfns_subsampling_expectation_ge_on`,
  `PaperLib.Optimization.bfns_subsampling_integral_ge`,
  `PaperLib.Optimization.bfns_subsampling_integral_ge_on`,
  `PaperLib.Optimization.bfns_subsampling_union_opt_ge`,
  `PaperLib.Optimization.bfns_subsampling_union_opt_ge_on`.
* `PaperLib.Optimization.exists_bfns_subsampling_tight_fin_two`,
  `PaperLib.Optimization.exists_not_isSubmodular_bfns_subsampling_fail_fin_two`,
  `PaperLib.Optimization.exists_not_nonneg_bfns_subsampling_fail_fin_two`.

## References

* Mohamad H. Kazma, Ahmad F. Taha, *Multilinear Extensions in Submodular Optimization for
  Optimal Sensor Scheduling in Nonlinear Networks*, arXiv:2408.03833 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Optimization

/-! ### Set marginal gains -/

section MarginalSetSub

variable {E K : Type*} [DecidableEq E] [Sub K]

/-- The discrete marginal gain `f (S ∪ A) - f S` of adjoining a finite subset `A` to `S`. -/
def marginalSet (f : Finset E → K) (A S : Finset E) : K :=
  f (S ∪ A) - f S

/-- Definitional formula for `PaperLib.Optimization.marginalSet`. -/
theorem marginalSet_def (f : Finset E → K) (A S : Finset E) :
    marginalSet f A S = f (S ∪ A) - f S := by
  rfl

/-- Evaluating `PaperLib.Optimization.marginalSet` at `∅` on the right yields `f A - f ∅`. -/
theorem marginalSet_empty_right (f : Finset E → K) (A : Finset E) :
    marginalSet f A ∅ = f A - f ∅ := by
  rw [marginalSet_def, Finset.empty_union]

/-- `PaperLib.Optimization.marginalSet f A S` agrees with `contractSetFn f S A`. -/
theorem marginalSet_eq_contractSetFn (f : Finset E → K) (A S : Finset E) :
    marginalSet f A S = contractSetFn f S A := by
  rw [marginalSet_def, contractSetFn_def, Finset.union_comm]

/-- Evaluating `PaperLib.Optimization.marginalSet` at `{e}` yields `marginalReturn f e S`. -/
@[simp, grind =]
theorem marginalSet_singleton (f : Finset E → K) (e : E) (S : Finset E) :
    marginalSet f {e} S = marginalReturn f e S := by
  rw [marginalSet_def, marginalReturn_def, Finset.union_singleton]

end MarginalSetSub

section MarginalSetGroup

variable {E K : Type*} [DecidableEq E] [AddCommGroup K]

/-- Adjoining the empty set yields zero marginal gain. -/
@[simp, grind =]
theorem marginalSet_empty_left (f : Finset E → K) (S : Finset E) :
    marginalSet f ∅ S = 0 := by
  rw [marginalSet_def, Finset.union_empty, sub_self]

/-- Adding `f S` on the left of `marginalSet f A S` recovers `f (S ∪ A)`. -/
theorem add_marginalSet (f : Finset E → K) (A S : Finset E) :
    f S + marginalSet f A S = f (S ∪ A) :=
  add_sub_cancel _ _

/-- Adding `f S` on the right of `marginalSet f A S` recovers `f (S ∪ A)`. -/
theorem marginalSet_add_self (f : Finset E → K) (A S : Finset E) :
    marginalSet f A S + f S = f (S ∪ A) :=
  sub_add_cancel _ _

/-- Chain rule for set marginal gains: adjoining `A ∪ B` equals adjoining `A` and then `B`. -/
theorem marginalSet_union (f : Finset E → K) (A B S : Finset E) :
    marginalSet f (A ∪ B) S = marginalSet f A S + marginalSet f B (S ∪ A) := by
  rw [marginalSet_def, marginalSet_def, marginalSet_def, Finset.union_assoc]
  abel

/-- Set marginal gains distribute over pointwise addition of set functions. -/
@[simp]
theorem marginalSet_add (f g : Finset E → K) (A S : Finset E) :
    marginalSet (fun T ↦ f T + g T) A S = marginalSet f A S + marginalSet g A S :=
  add_sub_add_comm _ _ _ _

/-- Set marginal gains commute with pointwise negation of a set function. -/
@[simp]
theorem marginalSet_neg (f : Finset E → K) (A S : Finset E) :
    marginalSet (fun T ↦ -f T) A S = -marginalSet f A S := by
  rw [marginalSet_def, marginalSet_def]
  abel

/-- Set marginal gains distribute over pointwise subtraction of set functions. -/
@[simp]
theorem marginalSet_sub (f g : Finset E → K) (A S : Finset E) :
    marginalSet (fun T ↦ f T - g T) A S = marginalSet f A S - marginalSet g A S :=
  sub_sub_sub_comm _ _ _ _

/-- Set marginal gains commute with pointwise scalar multiplication of a set function. -/
@[simp]
theorem marginalSet_smul {R : Type*} [DistribSMul R K] (c : R) (f : Finset E → K)
    (A S : Finset E) :
    marginalSet (fun T ↦ c • f T) A S = c • marginalSet f A S :=
  (smul_sub c (f (S ∪ A)) (f S)).symm

/-- Every constant set function has identically zero set marginal gains. -/
@[simp]
theorem marginalSet_const (c : K) (A S : Finset E) :
    marginalSet (fun _ : Finset E ↦ c) A S = 0 :=
  sub_self c

end MarginalSetGroup

/-! ### Ordered marginal sums along an enumeration -/

section OrderedMarginalSum

variable {E K : Type*} [DecidableEq E] [AddCommGroup K]

/-- The ordered marginal sum of `f` on `B` relative to `A` along an enumeration `u : Fin n → E`,
defined by summing `marginalReturn f (u i) (A ∩ (Finset.Iio i).image u)` over all indices `i` with
`u i ∈ B`. -/
def orderedMarginalSum (f : Finset E → K) {n : ℕ} (u : Fin n → E) (B A : Finset E) : K :=
  ∑ i : Fin n, if u i ∈ B then marginalReturn f (u i) (A ∩ (Finset.Iio i).image u) else 0

/-- Definitional formula for `PaperLib.Optimization.orderedMarginalSum`. -/
theorem orderedMarginalSum_def (f : Finset E → K) {n : ℕ} (u : Fin n → E) (B A : Finset E) :
    orderedMarginalSum f u B A =
      ∑ i : Fin n, if u i ∈ B then marginalReturn f (u i) (A ∩ (Finset.Iio i).image u) else 0 := by
  rfl

/-- The ordered marginal sum over the empty set is `0`. -/
@[simp, grind =]
theorem orderedMarginalSum_empty_left (f : Finset E → K) {n : ℕ} (u : Fin n → E) (A : Finset E) :
    orderedMarginalSum f u ∅ A = 0 := by
  simp [orderedMarginalSum_def]

/-- Ordered marginal sums split additively across disjoint left sets `B₁` and `B₂`. -/
theorem orderedMarginalSum_union_of_disjoint (f : Finset E → K) {n : ℕ} (u : Fin n → E)
    {B₁ B₂ : Finset E} (hB : Disjoint B₁ B₂) (A : Finset E) :
    orderedMarginalSum f u (B₁ ∪ B₂) A =
      orderedMarginalSum f u B₁ A + orderedMarginalSum f u B₂ A := by
  rw [orderedMarginalSum_def, orderedMarginalSum_def, orderedMarginalSum_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h₁ : u i ∈ B₁ <;> by_cases h₂ : u i ∈ B₂
  · exact False.elim (Finset.disjoint_left.mp hB h₁ h₂)
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

/-- Along an injective enumeration `u`, the ordered marginal sum over a singleton `{e}` with
`u i = e` equals `marginalReturn f e (A ∩ (Finset.Iio i).image u)`. -/
theorem orderedMarginalSum_singleton_of_eq (f : Finset E → K) {n : ℕ} {u : Fin n → E}
    (hu : Function.Injective u) {i : Fin n} {e : E} (he : u i = e) (A : Finset E) :
    orderedMarginalSum f u {e} A = marginalReturn f e (A ∩ (Finset.Iio i).image u) := by
  rw [orderedMarginalSum_def, ← he]
  simp [Finset.mem_singleton, hu.eq_iff]

private lemma notMem_image_Iio_of_injective {n : ℕ} {u : Fin n → E}
    (hu : Function.Injective u) (i : Fin n) :
    u i ∉ (Finset.Iio i).image u := by
  intro hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨j, hj, hju⟩ := hmem
  exact (Finset.mem_Iio.mp hj).ne (hu hju)

/-- For a submodular set function `f` and an injective enumeration `u`, `orderedMarginalSum f u B`
is antitone in its right set argument `A`. -/
theorem orderedMarginalSum_mono_right [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : TauCeti.IsSubmodular f) {n : ℕ} {u : Fin n → E}
    (hu : Function.Injective u) (B : Finset E) {A₁ A₂ : Finset E} (hA : A₁ ⊆ A₂) :
    orderedMarginalSum f u B A₂ ≤ orderedMarginalSum f u B A₁ := by
  rw [orderedMarginalSum_def, orderedMarginalSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact hf.marginalReturn_le_of_subset
      (Finset.inter_subset_inter_right hA)
      fun hmem ↦ notMem_image_Iio_of_injective hu i (Finset.mem_inter.mp hmem).2
  · exact le_rfl

private lemma sum_fin_succ_sub_castSucc :
    ∀ {n : ℕ} (g : Fin (n + 1) → K),
      ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc) =
        ∑ i : Fin n, (g i.succ.castSucc - g i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]
    rw [hcongr, sum_fin_succ_sub_castSucc (fun k ↦ g k.castSucc)]
    have hlast : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := rfl
    rw [hlast, Fin.castSucc_zero]
    abel

/-- For any submodular function `f`, injective enumeration `u : Fin n → E`, subset
`B ⊆ Finset.univ.image u`, and arbitrary `A : Finset E`, the set marginal gain of `B` given
`A \ B` is bounded above by the ordered marginal sum `orderedMarginalSum f u B A`. -/
theorem marginalSet_sdiff_le_orderedMarginalSum [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : TauCeti.IsSubmodular f) {n : ℕ} {u : Fin n → E}
    (hu : Function.Injective u) {B : Finset E} (hBu : B ⊆ Finset.univ.image u) (A : Finset E) :
    marginalSet f B (A \ B) ≤ orderedMarginalSum f u B A := by
  let pref : Fin (n + 1) → Finset E :=
    fun k ↦ (Finset.univ.filter fun j : Fin n ↦ j.val < k.val).image u
  have hpref0 : pref 0 = ∅ := by
    ext e
    simp [pref]
  have hpref_last : pref (Fin.last n) = Finset.univ.image u := by
    ext e
    simp [pref]
  have hpref_castSucc : ∀ i : Fin n, pref i.castSucc = (Finset.Iio i).image u := fun i ↦ by
    ext e
    simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castSucc, Finset.mem_Iio]
    exact ⟨fun ⟨j, hj, hju⟩ ↦ ⟨j, hj, hju⟩, fun ⟨j, hj, hju⟩ ↦ ⟨j, hj, hju⟩⟩
  have hpref_succ : ∀ i : Fin n, pref i.succ = insert (u i) (pref i.castSucc) := fun i ↦ by
    ext e
    simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq, Finset.mem_insert]
    constructor
    · rintro ⟨j, hj | hj, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl (congrArg u (Fin.ext hj))
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Or.inr rfl, rfl⟩
      · exact ⟨j, Or.inl hj, rfl⟩
  let T : Fin (n + 1) → Finset E := fun k ↦ (A \ B) ∪ (B ∩ pref k)
  have hT0 : T 0 = A \ B := by
    simp [T, hpref0]
  have hT_last : T (Fin.last n) = (A \ B) ∪ B := by
    simp [T, hpref_last, Finset.inter_eq_left.mpr hBu]
  rw [marginalSet_def, ← hT_last, ← hT0, ← sum_fin_succ_sub_castSucc (fun k ↦ f (T k)),
    orderedMarginalSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : u i ∈ B
  · simp only [hi, ↓reduceIte]
    have hTstep : T i.succ = insert (u i) (T i.castSucc) := by
      simp only [T, hpref_succ, Finset.inter_insert_of_mem hi, Finset.union_insert]
    have hsub : A ∩ (Finset.Iio i).image u ⊆ T i.castSucc := by
      intro x hx
      rw [Finset.mem_inter, ← hpref_castSucc i] at hx
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxB, hx.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx.1, hxB⟩)
    have hnot : u i ∉ T i.castSucc := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hsdiff | hinter
      · exact (Finset.mem_sdiff.mp hsdiff).2 hi
      · rw [Finset.mem_inter, hpref_castSucc i] at hinter
        exact notMem_image_Iio_of_injective hu i hinter.2
    rw [hTstep, ← marginalReturn_def]
    exact hf.marginalReturn_le_of_subset hsub hnot
  · simp only [hi, ↓reduceIte]
    have hTstep : T i.succ = T i.castSucc := by
      simp only [T, hpref_succ, Finset.inter_insert_of_notMem hi]
    rw [hTstep, sub_self]

end OrderedMarginalSum

/-! ### Linear set functions -/

section LinearSetFn

variable {E K : Type*} [DecidableEq E]

/-- A set function `f : Finset E → K` is *linear* (modular) if its marginal returns are invariant
under enlarging the base set outside the adjoined element: `marginalReturn f e A =
marginalReturn f e B` whenever `A ⊆ B` and `e ∉ B`. -/
def IsLinearSetFn [Sub K] (f : Finset E → K) : Prop :=
  ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ ⦃e : E⦄, e ∉ B → marginalReturn f e A = marginalReturn f e B

/-- Definitional equality for `PaperLib.Optimization.IsLinearSetFn`. -/
theorem isLinearSetFn_def [Sub K] (f : Finset E → K) :
    IsLinearSetFn f =
      (∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ ⦃e : E⦄, e ∉ B →
        marginalReturn f e A = marginalReturn f e B) := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsLinearSetFn` by invariance of marginal returns
under subset inclusion. -/
@[grind =]
theorem isLinearSetFn_iff [Sub K] {f : Finset E → K} :
    IsLinearSetFn f ↔
      ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ ⦃e : E⦄, e ∉ B →
        marginalReturn f e A = marginalReturn f e B := by
  rfl

/-- A linear set function has constant marginal return `marginalReturn f e ∅` at every base set
`S` not containing `e`. -/
theorem IsLinearSetFn.marginalReturn_eq [Sub K] {f : Finset E → K} (hf : IsLinearSetFn f)
    {e : E} {S : Finset E} (he : e ∉ S) :
    marginalReturn f e S = marginalReturn f e ∅ :=
  (hf (Finset.empty_subset S) he).symm

/-- A set function `f : Finset E → K` into an abelian group is linear if and only if
`f S = f ∅ + ∑ e ∈ S, marginalReturn f e ∅` for every finite subset `S`. -/
theorem isLinearSetFn_iff_eq_const_add_sum [AddCommGroup K] {f : Finset E → K} :
    IsLinearSetFn f ↔ ∀ S : Finset E, f S = f ∅ + ∑ e ∈ S, marginalReturn f e ∅ := by
  refine ⟨fun hf S ↦ ?_, fun h A B hAB e heB ↦ ?_⟩
  · induction S using Finset.induction_on with
    | empty => simp
    | @insert e S he ih =>
      rw [← add_marginalReturn f e S, ih, hf.marginalReturn_eq he, Finset.sum_insert he]
      abel
  · have heA : e ∉ A := fun hmem ↦ heB (hAB hmem)
    rw [marginalReturn_def, marginalReturn_def, h (insert e A), h A, h (insert e B), h B,
      Finset.sum_insert heA, Finset.sum_insert heB]
    abel

/-- Every linear set function satisfies the modular identity
`f (A ∪ B) + f (A ∩ B) = f A + f B`. -/
theorem IsLinearSetFn.map_union_add_map_inter [AddCommGroup K] {f : Finset E → K}
    (hf : IsLinearSetFn f) (A B : Finset E) :
    f (A ∪ B) + f (A ∩ B) = f A + f B := by
  have h := isLinearSetFn_iff_eq_const_add_sum.mp hf
  rw [h (A ∪ B), h (A ∩ B), h A, h B]
  have hui : (∑ e ∈ A ∪ B, marginalReturn f e ∅) + (∑ e ∈ A ∩ B, marginalReturn f e ∅) =
      (∑ e ∈ A, marginalReturn f e ∅) + (∑ e ∈ B, marginalReturn f e ∅) :=
    Finset.sum_union_inter
  rw [add_add_add_comm, hui, add_add_add_comm]

/-- Every linear set function is submodular. -/
theorem IsLinearSetFn.isSubmodular [AddCommGroup K] [Preorder K] {f : Finset E → K}
    (hf : IsLinearSetFn f) : TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  exact le_of_eq (hf.map_union_add_map_inter A B)

/-- For a linear set function `f`, the set marginal gain `marginalSet f A S` equals the sum of
singleton marginal returns over `A \ S`. -/
theorem IsLinearSetFn.marginalSet_eq [AddCommGroup K] {f : Finset E → K} (hf : IsLinearSetFn f)
    (A S : Finset E) :
    marginalSet f A S = ∑ e ∈ A \ S, marginalReturn f e ∅ := by
  have h := isLinearSetFn_iff_eq_const_add_sum.mp hf
  rw [marginalSet_def, h (S ∪ A), h S, ← Finset.union_sdiff_self_eq_union,
    Finset.sum_union Finset.disjoint_sdiff]
  abel

/-- For a linear set function `f` and disjoint sets `A` and `S`, `marginalSet f A S` equals
`∑ e ∈ A, marginalReturn f e ∅`. -/
theorem IsLinearSetFn.marginalSet_eq_of_disjoint [AddCommGroup K] {f : Finset E → K}
    (hf : IsLinearSetFn f) {A S : Finset E} (hAS : Disjoint A S) :
    marginalSet f A S = ∑ e ∈ A, marginalReturn f e ∅ := by
  rw [hf.marginalSet_eq A S, Finset.sdiff_eq_self_of_disjoint hAS]

/-- The cardinality set function on `Fin 2` is linear. -/
theorem isLinearSetFn_card_fin_two :
    IsLinearSetFn (fun S : Finset (Fin 2) ↦ (S.card : ℤ)) :=
  isLinearSetFn_iff_eq_const_add_sum.mpr fun S ↦ by simp [marginalReturn_def]

/-- `uniformCapOneFinTwo` is not a linear set function (`∅ ⊆ {0}` and `1 ∉ {0}` violate
invariance). -/
theorem not_isLinearSetFn_uniformCapOneFinTwo : ¬ IsLinearSetFn uniformCapOneFinTwo := by
  intro hf
  have hnot : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have h := hf (Finset.empty_subset ({0} : Finset (Fin 2))) hnot
  rw [marginalReturn_def, marginalReturn_def] at h
  simp only [uniformCapOneFinTwo_apply] at h
  revert h
  decide

/-- Positive non-vacuity witness: there exists a linear integer-valued set function on `Fin 2`. -/
theorem exists_isLinearSetFn_fin_two : ∃ f : Finset (Fin 2) → ℤ, IsLinearSetFn f :=
  ⟨fun S ↦ (S.card : ℤ), isLinearSetFn_card_fin_two⟩

/-- Negative witness: there exists an integer-valued set function on `Fin 2` that is not
linear. -/
theorem exists_not_isLinearSetFn_fin_two : ∃ f : Finset (Fin 2) → ℤ, ¬ IsLinearSetFn f :=
  ⟨uniformCapOneFinTwo, not_isLinearSetFn_uniformCapOneFinTwo⟩

end LinearSetFn

/-! ### Buchbinder–Feldman–Naor–Schwartz (BFNS14) subsampling lemma -/

section Subsampling

/-- Shifting the argument of a submodular set function by union with a fixed set `S₀` preserves
submodularity. -/
theorem isSubmodular_union_right {E K : Type*} [DecidableEq E] [Add K] [LE K]
    {f : Finset E → K} (hf : TauCeti.IsSubmodular f) (S₀ : Finset E) :
    TauCeti.IsSubmodular (fun T ↦ f (T ∪ S₀)) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  rw [Finset.union_union_distrib_right, Finset.inter_union_distrib_right]
  exact hf.apply (A ∪ S₀) (B ∪ S₀)

private lemma neg_mul_le_lovaszExtension_of_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    {g : Finset E → ℝ} (hg_nonneg : ∀ S, 0 ≤ g S) {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) {q : ℝ}
    (hq : 0 ≤ q) (hwq : ∀ e, w e ≤ q) :
    -(q * g ∅) ≤ lovaszExtension (contractSetFn g ∅) w := by
  let g₀ : Finset E → ℝ := contractSetFn g ∅
  have hg₀_empty : g₀ ∅ = 0 := contractSetFn_empty_right g ∅
  have hg₀_ge : ∀ S, -g ∅ ≤ g₀ S := fun S ↦ by
    rw [show g₀ S = g S - g ∅ from contractSetFn_empty_left g S]
    linarith [hg_nonneg S]
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone w
  rw [lovaszExtension_eq_sum_greedyVec g₀ hσ]
  have haux : ∀ {n : ℕ} (σ : Fin n ≃ E), Antitone (w ∘ σ) →
      -(q * g ∅) ≤ ∑ e : E, w e * greedyVec g₀ σ e := fun {n} σ hσ ↦ by
    cases n with
    | zero =>
      have : IsEmpty E := σ.symm.isEmpty
      simp [mul_nonneg hq (hg_nonneg ∅)]
    | succ m =>
      rw [sum_mul_eq_sum_sub_mul_chainPrefix σ w (greedyVec g₀ σ),
        sum_greedyVec_univ_of_map_empty hg₀_empty σ]
      have hterm : ∀ j : Fin m,
          (w (σ j.castSucc) - w (σ j.succ)) * (-g ∅) ≤
            (w (σ j.castSucc) - w (σ j.succ)) *
              ∑ e ∈ chainPrefix σ j.castSucc.succ, greedyVec g₀ σ e := fun j ↦ by
        rw [sum_greedyVec_chainPrefix_of_map_empty hg₀_empty σ j.castSucc.succ]
        exact mul_le_mul_of_nonneg_left (hg₀_ge _) (sub_nonneg.mpr (hσ (Fin.castSucc_le_succ j)))
      have hlast : w (σ (Fin.last m)) * (-g ∅) ≤
          w (σ (Fin.last m)) * g₀ Finset.univ :=
        mul_le_mul_of_nonneg_left (hg₀_ge _) (hw0 _)
      have hsum :
          (∑ j : Fin m, (w (σ j.castSucc) - w (σ j.succ)) * (-g ∅)) +
              w (σ (Fin.last m)) * (-g ∅) =
            w (σ 0) * (-g ∅) := by
        rw [← Finset.sum_mul, ← add_mul]
        congr 1
        have htel := sum_fin_succ_sub_castSucc (fun k : Fin (m + 1) ↦ w (σ k))
        have hneg : ∑ j : Fin m, (w (σ j.castSucc) - w (σ j.succ)) =
            -(∑ j : Fin m, (w (σ j.succ) - w (σ j.castSucc))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hneg, htel]
        ring
      have hqbd : -(q * g ∅) ≤ w (σ 0) * (-g ∅) := by
        rw [show -(q * g ∅) = q * (-g ∅) from by ring]
        exact mul_le_mul_of_nonpos_right (hwq (σ 0)) (neg_nonpos.mpr (hg_nonneg ∅))
      exact hqbd.trans (hsum.symm.trans_le (add_le_add (Finset.sum_le_sum fun j _ ↦ hterm j) hlast))
  exact haux σ hσ

private lemma bfns_subsampling_isProbDist_ge_finite {E Ω : Type*} [Finite E] [DecidableEq E]
    [Fintype Ω] {g : Finset E → ℝ} (hg_nonneg : ∀ S, 0 ≤ g S) (hg_sub : TauCeti.IsSubmodular g)
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) (B : Ω → Finset E) {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ e : E, (∑ ω : Ω, if e ∈ B ω then p ω else 0) ≤ q) :
    (1 - q) * g ∅ ≤ ∑ ω : Ω, p ω * g (B ω) := by
  let _ := Fintype.ofFinite E
  let g₀ : Finset E → ℝ := contractSetFn g ∅
  have hg₀_empty : g₀ ∅ = 0 := contractSetFn_empty_right g ∅
  have hconv : ConvexOn ℝ Set.univ (lovaszExtension g₀) :=
    (hg_sub.contractSetFn ∅).convexOn_lovaszExtension hg₀_empty
  let ind : Ω → E → ℝ := fun ω e ↦ if e ∈ B ω then 1 else 0
  let w : E → ℝ := ∑ ω : Ω, p ω • ind ω
  have hw_apply : ∀ e : E, w e = ∑ ω : Ω, if e ∈ B ω then p ω else 0 := fun e ↦ by
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind]
    refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  have hw0 : ∀ e : E, 0 ≤ w e := fun e ↦ by
    rw [hw_apply e]
    exact Finset.sum_nonneg fun ω _ ↦ by split_ifs; exacts [hp.nonneg ω, le_rfl]
  have hwq : ∀ e : E, w e ≤ q := fun e ↦ by
    rw [hw_apply e]
    exact hprob e
  have hjensen : lovaszExtension g₀ w ≤ ∑ ω : Ω, p ω • lovaszExtension g₀ (ind ω) :=
    hconv.map_sum_le (fun ω _ ↦ hp.nonneg ω) hp.sum_eq_one (fun _ _ ↦ trivial)
  have hrhs : ∑ ω : Ω, p ω • lovaszExtension g₀ (ind ω) =
      (∑ ω : Ω, p ω * g (B ω)) - g ∅ := by
    have hterm : ∀ ω : Ω, p ω • lovaszExtension g₀ (ind ω) = p ω * g (B ω) - p ω * g ∅ := fun ω ↦ by
      rw [smul_eq_mul, lovaszExtension_indicator_of_map_empty hg₀_empty (B ω)]
      dsimp only [g₀]
      rw [contractSetFn_empty_left g (B ω), mul_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have hlow := (neg_mul_le_lovaszExtension_of_nonneg hg_nonneg hw0 hq hwq).trans hjensen
  rw [hrhs] at hlow
  linarith

/-- **BFNS14 Subsampling Lemma on an Arbitrary Finite Subset `N` (Probability-Distribution Form)**:
for any ground type `E`, finite subset `N : Finset E` containing every `B ω`, set function `g` that
is submodular and nonnegative on subsets of `N`, and probability distribution `p : Ω → ℝ` with
elementwise inclusion probabilities at most `q ≥ 0` on `N`, `(1 - q) * g ∅ ≤ ∑ ω, p ω * g (B ω)`. -/
theorem bfns_subsampling_isProbDist_ge_on {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    {N : Finset E} {g : Finset E → ℝ} (hg_nonneg : ∀ S ⊆ N, 0 ≤ g S)
    (hg_sub : TauCeti.IsSubmodular g) {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (B : Ω → Finset E) (hBN : ∀ ω, B ω ⊆ N) {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ e ∈ N, (∑ ω : Ω, if e ∈ B ω then p ω else 0) ≤ q) :
    (1 - q) * g ∅ ≤ ∑ ω : Ω, p ω * g (B ω) := by
  let gN : Finset ↥N → ℝ := fun S ↦ g (S.map (.subtype _))
  let BN : Ω → Finset ↥N := fun ω ↦ (B ω).subtype (· ∈ N)
  have hmap_sub : ∀ S : Finset ↥N, S.map (.subtype _) ⊆ N := fun S e he ↦ by
    rw [Finset.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    exact x.prop
  have hgN_nonneg : ∀ S : Finset ↥N, 0 ≤ gN S := fun S ↦ hg_nonneg _ (hmap_sub S)
  have hgN_sub : TauCeti.IsSubmodular gN := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    have hun : (S ∪ T).map (.subtype _) = S.map (.subtype _) ∪ T.map (.subtype _) := by
      rw [← Finset.coe_inj, Finset.coe_map, Finset.coe_union, Finset.coe_union, Finset.coe_map,
        Finset.coe_map, Set.image_union]
    have hin : (S ∩ T).map (.subtype _) = S.map (.subtype _) ∩ T.map (.subtype _) := by
      rw [← Finset.coe_inj, Finset.coe_map, Finset.coe_inter, Finset.coe_inter, Finset.coe_map,
        Finset.coe_map, Function.Embedding.coe_subtype, Set.image_inter Subtype.val_injective]
    simpa only [gN, hun, hin] using hg_sub.apply (S.map (.subtype _)) (T.map (.subtype _))
  have hBN_prob : ∀ x : ↥N, (∑ ω : Ω, if x ∈ BN ω then p ω else 0) ≤ q := fun x ↦ by
    simpa only [BN, Finset.mem_subtype] using hprob x.val x.prop
  have hres := bfns_subsampling_isProbDist_ge_finite hgN_nonneg hgN_sub hp BN hq hBN_prob
  have hgN_empty : gN ∅ = g ∅ := by
    simp [gN]
  have hgN_eval : ∀ ω : Ω, gN (BN ω) = g (B ω) := fun ω ↦ by
    simp only [gN, BN, Finset.subtype_map_of_mem (hBN ω)]
  simpa only [hgN_empty, hgN_eval] using hres

/-- **BFNS14 Subsampling Lemma (Probability-Distribution Form)**: for a nonnegative submodular
function `g : Finset E → ℝ` and any probability distribution `p : Ω → ℝ` over a finite sample space
`Ω` with random subset `B : Ω → Finset E` satisfying `∑ ω, (if e ∈ B ω then p ω else 0) ≤ q` for
every `e : E`, we have `(1 - q) * g ∅ ≤ ∑ ω, p ω * g (B ω)`. -/
theorem bfns_subsampling_isProbDist_ge {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    {g : Finset E → ℝ} (hg_nonneg : ∀ S, 0 ≤ g S) (hg_sub : TauCeti.IsSubmodular g)
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) (B : Ω → Finset E) {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ e : E, (∑ ω : Ω, if e ∈ B ω then p ω else 0) ≤ q) :
    (1 - q) * g ∅ ≤ ∑ ω : Ω, p ω * g (B ω) :=
  bfns_subsampling_isProbDist_ge_on (N := Finset.univ.biUnion B) (fun S _ ↦ hg_nonneg S) hg_sub
    hp B (fun ω ↦ Finset.subset_biUnion_of_mem B (Finset.mem_univ ω)) hq fun e _ ↦ hprob e

/-- **BFNS14 Subsampling Lemma on an Arbitrary Finite Subset `N`**: for any ground type `E` and
any `N : Finset E` containing every `B ω`, if `g` is submodular and nonnegative on subsets of `N`
and every `e ∈ N` lies in `B` with probability at most `q ≥ 0`, then
`(1 - q) * g ∅ ≤ ∑ ω, (μ ω).toReal * g (B ω)`. -/
theorem bfns_subsampling_expectation_ge_on {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    {N : Finset E} {g : Finset E → ℝ} (hg_nonneg : ∀ S ⊆ N, 0 ≤ g S)
    (hg_sub : TauCeti.IsSubmodular g) (μ : PMF Ω) (B : Ω → Finset E)
    (hBN : ∀ ω, B ω ⊆ N) {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ e ∈ N, (∑ ω : Ω, if e ∈ B ω then (μ ω).toReal else 0) ≤ q) :
    (1 - q) * g ∅ ≤ ∑ ω : Ω, (μ ω).toReal * g (B ω) := by
  simpa only [PMF.toProbDist_apply] using
    bfns_subsampling_isProbDist_ge_on hg_nonneg hg_sub μ.isProbDist_toProbDist B hBN hq
      (by simpa only [PMF.toProbDist_apply] using hprob)

/-- **BFNS14 Subsampling Lemma (`PMF` Expectation Form)**: for a nonnegative submodular function
`g : Finset E → ℝ` and a `PMF` `μ : PMF Ω` with `B : Ω → Finset E` whose elementwise inclusion
probabilities are at most `q ≥ 0`, `(1 - q) * g ∅ ≤ ∑ ω, (μ ω).toReal * g (B ω)`. -/
theorem bfns_subsampling_expectation_ge {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    {g : Finset E → ℝ} (hg_nonneg : ∀ S, 0 ≤ g S) (hg_sub : TauCeti.IsSubmodular g)
    (μ : PMF Ω) (B : Ω → Finset E) {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ e : E, (∑ ω : Ω, if e ∈ B ω then (μ ω).toReal else 0) ≤ q) :
    (1 - q) * g ∅ ≤ ∑ ω : Ω, (μ ω).toReal * g (B ω) := by
  simpa only [PMF.toProbDist_apply] using
    bfns_subsampling_isProbDist_ge hg_nonneg hg_sub μ.isProbDist_toProbDist B hq
      (by simpa only [PMF.toProbDist_apply] using hprob)

private lemma pmf_toMeasureReal_setOf_mem_eq_sum {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : PMF Ω) (B : Ω → Finset E) (e : E) :
    μ.toMeasure.real {ω | e ∈ B ω} = ∑ ω : Ω, if e ∈ B ω then (μ ω).toReal else 0 := by
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun ω _ ↦ by
      by_cases h : e ∈ B ω
      · simp [h, μ.apply_ne_top ω]
      · simp [h]]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : e ∈ B ω
  · simp [h]
  · simp [h]

/-- **BFNS14 Subsampling Lemma (Bochner Integral Form)**: for a nonnegative submodular function
`g : Finset E → ℝ` and `μ : PMF Ω` on a finite sample space `Ω`, if
`μ.toMeasure.real {ω | e ∈ B ω} ≤ q` for every `e : E`, then
`(1 - q) * g ∅ ≤ ∫ ω, g (B ω) ∂μ.toMeasure`. -/
theorem bfns_subsampling_integral_ge {E Ω : Type*} [DecidableEq E] [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {g : Finset E → ℝ}
    (hg_nonneg : ∀ S, 0 ≤ g S) (hg_sub : TauCeti.IsSubmodular g) (μ : PMF Ω)
    (B : Ω → Finset E) {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ e : E, μ.toMeasure.real {ω | e ∈ B ω} ≤ q) :
    (1 - q) * g ∅ ≤ ∫ ω, g (B ω) ∂μ.toMeasure := by
  let _ := Fintype.ofFinite Ω
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  exact bfns_subsampling_expectation_ge hg_nonneg hg_sub μ B hq fun e ↦
    (pmf_toMeasureReal_setOf_mem_eq_sum μ B e).symm.trans_le (hprob e)

/-- **BFNS14 Subsampling Lemma on `N : Finset E` (Bochner Integral Form)**. -/
theorem bfns_subsampling_integral_ge_on {E Ω : Type*} [DecidableEq E] [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {N : Finset E} {g : Finset E → ℝ}
    (hg_nonneg : ∀ S ⊆ N, 0 ≤ g S) (hg_sub : TauCeti.IsSubmodular g) (μ : PMF Ω)
    (B : Ω → Finset E) (hBN : ∀ ω, B ω ⊆ N) {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ e ∈ N, μ.toMeasure.real {ω | e ∈ B ω} ≤ q) :
    (1 - q) * g ∅ ≤ ∫ ω, g (B ω) ∂μ.toMeasure := by
  let _ := Fintype.ofFinite Ω
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  exact bfns_subsampling_expectation_ge_on hg_nonneg hg_sub μ B hBN hq fun e he ↦
    (pmf_toMeasureReal_setOf_mem_eq_sum μ B e).symm.trans_le (hprob e he)

/-- **`OPT`-Union BFNS14 Subsampling Bound**: applying BFNS14 to `T ↦ f (T ∪ OPT)` yields
`(1 - q) * f OPT ≤ ∑ ω, (μ ω).toReal * f (B ω ∪ OPT)`. -/
theorem bfns_subsampling_union_opt_ge {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    {f : Finset E → ℝ} (hf_nonneg : ∀ S, 0 ≤ f S) (hf_sub : TauCeti.IsSubmodular f)
    (OPT : Finset E) (μ : PMF Ω) (B : Ω → Finset E) {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ e : E, (∑ ω : Ω, if e ∈ B ω then (μ ω).toReal else 0) ≤ q) :
    (1 - q) * f OPT ≤ ∑ ω : Ω, (μ ω).toReal * f (B ω ∪ OPT) := by
  simpa only [Finset.empty_union] using bfns_subsampling_expectation_ge
    (g := fun T ↦ f (T ∪ OPT)) (fun S ↦ hf_nonneg (S ∪ OPT))
    (isSubmodular_union_right hf_sub OPT) μ B hq hprob

/-- **`OPT`-Union BFNS14 Subsampling Bound on `N : Finset E`**. -/
theorem bfns_subsampling_union_opt_ge_on {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    {N : Finset E} {f : Finset E → ℝ} (hf_nonneg : ∀ S, 0 ≤ f S)
    (hf_sub : TauCeti.IsSubmodular f) (OPT : Finset E) (μ : PMF Ω) (B : Ω → Finset E)
    (hBN : ∀ ω, B ω ⊆ N) {q : ℝ} (hq : 0 ≤ q)
    (hprob : ∀ e ∈ N, (∑ ω : Ω, if e ∈ B ω then (μ ω).toReal else 0) ≤ q) :
    (1 - q) * f OPT ≤ ∑ ω : Ω, (μ ω).toReal * f (B ω ∪ OPT) := by
  simpa only [Finset.empty_union] using bfns_subsampling_expectation_ge_on
    (g := fun T ↦ f (T ∪ OPT)) (fun S _ ↦ hf_nonneg (S ∪ OPT))
    (isSubmodular_union_right hf_sub OPT) μ B hBN hq hprob

end Subsampling

/-! ### Tightness and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Symmetric strictly submodular indicator `S ↦ if S = Finset.univ then 0 else 1` on `Fin 2`. -/
def unitDropFinTwo (S : Finset (Fin 2)) : ℝ :=
  if S = Finset.univ then 0 else 1

/-- Pointwise evaluation of `PaperLib.Optimization.unitDropFinTwo`. -/
@[simp, grind =]
theorem unitDropFinTwo_apply (S : Finset (Fin 2)) :
    unitDropFinTwo S = if S = Finset.univ then 0 else 1 := by
  rfl

private noncomputable def uniformFinTwoPMF : PMF (Fin 2) :=
  (ProbabilityTheory.isProbDist_binaryPrior (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)).toPMF

private lemma toReal_uniformFinTwoPMF (ω : Fin 2) :
    (uniformFinTwoPMF ω).toReal = 1 / 2 := by
  simp only [uniformFinTwoPMF, ProbabilityTheory.IsProbDist.toPMF_apply,
    ProbabilityTheory.binaryPrior_apply]
  split_ifs <;> norm_num

/-- Positive tightness witness on `Fin 2`: the symmetric nonnegative submodular function
`unitDropFinTwo` achieves exact equality `(1 - q) * g ∅ = E[g(B)]` with `q = 1 / 2` and
`g ∅ = 1 > 0`. -/
theorem exists_bfns_subsampling_tight_fin_two :
    ∃ (g : Finset (Fin 2) → ℝ) (μ : PMF (Fin 2)) (B : Fin 2 → Finset (Fin 2)) (q : ℝ),
      0 < q ∧ q < 1 ∧ 0 < g ∅ ∧ (∀ S, 0 ≤ g S) ∧ TauCeti.IsSubmodular g ∧
        (∀ (π : Equiv.Perm (Fin 2)) (S : Finset (Fin 2)), g (S.map π.toEmbedding) = g S) ∧
        (∀ e : Fin 2, (∑ ω : Fin 2, if e ∈ B ω then (μ ω).toReal else 0) ≤ q) ∧
        (1 - q) * g ∅ = ∑ ω : Fin 2, (μ ω).toReal * g (B ω) := by
  let B : Fin 2 → Finset (Fin 2) := fun ω ↦ if ω = 0 then ∅ else Finset.univ
  have hnonneg : ∀ S : Finset (Fin 2), 0 ≤ unitDropFinTwo S := fun S ↦ by
    rw [unitDropFinTwo_apply]
    split_ifs <;> norm_num
  have hsub : TauCeti.IsSubmodular unitDropFinTwo := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    simp only [unitDropFinTwo_apply]
    by_cases hS : S = Finset.univ
    · subst hS
      simp
    · by_cases hT : T = Finset.univ
      · subst hT
        simp
      · simp only [hS, hT, ↓reduceIte]
        split_ifs <;> norm_num
  have hsymm : ∀ (π : Equiv.Perm (Fin 2)) (S : Finset (Fin 2)),
      unitDropFinTwo (S.map π.toEmbedding) = unitDropFinTwo S := fun π S ↦ by
    rw [unitDropFinTwo_apply, unitDropFinTwo_apply]
    have hmap : S.map π.toEmbedding = Finset.univ ↔ S = Finset.univ := by
      simp only [Finset.eq_univ_iff_forall, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun h x ↦ by
        obtain ⟨y, hy, hyx⟩ := h (π x)
        exact (π.injective hyx) ▸ hy, fun h x ↦ ⟨π.symm x, h _, π.apply_symm_apply x⟩⟩
    rw [if_congr hmap rfl rfl]
  have hprob : ∀ e : Fin 2,
      (∑ ω : Fin 2, if e ∈ B ω then (uniformFinTwoPMF ω).toReal else 0) ≤ 1 / 2 := fun e ↦ by
    rw [Fin.sum_univ_two]
    simp [B, toReal_uniformFinTwoPMF]
  refine ⟨unitDropFinTwo, uniformFinTwoPMF, B, 1 / 2, by norm_num, by norm_num, ?_, hnonneg,
    hsub, hsymm, hprob, ?_⟩
  · have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
    simp [unitDropFinTwo_apply, hne]
  · rw [Fin.sum_univ_two]
    have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
    simp [B, unitDropFinTwo_apply, hne, toReal_uniformFinTwoPMF]
    norm_num

/-- Sharpness counterexample on `Fin 2` (dropping submodularity): using `cardSqFinTwo Sᶜ`,
nonnegativity and marginal probability bounds hold, yet `E[g(B)] < (1 - q) * g ∅`. -/
theorem exists_not_isSubmodular_bfns_subsampling_fail_fin_two :
    ∃ (g : Finset (Fin 2) → ℝ) (μ : PMF (Fin 2)) (B : Fin 2 → Finset (Fin 2)) (q : ℝ),
      0 ≤ q ∧ (∀ S, 0 ≤ g S) ∧ ¬ TauCeti.IsSubmodular g ∧
        (∀ e : Fin 2, (∑ ω : Fin 2, if e ∈ B ω then (μ ω).toReal else 0) ≤ q) ∧
        ∑ ω : Fin 2, (μ ω).toReal * g (B ω) < (1 - q) * g ∅ := by
  let g : Finset (Fin 2) → ℝ := fun S ↦ (cardSqFinTwo Sᶜ : ℝ)
  let B : Fin 2 → Finset (Fin 2) := fun ω ↦ {ω}
  have hg_nonneg : ∀ S : Finset (Fin 2), 0 ≤ g S := fun S ↦ by
    dsimp only [g]
    rw [cardSqFinTwo_apply]
    positivity
  have hg_not_sub : ¬ TauCeti.IsSubmodular g := by
    intro hsub
    have hbad := hsub.apply ({0} : Finset (Fin 2)) {1}
    have hu : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
    have hi : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
    have hc01 : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
    have hcE : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    dsimp only [g] at hbad
    rw [hu, hi, hc01, hcE, hc0, hc1] at hbad
    norm_num [cardSqFinTwo_apply] at hbad
  have hprob : ∀ e : Fin 2,
      (∑ ω : Fin 2, if e ∈ B ω then (uniformFinTwoPMF ω).toReal else 0) ≤ 1 / 2 := fun e ↦ by
    rw [Fin.sum_univ_two]
    fin_cases e <;> simp [B, toReal_uniformFinTwoPMF]
  refine ⟨g, uniformFinTwoPMF, B, 1 / 2, by norm_num, hg_nonneg, hg_not_sub, hprob, ?_⟩
  rw [Fin.sum_univ_two]
  have hcE : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  dsimp only [g, B]
  rw [hcE, hc0, hc1, toReal_uniformFinTwoPMF, toReal_uniformFinTwoPMF]
  norm_num [cardSqFinTwo_apply]

/-- Sharpness counterexample on `Fin 2` (dropping nonnegativity): for the linear (hence
submodular) function `S ↦ 1 - 2 * S.card`, marginal probability bounds hold, yet
`E[g(B)] < (1 - q) * g ∅`. -/
theorem exists_not_nonneg_bfns_subsampling_fail_fin_two :
    ∃ (g : Finset (Fin 2) → ℝ) (μ : PMF (Fin 2)) (B : Fin 2 → Finset (Fin 2)) (q : ℝ),
      0 ≤ q ∧ ¬ (∀ S, 0 ≤ g S) ∧ TauCeti.IsSubmodular g ∧
        (∀ e : Fin 2, (∑ ω : Fin 2, if e ∈ B ω then (μ ω).toReal else 0) ≤ q) ∧
        ∑ ω : Fin 2, (μ ω).toReal * g (B ω) < (1 - q) * g ∅ := by
  let g : Finset (Fin 2) → ℝ := fun S ↦ 1 - 2 * (S.card : ℝ)
  let B : Fin 2 → Finset (Fin 2) := fun ω ↦ {ω}
  have hg_not_nonneg : ¬ (∀ S : Finset (Fin 2), 0 ≤ g S) := fun h ↦ by
    have h1 := h ({0} : Finset (Fin 2))
    norm_num [g] at h1
  have hg_sub : TauCeti.IsSubmodular g := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    dsimp only [g]
    have hcard := congrArg (Nat.cast (R := ℝ)) (Finset.card_union_add_card_inter S T)
    push_cast at hcard
    linarith
  have hprob : ∀ e : Fin 2,
      (∑ ω : Fin 2, if e ∈ B ω then (uniformFinTwoPMF ω).toReal else 0) ≤ 1 / 2 := fun e ↦ by
    rw [Fin.sum_univ_two]
    fin_cases e <;> simp [B, toReal_uniformFinTwoPMF]
  refine ⟨g, uniformFinTwoPMF, B, 1 / 2, by norm_num, hg_not_nonneg, hg_sub, hprob, ?_⟩
  rw [Fin.sum_univ_two]
  dsimp only [g, B]
  rw [toReal_uniformFinTwoPMF, toReal_uniformFinTwoPMF]
  norm_num

end Witnesses

end PaperLib.Optimization
