module

public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Family-Constrained Monotonicity, Submodularity, and Greedy Maximization

Theory of set functions that are monotone or submodular only over a restricted set family
`ℱ : Set (Finset E)`, together with the family-constrained greedy algorithm and its
$(1 - (1 - 1/p)^p)$ and $(1 - e^{-1})$ cardinality-constrained approximation guarantees:

1. **Family-restricted monotonicity (`IsMonotoneOver`)**: `isMonotoneOver_def`,
   `isMonotoneOver_iff`, `IsMonotoneOver.apply`, `IsMonotoneOver.mono`, `isMonotoneOver_univ_iff`,
   single-element insert characterization `isMonotoneOver_iff_insert` on lower sets, and closure
   under addition, nonnegative scalar multiplication, and finite sums.
2. **Family-restricted submodularity (`IsSubmodularOver`)**: diminishing marginal returns
   restricted to `insert i T ∈ ℱ`, pairwise insert characterization `isSubmodularOver_iff_pair` and
   `isSubmodularOver_iff_pair_sub` on lower sets, equivalence with `TauCeti.IsSubmodular` on
   `Set.univ` (`isSubmodularOver_univ_iff`), closure under sums and nonnegative scaling, and the
   disjoint increment bound `IsSubmodularOver.sub_le_sum_marginalReturn`.
3. **Constrained greedy trajectories and guarantees**: feasible candidates `greedyCandidates`,
   functional step/sequence/output operators (`greedyFamilyStep`, `greedyFamilySeq`,
   `greedyFamilyOut`), relational any-tie-breaking trajectory predicates `IsGreedyFamilyStep` and
   `IsGreedyFamilyRun`, exact cardinality `IsGreedyFamilyRun.card_eq_min`, and the cardinality-
   constrained approximation theorems `IsGreedyFamilyRun.approx_of_step_contract` and
   `IsGreedyFamilyRun.approx_of_isSubmodularOver` (specialized to `greedyFamilyOut`), alongside
   concrete `Fin 3` witnesses for local submodularity, greedy execution, tight `3 / 4` ratio, and
   sharpness of `2 * p`-bounded monotonicity.

## Main declarations

* `IsMonotoneOver`, `isMonotoneOver_univ_iff`, `isMonotoneOver_iff_insert`,
  `IsMonotoneOver.add`, `IsMonotoneOver.smul`, `IsMonotoneOver.sum`.
* `IsSubmodularOver`, `isSubmodularOver_iff_pair`, `isSubmodularOver_iff_pair_sub`,
  `isSubmodularOver_univ_iff`, `IsSubmodularOver.add`, `IsSubmodularOver.smul`,
  `IsSubmodularOver.sum`, `IsSubmodularOver.sub_le_sum_marginalReturn`.
* `greedyCandidates`, `greedyFamilyStep`, `greedyFamilySeq`, `greedyFamilyOut`,
  `IsGreedyFamilyStep`, `IsGreedyFamilyRun`, `greedyFamilyOut_isGreedyFamilyRun`,
  `IsGreedyFamilyRun.card_eq_min`.
* `IsGreedyFamilyRun.approx_of_step_contract`, `greedyFamilyOut_approx_of_step_contract`,
  `IsGreedyFamilyRun.approx_of_isSubmodularOver`, `greedyFamilyOut_approx_of_isSubmodularOver`,
  `IsGreedyFamilyRun.approx_of_isSubmodularOver_of_nonneg`,
  `greedyFamilyOut_approx_of_isSubmodularOver_of_nonneg`.
* `exists_isSubmodularOver_not_isSubmodular_fin_three`, `exists_greedyFamilyOut_fin_three`,
  `exists_isGreedyFamilyRun_tight_fin_three`, `exists_isMonotoneOver_card_le_not_approx_fin_three`.

## References

* Shaoning Han, Andrés Gómez, Oleg A. Prokopyev, *Fractional 0-1 programming and submodularity*,
  arXiv:2012.07235 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Family-restricted monotonicity -/

section MonotoneOver

/-- A set function `f : Finset E → K` is monotone over a family `ℱ : Set (Finset E)` if `S ⊆ T`
implies `f S ≤ f T` whenever both `S` and `T` belong to `ℱ`. -/
def IsMonotoneOver {E K : Type*} [LE K] (f : Finset E → K) (ℱ : Set (Finset E)) : Prop :=
  ∀ ⦃S T : Finset E⦄, S ∈ ℱ → T ∈ ℱ → S ⊆ T → f S ≤ f T

/-- Definitional formula for `IsMonotoneOver`. -/
theorem isMonotoneOver_def {E K : Type*} [LE K] (f : Finset E → K) (ℱ : Set (Finset E)) :
    IsMonotoneOver f ℱ = (∀ ⦃S T : Finset E⦄, S ∈ ℱ → T ∈ ℱ → S ⊆ T → f S ≤ f T) := rfl

/-- Characterization of `IsMonotoneOver`. -/
@[simp, grind =]
theorem isMonotoneOver_iff {E K : Type*} [LE K] {f : Finset E → K} {ℱ : Set (Finset E)} :
    IsMonotoneOver f ℱ ↔ ∀ ⦃S T : Finset E⦄, S ∈ ℱ → T ∈ ℱ → S ⊆ T → f S ≤ f T := Iff.rfl

/-- Extract monotonicity `f S ≤ f T` from `IsMonotoneOver f ℱ` on `S ∈ ℱ`, `T ∈ ℱ`, `S ⊆ T`. -/
theorem IsMonotoneOver.apply {E K : Type*} [LE K] {f : Finset E → K} {ℱ : Set (Finset E)}
    (hf : IsMonotoneOver f ℱ) {S T : Finset E} (hS : S ∈ ℱ) (hT : T ∈ ℱ) (hST : S ⊆ T) :
    f S ≤ f T :=
  hf hS hT hST

/-- Monotonicity over `ℱ` restricts to every subfamily `𝒢 ⊆ ℱ`. -/
theorem IsMonotoneOver.mono {E K : Type*} [LE K] {f : Finset E → K} {ℱ 𝒢 : Set (Finset E)}
    (hf : IsMonotoneOver f ℱ) (h𝒢ℱ : 𝒢 ⊆ ℱ) : IsMonotoneOver f 𝒢 :=
  fun _ _ hS hT hST ↦ hf (h𝒢ℱ hS) (h𝒢ℱ hT) hST

/-- Any globally monotone set function is monotone over every family `ℱ`. -/
theorem Monotone.isMonotoneOver {E K : Type*} [Preorder K] {f : Finset E → K} (hf : Monotone f)
    (ℱ : Set (Finset E)) : IsMonotoneOver f ℱ :=
  fun _ _ _ _ hST ↦ hf hST

/-- Monotonicity over `Set.univ` is equivalent to global `Monotone f`. -/
theorem isMonotoneOver_univ_iff {E K : Type*} [Preorder K] {f : Finset E → K} :
    IsMonotoneOver f Set.univ ↔ Monotone f :=
  ⟨fun h _ _ hST ↦ h (Set.mem_univ _) (Set.mem_univ _) hST,
    fun h _ _ _ _ hST ↦ h hST⟩

/-- On a lower-set family `ℱ`, `f` is monotone over `ℱ` if and only if single-element insertions
inside `ℱ` do not decrease `f`. -/
theorem isMonotoneOver_iff_insert {E K : Type*} [DecidableEq E] [Preorder K]
    {f : Finset E → K} {ℱ : Set (Finset E)} (hℱ : IsLowerSet ℱ) :
    IsMonotoneOver f ℱ ↔
      ∀ ⦃S : Finset E⦄ ⦃i : E⦄, i ∉ S → insert i S ∈ ℱ → f S ≤ f (insert i S) := by
  refine ⟨fun hf S i hi hiS ↦ hf (hℱ (Finset.subset_insert i S) hiS) hiS
    (Finset.subset_insert i S), fun h S T hS hT hST ↦ ?_⟩
  have hdiff : ∀ D : Finset E, Disjoint S D → S ∪ D ∈ ℱ → f S ≤ f (S ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert i D' hiD ih =>
      intro hdisj hmem
      rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.union_insert] at hmem ⊢
      have hsub_mem : S ∪ D' ∈ ℱ := hℱ (Finset.subset_insert i (S ∪ D')) hmem
      have hi_not : i ∉ S ∪ D' := by simp [hdisj.1, hiD]
      exact (ih hdisj.2 hsub_mem).trans (h hi_not hmem)
  simpa only [Finset.union_sdiff_of_subset hST] using
    hdiff (T \ S) Finset.disjoint_sdiff (by simpa [Finset.union_sdiff_of_subset hST] using hT)

/-- Pointwise sums preserve monotonicity over a family `ℱ`. -/
theorem IsMonotoneOver.add {E K : Type*} [Add K] [Preorder K] [AddLeftMono K] [AddRightMono K]
    {f g : Finset E → K} {ℱ : Set (Finset E)}
    (hf : IsMonotoneOver f ℱ) (hg : IsMonotoneOver g ℱ) :
    IsMonotoneOver (fun S ↦ f S + g S) ℱ :=
  fun _ _ hS hT hST ↦ add_le_add (hf hS hT hST) (hg hS hT hST)

/-- Nonnegative scalar multiplication preserves monotonicity over a family `ℱ`. -/
theorem IsMonotoneOver.smul {E K R : Type*} [SMul R K] [Zero R] [Preorder R] [Preorder K]
    [PosSMulMono R K] {f : Finset E → K} {ℱ : Set (Finset E)} (hf : IsMonotoneOver f ℱ)
    {c : R} (hc : 0 ≤ c) : IsMonotoneOver (fun S ↦ c • f S) ℱ :=
  fun _ _ hS hT hST ↦ smul_le_smul_of_nonneg_left (hf hS hT hST) hc

/-- Finite sums preserve monotonicity over a family `ℱ`. -/
theorem IsMonotoneOver.sum {ι E K : Type*} [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {s : Finset ι} {f : ι → Finset E → K} {ℱ : Set (Finset E)}
    (hf : ∀ i ∈ s, IsMonotoneOver (f i) ℱ) :
    IsMonotoneOver (fun S ↦ ∑ i ∈ s, f i S) ℱ :=
  fun _ _ hS hT hST ↦ Finset.sum_le_sum fun i hi ↦ hf i hi hS hT hST

end MonotoneOver

/-! ### Family-restricted submodularity -/

section SubmodularOver

/-- A set function `f : Finset E → K` is submodular over a family `ℱ : Set (Finset E)` if it
satisfies diminishing marginal returns `marginalReturn f i T ≤ marginalReturn f i S` whenever
`S ⊆ T`, `i ∉ T`, and `insert i T ∈ ℱ`. -/
def IsSubmodularOver {E K : Type*} [DecidableEq E] [AddCommGroup K] [LE K]
    (f : Finset E → K) (ℱ : Set (Finset E)) : Prop :=
  ∀ ⦃S T : Finset E⦄ ⦃i : E⦄,
    S ⊆ T → i ∉ T → insert i T ∈ ℱ → marginalReturn f i T ≤ marginalReturn f i S

/-- Definitional formula for `IsSubmodularOver`. -/
theorem isSubmodularOver_def {E K : Type*} [DecidableEq E] [AddCommGroup K] [LE K]
    (f : Finset E → K) (ℱ : Set (Finset E)) :
    IsSubmodularOver f ℱ =
      (∀ ⦃S T : Finset E⦄ ⦃i : E⦄,
        S ⊆ T → i ∉ T → insert i T ∈ ℱ → marginalReturn f i T ≤ marginalReturn f i S) := rfl

/-- Characterization of `IsSubmodularOver`. -/
@[simp, grind =]
theorem isSubmodularOver_iff {E K : Type*} [DecidableEq E] [AddCommGroup K] [LE K]
    {f : Finset E → K} {ℱ : Set (Finset E)} :
    IsSubmodularOver f ℱ ↔
      ∀ ⦃S T : Finset E⦄ ⦃i : E⦄,
        S ⊆ T → i ∉ T → insert i T ∈ ℱ → marginalReturn f i T ≤ marginalReturn f i S := Iff.rfl

/-- Extract diminishing marginal return `marginalReturn f i T ≤ marginalReturn f i S` from
`IsSubmodularOver f ℱ`. -/
theorem IsSubmodularOver.apply {E K : Type*} [DecidableEq E] [AddCommGroup K] [LE K]
    {f : Finset E → K} {ℱ : Set (Finset E)} (hf : IsSubmodularOver f ℱ)
    {S T : Finset E} {i : E} (hST : S ⊆ T) (hi : i ∉ T) (hiT : insert i T ∈ ℱ) :
    marginalReturn f i T ≤ marginalReturn f i S :=
  hf hST hi hiT

/-- Submodularity over `ℱ` restricts to every subfamily `𝒢 ⊆ ℱ`. -/
theorem IsSubmodularOver.mono {E K : Type*} [DecidableEq E] [AddCommGroup K] [LE K]
    {f : Finset E → K} {ℱ 𝒢 : Set (Finset E)}
    (hf : IsSubmodularOver f ℱ) (h𝒢ℱ : 𝒢 ⊆ ℱ) : IsSubmodularOver f 𝒢 :=
  fun _ _ _ hST hi hiT ↦ hf hST hi (h𝒢ℱ hiT)

/-- Any globally submodular set function is submodular over every family `ℱ`. -/
theorem TauCeti.IsSubmodular.isSubmodularOver {E K : Type*} [DecidableEq E] [AddCommGroup K]
    [Preorder K] [IsOrderedAddMonoid K] {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (ℱ : Set (Finset E)) : IsSubmodularOver f ℱ :=
  fun _ _ _ hST hi _ ↦ hf.marginalReturn_le_of_subset hST hi

/-- On a lower-set family `ℱ`, `IsSubmodularOver f ℱ` is equivalent to pairwise diminishing
marginal returns `marginalReturn f i (insert j S) ≤ marginalReturn f i S`. -/
theorem isSubmodularOver_iff_pair {E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K]
    {f : Finset E → K} {ℱ : Set (Finset E)} (hℱ : IsLowerSet ℱ) :
    IsSubmodularOver f ℱ ↔
      ∀ ⦃S : Finset E⦄ ⦃i j : E⦄,
        i ∉ S → j ∉ S → i ≠ j → insert i (insert j S) ∈ ℱ →
          marginalReturn f i (insert j S) ≤ marginalReturn f i S := by
  refine ⟨fun hf S i j hi hj hij hijS ↦
    hf (Finset.subset_insert j S) (by simp [hi, hij]) hijS, fun h S T i hST hiT hiTmem ↦ ?_⟩
  have hdiff : ∀ D : Finset E, Disjoint S D → i ∉ S ∪ D → insert i (S ∪ D) ∈ ℱ →
      marginalReturn f i (S ∪ D) ≤ marginalReturn f i S := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _ _
      simp
    | @insert j D' hjD ih =>
      intro hdisj hiSD hmem
      rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.union_insert] at hiSD hmem ⊢
      have hij : i ≠ j := fun heq ↦ hiSD (by simp [heq])
      have hiU : i ∉ S ∪ D' := fun hm ↦ hiSD (Finset.mem_insert_of_mem hm)
      have hjU : j ∉ S ∪ D' := by simp [hdisj.1, hjD]
      have hmemU : insert i (S ∪ D') ∈ ℱ :=
        hℱ (Finset.insert_subset_insert i (Finset.subset_insert j (S ∪ D'))) hmem
      exact (h hiU hjU hij hmem).trans (ih hdisj.2 hiU hmemU)
  simpa only [Finset.union_sdiff_of_subset hST] using
    hdiff (T \ S) Finset.disjoint_sdiff (by simpa [Finset.union_sdiff_of_subset hST] using hiT)
      (by simpa [Finset.union_sdiff_of_subset hST] using hiTmem)

/-- Difference form of `isSubmodularOver_iff_pair` on lower-set families: `IsSubmodularOver f ℱ`
is equivalent to `f (insert j (insert i S)) - f (insert j S) ≤ f (insert i S) - f S` for
`i ∉ S`, `j ∉ S`, `i ≠ j`, and `insert i (insert j S) ∈ ℱ`. -/
theorem isSubmodularOver_iff_pair_sub {E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K]
    {f : Finset E → K} {ℱ : Set (Finset E)} (hℱ : IsLowerSet ℱ) :
    IsSubmodularOver f ℱ ↔
      ∀ ⦃S : Finset E⦄ ⦃i j : E⦄,
        i ∉ S → j ∉ S → i ≠ j → insert i (insert j S) ∈ ℱ →
          f (insert j (insert i S)) - f (insert j S) ≤ f (insert i S) - f S := by
  rw [isSubmodularOver_iff_pair hℱ]
  refine forall₄_congr fun S i j _ ↦ forall₃_congr fun _ _ _ ↦ ?_
  rw [marginalReturn_def, marginalReturn_def, Finset.insert_comm j i S]

/-- Submodularity over `Set.univ` is equivalent to global `TauCeti.IsSubmodular f`. -/
theorem isSubmodularOver_univ_iff {E K : Type*} [DecidableEq E] [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {f : Finset E → K} :
    IsSubmodularOver f Set.univ ↔ TauCeti.IsSubmodular f := by
  rw [isSubmodularOver_iff, isSubmodular_iff_marginalReturn_antitone]
  exact ⟨fun h S T hST i hi ↦ h hST hi (Set.mem_univ _),
    fun h S T i hST hi _ ↦ h hST hi⟩

/-- Pointwise sums preserve submodularity over a family `ℱ`. -/
theorem IsSubmodularOver.add {E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] {f g : Finset E → K} {ℱ : Set (Finset E)}
    (hf : IsSubmodularOver f ℱ) (hg : IsSubmodularOver g ℱ) :
    IsSubmodularOver (fun S ↦ f S + g S) ℱ := by
  intro S T i hST hi hiT
  rw [marginalReturn_add, marginalReturn_add]
  exact add_le_add (hf hST hi hiT) (hg hST hi hiT)

/-- Nonnegative scalar multiplication preserves submodularity over a family `ℱ`. -/
theorem IsSubmodularOver.smul {E K R : Type*} [DecidableEq E] [Zero R] [Preorder R]
    [AddCommGroup K] [Preorder K] [DistribSMul R K] [PosSMulMono R K]
    {f : Finset E → K} {ℱ : Set (Finset E)} (hf : IsSubmodularOver f ℱ) {c : R} (hc : 0 ≤ c) :
    IsSubmodularOver (fun S ↦ c • f S) ℱ := by
  intro S T i hST hi hiT
  rw [marginalReturn_smul, marginalReturn_smul]
  exact smul_le_smul_of_nonneg_left (hf hST hi hiT) hc

/-- Marginal returns distribute over finite sums of set functions. -/
@[simp]
theorem marginalReturn_sum {ι E K : Type*} [DecidableEq E] [AddCommGroup K]
    (s : Finset ι) (f : ι → Finset E → K) (e : E) (S : Finset E) :
    marginalReturn (fun T ↦ ∑ j ∈ s, f j T) e S = ∑ j ∈ s, marginalReturn (f j) e S := by
  simp only [marginalReturn_def, Finset.sum_sub_distrib]

/-- Finite sums preserve submodularity over a family `ℱ`. -/
theorem IsSubmodularOver.sum {ι E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] {s : Finset ι} {f : ι → Finset E → K} {ℱ : Set (Finset E)}
    (hf : ∀ j ∈ s, IsSubmodularOver (f j) ℱ) :
    IsSubmodularOver (fun S ↦ ∑ j ∈ s, f j S) ℱ := by
  intro S T i hST hi hiT
  rw [marginalReturn_sum, marginalReturn_sum]
  exact Finset.sum_le_sum fun j hj ↦ hf j hj hST hi hiT

/-- On a lower-set family `ℱ`, any submodular function over `ℱ` satisfies the disjoint increment
bound `f (S ∪ R) - f S ≤ ∑ x ∈ R, marginalReturn f x S` whenever `Disjoint S R` and `S ∪ R ∈ ℱ`. -/
theorem IsSubmodularOver.sub_le_sum_marginalReturn {E K : Type*} [DecidableEq E] [AddCommGroup K]
    [Preorder K] [IsOrderedAddMonoid K] {f : Finset E → K} {ℱ : Set (Finset E)}
    (hf : IsSubmodularOver f ℱ) (hℱ : IsLowerSet ℱ) {S R : Finset E}
    (hdisj : Disjoint S R) (hmem : S ∪ R ∈ ℱ) :
    f (S ∪ R) - f S ≤ ∑ x ∈ R, marginalReturn f x S := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert x R' hxR ih =>
    rw [Finset.disjoint_insert_right] at hdisj
    rw [Finset.union_insert] at hmem ⊢
    have hmem_sub : S ∪ R' ∈ ℱ := hℱ (Finset.subset_insert x (S ∪ R')) hmem
    have hih := ih hdisj.2 hmem_sub
    have hx_not : x ∉ S ∪ R' := by simp [hdisj.1, hxR]
    have hstep := hf Finset.subset_union_left hx_not hmem
    rw [Finset.sum_insert hxR]
    have hsum :
        (f (insert x (S ∪ R')) - f (S ∪ R')) + (f (S ∪ R') - f S) =
          f (insert x (S ∪ R')) - f S := sub_add_sub_cancel _ _ _
    rw [← hsum]
    exact add_le_add (by simpa [marginalReturn_def] using hstep) hih

/-- Combined monotonicity and submodularity over a lower-set family `ℱ` gives
`f T - f S ≤ ∑ x ∈ T \ S, marginalReturn f x S` whenever `S ∪ T ∈ ℱ`. -/
theorem IsSubmodularOver.sub_le_sum_marginalReturn_of_isMonotoneOver {E K : Type*} [DecidableEq E]
    [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K] {f : Finset E → K} {ℱ : Set (Finset E)}
    (hsub : IsSubmodularOver f ℱ) (hmono : IsMonotoneOver f ℱ) (hℱ : IsLowerSet ℱ)
    {S T : Finset E} (hST : S ∪ T ∈ ℱ) :
    f T - f S ≤ ∑ x ∈ T \ S, marginalReturn f x S := by
  have hTmem : T ∈ ℱ := hℱ Finset.subset_union_right hST
  have hT_le : f T ≤ f (S ∪ T) := hmono hTmem hST Finset.subset_union_right
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ (T \ S) = S ∪ T := Finset.union_sdiff_self_eq_union
  have hbound := hsub.sub_le_sum_marginalReturn hℱ hdisj (by rwa [hunion])
  rw [hunion] at hbound
  exact (sub_le_sub_right hT_le (f S)).trans hbound

end SubmodularOver

/-! ### Family-constrained greedy trajectories and approximation guarantees -/

section GreedyFamily
variable {E : Type*} [DecidableEq E]

/-- Feasible candidate elements `ℓ ∈ U \ S` whose insertion keeps the current set inside `ℱ`. -/
noncomputable def greedyCandidates (U : Finset E) (ℱ : Set (Finset E)) (S : Finset E) :
    Finset E :=
  @Finset.filter E (fun ℓ ↦ insert ℓ S ∈ ℱ) (Classical.decPred _) (U \ S)

/-- Definitional formula for `greedyCandidates`. -/
theorem greedyCandidates_def (U : Finset E) (ℱ : Set (Finset E)) (S : Finset E) :
    greedyCandidates U ℱ S =
      @Finset.filter E (fun ℓ ↦ insert ℓ S ∈ ℱ) (Classical.decPred _) (U \ S) := rfl

/-- Membership characterization for `greedyCandidates U ℱ S`. -/
@[simp, grind =]
theorem mem_greedyCandidates_iff {U : Finset E} {ℱ : Set (Finset E)} {S : Finset E} {ℓ : E} :
    ℓ ∈ greedyCandidates U ℱ S ↔ ℓ ∈ U ∧ ℓ ∉ S ∧ insert ℓ S ∈ ℱ := by
  simp [greedyCandidates_def, and_assoc]

/-- Every feasible candidate belongs to `U \ S`. -/
theorem greedyCandidates_subset_sdiff (U : Finset E) (ℱ : Set (Finset E)) (S : Finset E) :
    greedyCandidates U ℱ S ⊆ U \ S := by
  intro ℓ hℓ
  rw [mem_greedyCandidates_iff] at hℓ
  exact Finset.mem_sdiff.mpr ⟨hℓ.1, hℓ.2.1⟩

/-- Every feasible candidate belongs to the ground pool `U`. -/
theorem greedyCandidates_subset (U : Finset E) (ℱ : Set (Finset E)) (S : Finset E) :
    greedyCandidates U ℱ S ⊆ U :=
  (greedyCandidates_subset_sdiff U ℱ S).trans Finset.sdiff_subset

/-- One constrained greedy step on `S` over ground pool `U` and family `ℱ`, adjoining a feasible
candidate `ℓ ∈ greedyCandidates U ℱ S` maximizing `marginalReturn f ℓ S` when candidates exist. -/
noncomputable def greedyFamilyStep (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E))
    (S : Finset E) : Finset E :=
  greedyPoolStep (fun x T ↦ marginalReturn f x T) (greedyCandidates U ℱ S) S

/-- Definitional formula for `greedyFamilyStep`. -/
theorem greedyFamilyStep_def (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E))
    (S : Finset E) :
    greedyFamilyStep f U ℱ S =
      greedyPoolStep (fun x T ↦ marginalReturn f x T) (greedyCandidates U ℱ S) S := rfl

/-- When no feasible candidates remain, `greedyFamilyStep` fixes `S`. -/
theorem greedyFamilyStep_of_candidates_empty (f : Finset E → ℝ) (U : Finset E)
    (ℱ : Set (Finset E)) {S : Finset E} (h : greedyCandidates U ℱ S = ∅) :
    greedyFamilyStep f U ℱ S = S := by
  rw [greedyFamilyStep_def, h, greedyPoolStep_of_empty]

/-- When feasible candidates exist, `greedyFamilyStep` inserts a marginal-return maximizer
`m ∈ greedyCandidates U ℱ S`. -/
theorem exists_mem_greedyFamilyStep (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E))
    {S : Finset E} (h : (greedyCandidates U ℱ S).Nonempty) :
    ∃ m ∈ greedyCandidates U ℱ S, greedyFamilyStep f U ℱ S = insert m S ∧
      ∀ y ∈ greedyCandidates U ℱ S, marginalReturn f y S ≤ marginalReturn f m S :=
  exists_mem_greedyPoolStep (score := fun x T ↦ marginalReturn f x T) (S := S) h

/-- Every constrained greedy step contains the previous set `S`. -/
theorem subset_greedyFamilyStep (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E))
    (S : Finset E) : S ⊆ greedyFamilyStep f U ℱ S :=
  subset_greedyPoolStep (fun x T ↦ marginalReturn f x T) (greedyCandidates U ℱ S) S

/-- If `S ⊆ U`, then `greedyFamilyStep f U ℱ S` stays inside `U`. -/
theorem greedyFamilyStep_subset (f : Finset E → ℝ) {U : Finset E} (ℱ : Set (Finset E))
    {S : Finset E} (hSU : S ⊆ U) : greedyFamilyStep f U ℱ S ⊆ U := by
  by_cases h : (greedyCandidates U ℱ S).Nonempty
  · obtain ⟨m, hm, heq, _⟩ := exists_mem_greedyFamilyStep f U ℱ h
    rw [heq]
    exact Finset.insert_subset_iff.mpr ⟨(mem_greedyCandidates_iff.mp hm).1, hSU⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [greedyFamilyStep_of_candidates_empty f U ℱ h]
    exact hSU

/-- If `S ∈ ℱ`, then `greedyFamilyStep f U ℱ S` remains in `ℱ`. -/
theorem greedyFamilyStep_mem (f : Finset E → ℝ) (U : Finset E) {ℱ : Set (Finset E)}
    {S : Finset E} (hS : S ∈ ℱ) : greedyFamilyStep f U ℱ S ∈ ℱ := by
  by_cases h : (greedyCandidates U ℱ S).Nonempty
  · obtain ⟨m, hm, heq, _⟩ := exists_mem_greedyFamilyStep f U ℱ h
    rw [heq]
    exact (mem_greedyCandidates_iff.mp hm).2.2
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [greedyFamilyStep_of_candidates_empty f U ℱ h]
    exact hS

/-- One constrained greedy step increases cardinality by at most `1`. -/
theorem card_greedyFamilyStep_le (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E))
    (S : Finset E) : (greedyFamilyStep f U ℱ S).card ≤ S.card + 1 :=
  card_greedyPoolStep_le (fun x T ↦ marginalReturn f x T) (greedyCandidates U ℱ S) S

/-- Iterated constrained greedy sequence starting from `∅` over `(U, ℱ)`. -/
noncomputable def greedyFamilySeq (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E)) :
    ℕ → Finset E
  | 0 => ∅
  | i + 1 => greedyFamilyStep f U ℱ (greedyFamilySeq f U ℱ i)

/-- At step `0`, `greedyFamilySeq` starts at `∅`. -/
@[simp, grind =]
theorem greedyFamilySeq_zero (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E)) :
    greedyFamilySeq f U ℱ 0 = ∅ := rfl

/-- Step recurrence unfolding `greedyFamilySeq f U ℱ (i + 1)`. -/
@[simp, grind =]
theorem greedyFamilySeq_succ (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E)) (i : ℕ) :
    greedyFamilySeq f U ℱ (i + 1) = greedyFamilyStep f U ℱ (greedyFamilySeq f U ℱ i) := rfl

/-- `greedyFamilySeq` is monotone under inclusion. -/
theorem greedyFamilySeq_mono (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E)) :
    Monotone (greedyFamilySeq f U ℱ) :=
  monotone_nat_of_le_succ fun i ↦ subset_greedyFamilyStep f U ℱ (greedyFamilySeq f U ℱ i)

/-- Every iterate `greedyFamilySeq f U ℱ i` is contained in `U`. -/
theorem greedyFamilySeq_subset (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E)) (i : ℕ) :
    greedyFamilySeq f U ℱ i ⊆ U := by
  induction i with
  | zero => exact Finset.empty_subset U
  | succ j ih => exact greedyFamilyStep_subset f ℱ ih

/-- When `∅ ∈ ℱ`, every iterate `greedyFamilySeq f U ℱ i` belongs to `ℱ`. -/
theorem greedyFamilySeq_mem (f : Finset E → ℝ) (U : Finset E) {ℱ : Set (Finset E)}
    (h0 : ∅ ∈ ℱ) (i : ℕ) : greedyFamilySeq f U ℱ i ∈ ℱ := by
  induction i with
  | zero => exact h0
  | succ j ih => exact greedyFamilyStep_mem f U ih

/-- After `i` steps, `greedyFamilySeq f U ℱ i` has cardinality at most `i`. -/
theorem card_greedyFamilySeq_le (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E)) (i : ℕ) :
    (greedyFamilySeq f U ℱ i).card ≤ i := by
  induction i with
  | zero => simp
  | succ j ih =>
    exact (card_greedyFamilyStep_le f U ℱ (greedyFamilySeq f U ℱ j)).trans
      (Nat.add_le_add_right ih 1)

/-- The canonical constrained greedy output after `U.card` steps on ground pool `U` and family
`ℱ`. -/
noncomputable def greedyFamilyOut (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E)) :
    Finset E :=
  greedyFamilySeq f U ℱ U.card

/-- Definitional formula for `greedyFamilyOut`. -/
theorem greedyFamilyOut_def (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E)) :
    greedyFamilyOut f U ℱ = greedyFamilySeq f U ℱ U.card := rfl

/-- `greedyFamilyOut f U ℱ` is contained in the ground pool `U`. -/
theorem greedyFamilyOut_subset (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E)) :
    greedyFamilyOut f U ℱ ⊆ U :=
  greedyFamilySeq_subset f U ℱ U.card

/-- When `∅ ∈ ℱ`, `greedyFamilyOut f U ℱ` belongs to `ℱ`. -/
theorem greedyFamilyOut_mem (f : Finset E → ℝ) (U : Finset E) {ℱ : Set (Finset E)}
    (h0 : ∅ ∈ ℱ) : greedyFamilyOut f U ℱ ∈ ℱ :=
  greedyFamilySeq_mem f U h0 U.card

/-- Relational single-step predicate allowing arbitrary tie-breaking among marginal-return
maximizers in `greedyCandidates U ℱ S`. -/
def IsGreedyFamilyStep (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E))
    (S S' : Finset E) : Prop :=
  (greedyCandidates U ℱ S = ∅ ∧ S' = S) ∨
    ∃ m ∈ greedyCandidates U ℱ S, S' = insert m S ∧
      ∀ y ∈ greedyCandidates U ℱ S, marginalReturn f y S ≤ marginalReturn f m S

/-- Definitional formula for `IsGreedyFamilyStep`. -/
theorem isGreedyFamilyStep_def (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E))
    (S S' : Finset E) :
    IsGreedyFamilyStep f U ℱ S S' =
      ((greedyCandidates U ℱ S = ∅ ∧ S' = S) ∨
        ∃ m ∈ greedyCandidates U ℱ S, S' = insert m S ∧
          ∀ y ∈ greedyCandidates U ℱ S, marginalReturn f y S ≤ marginalReturn f m S) := rfl

/-- Characterization of `IsGreedyFamilyStep`. -/
@[simp, grind =]
theorem isGreedyFamilyStep_iff {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {S S' : Finset E} :
    IsGreedyFamilyStep f U ℱ S S' ↔
      (greedyCandidates U ℱ S = ∅ ∧ S' = S) ∨
        ∃ m ∈ greedyCandidates U ℱ S, S' = insert m S ∧
          ∀ y ∈ greedyCandidates U ℱ S, marginalReturn f y S ≤ marginalReturn f m S := Iff.rfl

/-- `greedyFamilyStep f U ℱ S` satisfies `IsGreedyFamilyStep`. -/
theorem greedyFamilyStep_isGreedyFamilyStep (f : Finset E → ℝ) (U : Finset E)
    (ℱ : Set (Finset E)) (S : Finset E) :
    IsGreedyFamilyStep f U ℱ S (greedyFamilyStep f U ℱ S) := by
  by_cases h : (greedyCandidates U ℱ S).Nonempty
  · exact Or.inr (exists_mem_greedyFamilyStep f U ℱ h)
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    exact Or.inl ⟨h, greedyFamilyStep_of_candidates_empty f U ℱ h⟩

/-- A valid greedy step contains the previous set `S`. -/
theorem IsGreedyFamilyStep.subset_left {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {S S' : Finset E} (h : IsGreedyFamilyStep f U ℱ S S') : S ⊆ S' := by
  rcases h with ⟨_, rfl⟩ | ⟨m, _, rfl, _⟩
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert m S

/-- A valid greedy step preserves inclusion in `U`. -/
theorem IsGreedyFamilyStep.subset {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {S S' : Finset E} (h : IsGreedyFamilyStep f U ℱ S S') (hSU : S ⊆ U) : S' ⊆ U := by
  rcases h with ⟨_, rfl⟩ | ⟨m, hm, rfl, _⟩
  · exact hSU
  · exact Finset.insert_subset_iff.mpr ⟨(mem_greedyCandidates_iff.mp hm).1, hSU⟩

/-- A valid greedy step preserves membership in `ℱ`. -/
theorem IsGreedyFamilyStep.mem_family {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {S S' : Finset E} (h : IsGreedyFamilyStep f U ℱ S S') (hS : S ∈ ℱ) : S' ∈ ℱ := by
  rcases h with ⟨_, rfl⟩ | ⟨m, hm, rfl, _⟩
  · exact hS
  · exact (mem_greedyCandidates_iff.mp hm).2.2

/-- A valid greedy step increases cardinality by at most `1`. -/
theorem IsGreedyFamilyStep.card_le {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {S S' : Finset E} (h : IsGreedyFamilyStep f U ℱ S S') : S'.card ≤ S.card + 1 := by
  rcases h with ⟨_, heq⟩ | ⟨m, _, rfl, _⟩
  · rw [heq]
    exact Nat.le_succ S.card
  · exact Finset.card_insert_le m S

/-- When candidates exist, a valid greedy step strictly increases cardinality by `1`. -/
theorem IsGreedyFamilyStep.card_eq_succ {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {S S' : Finset E} (h : IsGreedyFamilyStep f U ℱ S S')
    (hne : (greedyCandidates U ℱ S).Nonempty) : S'.card = S.card + 1 := by
  rcases h with ⟨hemp, _⟩ | ⟨m, hm, rfl, _⟩
  · exact False.elim (hne.ne_empty hemp)
  · exact Finset.card_insert_of_notMem (mem_greedyCandidates_iff.mp hm).2.1

/-- Relational trajectory predicate for any-tie-breaking constrained greedy runs: `seq` starts at
`∅`, advances by `IsGreedyFamilyStep`, and terminates with `out = seq k` at some state where no
feasible candidates remain. -/
def IsGreedyFamilyRun (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E))
    (seq : ℕ → Finset E) (out : Finset E) : Prop :=
  seq 0 = ∅ ∧ (∀ i, IsGreedyFamilyStep f U ℱ (seq i) (seq (i + 1))) ∧
    ∃ k, greedyCandidates U ℱ (seq k) = ∅ ∧ out = seq k

/-- Definitional formula for `IsGreedyFamilyRun`. -/
theorem isGreedyFamilyRun_def (f : Finset E → ℝ) (U : Finset E) (ℱ : Set (Finset E))
    (seq : ℕ → Finset E) (out : Finset E) :
    IsGreedyFamilyRun f U ℱ seq out =
      (seq 0 = ∅ ∧ (∀ i, IsGreedyFamilyStep f U ℱ (seq i) (seq (i + 1))) ∧
        ∃ k, greedyCandidates U ℱ (seq k) = ∅ ∧ out = seq k) := rfl

/-- Characterization of `IsGreedyFamilyRun`. -/
@[simp, grind =]
theorem isGreedyFamilyRun_iff {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} {out : Finset E} :
    IsGreedyFamilyRun f U ℱ seq out ↔
      seq 0 = ∅ ∧ (∀ i, IsGreedyFamilyStep f U ℱ (seq i) (seq (i + 1))) ∧
        ∃ k, greedyCandidates U ℱ (seq k) = ∅ ∧ out = seq k := Iff.rfl

private lemma seq_eq_of_candidates_empty {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} (hsteps : ∀ i, IsGreedyFamilyStep f U ℱ (seq i) (seq (i + 1)))
    {k : ℕ} (hcand : greedyCandidates U ℱ (seq k) = ∅) :
    ∀ j, k ≤ j → seq j = seq k := by
  have hadd : ∀ d, seq (k + d) = seq k := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hcand_d : greedyCandidates U ℱ (seq (k + d)) = ∅ := by rwa [ih]
      rcases hsteps (k + d) with ⟨_, heq⟩ | ⟨m, hm, _⟩
      · exact heq.trans ih
      · simp [hcand_d] at hm
  intro j hkj
  rw [← Nat.add_sub_of_le hkj]
  exact hadd (j - k)

private lemma seq_subset_of_steps {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} (h0 : seq 0 = ∅)
    (hsteps : ∀ i, IsGreedyFamilyStep f U ℱ (seq i) (seq (i + 1))) (i : ℕ) : seq i ⊆ U := by
  induction i with
  | zero =>
    rw [h0]
    exact Finset.empty_subset U
  | succ j ih => exact (hsteps j).subset ih

private lemma seq_candidates_empty_at_card {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} (h0 : seq 0 = ∅)
    (hsteps : ∀ i, IsGreedyFamilyStep f U ℱ (seq i) (seq (i + 1))) :
    greedyCandidates U ℱ (seq U.card) = ∅ := by
  by_cases hex : ∃ k ≤ U.card, greedyCandidates U ℱ (seq k) = ∅
  · obtain ⟨k, hk, hcand⟩ := hex
    rw [seq_eq_of_candidates_empty hsteps hcand U.card hk]
    exact hcand
  · push Not at hex
    have hcard : ∀ i ≤ U.card, (seq i).card = i := by
      intro i hi
      induction i with
      | zero => simp [h0]
      | succ j ih =>
        have hj : j < U.card := Nat.lt_of_succ_le hi
        have hne : (greedyCandidates U ℱ (seq j)).Nonempty := hex j hj.le
        rw [(hsteps j).card_eq_succ hne, ih hj.le]
    have hsub : seq U.card ⊆ U := seq_subset_of_steps h0 hsteps U.card
    have heq : seq U.card = U :=
      Finset.eq_of_subset_of_card_le hsub (hcard U.card le_rfl).ge
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    have hmem := mem_greedyCandidates_iff.mp hℓ
    have hmemU : ℓ ∈ U := hmem.1
    rw [← heq] at hmemU
    exact hmem.2.1 hmemU

/-- The canonical functional trajectory `(greedyFamilySeq f U ℱ, greedyFamilyOut f U ℱ)` is an
`IsGreedyFamilyRun`. -/
theorem greedyFamilyOut_isGreedyFamilyRun (f : Finset E → ℝ) (U : Finset E)
    (ℱ : Set (Finset E)) :
    IsGreedyFamilyRun f U ℱ (greedyFamilySeq f U ℱ) (greedyFamilyOut f U ℱ) := by
  refine ⟨rfl, fun i ↦ greedyFamilyStep_isGreedyFamilyStep f U ℱ _, U.card, ?_, rfl⟩
  exact seq_candidates_empty_at_card rfl fun i ↦ greedyFamilyStep_isGreedyFamilyStep f U ℱ _

/-- Every iterate in an `IsGreedyFamilyRun` is monotone under inclusion. -/
theorem IsGreedyFamilyRun.seq_mono {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} {out : Finset E} (hrun : IsGreedyFamilyRun f U ℱ seq out) :
    Monotone seq :=
  monotone_nat_of_le_succ fun i ↦ (hrun.2.1 i).subset_left

/-- Every iterate in an `IsGreedyFamilyRun` is contained in `U`. -/
theorem IsGreedyFamilyRun.seq_subset {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} {out : Finset E} (hrun : IsGreedyFamilyRun f U ℱ seq out) (i : ℕ) :
    seq i ⊆ U :=
  seq_subset_of_steps hrun.1 hrun.2.1 i

/-- The output of an `IsGreedyFamilyRun` is contained in `U`. -/
theorem IsGreedyFamilyRun.subset {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} {out : Finset E} (hrun : IsGreedyFamilyRun f U ℱ seq out) :
    out ⊆ U := by
  obtain ⟨k, _, rfl⟩ := hrun.2.2
  exact hrun.seq_subset k

/-- When `∅ ∈ ℱ`, every iterate in an `IsGreedyFamilyRun` belongs to `ℱ`. -/
theorem IsGreedyFamilyRun.seq_mem_family {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} {out : Finset E} (hrun : IsGreedyFamilyRun f U ℱ seq out)
    (h0 : ∅ ∈ ℱ) (i : ℕ) : seq i ∈ ℱ := by
  induction i with
  | zero =>
    rw [hrun.1]
    exact h0
  | succ j ih => exact (hrun.2.1 j).mem_family ih

/-- When `∅ ∈ ℱ`, the output of an `IsGreedyFamilyRun` belongs to `ℱ`. -/
theorem IsGreedyFamilyRun.mem_family {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} {out : Finset E} (hrun : IsGreedyFamilyRun f U ℱ seq out)
    (h0 : ∅ ∈ ℱ) : out ∈ ℱ := by
  obtain ⟨k, _, rfl⟩ := hrun.2.2
  exact hrun.seq_mem_family h0 k

private lemma card_seq_le_min_card {f : Finset E → ℝ} {U : Finset E} {p : ℕ}
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out) :
    ∀ i ≤ min p U.card,
      (seq i).card = i ∧ (i < min p U.card →
        (greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ p} (seq i)).Nonempty) := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ p}
  have haux : ∀ i ≤ min p U.card, (seq i).card = i := by
    intro i hi
    induction i with
    | zero => simp [hrun.1]
    | succ j ih =>
      have hj : j < min p U.card := Nat.lt_of_succ_le hi
      have hcard_j : (seq j).card = j := ih hj.le
      have hSU : seq j ⊆ U := hrun.seq_subset j
      have hsdiff_ne : (U \ seq j).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hUsub : U ⊆ seq j := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle : U.card ≤ (seq j).card := Finset.card_le_card hUsub
        omega
      obtain ⟨x, hx⟩ := hsdiff_ne
      rw [Finset.mem_sdiff] at hx
      have hcand_ne : (greedyCandidates U ℱ (seq j)).Nonempty := by
        refine ⟨x, mem_greedyCandidates_iff.mpr ⟨hx.1, hx.2, ?_⟩⟩
        refine ⟨Finset.insert_subset_iff.mpr ⟨hx.1, hSU⟩, ?_⟩
        rw [Finset.card_insert_of_notMem hx.2, hcard_j]
        omega
      rw [(hrun.2.1 j).card_eq_succ hcand_ne, hcard_j]
  intro i hi
  refine ⟨haux i hi, fun hlt ↦ ?_⟩
  have hSU : seq i ⊆ U := hrun.seq_subset i
  have hsdiff_ne : (U \ seq i).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hUsub : U ⊆ seq i := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : U.card ≤ (seq i).card := Finset.card_le_card hUsub
    have := haux i hi
    omega
  obtain ⟨x, hx⟩ := hsdiff_ne
  rw [Finset.mem_sdiff] at hx
  refine ⟨x, mem_greedyCandidates_iff.mpr ⟨hx.1, hx.2, ?_⟩⟩
  refine ⟨Finset.insert_subset_iff.mpr ⟨hx.1, hSU⟩, ?_⟩
  rw [Finset.card_insert_of_notMem hx.2, haux i hi]
  omega

private lemma out_eq_seq_min_card {f : Finset E → ℝ} {U : Finset E} {p : ℕ}
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out) :
    out = seq (min p U.card) := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ p}
  have hprefix := card_seq_le_min_card hrun
  have hstop : greedyCandidates U ℱ (seq (min p U.card)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    have hmem := mem_greedyCandidates_iff.mp hℓ
    have hcard_ins : (insert ℓ (seq (min p U.card))).card = min p U.card + 1 := by
      rw [Finset.card_insert_of_notMem hmem.2.1, (hprefix (min p U.card) le_rfl).1]
    have hp_le : min p U.card + 1 ≤ p := hcard_ins ▸ hmem.2.2.2
    have hU_le : min p U.card + 1 ≤ U.card :=
      hcard_ins ▸ Finset.card_le_card hmem.2.2.1
    omega
  obtain ⟨k, hcand_k, rfl⟩ := hrun.2.2
  by_cases hkm : k ≤ min p U.card
  · by_cases hlt : k < min p U.card
    · exact False.elim ((hprefix k hkm).2 hlt |>.ne_empty hcand_k)
    · have heq : k = min p U.card := Nat.le_antisymm hkm (Nat.le_of_not_lt hlt)
      rw [heq]
  · exact seq_eq_of_candidates_empty hrun.2.1 hstop k (Nat.le_of_not_ge hkm)

/-- For the cardinality-constrained family `ℱ = {S : Finset E | S ⊆ U ∧ S.card ≤ p}`, any
greedy trajectory terminates with output cardinality `min p U.card`. -/
theorem IsGreedyFamilyRun.card_eq_min {f : Finset E → ℝ} {U : Finset E} {p : ℕ}
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out) :
    out.card = min p U.card := by
  rw [out_eq_seq_min_card hrun]
  exact (card_seq_le_min_card hrun (min p U.card) le_rfl).1

omit [DecidableEq E] in
private lemma sum_step_gains_seq (f : Finset E → ℝ) {seq : ℕ → Finset E} (h0 : seq 0 = ∅)
    (k : ℕ) :
    ∑ i ∈ Finset.range k, (f (seq (i + 1)) - f (seq i)) = f (seq k) - f ∅ := by
  induction k with
  | zero => simp [h0]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **Cardinality-Constrained Greedy Bound from Stepwise Contraction**: if `1 ≤ p`,
`ℱ = {S : Finset E | S ⊆ U ∧ S.card ≤ p}`, `f` is monotone over `ℱ`, `T ∈ ℱ`, and every
`S ⊆ U` with `S.card < p` satisfies the marginal-gain contraction inequality
`f T - f S ≤ ∑ x ∈ T \ S, marginalReturn f x S`, then any greedy run `(seq, out)` achieves both
`(1 - (1 - 1 / p) ^ p) * (f T - f ∅) ≤ f out - f ∅` and
`(1 - exp (-1)) * (f T - f ∅) ≤ f out - f ∅`. -/
theorem IsGreedyFamilyRun.approx_of_step_contract {f : Finset E → ℝ} {U : Finset E} {p : ℕ}
    (hp : 1 ≤ p) (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ p})
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p})
    (hcontract : ∀ ⦃S : Finset E⦄, S ⊆ U → S.card < p →
      f T - f S ≤ ∑ x ∈ T \ S, marginalReturn f x S) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * (f T - f ∅) ≤ f out - f ∅ ∧
      (1 - Real.exp (-1)) * (f T - f ∅) ≤ f out - f ∅ := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ p}
  have h0mem : ∅ ∈ ℱ := ⟨Finset.empty_subset U, by simp⟩
  have hP : 0 ≤ f T - f ∅ :=
    sub_nonneg.mpr (hmono h0mem hT (Finset.empty_subset T))
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  by_cases hpU : p ≤ U.card
  · have hm_eq : min p U.card = p := min_eq_left hpU
    have hout_eq : out = seq p := by rw [out_eq_seq_min_card hrun, hm_eq]
    let A : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
    have hstep : ∀ i < p, (1 : ℝ) / p * ((f T - f ∅) - ∑ j ∈ Finset.range i, A j) ≤ A i := by
      intro i hi
      have hsum_i : ∑ j ∈ Finset.range i, A j = f (seq i) - f ∅ :=
        sum_step_gains_seq f hrun.1 i
      rw [hsum_i]
      have hrem_eq : (f T - f ∅) - (f (seq i) - f ∅) = f T - f (seq i) := by ring
      rw [hrem_eq]
      have hAi_nonneg : 0 ≤ A i :=
        sub_nonneg.mpr (hmono (hrun.seq_mem_family h0mem i)
          (hrun.seq_mem_family h0mem (i + 1)) (hrun.seq_mono (Nat.le_succ i)))
      by_cases hrem : f T - f (seq i) ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hp_pos.le) hrem).trans
          hAi_nonneg
      · push Not at hrem
        have him : i < min p U.card := lt_of_lt_of_eq hi hm_eq.symm
        have hpref := card_seq_le_min_card hrun i him.le
        have hcand_ne := hpref.2 him
        rcases hrun.2.1 i with ⟨hemp, _⟩ | ⟨m, _, hm_eq_step, hm_max⟩
        · exact False.elim (hcand_ne.ne_empty hemp)
        · have hAi_eq : A i = marginalReturn f m (seq i) := by
            dsimp [A]
            rw [hm_eq_step, marginalReturn_def]
          have hsub_cand : T \ seq i ⊆ greedyCandidates U ℱ (seq i) := by
            intro x hx
            rw [Finset.mem_sdiff] at hx
            refine mem_greedyCandidates_iff.mpr ⟨hT.1 hx.1, hx.2, ?_⟩
            refine ⟨Finset.insert_subset_iff.mpr ⟨hT.1 hx.1, hrun.seq_subset i⟩, ?_⟩
            rw [Finset.card_insert_of_notMem hx.2, hpref.1]
            exact hi
          have hsum_le : ∑ x ∈ T \ seq i, marginalReturn f x (seq i) ≤
              ((T \ seq i).card : ℝ) * A i := by
            calc
              ∑ x ∈ T \ seq i, marginalReturn f x (seq i)
                  ≤ ∑ _x ∈ T \ seq i, A i :=
                Finset.sum_le_sum fun x hx ↦ hAi_eq ▸ hm_max x (hsub_cand hx)
              _ = ((T \ seq i).card : ℝ) * A i := by rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_le : (T \ seq i).card ≤ p :=
            (Finset.card_le_card Finset.sdiff_subset).trans hT.2
          have hcard_mul : ((T \ seq i).card : ℝ) * A i ≤ (p : ℝ) * A i :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hAi_nonneg
          have hcon := hcontract (hrun.seq_subset i) (hpref.1.symm ▸ hi)
          have hmain : f T - f (seq i) ≤ (p : ℝ) * A i := hcon.trans (hsum_le.trans hcard_mul)
          rw [one_div, inv_mul_eq_div, div_le_iff₀ hp_pos]
          linarith
    have hgain := greedy_approx_of_step_gain hp hP (α := 1) (by exact_mod_cast hp) hstep
    have htot : ∑ j ∈ Finset.range p, A j = f out - f ∅ := by
      rw [hout_eq]
      exact sum_step_gains_seq f hrun.1 p
    rwa [htot] at hgain
  · have hUp : U.card ≤ p := Nat.le_of_not_ge hpU
    have hcard_out : out.card = U.card := by
      rw [hrun.card_eq_min, min_eq_right hUp]
    have hout_eq_U : out = U := Finset.eq_of_subset_of_card_le hrun.subset hcard_out.ge
    have hout_mem : out ∈ ℱ := hrun.mem_family h0mem
    have hT_le_out : f T ≤ f out := hmono hT hout_mem (hout_eq_U ▸ hT.1)
    have h1p_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one hp_pos]
      exact_mod_cast hp
    have hpoly_le_one : 1 - (1 - 1 / (p : ℝ)) ^ p ≤ 1 := by
      linarith [pow_nonneg h1p_nonneg p]
    have hexp_le_one : 1 - Real.exp (-1) ≤ 1 := by
      linarith [Real.exp_nonneg (-1)]
    refine ⟨?_, ?_⟩
    · exact (mul_le_of_le_one_left hP hpoly_le_one).trans (sub_le_sub_right hT_le_out (f ∅))
    · exact (mul_le_of_le_one_left hP hexp_le_one).trans (sub_le_sub_right hT_le_out (f ∅))

/-- Specialization of `IsGreedyFamilyRun.approx_of_step_contract` to the canonical constrained
greedy output `greedyFamilyOut`. -/
theorem greedyFamilyOut_approx_of_step_contract {f : Finset E → ℝ} {U : Finset E} {p : ℕ}
    (hp : 1 ≤ p) (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ p})
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p})
    (hcontract : ∀ ⦃S : Finset E⦄, S ⊆ U → S.card < p →
      f T - f S ≤ ∑ x ∈ T \ S, marginalReturn f x S) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * (f T - f ∅) ≤
        f (greedyFamilyOut f U {S : Finset E | S ⊆ U ∧ S.card ≤ p}) - f ∅ ∧
      (1 - Real.exp (-1)) * (f T - f ∅) ≤
        f (greedyFamilyOut f U {S : Finset E | S ⊆ U ∧ S.card ≤ p}) - f ∅ :=
  (greedyFamilyOut_isGreedyFamilyRun f U _).approx_of_step_contract hp hmono hT hcontract

/-- **Cardinality-Constrained Monotone Submodular Greedy Guarantee**: if `1 ≤ p` and `f` is
monotone and submodular over `{S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p}`, then every greedy
trajectory `(seq, out)` on `{S : Finset E | S ⊆ U ∧ S.card ≤ p}` satisfies both the exact
`(1 - (1 - 1 / p) ^ p)` bound and `(1 - exp (-1)) * (f T - f ∅) ≤ f out - f ∅` for every
`T ⊆ U` with `T.card ≤ p`. -/
theorem IsGreedyFamilyRun.approx_of_isSubmodularOver {f : Finset E → ℝ} {U : Finset E} {p : ℕ}
    (hp : 1 ≤ p) (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p}) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * (f T - f ∅) ≤ f out - f ∅ ∧
      (1 - Real.exp (-1)) * (f T - f ∅) ≤ f out - f ∅ := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ p}
  let ℱ₂ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p}
  have hℱsub : ℱ ⊆ ℱ₂ := fun S hS ↦ ⟨hS.1, hS.2.trans (by omega)⟩
  have hlower : IsLowerSet ℱ₂ := by
    intro A B hAB hB
    exact ⟨hAB.trans hB.1, (Finset.card_le_card hAB).trans hB.2⟩
  refine hrun.approx_of_step_contract hp (hmono.mono hℱsub) hT fun S hSU hSp ↦ ?_
  have hST : S ∪ T ∈ ℱ₂ := by
    refine ⟨Finset.union_subset hSU hT.1, ?_⟩
    exact (Finset.card_union_le S T).trans (by have := hT.2; omega)
  exact hsub.sub_le_sum_marginalReturn_of_isMonotoneOver hmono hlower hST

/-- Under `0 ≤ f ∅`, `IsGreedyFamilyRun.approx_of_isSubmodularOver` drops `- f ∅` to yield
`(1 - (1 - 1 / p) ^ p) * f T ≤ f out` and `(1 - exp (-1)) * f T ≤ f out`. -/
theorem IsGreedyFamilyRun.approx_of_isSubmodularOver_of_nonneg {f : Finset E → ℝ} {U : Finset E}
    {p : ℕ} (hp : 1 ≤ p) (h0 : 0 ≤ f ∅)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p}) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * f T ≤ f out ∧ (1 - Real.exp (-1)) * f T ≤ f out := by
  obtain ⟨hpoly, hexp⟩ := hrun.approx_of_isSubmodularOver hp hmono hsub hT
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h1p_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one hp_pos]
    exact_mod_cast hp
  have hpow_nonneg : 0 ≤ (1 - 1 / (p : ℝ)) ^ p * f ∅ :=
    mul_nonneg (pow_nonneg h1p_nonneg p) h0
  have hexp_nonneg : 0 ≤ Real.exp (-1) * f ∅ := mul_nonneg (Real.exp_nonneg (-1)) h0
  exact ⟨by linarith, by linarith⟩

/-- Specialization of `IsGreedyFamilyRun.approx_of_isSubmodularOver` to `greedyFamilyOut`. -/
theorem greedyFamilyOut_approx_of_isSubmodularOver {f : Finset E → ℝ} {U : Finset E} {p : ℕ}
    (hp : 1 ≤ p) (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p}) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * (f T - f ∅) ≤
        f (greedyFamilyOut f U {S : Finset E | S ⊆ U ∧ S.card ≤ p}) - f ∅ ∧
      (1 - Real.exp (-1)) * (f T - f ∅) ≤
        f (greedyFamilyOut f U {S : Finset E | S ⊆ U ∧ S.card ≤ p}) - f ∅ :=
  (greedyFamilyOut_isGreedyFamilyRun f U _).approx_of_isSubmodularOver hp hmono hsub hT

/-- Specialization of `IsGreedyFamilyRun.approx_of_isSubmodularOver_of_nonneg` to
`greedyFamilyOut`. -/
theorem greedyFamilyOut_approx_of_isSubmodularOver_of_nonneg {f : Finset E → ℝ} {U : Finset E}
    {p : ℕ} (hp : 1 ≤ p) (h0 : 0 ≤ f ∅)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p}) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * f T ≤
        f (greedyFamilyOut f U {S : Finset E | S ⊆ U ∧ S.card ≤ p}) ∧
      (1 - Real.exp (-1)) * f T ≤
        f (greedyFamilyOut f U {S : Finset E | S ⊆ U ∧ S.card ≤ p}) :=
  (greedyFamilyOut_isGreedyFamilyRun f U _).approx_of_isSubmodularOver_of_nonneg
    hp h0 hmono hsub hT

end GreedyFamily

/-! ### Concrete `Fin 3` witnesses and sharpness checks -/

section Witnesses

/-- Concrete `Fin 3` witness of a monotone set function that is strictly submodular on
`{S : Finset (Fin 3) | S.card ≤ 2}` (`IsSubmodularOver`) without being globally submodular. -/
theorem exists_isSubmodularOver_not_isSubmodular_fin_three :
    ∃ f : Finset (Fin 3) → ℝ,
      f ∅ = 0 ∧ Monotone f ∧ IsSubmodularOver f {S : Finset (Fin 3) | S.card ≤ 2} ∧
        ¬ TauCeti.IsSubmodular f := by
  let f : Finset (Fin 3) → ℝ := fun S ↦
    if S.card = 0 then 0 else if S.card = 1 then 2 else if S.card = 2 then 3 else 10
  refine ⟨f, by simp [f], ?_, ?_, ?_⟩
  · intro A B hAB
    have hcard : A.card ≤ B.card := Finset.card_le_card hAB
    dsimp [f]
    split_ifs <;> first | omega | norm_num
  · intro S T i hST hi hiT
    have hT1 : T.card ≤ 1 := by
      have hcard : (insert i T).card ≤ 2 := hiT
      rw [Finset.card_insert_of_notMem hi] at hcard
      omega
    have hST_card : S.card ≤ T.card := Finset.card_le_card hST
    have hiS : i ∉ S := fun hm ↦ hi (hST hm)
    rw [marginalReturn_def, marginalReturn_def]
    dsimp [f]
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hiS]
    split_ifs <;> first | omega | norm_num
  · intro hsub
    have h := hsub.apply ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
    have hu : (({0, 1} : Finset (Fin 3)) ⊔ ({1, 2} : Finset (Fin 3))).card = 3 := by decide
    have hi : (({0, 1} : Finset (Fin 3)) ⊓ ({1, 2} : Finset (Fin 3))).card = 1 := by decide
    have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    dsimp [f] at h
    norm_num at h

/-- Concrete `Fin 3` cardinality-constrained `greedyFamilyOut` witness (`p = 2`) where the
unique maximizer trajectory selects `{0, 2}` and achieves the approximation guarantee. -/
theorem exists_greedyFamilyOut_fin_three :
    ∃ f : Finset (Fin 3) → ℝ,
      f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f ∧
        greedyFamilyOut f Finset.univ {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2} =
          ({0, 2} : Finset (Fin 3)) ∧
        f ({0, 2} : Finset (Fin 3)) = 4 ∧
        (1 - Real.exp (-1)) * f ({1, 2} : Finset (Fin 3)) ≤
          f (greedyFamilyOut f Finset.univ
            {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}) := by
  let w : Fin 3 → ℝ := ![3, 2, 1]
  let f : Finset (Fin 3) → ℝ :=
    fun S ↦ (∑ x ∈ S, w x) + if ({0, 1} : Finset (Fin 3)) ⊆ S then (-2 : ℝ) else 0
  have h0 : f ∅ = 0 := by simp [f]
  have hf_mono : Monotone f := by
    rw [monotone_iff_marginalReturn_nonneg]
    intro S e he
    rw [marginalReturn_def]
    dsimp [f]
    rw [Finset.sum_insert he]
    by_cases h1 : ({0, 1} : Finset (Fin 3)) ⊆ insert e S <;>
      by_cases h2 : ({0, 1} : Finset (Fin 3)) ⊆ S
    · rw [ite_eq_left h1, ite_eq_left h2]
      have hw : 0 ≤ w e := by fin_cases e <;> simp [w]
      linarith
    · rw [ite_eq_left h1, ite_eq_right h2]
      have hw : 2 ≤ w e := by
        have hmem : e = 0 ∨ e = 1 := by
          have ha : (0 : Fin 3) ∈ insert e S := h1 (by decide)
          have hb : (1 : Fin 3) ∈ insert e S := h1 (by decide)
          rcases Finset.mem_insert.mp ha with rfl | h0S
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hb with rfl | h1S
            · exact Or.inr rfl
            · exact False.elim (h2 (by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact h0S
                · rw [Finset.mem_singleton.mp hz']; exact h1S))
        rcases hmem with rfl | rfl <;> norm_num [w]
      linarith
    · exact False.elim (h1 (h2.trans (Finset.subset_insert e S)))
    · rw [ite_eq_right h1, ite_eq_right h2]
      have hw : 0 ≤ w e := by fin_cases e <;> simp [w]
      linarith
  have hf_sub : TauCeti.IsSubmodular f := by
    have hsum : TauCeti.IsSubmodular (fun S : Finset (Fin 3) ↦ ∑ x ∈ S, w x) :=
      TauCeti.isSubmodular_finsetSum w
    have hpen : TauCeti.IsSubmodular
        (fun S : Finset (Fin 3) ↦ if ({0, 1} : Finset (Fin 3)) ⊆ S then (-2 : ℝ) else 0) := by
      rw [TauCeti.isSubmodular_def]
      intro A B
      by_cases hAB : ({0, 1} : Finset (Fin 3)) ⊆ A ⊓ B
      · have hA : ({0, 1} : Finset (Fin 3)) ⊆ A := hAB.trans inf_le_left
        have hB : ({0, 1} : Finset (Fin 3)) ⊆ B := hAB.trans inf_le_right
        have hU : ({0, 1} : Finset (Fin 3)) ⊆ A ⊔ B := hA.trans le_sup_left
        simp [hAB, hA, hB, hU]
      · simp only [hAB, ↓reduceIte, add_zero]
        by_cases hA : ({0, 1} : Finset (Fin 3)) ⊆ A <;>
          by_cases hB : ({0, 1} : Finset (Fin 3)) ⊆ B <;>
          simp only [hA, hB, ↓reduceIte]
        · exact False.elim (hAB (Finset.subset_inter hA hB))
        · have hU : ({0, 1} : Finset (Fin 3)) ⊆ A ⊔ B := hA.trans le_sup_left
          simp [hU]
        · have hU : ({0, 1} : Finset (Fin 3)) ⊆ A ⊔ B := hB.trans le_sup_right
          simp [hU]
        · split_ifs <;> norm_num
    exact hsum.add hpen
  let ℱ : Set (Finset (Fin 3)) := {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}
  have hseq1 : greedyFamilySeq f Finset.univ ℱ 1 = ({0} : Finset (Fin 3)) := by
    rw [greedyFamilySeq_succ, greedyFamilySeq_zero]
    have hne : (greedyCandidates Finset.univ ℱ ∅).Nonempty := by
      refine ⟨0, mem_greedyCandidates_iff.mpr
        ⟨Finset.mem_univ 0, by simp, Finset.subset_univ _, ?_⟩⟩
      simp
    obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱ hne
    have hm0 : m = 0 := by
      have h0c : (0 : Fin 3) ∈ greedyCandidates Finset.univ ℱ ∅ := by
        refine mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 0, by simp, Finset.subset_univ _, ?_⟩
        simp
      have hle := hm_max 0 h0c
      have hno0 : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {0} := by decide
      have hf0 : f ({0} : Finset (Fin 3)) = 3 := by
        dsimp [f]; rw [Finset.sum_singleton, ite_eq_right hno0]; norm_num [w]
      have hf1 : f ({1} : Finset (Fin 3)) = 2 := by
        dsimp [f]; rw [Finset.sum_singleton]; norm_num [w]
      have hf2 : f ({2} : Finset (Fin 3)) = 1 := by
        have hno2 : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {2} := by decide
        dsimp [f]; rw [Finset.sum_singleton, ite_eq_right hno2]; norm_num [w]
      rw [marginalReturn_def, marginalReturn_def] at hle
      fin_cases m
      · rfl
      · exfalso
        change f ({0} : Finset (Fin 3)) - f ∅ ≤ f ({1} : Finset (Fin 3)) - f ∅ at hle
        rw [hf0, hf1, h0] at hle
        norm_num at hle
      · exfalso
        change f ({0} : Finset (Fin 3)) - f ∅ ≤ f ({2} : Finset (Fin 3)) - f ∅ at hle
        rw [hf0, hf2, h0] at hle
        norm_num at hle
    rw [hm_eq, hm0]
    rfl
  have hseq2 : greedyFamilySeq f Finset.univ ℱ 2 = ({0, 2} : Finset (Fin 3)) := by
    rw [greedyFamilySeq_succ, hseq1]
    have hne : (greedyCandidates Finset.univ ℱ ({0} : Finset (Fin 3))).Nonempty := by
      refine ⟨2, mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 2, by decide,
        Finset.subset_univ _, by decide⟩⟩
    obtain ⟨m, hm, hm_eq, hm_max⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱ hne
    have hm2 : m = 2 := by
      have h2c : (2 : Fin 3) ∈ greedyCandidates Finset.univ ℱ ({0} : Finset (Fin 3)) :=
        mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 2, by decide, Finset.subset_univ _, by decide⟩
      have hle := hm_max 2 h2c
      have hm_not0 : m ≠ 0 := by
        intro heq
        subst heq
        exact (mem_greedyCandidates_iff.mp hm).2.1 (Finset.mem_singleton_self 0)
      fin_cases m
      · exact False.elim (hm_not0 rfl)
      · exfalso
        have h01_sub : ({0, 1} : Finset (Fin 3)) ⊆ {1, 0} := by decide
        have h02_sub : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {2, 0} := by decide
        have h0_sub : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {0} := by decide
        have hs10 : ∑ x ∈ ({1, 0} : Finset (Fin 3)), w x = 5 := by
          rw [Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [w]
        have hs20 : ∑ x ∈ ({2, 0} : Finset (Fin 3)), w x = 4 := by
          rw [Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [w]
        have hs0 : ∑ x ∈ ({0} : Finset (Fin 3)), w x = 3 := by
          rw [Finset.sum_singleton]; norm_num [w]
        have hf10 : f ({1, 0} : Finset (Fin 3)) = 3 := by
          dsimp [f]; rw [hs10, ite_eq_left h01_sub]; norm_num
        have hf20 : f ({2, 0} : Finset (Fin 3)) = 4 := by
          dsimp [f]; rw [hs20, ite_eq_right h02_sub]; norm_num
        have hf0 : f ({0} : Finset (Fin 3)) = 3 := by
          dsimp [f]; rw [hs0, ite_eq_right h0_sub]; norm_num
        rw [marginalReturn_def, marginalReturn_def] at hle
        change f ({2, 0} : Finset (Fin 3)) - f ({0} : Finset (Fin 3)) ≤
          f ({1, 0} : Finset (Fin 3)) - f ({0} : Finset (Fin 3)) at hle
        rw [hf20, hf10, hf0] at hle
        norm_num at hle
      · rfl
    rw [hm_eq, hm2]
    ext x; simp [Finset.mem_insert, Finset.mem_singleton, or_comm]
  have hout : greedyFamilyOut f Finset.univ ℱ = ({0, 2} : Finset (Fin 3)) := by
    have hcardU : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [greedyFamilyOut_def, hcardU, greedyFamilySeq_succ, hseq2]
    have hemp : greedyCandidates Finset.univ ℱ ({0, 2} : Finset (Fin 3)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have hmem := mem_greedyCandidates_iff.mp hℓ
      have hcard3 : (insert ℓ ({0, 2} : Finset (Fin 3))).card = 3 := by
        rw [Finset.card_insert_of_notMem hmem.2.1]; decide
      have hle2 := hmem.2.2.2
      omega
    exact greedyFamilyStep_of_candidates_empty f Finset.univ ℱ hemp
  have hf02 : f ({0, 2} : Finset (Fin 3)) = 4 := by
    dsimp [f]
    have hs02 : ∑ x ∈ ({0, 2} : Finset (Fin 3)), w x = 4 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [w]
    rw [hs02]
    norm_num
  have hbound : (1 - Real.exp (-1)) * f ({1, 2} : Finset (Fin 3)) ≤
      f (greedyFamilyOut f Finset.univ ℱ) := by
    have hT : ({1, 2} : Finset (Fin 3)) ∈ ℱ := ⟨Finset.subset_univ _, by decide⟩
    exact (greedyFamilyOut_approx_of_isSubmodularOver_of_nonneg (U := Finset.univ) (p := 2)
      (by norm_num) h0.ge (hf_mono.isMonotoneOver _) (hf_sub.isSubmodularOver _) hT).2
  exact ⟨f, h0, hf_mono, hf_sub, hout, hf02, hbound⟩

/-- Concrete `Fin 3` witness of a tight any-tie-breaking `IsGreedyFamilyRun` achieving equality
`(1 - (1 - 1 / 2) ^ 2) * f T = f out` (`3 / 4 * 4 = 3`) for cardinality bound `p = 2`. -/
theorem exists_isGreedyFamilyRun_tight_fin_three :
    ∃ (f : Finset (Fin 3) → ℝ) (seq : ℕ → Finset (Fin 3)) (out T : Finset (Fin 3)),
      f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f ∧
        IsGreedyFamilyRun f Finset.univ {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}
          seq out ∧
        T ∈ {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2} ∧
        f out = (1 - (1 - 1 / (2 : ℝ)) ^ 2) * f T := by
  let cov : Fin 3 → Finset (Fin 4)
    | 0 => {0, 1}
    | 1 => {0, 2}
    | 2 => {1, 3}
  let f : Finset (Fin 3) → ℝ := fun S ↦ ((S.biUnion cov).card : ℝ)
  have h0 : f ∅ = 0 := by simp [f]
  have hf_mono : Monotone f := by
    intro A B hAB
    exact Nat.cast_le.mpr
      (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left cov hAB))
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro A B
    have h1 : (A ⊔ B).biUnion cov = A.biUnion cov ∪ B.biUnion cov := by
      rw [Finset.union_biUnion]
    have h2 : (A ⊓ B).biUnion cov ⊆ A.biUnion cov ∩ B.biUnion cov := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      rcases hz with ⟨x, hx, hzx⟩
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨x, (Finset.mem_inter.mp hx).1, hzx⟩,
          Finset.mem_biUnion.mpr ⟨x, (Finset.mem_inter.mp hx).2, hzx⟩⟩
    have hcard := Finset.card_union_add_card_inter (A.biUnion cov) (B.biUnion cov)
    have hle : ((A ⊔ B).biUnion cov).card + ((A ⊓ B).biUnion cov).card ≤
        (A.biUnion cov).card + (B.biUnion cov).card := by
      rw [h1]
      exact (Nat.add_le_add_left (Finset.card_le_card h2) _).trans_eq hcard
    dsimp [f]
    exact_mod_cast hle
  let ℱ : Set (Finset (Fin 3)) := {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}
  let seq : ℕ → Finset (Fin 3)
    | 0 => ∅
    | 1 => {0}
    | _ + 2 => {0, 1}
  have hsing : ∀ y : Fin 3, (({y} : Finset (Fin 3)).biUnion cov).card = 2 := by
    intro y; fin_cases y <;> decide
  have hrun : IsGreedyFamilyRun f Finset.univ ℱ seq ({0, 1} : Finset (Fin 3)) := by
    refine ⟨rfl, fun i ↦ ?_, 2, ?_, rfl⟩
    · rcases i with _ | _ | j
      · refine Or.inr ⟨0, mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 0, by decide,
          Finset.subset_univ _, by decide⟩, rfl, fun y _ ↦ ?_⟩
        rw [marginalReturn_def, marginalReturn_def]
        dsimp [f, seq]
        rw [hsing y, hsing 0]
      · refine Or.inr ⟨1, mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 1, by decide,
          Finset.subset_univ _, by decide⟩, by dsimp [seq]; decide, fun y hy ↦ ?_⟩
        have hy_not0 : y ≠ 0 := fun h ↦ by
          subst h; exact (mem_greedyCandidates_iff.mp hy).2.1 (Finset.mem_singleton_self 0)
        have hy12 : y = 1 ∨ y = 2 := by fin_cases y <;> simp_all
        rw [marginalReturn_def, marginalReturn_def]
        dsimp [f, seq]
        rcases hy12 with rfl | rfl
        · exact le_rfl
        · have hc10 : (({1, 0} : Finset (Fin 3)).biUnion cov).card = 3 := by decide
          have hc20 : (({2, 0} : Finset (Fin 3)).biUnion cov).card = 3 := by decide
          change ((({2, 0} : Finset (Fin 3)).biUnion cov).card : ℝ) -
              ((({0} : Finset (Fin 3)).biUnion cov).card : ℝ) ≤
            ((({1, 0} : Finset (Fin 3)).biUnion cov).card : ℝ) -
              ((({0} : Finset (Fin 3)).biUnion cov).card : ℝ)
          rw [hc10, hc20]
      · refine Or.inl ⟨?_, rfl⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ℓ hℓ
        have hmem := mem_greedyCandidates_iff.mp hℓ
        have hseq2 : seq (j + 2) = {0, 1} := rfl
        rw [hseq2] at hmem
        have hcard3 : (insert ℓ ({0, 1} : Finset (Fin 3))).card = 3 := by
          rw [Finset.card_insert_of_notMem hmem.2.1]; decide
        have hle2 := hmem.2.2.2
        omega
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have hmem := mem_greedyCandidates_iff.mp hℓ
      have hseq2 : seq 2 = {0, 1} := rfl
      rw [hseq2] at hmem
      have hcard3 : (insert ℓ ({0, 1} : Finset (Fin 3))).card = 3 := by
        rw [Finset.card_insert_of_notMem hmem.2.1]; decide
      have hle2 := hmem.2.2.2
      omega
  have hT : ({1, 2} : Finset (Fin 3)) ∈ ℱ := ⟨Finset.subset_univ _, by decide⟩
  have hf_out : f ({0, 1} : Finset (Fin 3)) = 3 := by
    have hc : (({0, 1} : Finset (Fin 3)).biUnion cov).card = 3 := by decide
    dsimp [f]
    rw [hc]
    norm_num
  have hf_T : f ({1, 2} : Finset (Fin 3)) = 4 := by
    have hc : (({1, 2} : Finset (Fin 3)).biUnion cov).card = 4 := by decide
    dsimp [f]
    rw [hc]
    norm_num
  refine ⟨f, seq, {0, 1}, {1, 2}, h0, hf_mono, hf_sub, hrun, hT, ?_⟩
  rw [hf_out, hf_T]
  norm_num

/-- Sharpness witness on `Fin 3` (`p = 2`): assuming `IsMonotoneOver` only up to cardinality `p`
together with `IsSubmodularOver` up to cardinality `2 * p` does **not** suffice for either the
`(1 - (1 - 1 / p) ^ p)` or `(1 - exp (-1))` greedy guarantee; monotonicity up to `2 * p` is
genuinely needed. -/
theorem exists_isMonotoneOver_card_le_not_approx_fin_three :
    ∃ f : Finset (Fin 3) → ℝ,
      f ∅ = 0 ∧
        IsMonotoneOver f {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2} ∧
        IsSubmodularOver f {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 4} ∧
        f (greedyFamilyOut f Finset.univ {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}) <
          (1 - Real.exp (-1)) * f ({1, 2} : Finset (Fin 3)) ∧
        f (greedyFamilyOut f Finset.univ {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}) <
          (1 - (1 - 1 / (2 : ℝ)) ^ 2) * f ({1, 2} : Finset (Fin 3)) := by
  let f : Finset (Fin 3) → ℝ := fun S ↦
    if S.card = 0 then 0
    else if S.card ≤ 2 then (if (0 : Fin 3) ∈ S then 11 / 10 else (S.card : ℝ))
    else 0
  have h0 : f ∅ = 0 := by simp [f]
  have hmono : IsMonotoneOver f {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2} := by
    intro A B _ hB hAB
    have hcard : A.card ≤ B.card := Finset.card_le_card hAB
    have hB2 : B.card ≤ 2 := hB.2
    by_cases hA0 : A.card = 0
    · have hfA : f A = 0 := by dsimp [f]; rw [ite_eq_left hA0]
      rw [hfA]
      dsimp [f]
      split_ifs <;> positivity
    · have hB0 : B.card ≠ 0 := by omega
      have hA2 : A.card ≤ 2 := hcard.trans hB2
      dsimp [f]
      rw [ite_eq_right hA0, ite_eq_left hA2, ite_eq_right hB0, ite_eq_left hB2]
      by_cases h0A : (0 : Fin 3) ∈ A
      · have h0B : (0 : Fin 3) ∈ B := hAB h0A
        rw [ite_eq_left h0A, ite_eq_left h0B]
      · rw [ite_eq_right h0A]
        by_cases h0B : (0 : Fin 3) ∈ B
        · rw [ite_eq_left h0B]
          have hAneB : A ≠ B := fun heq ↦ h0A (heq ▸ h0B)
          have hAltB : A.card < B.card :=
            Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hAB, hAneB⟩)
          have hA1 : A.card = 1 := by omega
          rw [hA1]
          norm_num
        · rw [ite_eq_right h0B]
          exact_mod_cast hcard
  have hsub : IsSubmodularOver f {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 4} := by
    have hlower : IsLowerSet {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 4} := by
      intro A B hAB hB
      exact ⟨hAB.trans hB.1, (Finset.card_le_card hAB).trans hB.2⟩
    rw [isSubmodularOver_iff_pair hlower]
    intro S i j hi hj hij _
    have hS1 : S.card ≤ 1 := by
      have hle3 : (insert i (insert j S)).card ≤ 3 := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp [hi, hij]),
        Finset.card_insert_of_notMem hj] at hle3
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS1 with hS0 | hS1eq
    · rw [Finset.card_eq_zero] at hS0
      subst hS0
      rw [marginalReturn_def, marginalReturn_def, h0, sub_zero]
      have hf_sing : ∀ a : Fin 3,
          f (insert a (∅ : Finset (Fin 3))) = if a = 0 then 11 / 10 else 1 := by
        intro a
        fin_cases a
        · dsimp [f]
        · dsimp [f]; simp
        · dsimp [f]; simp
      have hf_pair_le : ∀ a b : Fin 3, a ≠ b →
          f (insert a (insert b (∅ : Finset (Fin 3)))) -
            f (insert b (∅ : Finset (Fin 3))) ≤
            f (insert a (∅ : Finset (Fin 3))) := by
        intro a b hab
        rw [hf_sing a, hf_sing b]
        fin_cases a <;> fin_cases b <;> try exact False.elim (hab rfl)
        all_goals (dsimp [f]; simp)
        all_goals norm_num
      exact hf_pair_le i j hij
    · have hc3 : (insert i (insert j S)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hi, hij]),
          Finset.card_insert_of_notMem hj, hS1eq]
      have hc_jS : (insert j S).card = 2 := by rw [Finset.card_insert_of_notMem hj, hS1eq]
      have hc_iS : (insert i S).card = 2 := by rw [Finset.card_insert_of_notMem hi, hS1eq]
      have htop : f (insert i (insert j S)) = 0 := by
        dsimp [f]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hjS_ge : 11 / 10 ≤ f (insert j S) := by
        dsimp [f]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hc_jS]
        split_ifs <;> norm_num
      have hiS_ge : 11 / 10 ≤ f (insert i S) := by
        dsimp [f]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hc_iS]
        split_ifs <;> norm_num
      have hS_le : f S ≤ 11 / 10 := by
        dsimp [f]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hS1eq]
        split_ifs <;> norm_num
      rw [marginalReturn_def, marginalReturn_def, htop]
      linarith
  let ℱ : Set (Finset (Fin 3)) := {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}
  have hseq1 : greedyFamilySeq f Finset.univ ℱ 1 = ({0} : Finset (Fin 3)) := by
    rw [greedyFamilySeq_succ, greedyFamilySeq_zero]
    have hne : (greedyCandidates Finset.univ ℱ ∅).Nonempty :=
      ⟨0, mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 0, by simp, Finset.subset_univ _, by simp⟩⟩
    obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱ hne
    have hm0 : m = 0 := by
      have h0c : (0 : Fin 3) ∈ greedyCandidates Finset.univ ℱ ∅ :=
        mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 0, by simp, Finset.subset_univ _, by simp⟩
      have hle := hm_max 0 h0c
      have hf0 : f ({0} : Finset (Fin 3)) = 11 / 10 := by
        dsimp [f]
      have hf1 : f ({1} : Finset (Fin 3)) = 1 := by
        dsimp [f]; simp
      have hf2 : f ({2} : Finset (Fin 3)) = 1 := by
        dsimp [f]; simp
      rw [marginalReturn_def, marginalReturn_def] at hle
      fin_cases m
      · rfl
      · exfalso
        change f ({0} : Finset (Fin 3)) - f ∅ ≤ f ({1} : Finset (Fin 3)) - f ∅ at hle
        rw [hf0, hf1, h0] at hle; norm_num at hle
      · exfalso
        change f ({0} : Finset (Fin 3)) - f ∅ ≤ f ({2} : Finset (Fin 3)) - f ∅ at hle
        rw [hf0, hf2, h0] at hle; norm_num at hle
    rw [hm_eq, hm0]
    rfl
  have hf_out_val : f (greedyFamilyOut f Finset.univ ℱ) = 11 / 10 := by
    have hcardU : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [greedyFamilyOut_def, hcardU, greedyFamilySeq_succ, greedyFamilySeq_succ, hseq1]
    have hne : (greedyCandidates Finset.univ ℱ ({0} : Finset (Fin 3))).Nonempty :=
      ⟨1, mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 1, by decide,
        Finset.subset_univ _, by decide⟩⟩
    obtain ⟨m, hm, hm_eq, _⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱ hne
    have hnot_mem : m ∉ ({0} : Finset (Fin 3)) := (mem_greedyCandidates_iff.mp hm).2.1
    have hseq2_card : (insert m ({0} : Finset (Fin 3))).card = 2 := by
      rw [Finset.card_insert_of_notMem hnot_mem]; simp
    have hemp : greedyCandidates Finset.univ ℱ (greedyFamilySeq f Finset.univ ℱ 2) = ∅ := by
      rw [greedyFamilySeq_succ, hseq1, hm_eq, Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have hmem := mem_greedyCandidates_iff.mp hℓ
      have hcard3 : (insert ℓ (insert m ({0} : Finset (Fin 3)))).card = 3 := by
        rw [Finset.card_insert_of_notMem hmem.2.1, hseq2_card]
      have hle2 := hmem.2.2.2
      omega
    have heq2 : greedyFamilyStep f Finset.univ ℱ (insert m ({0} : Finset (Fin 3))) =
        insert m ({0} : Finset (Fin 3)) := by
      rw [← hm_eq, ← hseq1, ← greedyFamilySeq_succ]
      exact greedyFamilyStep_of_candidates_empty f Finset.univ ℱ hemp
    rw [hm_eq, heq2]
    have h0in : (0 : Fin 3) ∈ insert m ({0} : Finset (Fin 3)) := by simp
    dsimp [f]
    rw [hseq2_card]
    split_ifs <;> first | contradiction | omega | norm_num
  have hf12 : f ({1, 2} : Finset (Fin 3)) = 2 := by
    dsimp [f]
    simp
  have hexp_lt : Real.exp (-1) < 2 / 5 := by
    have hsum : (1 : ℝ) + 1 + 1 ^ 2 / 2 < Real.exp 1 := by
      have h4 : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp 1 :=
        Real.sum_le_exp_of_nonneg zero_le_one 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h4
      norm_num [Nat.factorial] at h4
      linarith
    have hexp_gt : (5 : ℝ) / 2 < Real.exp 1 := by linarith
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  refine ⟨f, h0, hmono, hsub, ?_, ?_⟩
  · rw [hf_out_val, hf12]
    linarith
  · rw [hf_out_val, hf12]
    norm_num

end Witnesses
