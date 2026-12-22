module

public import PaperLib.Optimization.SubmodularityRatio.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Submodularity Ratio Predicate and Closure Laws

Global multiplicative submodularity-ratio predicate `HasSubmodularityRatio f γ`, bridges to the
parameterized submodularity ratio `submodularityRatio f U k` and `TauCeti.IsSubmodular`, closure
operations under shifts, nonnegative scaling, finite sums, and upper truncation `min (f ·) c`,
together with the quadratic cardinality example and concrete `Fin 2` sharpness counterexamples:

1. **Global submodularity-ratio predicate (`Optimization.HasSubmodularityRatio`)**:
   `γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L` for all disjoint `L, S : Finset E`,
   with `Optimization.hasSubmodularityRatio_def`, `Optimization.hasSubmodularityRatio_iff`, and
   `Optimization.HasSubmodularityRatio.apply`.
2. **Bridges and parameter bounds**:
   `Monotone.hasSubmodularityRatio_submodularityRatio`,
   `Monotone.le_submodularityRatio_of_hasSubmodularityRatio`,
   `TauCeti.IsSubmodular.hasSubmodularityRatio_one`, `Monotone.hasSubmodularityRatio_zero`,
   `Optimization.HasSubmodularityRatio.mono_param`,
   `Optimization.HasSubmodularityRatio.le_one_of_exists`,
   `Optimization.HasSubmodularityRatio.nonneg_of_maximal`, and
   `Monotone.le_submodularityRatio_of_hasSubmodularityRatio_of_exists`.
3. **Closure laws**:
   `Optimization.HasSubmodularityRatio.sub_const`,
   `Optimization.HasSubmodularityRatio.add_const`,
   `Optimization.HasSubmodularityRatio.smul_nonneg`,
   `Optimization.HasSubmodularityRatio.add`, `Optimization.HasSubmodularityRatio.sum`,
   `Monotone.min_const`, `Optimization.HasSubmodularityRatio.min_const`, and
   `TauCeti.IsSubmodular.min_const`.
4. **Examples and sharpness counterexamples (`Fin 2`)**:
   `Optimization.cardSq_hasSubmodularityRatio`,
   `Optimization.exists_monotone_hasSubmodularityRatio_neg`,
   `Optimization.exists_hasSubmodularityRatio_gt_one_not_le_submodularityRatio`,
   `Optimization.exists_not_hasSubmodularityRatio_add_of_not`,
   `Optimization.exists_not_hasSubmodularityRatio_smul_neg`, and
   `Optimization.exists_not_hasSubmodularityRatio_min_const_of_not_monotone`.

## Main declarations

* `Optimization.HasSubmodularityRatio`, `Optimization.hasSubmodularityRatio_def`,
  `Optimization.hasSubmodularityRatio_iff`, `Optimization.HasSubmodularityRatio.apply`.
* `Monotone.hasSubmodularityRatio_submodularityRatio`,
  `Monotone.le_submodularityRatio_of_hasSubmodularityRatio`,
  `TauCeti.IsSubmodular.hasSubmodularityRatio_one`, `Monotone.hasSubmodularityRatio_zero`,
  `Optimization.HasSubmodularityRatio.mono_param`,
  `Optimization.HasSubmodularityRatio.le_one_of_exists`,
  `Optimization.HasSubmodularityRatio.nonneg_of_maximal`,
  `Monotone.le_submodularityRatio_of_hasSubmodularityRatio_of_exists`.
* `Optimization.HasSubmodularityRatio.sub_const`,
  `Optimization.HasSubmodularityRatio.add_const`,
  `Optimization.HasSubmodularityRatio.smul_nonneg`,
  `Optimization.HasSubmodularityRatio.add`, `Optimization.HasSubmodularityRatio.sum`,
  `Monotone.min_const`, `Optimization.HasSubmodularityRatio.min_const`,
  `TauCeti.IsSubmodular.min_const`.
* `Optimization.cardSq_hasSubmodularityRatio`,
  `Optimization.exists_monotone_hasSubmodularityRatio_neg`,
  `Optimization.exists_hasSubmodularityRatio_gt_one_not_le_submodularityRatio`,
  `Optimization.exists_not_hasSubmodularityRatio_add_of_not`,
  `Optimization.exists_not_hasSubmodularityRatio_smul_neg`,
  `Optimization.exists_not_hasSubmodularityRatio_min_const_of_not_monotone`.

## References

* Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, *Submodular Information Selection for
  Hypothesis Testing with Misclassification Penalties*, arXiv:2405.10930 (2024) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### Global submodularity-ratio predicate -/

namespace Optimization

section Predicate

/-- A set function `f : Finset E → ℝ` has global submodularity ratio parameter `γ : ℝ` if
`γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L` holds for all disjoint finite subsets
`L, S : Finset E`. -/
@[expose]
def HasSubmodularityRatio {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (γ : ℝ) : Prop :=
  ∀ L S : Finset E, Disjoint L S → γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L

/-- Definitional formula for `HasSubmodularityRatio`. -/
theorem hasSubmodularityRatio_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (γ : ℝ) :
    HasSubmodularityRatio f γ =
      (∀ L S : Finset E, Disjoint L S →
        γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L) :=
  rfl

/-- Characterization of `HasSubmodularityRatio`. -/
theorem hasSubmodularityRatio_iff {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {γ : ℝ} :
    HasSubmodularityRatio f γ ↔
      ∀ L S : Finset E, Disjoint L S →
        γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L :=
  Iff.rfl

/-- Extract the contraction inequality `γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L`
from `HasSubmodularityRatio f γ` and `Disjoint L S`. -/
theorem HasSubmodularityRatio.apply {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {γ : ℝ}
    (hf : HasSubmodularityRatio f γ) {L S : Finset E} (hLS : Disjoint L S) :
    γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L :=
  hf L S hLS

end Predicate

end Optimization

/-! ### Bridges with `submodularityRatio` and `TauCeti.IsSubmodular` -/

section Bridges

open Optimization

/-- Any monotone set function `f` on a finite ground type satisfies `HasSubmodularityRatio` with
parameter `submodularityRatio f Finset.univ (Fintype.card E)`. -/
theorem Monotone.hasSubmodularityRatio_submodularityRatio {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : Monotone f) :
    HasSubmodularityRatio f (submodularityRatio f Finset.univ (Fintype.card E)) :=
  fun L S hLS ↦
    hf.submodularityRatio_mul_contractSetFn_le (Finset.subset_univ L) (Finset.card_le_univ S) hLS

/-- For any monotone set function `f` on a finite ground type, if `HasSubmodularityRatio f γ` and
`γ ≤ 1`, then `γ ≤ submodularityRatio f U k` for every `U` and `k`. -/
theorem Monotone.le_submodularityRatio_of_hasSubmodularityRatio {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (hf : Monotone f) {γ : ℝ}
    (hγ : HasSubmodularityRatio f γ) (hγ1 : γ ≤ 1) :
    ∀ U k, γ ≤ submodularityRatio f U k := by
  intro U k
  refine le_submodularityRatio_of_le_one hγ1 fun L S _ _ hLS hne0 ↦ ?_
  have hnonneg : 0 ≤ _root_.contractSetFn f L S := by
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hf Finset.subset_union_right)
  have hpos : 0 < _root_.contractSetFn f L S := lt_of_le_of_ne hnonneg (Ne.symm hne0)
  exact (le_div_iff₀ hpos).mpr (hγ L S hLS)

/-- Every submodular set function `f : Finset E → ℝ` satisfies `HasSubmodularityRatio f 1`. -/
theorem TauCeti.IsSubmodular.hasSubmodularityRatio_one {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) : HasSubmodularityRatio f 1 := by
  intro L S _
  rw [one_mul]
  have h1 := submodular_le_sum_singleton (contractSetFn_empty_right f L)
    (TauCeti.IsSubmodular.contractSetFn hf L) S
  refine h1.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]

/-- Every monotone set function `f : Finset E → ℝ` satisfies `HasSubmodularityRatio f 0`. -/
theorem Monotone.hasSubmodularityRatio_zero {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf : Monotone f) : HasSubmodularityRatio f 0 := by
  intro L S _
  rw [zero_mul]
  exact Finset.sum_nonneg fun x _ ↦ hf.marginalReturn_nonneg x L

/-- For a monotone set function `f`, `HasSubmodularityRatio f γ` is downward closed in `γ`. -/
theorem Optimization.HasSubmodularityRatio.mono_param {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {γ γ' : ℝ} (hf : Monotone f) (hγ : HasSubmodularityRatio f γ)
    (hγ' : γ' ≤ γ) :
    HasSubmodularityRatio f γ' := by
  intro L S hLS
  have hnonneg : 0 ≤ contractSetFn f L S := by
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hf Finset.subset_union_right)
  exact (mul_le_mul_of_nonneg_right hγ' hnonneg).trans (hγ L S hLS)

/-- If `f` is monotone, `HasSubmodularityRatio f γ`, and there exist disjoint subsets `L, S`
with `0 < contractSetFn f L S`, then `γ ≤ 1`. -/
theorem Optimization.HasSubmodularityRatio.le_one_of_exists {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {γ : ℝ} (hγ : HasSubmodularityRatio f γ) (hf : Monotone f)
    (hex : ∃ L S : Finset E, Disjoint L S ∧ 0 < contractSetFn f L S) : γ ≤ 1 := by
  obtain ⟨L, S, hLS, hpos⟩ := hex
  by_cases hex_x : ∃ x ∈ S, marginalReturn f x L ≠ 0
  · obtain ⟨x, hxS, hx0⟩ := hex_x
    have hx_pos : 0 < marginalReturn f x L :=
      lt_of_le_of_ne (hf.marginalReturn_nonneg x L) (Ne.symm hx0)
    have hLx : Disjoint L ({x} : Finset E) :=
      Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hLS hxS)
    have hmul := hγ L {x} hLx
    have hcon : contractSetFn f L {x} = marginalReturn f x L := by
      rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]
    rw [hcon, Finset.sum_singleton] at hmul
    exact ((le_div_iff₀ hx_pos).mpr hmul).trans_eq (div_self hx0)
  · push Not at hex_x
    have hsum : ∑ x ∈ S, marginalReturn f x L = 0 := Finset.sum_eq_zero hex_x
    have hmul := hγ L S hLS
    rw [hsum] at hmul
    exact (nonpos_of_mul_nonpos_left hmul hpos).trans zero_le_one

/-- For a monotone set function `f`, any maximal parameter `γ` satisfying
`HasSubmodularityRatio f γ` is nonnegative. -/
theorem Optimization.HasSubmodularityRatio.nonneg_of_maximal {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {γ : ℝ} (hf : Monotone f)
    (hmax : ∀ γ' : ℝ, HasSubmodularityRatio f γ' → γ' ≤ γ) :
    0 ≤ γ :=
  hmax 0 hf.hasSubmodularityRatio_zero

/-- On a finite ground type `E`, if `f` is monotone, `HasSubmodularityRatio f γ`, and some
disjoint pair `(L, S)` has `0 < contractSetFn f L S`, then `γ ≤ submodularityRatio f U k` for
every `U` and `k`. -/
theorem Monotone.le_submodularityRatio_of_hasSubmodularityRatio_of_exists {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (hf : Monotone f) {γ : ℝ}
    (hγ : HasSubmodularityRatio f γ)
    (hex : ∃ L S : Finset E, Disjoint L S ∧ 0 < _root_.contractSetFn f L S) :
    ∀ U k, γ ≤ submodularityRatio f U k :=
  hf.le_submodularityRatio_of_hasSubmodularityRatio hγ (hγ.le_one_of_exists hf hex)

end Bridges

/-! ### Closure properties of `HasSubmodularityRatio` -/

section Closure

open Optimization

/-- Subtracting a constant preserves `HasSubmodularityRatio`. -/
theorem Optimization.HasSubmodularityRatio.sub_const {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {γ : ℝ} (hf : HasSubmodularityRatio f γ) (c : ℝ) :
    HasSubmodularityRatio (fun S ↦ f S - c) γ := by
  intro L S hLS
  have hcon : contractSetFn (fun T ↦ f T - c) L S = contractSetFn f L S := by
    rw [contractSetFn_def, contractSetFn_def]
    ring
  have hmr : ∀ x, marginalReturn (fun T ↦ f T - c) x L = marginalReturn f x L := fun x ↦ by
    rw [marginalReturn_def, marginalReturn_def]
    ring
  rw [hcon]
  simpa only [hmr] using hf L S hLS

/-- Adding a constant preserves `HasSubmodularityRatio`. -/
theorem Optimization.HasSubmodularityRatio.add_const {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {γ : ℝ} (hf : HasSubmodularityRatio f γ) (c : ℝ) :
    HasSubmodularityRatio (fun S ↦ f S + c) γ := by
  intro L S hLS
  have hcon : contractSetFn (fun T ↦ f T + c) L S = contractSetFn f L S := by
    rw [contractSetFn_def, contractSetFn_def]
    ring
  have hmr : ∀ x, marginalReturn (fun T ↦ f T + c) x L = marginalReturn f x L := fun x ↦ by
    rw [marginalReturn_def, marginalReturn_def]
    ring
  rw [hcon]
  simpa only [hmr] using hf L S hLS

/-- Nonnegative scalar multiplication preserves `HasSubmodularityRatio`. -/
theorem Optimization.HasSubmodularityRatio.smul_nonneg {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {γ a : ℝ} (ha : 0 ≤ a) (hf : HasSubmodularityRatio f γ) :
    HasSubmodularityRatio (fun S ↦ a * f S) γ := by
  intro L S hLS
  have hcon : contractSetFn (fun T ↦ a * f T) L S = a * contractSetFn f L S := by
    rw [contractSetFn_def, contractSetFn_def]
    ring
  have hmr : ∀ x, marginalReturn (fun T ↦ a * f T) x L = a * marginalReturn f x L := fun x ↦ by
    rw [marginalReturn_def, marginalReturn_def]
    ring
  rw [hcon]
  simp only [hmr, ← Finset.mul_sum]
  calc
    γ * (a * contractSetFn f L S) = a * (γ * contractSetFn f L S) := by ring
    _ ≤ a * ∑ x ∈ S, marginalReturn f x L := mul_le_mul_of_nonneg_left (hf L S hLS) ha

/-- Pointwise addition of set functions with the same parameter `γ` preserves
`HasSubmodularityRatio`. -/
theorem Optimization.HasSubmodularityRatio.add {E : Type*} [DecidableEq E]
    {f g : Finset E → ℝ} {γ : ℝ} (hf : HasSubmodularityRatio f γ)
    (hg : HasSubmodularityRatio g γ) :
    HasSubmodularityRatio (fun S ↦ f S + g S) γ := by
  intro L S hLS
  have hcon : contractSetFn (fun T ↦ f T + g T) L S =
      contractSetFn f L S + contractSetFn g L S := by
    rw [contractSetFn_def, contractSetFn_def, contractSetFn_def]
    ring
  have hsum : ∑ x ∈ S, marginalReturn (fun T ↦ f T + g T) x L =
      (∑ x ∈ S, marginalReturn f x L) + ∑ x ∈ S, marginalReturn g x L := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ marginalReturn_add f g x L
  rw [hcon, mul_add, hsum]
  exact add_le_add (hf L S hLS) (hg L S hLS)

/-- Finite sums of set functions with parameter `γ` preserve `HasSubmodularityRatio`. -/
theorem Optimization.HasSubmodularityRatio.sum {ι E : Type*} [DecidableEq E] (s : Finset ι)
    (f : ι → Finset E → ℝ) {γ : ℝ} (hf : ∀ i ∈ s, HasSubmodularityRatio (f i) γ) :
    HasSubmodularityRatio (fun S ↦ ∑ i ∈ s, f i S) γ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro L S _
    simp [contractSetFn_def, marginalReturn_def]
  | @insert i s' hi ih =>
    have hsum : (fun S ↦ ∑ j ∈ insert i s', f j S) =
        fun S ↦ f i S + ∑ j ∈ s', f j S := by
      ext S
      exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Upper truncation `S ↦ min (f S) c` preserves monotonicity. -/
theorem Monotone.min_const {E : Type*} {f : Finset E → ℝ} (hf : Monotone f) (c : ℝ) :
    Monotone (fun S ↦ min (f S) c) :=
  fun _ _ hAB ↦ min_le_min_right c (hf hAB)

/-- Upper truncation `S ↦ min (f S) c` preserves `HasSubmodularityRatio f γ` when `f` is
monotone and `0 ≤ γ ≤ 1`. -/
theorem Optimization.HasSubmodularityRatio.min_const {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {γ : ℝ} (hf : Monotone f) (hγ : HasSubmodularityRatio f γ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (c : ℝ) :
    HasSubmodularityRatio (fun S ↦ min (f S) c) γ := by
  let g : Finset E → ℝ := fun S ↦ min (f S) c
  have hg_mono : Monotone g := hf.min_const c
  intro L S hLS
  by_cases hcL : c ≤ f L
  · have hgL : g L = c := min_eq_right hcL
    have hgSL : g (S ∪ L) = c := min_eq_right (hcL.trans (hf Finset.subset_union_right))
    have hcon : contractSetFn g L S = 0 := by
      rw [contractSetFn_def, hgSL, hgL, sub_self]
    have hsum : ∑ x ∈ S, marginalReturn g x L = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hgxL : g (insert x L) = c := min_eq_right (hcL.trans (hf (Finset.subset_insert x L)))
      rw [marginalReturn_def, hgxL, hgL, sub_self]
    rw [hcon, mul_zero, hsum]
  · have hfLc : f L < c := lt_of_not_ge hcL
    have hgL : g L = f L := min_eq_left hfLc.le
    by_cases hex : ∃ x ∈ S, c ≤ f (insert x L)
    · obtain ⟨x₀, hx₀S, hx₀c⟩ := hex
      have hcon_le : contractSetFn g L S ≤ c - f L := by
        rw [contractSetFn_def, hgL]
        exact sub_le_sub_right (min_le_right _ _) _
      have hcf_nonneg : 0 ≤ c - f L := sub_nonneg.mpr hfLc.le
      have hgx₀ : g (insert x₀ L) = c := min_eq_right hx₀c
      have hmr_x₀ : marginalReturn g x₀ L = c - f L := by
        rw [marginalReturn_def, hgx₀, hgL]
      have hle_sum : c - f L ≤ ∑ x ∈ S, marginalReturn g x L := by
        rw [← hmr_x₀]
        exact Finset.single_le_sum (fun x _ ↦ hg_mono.marginalReturn_nonneg x L) hx₀S
      calc
        γ * contractSetFn g L S ≤ γ * (c - f L) := mul_le_mul_of_nonneg_left hcon_le hγ0
        _ ≤ 1 * (c - f L) := mul_le_mul_of_nonneg_right hγ1 hcf_nonneg
        _ = c - f L := one_mul _
        _ ≤ ∑ x ∈ S, marginalReturn g x L := hle_sum
    · push Not at hex
      have hcon_le : contractSetFn g L S ≤ contractSetFn f L S := by
        rw [contractSetFn_def, contractSetFn_def, hgL]
        exact sub_le_sub_right (min_le_left _ _) _
      have hsum_eq : ∑ x ∈ S, marginalReturn f x L = ∑ x ∈ S, marginalReturn g x L := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hgx : g (insert x L) = f (insert x L) := min_eq_left (hex x hx).le
        rw [marginalReturn_def, marginalReturn_def, hgx, hgL]
      calc
        γ * contractSetFn g L S ≤ γ * contractSetFn f L S :=
          mul_le_mul_of_nonneg_left hcon_le hγ0
        _ ≤ ∑ x ∈ S, marginalReturn f x L := hγ L S hLS
        _ = ∑ x ∈ S, marginalReturn g x L := hsum_eq

/-- Upper truncation `S ↦ min (f S) c` preserves submodularity whenever `f` is monotone and
submodular. -/
theorem TauCeti.IsSubmodular.min_const {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f) (c : ℝ) :
    TauCeti.IsSubmodular (fun S ↦ min (f S) c) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST e heT
  have hdmr := hf_sub.marginalReturn_le_of_subset hST heT
  rw [marginalReturn_def, marginalReturn_def] at hdmr ⊢
  rcases le_total c (f T) with hcT | hTc
  · rw [min_eq_right hcT, min_eq_right (hcT.trans (hf_mono (Finset.subset_insert e T))), sub_self]
    exact sub_nonneg.mpr (min_le_min_right c (hf_mono (Finset.subset_insert e S)))
  · rw [min_eq_left hTc]
    rcases le_total c (f (insert e T)) with hciT | hiTc
    · rw [min_eq_right hciT]
      rcases le_total c (f (insert e S)) with hciS | hiSc
      · rw [min_eq_right hciS]
        exact sub_le_sub_left (min_le_of_left_le (hf_mono hST)) c
      · rw [min_eq_left hiSc, min_eq_left (hiSc.trans' (hf_mono (Finset.subset_insert e S)))]
        linarith
    · rw [min_eq_left hiTc]
      have hiSc : f (insert e S) ≤ c :=
        (hf_mono (Finset.insert_subset_insert e hST)).trans hiTc
      have hSc : f S ≤ c := (hf_mono (Finset.subset_insert e S)).trans hiSc
      rw [min_eq_left hiSc, min_eq_left hSc]
      exact hdmr

end Closure

/-! ### Quadratic cardinality example and `Fin 2` sharpness counterexamples -/

namespace Optimization

section Examples

/-- On a finite ground type of cardinality at most `k`, the quadratic cardinality function
`S ↦ (S.card : ℝ) ^ 2` satisfies `HasSubmodularityRatio` with parameter `1 / k`. -/
theorem cardSq_hasSubmodularityRatio {E : Type*} [Fintype E] [DecidableEq E]
    {k : ℕ} (hk : Fintype.card E ≤ k) :
    HasSubmodularityRatio (fun S : Finset E ↦ (S.card : ℝ) ^ 2) (1 / (k : ℝ)) := by
  let f : Finset E → ℝ := fun S ↦ (S.card : ℝ) ^ 2
  intro L S hLS
  have hunion : ((S ∪ L).card : ℝ) = (S.card : ℝ) + (L.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hLS.symm
  have hcon : contractSetFn f L S = 2 * (L.card : ℝ) * (S.card : ℝ) + (S.card : ℝ) ^ 2 := by
    rw [contractSetFn_def]
    dsimp [f]
    rw [hunion]
    ring
  have hmr : ∀ x ∈ S, marginalReturn f x L = 2 * (L.card : ℝ) + 1 := by
    intro x hxS
    have hxL : x ∉ L := Finset.disjoint_right.mp hLS hxS
    have hins : ((insert x L).card : ℝ) = (L.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_of_notMem hxL
    rw [marginalReturn_def]
    dsimp [f]
    rw [hins]
    ring
  have hsum : ∑ x ∈ S, marginalReturn f x L = (S.card : ℝ) * (2 * (L.card : ℝ) + 1) := by
    rw [Finset.sum_congr rfl hmr, Finset.sum_const, nsmul_eq_mul]
  rw [hcon, hsum]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hS0 : S = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((Finset.card_le_univ S).trans hk))
    subst hS0
    simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    have hSk : (S.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S).trans hk
    rw [one_div, inv_mul_le_iff₀ hk_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) L.card, Nat.cast_nonneg (α := ℝ) S.card,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) L.card) (Nat.cast_nonneg (α := ℝ) S.card)]

/-- Concrete `Fin 2` example showing that `HasSubmodularityRatio f γ`, `Monotone f`, and
`∃ L S, Disjoint L S ∧ 0 < contractSetFn f L S` do not force `0 ≤ γ`: for `f S = S.card`,
`HasSubmodularityRatio f (-1)` holds (`-1 < 0`), while `γ ≤ 1` is forced by
`HasSubmodularityRatio.le_one_of_exists`. -/
theorem exists_monotone_hasSubmodularityRatio_neg :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (f : Finset E → ℝ) (γ : ℝ),
      HasSubmodularityRatio f γ ∧ Monotone f ∧
        (∃ L S : Finset E, Disjoint L S ∧ 0 < contractSetFn f L S) ∧ γ < 0 := by
  refine ⟨Fin 2, inferInstance, inferInstance, fun S ↦ (S.card : ℝ), -1, ?_, ?_, ?_,
    by norm_num⟩
  · intro L S _
    have h1 : (0 : ℝ) ≤ (S ∪ L).card - (L.card : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right))
    have h2 : (0 : ℝ) ≤ ∑ x ∈ S, ((insert x L).card - (L.card : ℝ)) :=
      Finset.sum_nonneg fun x _ ↦
        sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_insert x L)))
    simp only [contractSetFn_def, marginalReturn_def]
    linarith
  · intro A B hAB
    exact Nat.cast_le.mpr (Finset.card_le_card hAB)
  · refine ⟨∅, {0}, Finset.disjoint_empty_left _, ?_⟩
    simp [contractSetFn_def]

/-- Sharpness of `γ ≤ 1` in `Monotone.le_submodularityRatio_of_hasSubmodularityRatio`: on `Fin 2`,
the constant zero function is monotone and satisfies `HasSubmodularityRatio f 2`, whereas
`submodularityRatio f Finset.univ 2 = 1 < 2`. -/
theorem exists_hasSubmodularityRatio_gt_one_not_le_submodularityRatio :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (f : Finset E → ℝ) (γ : ℝ),
      Monotone f ∧ HasSubmodularityRatio f γ ∧ 1 < γ ∧
        submodularityRatio f Finset.univ (Fintype.card E) < γ := by
  refine ⟨Fin 2, inferInstance, inferInstance, fun _ ↦ 0, 2, monotone_const, ?_,
    by norm_num, ?_⟩
  · intro L S _
    simp [contractSetFn_def, marginalReturn_def]
  · have hempty : activeSubmodularPairs (fun _ : Finset (Fin 2) ↦ (0 : ℝ)) Finset.univ 2 = ∅ := by
      ext p
      simp [contractSetFn_def]
    have h1 : submodularityRatio (fun _ : Finset (Fin 2) ↦ (0 : ℝ)) Finset.univ 2 = 1 :=
      submodularityRatio_of_active_empty hempty
    simp [h1]

/-- Sharpness of `HasSubmodularityRatio.add`: adding a function with `HasSubmodularityRatio f 1`
and a monotone function failing `HasSubmodularityRatio g 1` on `Fin 2` yields a sum failing
`HasSubmodularityRatio _ 1`. -/
theorem exists_not_hasSubmodularityRatio_add_of_not :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (f g : Finset E → ℝ),
      HasSubmodularityRatio f 1 ∧ Monotone g ∧ ¬ HasSubmodularityRatio g 1 ∧
        ¬ HasSubmodularityRatio (fun S ↦ f S + g S) 1 := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ)
  let g : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) ^ 2
  have hf_sub : TauCeti.IsSubmodular f := by
    simpa [f] using TauCeti.isSubmodular_finsetSum (fun _ : Fin 2 ↦ (1 : ℝ))
  have hg_mono : Monotone g := by
    intro A B hAB
    have hle : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    dsimp [g]
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  refine ⟨Fin 2, inferInstance, inferInstance, f, g, hf_sub.hasSubmodularityRatio_one, hg_mono,
    ?_, ?_⟩
  · intro hg
    have h := hg ∅ Finset.univ (Finset.disjoint_empty_left _)
    rw [Fin.sum_univ_two] at h
    simp [g, contractSetFn_def, marginalReturn_def] at h
    norm_num at h
  · intro hfg
    have h := hfg ∅ Finset.univ (Finset.disjoint_empty_left _)
    rw [Fin.sum_univ_two] at h
    simp [f, g, contractSetFn_def, marginalReturn_def] at h
    norm_num at h

/-- Sharpness of `0 ≤ a` in `HasSubmodularityRatio.smul_nonneg`: on `Fin 2`, scaling
`f S = (S.card : ℝ) ^ 2` (which satisfies `HasSubmodularityRatio f (1 / 2)`) by `a = -1` fails
`HasSubmodularityRatio _ (1 / 2)`. -/
theorem exists_not_hasSubmodularityRatio_smul_neg :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (f : Finset E → ℝ) (a γ : ℝ),
      a < 0 ∧ HasSubmodularityRatio f γ ∧ ¬ HasSubmodularityRatio (fun S ↦ a * f S) γ := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) ^ 2
  have hf_ratio : HasSubmodularityRatio f (1 / 2) := by
    simpa [f] using cardSq_hasSubmodularityRatio (E := Fin 2) (k := 2) (by decide)
  refine ⟨Fin 2, inferInstance, inferInstance, f, -1, 1 / 2, by norm_num, hf_ratio, ?_⟩
  intro hneg
  have h := hneg ∅ {0} (Finset.disjoint_empty_left _)
  simp [f, contractSetFn_def, marginalReturn_def] at h
  norm_num at h

/-- Sharpness of `Monotone f` in `HasSubmodularityRatio.min_const`: on `Fin 2`, the signed modular
function `f S = ∑ x ∈ S, (if x = 0 then 2 else -2)` is submodular (hence satisfies
`HasSubmodularityRatio f 1`), yet truncating by `min · 1` fails `HasSubmodularityRatio _ 1`. -/
theorem exists_not_hasSubmodularityRatio_min_const_of_not_monotone :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (f : Finset E → ℝ) (c : ℝ),
      ¬ Monotone f ∧ HasSubmodularityRatio f 1 ∧
        ¬ HasSubmodularityRatio (fun S ↦ min (f S) c) 1 := by
  let w : Fin 2 → ℝ := fun x ↦ if x = 0 then 2 else -2
  let f : Finset (Fin 2) → ℝ := fun S ↦ ∑ x ∈ S, w x
  have hf_sub : TauCeti.IsSubmodular f := TauCeti.isSubmodular_finsetSum w
  refine ⟨Fin 2, inferInstance, inferInstance, f, 1, ?_, hf_sub.hasSubmodularityRatio_one, ?_⟩
  · intro hmono
    have h := hmono (Finset.empty_subset ({1} : Finset (Fin 2)))
    simp [f, w] at h
    norm_num at h
  · intro hmin
    have h := hmin ∅ Finset.univ (Finset.disjoint_empty_left _)
    rw [Fin.sum_univ_two] at h
    simp [f, w, contractSetFn_def, marginalReturn_def] at h
    norm_num at h

end Examples

end Optimization
