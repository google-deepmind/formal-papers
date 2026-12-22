module

public import PaperLib.Probability.Combinatorics.SchwartzJanson
public import PaperLib.Probability.Combinatorics.SetBernoulli.Janson

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Riordan–Warnke General Lower-Tail Inequality (Janson's Deviation Bound)

This module extends `PaperLib.Probability.Combinatorics.SetBernoulli.Janson` and
`PaperLib.Probability.Combinatorics.SchwartzJanson` with Janson's general lower-tail deviation
inequality (Janson 1990; Riordan–Warnke 2015) for indexed finite subset families under Mathlib's
set-Bernoulli measure `setBer(u, p)` over arbitrary index types $\iota$:

1. **Family occurrence count and full correlation sum**:
   indexed count `ProbabilityTheory.jansonCount` (with definitional, empty, nonnegativity,
   set-monotonicity, measurability, expectation, and `subsetCount` identification lemmas) and the
   full ordered-pair correlation sum including diagonal pairs `ProbabilityTheory.jansonDeltaBar`
   (with definitional, empty, nonnegativity, power-sum, diagonal decomposition, mean comparison,
   and index-set monotonicity API).
2. **Laplace transform bound and lower-tail deviation inequalities**:
   unconditional Laplace transform bounds for `jansonCount` (centered and uncentered, valid for
   all $t \ge 0$ and arbitrary index types $\iota$), Janson–Riordan–Warnke's additive and
   multiplicative lower-tail deviation inequalities, specialization to `subsetCount`, and a
   concrete `[Nontrivial]` witness on `Fin 3` at $p = 1/2$.

## Main declarations

- `ProbabilityTheory.jansonCount`, `ProbabilityTheory.jansonCount_def`,
  `ProbabilityTheory.jansonCount_empty`, `ProbabilityTheory.jansonCount_nonneg`,
  `ProbabilityTheory.jansonCount_mono_set`, `ProbabilityTheory.measurable_jansonCount`,
  `ProbabilityTheory.integral_jansonCount_setBernoulli`,
  `ProbabilityTheory.jansonCount_id_eq_subsetCount`: indexed occurrence count $X$ and its API.
- `ProbabilityTheory.jansonDeltaBar`, `ProbabilityTheory.jansonDeltaBar_def`,
  `ProbabilityTheory.jansonDeltaBar_empty`, `ProbabilityTheory.jansonDeltaBar_nonneg`,
  `ProbabilityTheory.jansonDeltaBar_eq_sum_pow`,
  `ProbabilityTheory.jansonDeltaBar_eq_add_jansonDelta`,
  `ProbabilityTheory.jansonDeltaBar_le_add_jansonDelta`,
  `ProbabilityTheory.jansonMean_le_jansonDeltaBar`,
  `ProbabilityTheory.jansonDeltaBar_mono_finset`: full correlation sum $\overline{\Delta}$ and
  its API.
- `ProbabilityTheory.integral_exp_neg_mul_jansonCount_le`,
  `ProbabilityTheory.integral_exp_neg_mul_jansonCount_sub_le`,
  `ProbabilityTheory.janson_lower_tail_le`,
  `ProbabilityTheory.janson_lower_tail_one_sub_mul_le`,
  `ProbabilityTheory.subsetCount_lower_tail_le`: Laplace transform bounds and Janson–Riordan–Warnke
  lower-tail inequalities over arbitrary index types $\iota$.
- `ProbabilityTheory.exists_nontrivial_janson_lower_tail_witness`: concrete nontrivial witness on
  `Fin 3` at $p = 1/2$.

## References

* Rajko Nenadov, *Simplified dense model theorem for random discrete structures*,
  arXiv:2610.39176 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset

/-! ### 1. Indexed occurrence count and full correlation sum -/

section JansonCountAndDeltaBar

/-- Indexed occurrence count $X(S) = \sum_{i \in s} \mathbf{1}_{B_i \subseteq S}$ of a finite
family $(B_i)_{i \in s}$ of finite subsets of $\iota$, valued in $\mathbb{R}$. -/
noncomputable def jansonCount {ι α : Type*} (s : Finset α) (B : α → Finset ι) (S : Set ι) : ℝ :=
  ∑ i ∈ s, subsetIndicator (B i) S

/-- Definitional expansion of `jansonCount`. -/
theorem jansonCount_def {ι α : Type*} (s : Finset α) (B : α → Finset ι) (S : Set ι) :
    jansonCount s B S = ∑ i ∈ s, subsetIndicator (B i) S := rfl

/-- For the empty index finset, `jansonCount ∅ B S = 0`. -/
@[simp, grind =]
theorem jansonCount_empty {ι α : Type*} (B : α → Finset ι) (S : Set ι) :
    jansonCount (∅ : Finset α) B S = 0 := by simp [jansonCount_def]

/-- `jansonCount` is always nonnegative. -/
theorem jansonCount_nonneg {ι α : Type*} (s : Finset α) (B : α → Finset ι) (S : Set ι) :
    0 ≤ jansonCount s B S :=
  Finset.sum_nonneg fun i _ ↦ subsetIndicator_nonneg (B i) S

/-- `jansonCount s B` is monotone in $S$ under set inclusion. -/
theorem jansonCount_mono_set {ι α : Type*} (s : Finset α) (B : α → Finset ι) :
    Monotone (jansonCount s B) :=
  fun _ _ hS ↦ Finset.sum_le_sum fun i _ ↦ subsetIndicator_mono (B i) hS

/-- `jansonCount s B` is measurable on the cylinder $\sigma$-algebra of `Set ι`. -/
@[fun_prop]
theorem measurable_jansonCount {ι α : Type*} (s : Finset α) (B : α → Finset ι) :
    Measurable (jansonCount s B) :=
  Finset.measurable_sum s fun i _ ↦ measurable_subsetIndicator (B i)

/-- Under `setBer(u, p)`, the expectation of `jansonCount s B` equals `jansonMean u p s B`. -/
theorem integral_jansonCount_setBernoulli {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    ∫ S, jansonCount s B S ∂setBer(u, p) = jansonMean u p s B := by
  have hint : ∀ i ∈ s, Integrable (subsetIndicator (B i)) setBer(u, p) := fun i _ ↦ by
    rw [subsetIndicator_eq_indicator, integrable_indicator_iff (measurableSet_subset_finset (B i))]
    exact integrableOn_const (hs := measure_ne_top _ _)
  simp_rw [jansonCount_def, jansonMean_def]
  rw [integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [subsetIndicator_eq_indicator, integral_indicator_one (measurableSet_subset_finset (B i))]

/-- Specializing `jansonCount` to $s = \mathcal{F}$ and $B = \mathrm{id}$ recovers `subsetCount`. -/
theorem jansonCount_id_eq_subsetCount {ι : Type*} (ℱ : Finset (Finset ι)) (S : Set ι) :
    jansonCount ℱ id S = subsetCount ℱ S := by
  rw [jansonCount_def, subsetCount_def]
  rfl

/-- Full ordered-pair correlation sum including diagonal pairs,
$\overline{\Delta} = \sum_{i \in s} \sum_{j \in s,\, B_i \cap B_j \ne \emptyset}
\mathbb{P}_{u, p}(B_i \cup B_j \subseteq S)$. -/
noncomputable def jansonDeltaBar {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s,
    if ¬ Disjoint (B i) (B j) then
      (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S}
    else 0

/-- Definitional expansion of `jansonDeltaBar`. -/
theorem jansonDeltaBar_def {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    jansonDeltaBar u p s B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if ¬ Disjoint (B i) (B j) then
          (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S}
        else 0 := by
  classical rfl

/-- For the empty index finset, `jansonDeltaBar u p ∅ B = 0`. -/
@[simp, grind =]
theorem jansonDeltaBar_empty {ι α : Type*} (u : Set ι) (p : unitInterval) (B : α → Finset ι) :
    jansonDeltaBar u p (∅ : Finset α) B = 0 := by classical simp [jansonDeltaBar_def]

/-- `jansonDeltaBar` is always nonnegative. -/
theorem jansonDeltaBar_nonneg {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    0 ≤ jansonDeltaBar u p s B := by
  classical
  rw [jansonDeltaBar_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact le_rfl; exact measureReal_nonneg]

/-- When every $B_i \subseteq u$, `jansonDeltaBar u p s B` evaluates to
$\sum_{i \in s} \sum_{j \in s,\, B_i \cap B_j \ne \emptyset} p^{|B_i \cup B_j|}$. -/
theorem jansonDeltaBar_eq_sum_pow {ι α : Type*} [DecidableEq ι] {u : Set ι} (p : unitInterval)
    {s : Finset α} {B : α → Finset ι} (hBu : ∀ i ∈ s, (B i : Set ι) ⊆ u) :
    jansonDeltaBar u p s B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if ¬ Disjoint (B i) (B j) then (p : ℝ) ^ #(B i ∪ B j) else 0 := by
  classical
  rw [jansonDeltaBar_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs
  · rfl
  · rw [← Finset.coe_union]
    exact setBernoulli_real_subset_finset p (by
      rw [Finset.coe_union]; exact Set.union_subset (hBu i hi) (hBu j hj))

/-- When every $B_i$ is nonempty, the full correlation sum splits into the Janson mean plus the
off-diagonal correlation sum: $\overline{\Delta} = \mu + \Delta$. -/
theorem jansonDeltaBar_eq_add_jansonDelta {ι α : Type*} (u : Set ι) (p : unitInterval)
    {s : Finset α} {B : α → Finset ι} (hB : ∀ i ∈ s, (B i).Nonempty) :
    jansonDeltaBar u p s B = jansonMean u p s B + jansonDelta u p s B := by
  classical
  rw [jansonDeltaBar_def, jansonMean_def, jansonDelta_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  have hnd : ¬ Disjoint (B i) (B i) := fun hdj ↦ (hB i hi).ne_empty (disjoint_self.mp hdj)
  simp only [hnd, not_false_eq_true, ↓reduceIte, Set.union_self, ne_self_iff_false, false_and,
    zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [(Finset.mem_erase.mp hj).1]

/-- For any family $(B_i)_{i \in s}$ (even allowing empty sets),
$\overline{\Delta} \le \mu + \Delta$. -/
theorem jansonDeltaBar_le_add_jansonDelta {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    jansonDeltaBar u p s B ≤ jansonMean u p s B + jansonDelta u p s B := by
  classical
  rw [jansonDeltaBar_def, jansonMean_def, jansonDelta_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  simp only [ne_self_iff_false, false_and, ↓reduceIte, zero_add]
  refine add_le_add ?_ (le_of_eq <| Finset.sum_congr rfl fun j hj ↦ by
    simp [(Finset.mem_erase.mp hj).1])
  split_ifs
  · exact measureReal_nonneg
  · simp

/-- When every $B_i$ is nonempty, $\mu \le \overline{\Delta}$. -/
theorem jansonMean_le_jansonDeltaBar {ι α : Type*} (u : Set ι) (p : unitInterval)
    {s : Finset α} {B : α → Finset ι} (hB : ∀ i ∈ s, (B i).Nonempty) :
    jansonMean u p s B ≤ jansonDeltaBar u p s B := by
  rw [jansonDeltaBar_eq_add_jansonDelta u p hB]
  linarith [jansonDelta_nonneg u p s B]

/-- `jansonDeltaBar` is monotone in the index finset $s$. -/
theorem jansonDeltaBar_mono_finset {ι α : Type*} (u : Set ι) (p : unitInterval)
    {s₁ s₂ : Finset α} (hs : s₁ ⊆ s₂) (B : α → Finset ι) :
    jansonDeltaBar u p s₁ B ≤ jansonDeltaBar u p s₂ B := by
  classical
  rw [jansonDeltaBar_def, jansonDeltaBar_def]
  have hterm : ∀ i j : α,
      0 ≤ if ¬ Disjoint (B i) (B j) then
        (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S}
      else 0 := fun _ _ ↦ by
    split_ifs <;> [exact le_rfl; exact measureReal_nonneg]
  refine (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg hs fun j _ _ ↦ hterm i j).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm i j

end JansonCountAndDeltaBar

/-! ### 2. Laplace transform bound and Riordan–Warnke lower-tail inequality -/

section RiordanWarnkeLowerTail

private def productWeight {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) (T : Finset V) : ℝ :=
  (∏ v ∈ T, p v) * (∏ v ∈ Tᶜ, (1 - p v))

private lemma productWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1) (T : Finset V) :
    0 ≤ productWeight p T :=
  mul_nonneg (Finset.prod_nonneg fun v _ ↦ hp0 v)
    (Finset.prod_nonneg fun v _ ↦ sub_nonneg.mpr (hp1 v))

private lemma sum_productWeight {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    ∑ T : Finset V, productWeight p T = 1 := by
  have h := Finset.prod_add p (fun v ↦ 1 - p v) (Finset.univ : Finset V)
  have h1 : ∏ v ∈ (Finset.univ : Finset V), (p v + (1 - p v)) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ by ring
  rw [h1, Finset.powerset_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun T _ ↦ by simp [productWeight, Finset.compl_eq_univ_sdiff]

private lemma sum_productWeight_subset_mul {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (A : Finset V) (f : Finset V → ℝ) :
    (∑ T : Finset V, if A ⊆ T then productWeight p T * f T else 0) =
      (∏ v ∈ A, p v) * ∑ T : Finset V, productWeight p T * f (T ∪ A) := by
  let wA : Finset V → ℝ := fun T₁ ↦ (∏ v ∈ T₁, p v) * (∏ v ∈ A \ T₁, (1 - p v))
  let wAc : Finset V → ℝ := fun T₂ ↦ (∏ v ∈ T₂, p v) * (∏ v ∈ Aᶜ \ T₂, (1 - p v))
  have hsplit : ∀ T₁ ∈ A.powerset, ∀ T₂ ∈ Aᶜ.powerset,
      productWeight p (T₁ ∪ T₂) = wA T₁ * wAc T₂ := by
    intro T₁ h1 T₂ h2
    have h1' : T₁ ⊆ A := Finset.mem_powerset.mp h1
    have h2' : T₂ ⊆ Aᶜ := Finset.mem_powerset.mp h2
    have hdj : Disjoint T₁ T₂ :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_compl.mp (h2' hx2)) (h1' hx1)
    have hcompl : (T₁ ∪ T₂)ᶜ = (A \ T₁) ∪ (Aᶜ \ T₂) := by
      ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or]
      by_cases hx : x ∈ A
      · simp only [hx, not_true_eq_false, false_and, or_false, true_and, and_iff_left_iff_imp]
        intro _ hx2; exact (Finset.mem_compl.mp (h2' hx2)) hx
      · simp only [hx, false_and, false_or, not_false_eq_true, true_and, and_iff_right_iff_imp]
        intro _ hx1; exact hx (h1' hx1)
    have hdj_c : Disjoint (A \ T₁) (Aᶜ \ T₂) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp hx2).1) (Finset.mem_sdiff.mp hx1).1
    simp only [productWeight, wA, wAc, Finset.prod_union hdj, hcompl, Finset.prod_union hdj_c]
    ring
  have hrhs_bij : ∑ T : Finset V, productWeight p T * f (T ∪ A) =
      ∑ x ∈ A.powerset ×ˢ Aᶜ.powerset, productWeight p (x.1 ∪ x.2) * f (x.1 ∪ x.2 ∪ A) := by
    refine (Finset.sum_bij (fun (x : Finset V × Finset V) _ ↦ x.1 ∪ x.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro x hx y hy hxy
      have hx1 : x.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp hx).1
      have hx2 : x.2 ⊆ Aᶜ := Finset.mem_powerset.mp (Finset.mem_product.mp hx).2
      have hy1 : y.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp hy).1
      have hy2 : y.2 ⊆ Aᶜ := Finset.mem_powerset.mp (Finset.mem_product.mp hy).2
      ext a
      · have hmem : a ∈ x.1 ∪ x.2 ↔ a ∈ y.1 ∪ y.2 := by rw [hxy]
        simp only [Finset.mem_union] at hmem
        exact ⟨fun ha ↦ (hmem.mp (Or.inl ha)).resolve_right fun ha2 ↦
            (Finset.mem_compl.mp (hy2 ha2)) (hx1 ha),
          fun ha ↦ (hmem.mpr (Or.inl ha)).resolve_right fun ha2 ↦
            (Finset.mem_compl.mp (hx2 ha2)) (hy1 ha)⟩
      · have hmem : a ∈ x.1 ∪ x.2 ↔ a ∈ y.1 ∪ y.2 := by rw [hxy]
        simp only [Finset.mem_union] at hmem
        exact ⟨fun ha ↦ (hmem.mp (Or.inr ha)).resolve_left fun ha1 ↦
            (Finset.mem_compl.mp (hx2 ha)) (hy1 ha1),
          fun ha ↦ (hmem.mpr (Or.inr ha)).resolve_left fun ha1 ↦
            (Finset.mem_compl.mp (hy2 ha)) (hx1 ha1)⟩
    · intro T _
      refine ⟨(T ∩ A, T \ A), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
      ext x; by_cases hx : x ∈ A <;> simp
  have hwA_sum : ∑ T₁ ∈ A.powerset, wA T₁ = 1 := by
    have h := Finset.prod_add p (fun v ↦ 1 - p v) A
    have h1 : ∏ v ∈ A, (p v + (1 - p v)) = 1 := Finset.prod_eq_one fun _ _ ↦ by ring
    rw [h1] at h; exact h.symm
  have hrhs_eq : ∑ T : Finset V, productWeight p T * f (T ∪ A) =
      ∑ T₂ ∈ Aᶜ.powerset, wAc T₂ * f (A ∪ T₂) := by
    rw [hrhs_bij, Finset.sum_product]
    have hcongr : ∑ T₁ ∈ A.powerset, ∑ T₂ ∈ Aᶜ.powerset,
          productWeight p (T₁ ∪ T₂) * f (T₁ ∪ T₂ ∪ A) =
        ∑ T₁ ∈ A.powerset, wA T₁ * ∑ T₂ ∈ Aᶜ.powerset, wAc T₂ * f (A ∪ T₂) := by
      refine Finset.sum_congr rfl fun T₁ h1 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ h2 ↦ ?_
      have hunion : T₁ ∪ T₂ ∪ A = A ∪ T₂ := by
        ext x; simp only [Finset.mem_union]
        exact ⟨fun h ↦ h.elim (fun h12 ↦ h12.elim (fun hx ↦ Or.inl (Finset.mem_powerset.mp h1 hx))
          Or.inr) Or.inl, fun h ↦ h.elim Or.inr (fun hx ↦ Or.inl (Or.inr hx))⟩
      rw [hunion, hsplit T₁ h1 T₂ h2, mul_assoc]
    rw [hcongr, ← Finset.sum_mul, hwA_sum, one_mul]
  have hlhs_eq : (∑ T : Finset V, if A ⊆ T then productWeight p T * f T else 0) =
      ∑ T₂ ∈ Aᶜ.powerset, productWeight p (A ∪ T₂) * f (A ∪ T₂) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun T₂ _ ↦ A ∪ T₂) (fun T₂ _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩) ?_ ?_
      (fun _ _ ↦ rfl)).symm
    · intro T₂ h2 T₂' h2' heq
      have h2sub : T₂ ⊆ Aᶜ := Finset.mem_powerset.mp h2
      have h2'sub : T₂' ⊆ Aᶜ := Finset.mem_powerset.mp h2'
      ext x
      have hmem : x ∈ A ∪ T₂ ↔ x ∈ A ∪ T₂' := by rw [heq]
      simp only [Finset.mem_union] at hmem
      exact ⟨fun hx ↦ (hmem.mp (Or.inr hx)).resolve_left (Finset.mem_compl.mp (h2sub hx)),
        fun hx ↦ (hmem.mpr (Or.inr hx)).resolve_left (Finset.mem_compl.mp (h2'sub hx))⟩
    · intro T hT
      refine ⟨T \ A, Finset.mem_powerset.mpr fun x hx ↦
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
        Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2⟩
  rw [hlhs_eq, hrhs_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T₂ h2 ↦ ?_
  have hw := hsplit A (Finset.mem_powerset.mpr (Finset.Subset.refl A)) T₂ h2
  simp only [wA, Finset.sdiff_self, Finset.prod_empty, mul_one] at hw
  rw [hw, mul_assoc]

private lemma isLogSupermodular_productWeight {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1) :
    IsLogSupermodular (productWeight p) := by
  refine ⟨productWeight_nonneg hp0 hp1, fun T₁ T₂ ↦ le_of_eq ?_⟩
  calc productWeight p T₁ * productWeight p T₂
      = ((∏ v ∈ T₁, p v) * (∏ v ∈ T₂, p v)) *
          ((∏ v ∈ T₁ᶜ, (1 - p v)) * (∏ v ∈ T₂ᶜ, (1 - p v))) := by
        simp only [productWeight]; ring
    _ = ((∏ v ∈ T₁ ∪ T₂, p v) * (∏ v ∈ T₁ ∩ T₂, p v)) *
          ((∏ v ∈ T₁ᶜ ∪ T₂ᶜ, (1 - p v)) * (∏ v ∈ T₁ᶜ ∩ T₂ᶜ, (1 - p v))) := by
        rw [Finset.prod_union_inter, Finset.prod_union_inter]
    _ = productWeight p (T₁ ⊔ T₂) * productWeight p (T₁ ⊓ T₂) := by
        simp only [productWeight, Finset.compl_union, Finset.compl_inter]; ring

private lemma fkg_productWeight_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    {f g : Finset V → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∑ T : Finset V, productWeight p T * f T) * (∑ T : Finset V, productWeight p T * g T) ≤
      ∑ T : Finset V, productWeight p T * (f T * g T) := by
  have h := fkg_sum_monotone (isLogSupermodular_productWeight hp0 hp1)
    (fun _ _ hle ↦ neg_le_neg (hf hle)) (fun _ _ hle ↦ neg_le_neg (hg hle))
  rw [sum_productWeight p, one_mul] at h
  simpa [mul_neg, neg_mul, Finset.sum_neg_distrib] using h

private lemma measurableSet_singleton_finset {V : Type*} [Finite V]
    (T : Finset V) : MeasurableSet ({(T : Set V)} : Set (Set V)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have heq : ({(T : Set V)} : Set (Set V)) =
      {S : Set V | (T : Set V) ⊆ S} ∩ {S : Set V | Disjoint ((Tᶜ : Finset V) : Set V) S} := by
    ext S
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_def,
      Set.disjoint_left, Finset.mem_coe, Finset.mem_compl]
    exact ⟨fun h ↦ h ▸ ⟨fun _ hx ↦ hx, fun _ hx hT ↦ hx hT⟩,
      fun ⟨h1, h2⟩ ↦ Set.ext fun v ↦ ⟨fun hv ↦ by_contra fun hvT ↦ h2 hvT hv, fun hv ↦ h1 v hv⟩⟩
  rw [heq]
  exact (measurableSet_subset_finset T).inter (measurableSet_disjoint_finset Tᶜ)

private lemma setBernoulli_real_singleton_eq_productWeight {V : Type*} [Fintype V] [DecidableEq V]
    (uV : Set V) (p : unitInterval) (T : Finset V) :
    (setBer(uV, p)).real {(T : Set V)} =
      productWeight (fun v ↦ by classical exact if v ∈ uV then (p : ℝ) else 0) T := by
  classical
  let p' : V → ℝ := fun v ↦ if v ∈ uV then (p : ℝ) else 0
  by_cases hTu : (T : Set V) ⊆ uV
  · let uFin : Finset V := Finset.univ.filter (· ∈ uV)
    let C : Finset V := uFin \ T
    have hCu : (C : Set V) ⊆ uV := fun v hv ↦
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)).1).2
    have hdj : Disjoint T C := Finset.disjoint_sdiff
    let E : Set (Set V) := {S : Set V | (T : Set V) ⊆ S ∧ Disjoint (C : Set V) S}
    have hmE : MeasurableSet E :=
      (measurableSet_subset_finset T).inter (measurableSet_disjoint_finset C)
    have hsub : ({(T : Set V)} : Set (Set V)) ⊆ E := by
      rintro S rfl
      exact ⟨Set.Subset.rfl, Finset.disjoint_coe.mpr hdj.symm⟩
    have hdiff_null : setBer(uV, p) (E \ {(T : Set V)}) = 0 := by
      have hdiff_sub : E \ {(T : Set V)} ⊆
          ⋃ v ∈ ((uFinᶜ : Finset V) : Set V), {S : Set V | (({v} : Finset V) : Set V) ⊆ S} := by
        rintro S ⟨⟨hTS, hCS⟩, hne⟩
        have hnot : ¬ S ⊆ (T : Set V) := fun hST ↦ hne (Set.Subset.antisymm hST hTS)
        obtain ⟨v, hvS, hvT⟩ := Set.not_subset.mp hnot
        have hv_nu : v ∉ uV := fun hvu ↦
          Set.disjoint_left.mp hCS
            (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ v, hvu⟩, hvT⟩)) hvS
        exact Set.mem_biUnion
          (Finset.mem_coe.mpr (Finset.mem_compl.mpr fun h ↦ hv_nu (Finset.mem_filter.mp h).2))
          (by simpa using hvS)
      refine measure_mono_null hdiff_sub ?_
      rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
      intro v hv
      exact setBernoulli_subset_finset_of_not_subset p fun hsub' ↦
        (Finset.mem_compl.mp (Finset.mem_coe.mp hv)) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, hsub' (by simp)⟩)
    have hmeas_eq : (setBer(uV, p)).real {(T : Set V)} = (setBer(uV, p)).real E := by
      have hU : E = {(T : Set V)} ∪ (E \ {(T : Set V)}) := (Set.union_sdiff_cancel hsub).symm
      rw [measureReal_def, measureReal_def]
      congr 1
      calc setBer(uV, p) {(T : Set V)}
          = setBer(uV, p) {(T : Set V)} + setBer(uV, p) (E \ {(T : Set V)}) := by
            rw [hdiff_null, add_zero]
        _ = setBer(uV, p) E := by
            rw [← measure_union disjoint_sdiff_self_right
              (hmE.diff (measurableSet_singleton_finset T)), ← hU]
    rw [hmeas_eq, setBernoulli_real_subset_inter_disjoint_finset p hTu hCu hdj]
    have hprodT : ∏ v ∈ T, p' v = (p : ℝ) ^ #T := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun v hv ↦ by simp [p', hTu hv]
    have hTc_split : Tᶜ = C ∪ (Tᶜ \ C) := (Finset.union_sdiff_of_subset fun v hv ↦
      Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2).symm
    have hprodTc : ∏ v ∈ Tᶜ, (1 - p' v) = (1 - (p : ℝ)) ^ #C := by
      rw [hTc_split, Finset.prod_union Finset.disjoint_sdiff]
      have h1 : ∏ v ∈ C, (1 - p' v) = (1 - (p : ℝ)) ^ #C := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun v hv ↦ by simp [p', hCu hv]
      have h2 : ∏ v ∈ Tᶜ \ C, (1 - p' v) = 1 := Finset.prod_eq_one fun v hv ↦ by
        have hv1 : v ∉ T := Finset.mem_compl.mp (Finset.mem_sdiff.mp hv).1
        have hv2 : v ∉ C := (Finset.mem_sdiff.mp hv).2
        have hvu : v ∉ uV := fun h ↦
          hv2 (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩, hv1⟩)
        simp [p', hvu]
      rw [h1, h2, mul_one]
    change (p : ℝ) ^ #T * (1 - (p : ℝ)) ^ #C = productWeight p' T
    rw [productWeight, hprodT, hprodTc]
  · obtain ⟨v, hvT, hvu⟩ := Set.not_subset.mp hTu
    have hlhs : (setBer(uV, p)).real {(T : Set V)} = 0 :=
      le_antisymm ((measureReal_mono (fun S hS ↦ by
          rw [Set.mem_singleton_iff.mp hS]; exact Set.Subset.rfl)
        (measure_ne_top _ _)).trans_eq (setBernoulli_real_subset_finset_of_not_subset p hTu))
        measureReal_nonneg
    have hrhs : productWeight p' T = 0 := by
      simp only [productWeight]
      rw [Finset.prod_eq_zero (Finset.mem_coe.mp hvT) (by simp [p', hvu]), zero_mul]
    rw [hlhs, hrhs]

private lemma setBernoulli_real_subset_eq_prod {V : Type*}
    (uV : Set V) (p : unitInterval) (A : Finset V) :
    (setBer(uV, p)).real {S : Set V | (A : Set V) ⊆ S} =
      ∏ v ∈ A, (by classical exact if v ∈ uV then (p : ℝ) else 0) := by
  classical
  by_cases hAu : (A : Set V) ⊆ uV
  · rw [setBernoulli_real_subset_finset p hAu, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv ↦ by simp [hAu hv]
  · obtain ⟨v, hvA, hvu⟩ := Set.not_subset.mp hAu
    rw [setBernoulli_real_subset_finset_of_not_subset p hAu,
      Finset.prod_eq_zero (Finset.mem_coe.mp hvA) (by simp [hvu])]

private lemma integral_setBernoulli_fintype_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (uV : Set V) (p : unitInterval) (F : Set V → ℝ) :
    ∫ S, F S ∂setBer(uV, p) =
      ∑ T : Finset V,
        productWeight (fun v ↦ by classical exact if v ∈ uV then (p : ℝ) else 0) T *
          F (T : Set V) := by
  classical
  have huniv : (Set.univ : Set (Set V)) =
      ⋃ T ∈ (Finset.univ : Finset (Finset V)), {(T : Set V)} := by
    ext S; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      Set.mem_singleton_iff, true_iff]
    exact ⟨Finset.univ.filter (· ∈ S), by ext v; simp⟩
  have hdj : Set.PairwiseDisjoint (Finset.univ : Finset (Finset V))
      (fun T : Finset V ↦ ({(T : Set V)} : Set (Set V))) := fun T₁ _ T₂ _ hne ↦
    Set.disjoint_singleton.mpr (mt Finset.coe_inj.mp hne)
  rw [← setIntegral_univ, huniv, integral_biUnion_finset Finset.univ
    (fun T _ ↦ measurableSet_singleton_finset T) hdj
    (fun T _ ↦ (integrableOn_const (C := F (T : Set V)) (hs := measure_ne_top _ _)).congr_fun
      (fun S hS ↦ by rw [Set.mem_singleton_iff.mp hS]) (measurableSet_singleton_finset T))]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [setIntegral_congr_fun (measurableSet_singleton_finset T) (f := F)
      (g := fun _ ↦ F (T : Set V)) (fun S hS ↦ by rw [Set.mem_singleton_iff.mp hS]),
    setIntegral_const, smul_eq_mul, setBernoulli_real_singleton_eq_productWeight]

private lemma janson_laplace_deriv_bound_productWeight {V α : Type*} [Fintype V] [DecidableEq V]
    {p' : V → ℝ} (hp0 : ∀ v, 0 ≤ p' v) (hp1 : ∀ v, p' v ≤ 1)
    (s : Finset α) (B' : α → Finset V) {t : ℝ} (ht : 0 ≤ t) :
    let X : Finset V → ℝ := fun T ↦ jansonCount s B' (T : Set V)
    let ψ : ℝ := ∑ T : Finset V, productWeight p' T * Real.exp (-t * X T)
    let μ : ℝ := ∑ i ∈ s, ∏ v ∈ B' i, p' v
    let Δbar : ℝ := ∑ i ∈ s, ∑ j ∈ s,
      if ¬ Disjoint (B' i) (B' j) then ∏ v ∈ B' i ∪ B' j, p' v else 0
    (μ - t * Δbar) * ψ ≤
      ∑ T : Finset V, productWeight p' T * (X T * Real.exp (-t * X T)) := by
  classical
  intro X ψ μ Δbar
  have hψ_nn : 0 ≤ ψ := Finset.sum_nonneg fun T _ ↦
    mul_nonneg (productWeight_nonneg hp0 hp1 T) (Real.exp_pos _).le
  have hrhs_split : (∑ T : Finset V, productWeight p' T * (X T * Real.exp (-t * X T))) =
      ∑ i ∈ s, ∑ T : Finset V,
        if B' i ⊆ T then productWeight p' T * Real.exp (-t * X T) else 0 := by
    calc (∑ T : Finset V, productWeight p' T * (X T * Real.exp (-t * X T)))
        = ∑ T : Finset V, ∑ i ∈ s,
            productWeight p' T * (subsetIndicator (B' i) (T : Set V) * Real.exp (-t * X T)) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          simp only [X, jansonCount_def, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i ∈ s, ∑ T : Finset V,
            productWeight p' T * (subsetIndicator (B' i) (T : Set V) * Real.exp (-t * X T)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases hBT : B' i ⊆ T
          · simp [hBT]
          · simp [hBT]
  have hμ_sub_eq : (μ - t * Δbar) * ψ =
      ∑ i ∈ s, (∏ v ∈ B' i, p' v) *
        (ψ * (1 - t * ∑ T : Finset V, productWeight p' T *
          ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)),
            subsetIndicator (B' j) ((T ∪ B' i : Finset V) : Set V))) := by
    have hΔ_i : ∀ i ∈ s,
        (∏ v ∈ B' i, p' v) *
          (∑ T : Finset V, productWeight p' T *
            ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)),
              subsetIndicator (B' j) ((T ∪ B' i : Finset V) : Set V)) =
        ∑ j ∈ s, if ¬ Disjoint (B' i) (B' j) then ∏ v ∈ B' i ∪ B' j, p' v else 0 := by
      intro i _
      rw [← sum_productWeight_subset_mul p' (B' i) (fun T ↦
        ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)), subsetIndicator (B' j) (T : Set V))]
      have hcomm : (∑ T : Finset V, if B' i ⊆ T then productWeight p' T *
            ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)),
              subsetIndicator (B' j) (T : Set V) else 0) =
          ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)),
            ∑ T : Finset V, if B' i ∪ B' j ⊆ T then productWeight p' T * 1 else 0 := by
        calc (∑ T : Finset V, if B' i ⊆ T then productWeight p' T *
                ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)),
                  subsetIndicator (B' j) (T : Set V) else 0)
            = ∑ T : Finset V, ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)),
                if B' i ∪ B' j ⊆ T then productWeight p' T * 1 else 0 := by
              refine Finset.sum_congr rfl fun T _ ↦ ?_
              by_cases hiT : B' i ⊆ T
              · rw [ite_eq_left hiT, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hjT : B' j ⊆ T
                · simp [hiT, hjT, Finset.union_subset_iff]
                · simp [hiT, hjT, Finset.union_subset_iff]
              · rw [ite_eq_right hiT]
                exact (Finset.sum_eq_zero fun j _ ↦ by simp [hiT, Finset.union_subset_iff]).symm
          _ = _ := Finset.sum_comm
      rw [hcomm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rfl
      · rw [sum_productWeight_subset_mul p' (B' i ∪ B' j) (fun _ ↦ (1 : ℝ))]
        simp [sum_productWeight]
    calc (μ - t * Δbar) * ψ
        = ∑ i ∈ s, ((∏ v ∈ B' i, p' v) * ψ -
            t * ((∏ v ∈ B' i, p' v) *
              (∑ T : Finset V, productWeight p' T *
                ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)),
                  subsetIndicator (B' j) ((T ∪ B' i : Finset V) : Set V))) * ψ) := by
          simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          have hΔ_sum : (∑ i ∈ s, (∏ v ∈ B' i, p' v) *
              (∑ T : Finset V, productWeight p' T *
                ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)),
                  subsetIndicator (B' j) ((T ∪ B' i : Finset V) : Set V))) = Δbar :=
            Finset.sum_congr rfl hΔ_i
          rw [hΔ_sum]
          ring
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs_split, hμ_sub_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sum_productWeight_subset_mul p' (B' i) (fun T ↦ Real.exp (-t * X T))]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun v _ ↦ hp0 v)
  let X₀ : Finset V → ℝ := fun T ↦
    ∑ j ∈ s.filter (fun j ↦ Disjoint (B' i) (B' j)), subsetIndicator (B' j) (T : Set V)
  let X₁ : Finset V → ℝ := fun T ↦
    ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)), subsetIndicator (B' j) (T : Set V)
  have hX_split : ∀ T : Finset V, X T = X₀ T + X₁ T := fun T ↦ by
    simp only [X, jansonCount_def, X₀, X₁]
    exact (Finset.sum_filter_add_sum_filter_not s (fun j ↦ Disjoint (B' i) (B' j)) _).symm
  have hX₀_union : ∀ T : Finset V, X₀ (T ∪ B' i) = X₀ T := fun T ↦
    Finset.sum_congr rfl fun j hj ↦ by
      have hdj := Finset.disjoint_coe.mpr (Finset.mem_filter.mp hj).2
      have hiff : (B' j : Set V) ⊆ (T : Set V) ∪ (B' i : Set V) ↔ (B' j : Set V) ⊆ (T : Set V) :=
        ⟨fun h x hx ↦ (h hx).resolve_right (Set.disjoint_right.mp hdj hx),
          fun h ↦ h.trans Set.subset_union_left⟩
      rw [Finset.coe_union]
      by_cases hjT : (B' j : Set V) ⊆ (T : Set V)
      · rw [subsetIndicator_of_subset (hiff.mpr hjT), subsetIndicator_of_subset hjT]
      · rw [subsetIndicator_of_not_subset (mt hiff.mp hjT), subsetIndicator_of_not_subset hjT]
  have hanti₀ : Antitone (fun T : Finset V ↦ Real.exp (-t * X₀ T)) := fun T₁ T₂ hT ↦ by
    have hm : X₀ T₁ ≤ X₀ T₂ :=
      Finset.sum_le_sum fun j _ ↦ subsetIndicator_mono (B' j) (Finset.coe_subset.mpr hT)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hanti₁ : Antitone (fun T : Finset V ↦ Real.exp (-t * X₁ (T ∪ B' i))) := fun T₁ T₂ hT ↦ by
    have hm : X₁ (T₁ ∪ B' i) ≤ X₁ (T₂ ∪ B' i) :=
      Finset.sum_le_sum fun j _ ↦ subsetIndicator_mono (B' j)
        (Finset.coe_subset.mpr (Finset.union_subset_union hT (Finset.Subset.refl (B' i))))
    exact Real.exp_le_exp.mpr (by nlinarith)
  let A : ℝ := ∑ T : Finset V, productWeight p' T * Real.exp (-t * X₀ T)
  let Bfac : ℝ := ∑ T : Finset V, productWeight p' T * Real.exp (-t * X₁ (T ∪ B' i))
  let mi : ℝ := ∑ T : Finset V, productWeight p' T * X₁ (T ∪ B' i)
  have hψ_le_A : ψ ≤ A := Finset.sum_le_sum fun T _ ↦ by
    have hX₁_nn : 0 ≤ X₁ T := Finset.sum_nonneg fun j _ ↦ subsetIndicator_nonneg (B' j) (T : Set V)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hX_split T])) (productWeight_nonneg hp0 hp1 T)
  have hBfac_nn : 0 ≤ Bfac := Finset.sum_nonneg fun T _ ↦
    mul_nonneg (productWeight_nonneg hp0 hp1 T) (Real.exp_pos _).le
  have hlin_le_Bfac : 1 - t * mi ≤ Bfac := by
    have h1 : 1 - t * mi = ∑ T : Finset V, productWeight p' T * (1 - t * X₁ (T ∪ B' i)) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_productWeight]
      congr 1
      simp only [mi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]
    refine Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left ?_ (productWeight_nonneg hp0 hp1 T)
    linarith [Real.add_one_le_exp (-t * X₁ (T ∪ B' i))]
  have hprod_le : ψ * (1 - t * mi) ≤ A * Bfac := by
    by_cases hpos : 0 ≤ 1 - t * mi
    · exact mul_le_mul hψ_le_A hlin_le_Bfac hpos (hψ_nn.trans hψ_le_A)
    · exact (mul_nonpos_of_nonneg_of_nonpos hψ_nn (le_of_not_ge hpos)).trans
        (mul_nonneg (hψ_nn.trans hψ_le_A) hBfac_nn)
  have hfkg : A * Bfac ≤ ∑ T : Finset V, productWeight p' T * Real.exp (-t * X (T ∪ B' i)) := by
    have hfac : (∑ T : Finset V, productWeight p' T * Real.exp (-t * X (T ∪ B' i))) =
        ∑ T : Finset V, productWeight p' T *
          (Real.exp (-t * X₀ T) * Real.exp (-t * X₁ (T ∪ B' i))) :=
      Finset.sum_congr rfl fun T _ ↦ by
        rw [hX_split (T ∪ B' i), hX₀_union T, mul_add, Real.exp_add]
    rw [hfac]
    exact fkg_productWeight_antitone hp0 hp1 hanti₀ hanti₁
  exact hprod_le.trans hfkg

private lemma janson_laplace_productWeight_le {V α : Type*} [Fintype V] [DecidableEq V]
    {p' : V → ℝ} (hp0 : ∀ v, 0 ≤ p' v) (hp1 : ∀ v, p' v ≤ 1)
    (s : Finset α) (B' : α → Finset V) {t : ℝ} (ht : 0 ≤ t) :
    let X : Finset V → ℝ := fun T ↦ jansonCount s B' (T : Set V)
    let μ : ℝ := ∑ i ∈ s, ∏ v ∈ B' i, p' v
    let Δbar : ℝ := ∑ i ∈ s, ∑ j ∈ s,
      if ¬ Disjoint (B' i) (B' j) then ∏ v ∈ B' i ∪ B' j, p' v else 0
    (∑ T : Finset V, productWeight p' T * Real.exp (-t * X T)) ≤
      Real.exp (-t * μ + t ^ 2 * Δbar / 2) := by
  classical
  intro X μ Δbar
  let ψ : ℝ → ℝ := fun x ↦ ∑ T : Finset V, productWeight p' T * Real.exp (-x * X T)
  let h : ℝ → ℝ := fun x ↦ μ * x - Δbar * x ^ 2 / 2
  let g : ℝ → ℝ := fun x ↦ ψ x * Real.exp (h x)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ
      (- ∑ T : Finset V, productWeight p' T * (X T * Real.exp (-x * X T))) x := fun x ↦ by
    convert (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset V))) fun T _ ↦
      ((by simpa using (hasDerivAt_id x).neg.mul_const (X T) :
        HasDerivAt (fun y : ℝ ↦ -y * X T) (-X T) x).exp.const_mul (productWeight p' T))) using 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (μ - x * Δbar) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ μ * y) μ x := by
      simpa using (hasDerivAt_id x).const_mul μ
    have h2 : HasDerivAt (fun y : ℝ ↦ Δbar * y ^ 2 / 2) (x * Δbar) x := by
      convert (((hasDerivAt_pow 2 x).const_mul Δbar).div_const 2) using 1
      ring
    exact h1.sub h2
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (((μ - x * Δbar) * ψ x -
          ∑ T : Finset V, productWeight p' T * (X T * Real.exp (-x * X T))) *
        Real.exp (h x)) x := fun x ↦ by
    convert (hψ_deriv x).mul ((hh_deriv x).exp) using 1
    ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hg_deriv x).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    linarith [janson_laplace_deriv_bound_productWeight hp0 hp1 s B' hx.le]
  have hg0 : g 0 = 1 := by simp [g, ψ, h, sum_productWeight]
  have hgt : g t ≤ 1 := (hg_anti Set.self_mem_Ici ht ht).trans_eq hg0
  have hmul := mul_le_mul_of_nonneg_right hgt (Real.exp_pos (-t * μ + t ^ 2 * Δbar / 2)).le
  have hcancel : Real.exp (h t) * Real.exp (-t * μ + t ^ 2 * Δbar / 2) = 1 := by
    rw [← Real.exp_add]
    have h0 : h t + (-t * μ + t ^ 2 * Δbar / 2) = 0 := by simp only [h]; ring
    rw [h0, Real.exp_zero]
  dsimp only [g] at hmul
  rw [mul_assoc, hcancel, mul_one, one_mul] at hmul
  exact hmul

/-- **Janson–Riordan–Warnke Laplace transform bound (uncentered)**: for any index type $\iota$,
region $u \subseteq \iota$, $p \in [0, 1]$, finite indexed family $(B_i)_{i \in s}$ of finite
subsets of $\iota$, and all $t \ge 0$,
$\mathbb{E}_{u, p}[\exp(-t X)] \le \exp(-t \mu + t^2 \overline{\Delta} / 2)$. -/
theorem integral_exp_neg_mul_jansonCount_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    ∫ S, Real.exp (-t * jansonCount s B S) ∂setBer(u, p) ≤
      Real.exp (-t * jansonMean u p s B + t ^ 2 * jansonDeltaBar u p s B / 2) := by
  classical
  let V := {x : ι // x ∈ s.biUnion B}
  let _ : Fintype V := Finset.fintypeCoeSort (s.biUnion B)
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  let uV : Set V := Subtype.val ⁻¹' u
  have hmap :=
    map_preimage_setBernoulli_of_injective (Subtype.val_injective (p := (· ∈ s.biUnion B))) u p
  have hsub_iff : ∀ i ∈ s, ∀ S : Set ι,
      (B' i : Set V) ⊆ Subtype.val ⁻¹' S ↔ (B i : Set ι) ⊆ S := fun i hi S ↦ by
    simp only [B', Finset.coe_preimage, Set.subset_def, Set.mem_preimage]
    exact ⟨fun h x hx ↦ h ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩ hx,
      fun h v hv ↦ h v.val hv⟩
  have hdisj_iff : ∀ i ∈ s, ∀ j ∈ s, Disjoint (B' i) (B' j) ↔ Disjoint (B i) (B j) :=
    fun i hi _ _ ↦ by
      simp only [B', Finset.disjoint_left, Finset.mem_preimage]
      exact ⟨fun h x hxi hxj ↦ h (a := ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩⟩) hxi hxj,
        fun h _ hxi hxj ↦ h hxi hxj⟩
  have hcount_pre : ∀ S : Set ι,
      jansonCount s B' (Subtype.val ⁻¹' S) = jansonCount s B S := fun S ↦ by
    simp only [jansonCount_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hBi : (B i : Set ι) ⊆ S
    · rw [subsetIndicator_of_subset ((hsub_iff i hi S).mpr hBi), subsetIndicator_of_subset hBi]
    · rw [subsetIndicator_of_not_subset (mt (hsub_iff i hi S).mp hBi),
        subsetIndicator_of_not_subset hBi]
  have hint_eq : ∫ S, Real.exp (-t * jansonCount s B S) ∂setBer(u, p) =
      ∫ T, Real.exp (-t * jansonCount s B' T) ∂setBer(uV, p) := by
    have hfm : Measurable (fun T : Set V ↦ Real.exp (-t * jansonCount s B' T)) :=
      ((measurable_jansonCount s B').const_mul (-t)).exp
    rw [show setBer(uV, p) = setBer(u, p).map (Set.preimage Subtype.val) from hmap.symm,
      integral_map (measurable_preimage_set Subtype.val).aemeasurable hfm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun S ↦ by dsimp only; rw [hcount_pre S])
  have hreal_pre : ∀ E : Set (Set V), MeasurableSet E →
      (setBer(uV, p)).real E =
        (setBer(u, p)).real (Set.preimage Subtype.val ⁻¹' E) := fun E hmE ↦ by
    rw [show setBer(uV, p) = setBer(u, p).map (Set.preimage Subtype.val) from hmap.symm,
      measureReal_def, Measure.map_apply (measurable_preimage_set Subtype.val) hmE,
      ← measureReal_def]
  have hμ_eq : jansonMean u p s B = jansonMean uV p s B' := by
    simp only [jansonMean_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hreal_pre _ (measurableSet_subset_finset (B' i))]
    congr 1; ext S; exact (hsub_iff i hi S).symm
  have hΔ_eq : jansonDeltaBar u p s B = jansonDeltaBar uV p s B' := by
    rw [jansonDeltaBar_def, jansonDeltaBar_def]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hdj : Disjoint (B i) (B j)
    · simp [hdj, (hdisj_iff i hi j hj).mpr hdj]
    · have hdj' : ¬ Disjoint (B' i) (B' j) := mt (hdisj_iff i hi j hj).mp hdj
      rw [ite_eq_left hdj, ite_eq_left hdj', ← Finset.coe_union (B' i) (B' j),
        hreal_pre _ (measurableSet_subset_finset (B' i ∪ B' j))]
      congr 1; ext S
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.coe_union, Set.union_subset_iff]
      exact and_congr (hsub_iff i hi S).symm (hsub_iff j hj S).symm
  let p' : V → ℝ := fun v ↦ if v ∈ uV then (p : ℝ) else 0
  have hp0 : ∀ v : V, 0 ≤ p' v := fun v ↦ by
    dsimp only [p']; split_ifs <;> [exact p.property.1; exact le_rfl]
  have hp1 : ∀ v : V, p' v ≤ 1 := fun v ↦ by
    dsimp only [p']; split_ifs <;> [exact p.property.2; norm_num]
  have hμ_prod : jansonMean uV p s B' = ∑ i ∈ s, ∏ v ∈ B' i, p' v := by
    rw [jansonMean_def]
    exact Finset.sum_congr rfl fun i _ ↦ setBernoulli_real_subset_eq_prod uV p (B' i)
  have hΔ_prod : jansonDeltaBar uV p s B' =
      ∑ i ∈ s, ∑ j ∈ s, if ¬ Disjoint (B' i) (B' j) then ∏ v ∈ B' i ∪ B' j, p' v else 0 := by
    rw [jansonDeltaBar_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rfl
    · rw [← Finset.coe_union (B' i) (B' j)]
      exact setBernoulli_real_subset_eq_prod uV p (B' i ∪ B' j)
  rw [hint_eq, hμ_eq, hΔ_eq, integral_setBernoulli_fintype_eq_sum, hμ_prod, hΔ_prod]
  exact janson_laplace_productWeight_le hp0 hp1 s B' ht

/-- **Janson–Riordan–Warnke Laplace transform bound (centered)**: for any index type $\iota$,
region $u \subseteq \iota$, $p \in [0, 1]$, finite indexed family $(B_i)_{i \in s}$ of finite
subsets of $\iota$, and all $t \ge 0$,
$\mathbb{E}_{u, p}[\exp(-t (X - \mu))] \le \exp(t^2 \overline{\Delta} / 2)$. -/
theorem integral_exp_neg_mul_jansonCount_sub_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    ∫ S, Real.exp (-t * (jansonCount s B S - jansonMean u p s B)) ∂setBer(u, p) ≤
      Real.exp (t ^ 2 * jansonDeltaBar u p s B / 2) := by
  have heq : (fun S : Set ι ↦ Real.exp (-t * (jansonCount s B S - jansonMean u p s B))) =
      fun S ↦ Real.exp (t * jansonMean u p s B) * Real.exp (-t * jansonCount s B S) := by
    ext S; rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul]
  calc Real.exp (t * jansonMean u p s B) * ∫ S, Real.exp (-t * jansonCount s B S) ∂setBer(u, p)
      ≤ Real.exp (t * jansonMean u p s B) *
          Real.exp (-t * jansonMean u p s B + t ^ 2 * jansonDeltaBar u p s B / 2) :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_mul_jansonCount_le u p s B ht)
          (Real.exp_pos _).le
    _ = Real.exp (t ^ 2 * jansonDeltaBar u p s B / 2) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **Janson–Riordan–Warnke lower-tail deviation inequality (additive form)** over an arbitrary
index type $\iota$: whenever $\overline{\Delta} > 0$ and $a \ge 0$,
$\mathbb{P}_{u, p}(X \le \mu - a) \le \exp(-a^2 / (2 \overline{\Delta}))$. -/
theorem janson_lower_tail_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι)
    (hΔ : 0 < jansonDeltaBar u p s B) {a : ℝ} (ha : 0 ≤ a) :
    (setBer(u, p)).real {S : Set ι | jansonCount s B S ≤ jansonMean u p s B - a} ≤
      Real.exp (-a ^ 2 / (2 * jansonDeltaBar u p s B)) := by
  set μ := jansonMean u p s B
  set Δbar := jansonDeltaBar u p s B
  set t := a / Δbar
  have ht : 0 ≤ t := div_nonneg ha hΔ.le
  let E : Set (Set ι) := {S : Set ι | jansonCount s B S ≤ μ - a}
  let f : Set ι → ℝ := fun S ↦ Real.exp (-t * (jansonCount s B S - μ))
  have hmE : MeasurableSet E := measurableSet_le (measurable_jansonCount s B) measurable_const
  have hfm : Measurable f :=
    (((measurable_jansonCount s B).sub measurable_const).const_mul (-t)).exp
  have hf_int : Integrable f setBer(u, p) :=
    Integrable.of_bound hfm.aestronglyMeasurable (Real.exp (t * μ)) <|
      Filter.Eventually.of_forall fun S ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [jansonCount_nonneg s B S])
  have hmarkov : Real.exp (t * a) * (setBer(u, p)).real E ≤ ∫ S, f S ∂setBer(u, p) := by
    have h1 : Real.exp (t * a) * (setBer(u, p)).real E ≤ ∫ S in E, f S ∂setBer(u, p) := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hf_int.integrableOn hmE fun S hS ↦ ?_
      exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred_eq.mp hS])
    exact h1.trans <| setIntegral_le_integral hf_int
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hbound : Real.exp (t * a) * (setBer(u, p)).real E ≤ Real.exp (t ^ 2 * Δbar / 2) :=
    hmarkov.trans (integral_exp_neg_mul_jansonCount_sub_le u p s B ht)
  have hdiv := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-(t * a))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hdiv
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp only [t]
  field_simp [hΔ.ne']
  ring

/-- **Janson–Riordan–Warnke lower-tail deviation inequality (multiplicative form)** over an
arbitrary index type $\iota$: whenever $\overline{\Delta} > 0$ and $\gamma \ge 0$,
$\mathbb{P}_{u, p}(X \le (1 - \gamma)\mu) \le \exp(-(\gamma \mu)^2 / (2 \overline{\Delta}))$. -/
theorem janson_lower_tail_one_sub_mul_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι)
    (hΔ : 0 < jansonDeltaBar u p s B) {γ : ℝ} (hγ : 0 ≤ γ) :
    (setBer(u, p)).real {S : Set ι | jansonCount s B S ≤ (1 - γ) * jansonMean u p s B} ≤
      Real.exp (-(γ * jansonMean u p s B) ^ 2 / (2 * jansonDeltaBar u p s B)) := by
  have hset : {S : Set ι | jansonCount s B S ≤ (1 - γ) * jansonMean u p s B} =
      {S : Set ι | jansonCount s B S ≤ jansonMean u p s B - γ * jansonMean u p s B} := by
    ext S; simp only [Set.mem_ofPred_eq]; ring_nf
  rw [hset]
  exact janson_lower_tail_le u p s B hΔ (mul_nonneg hγ (jansonMean_nonneg u p s B))

/-- **Janson–Riordan–Warnke lower-tail inequality for `subsetCount`**: specialization of
`janson_lower_tail_le` to an unindexed finite subset family $\mathcal{F}$ over an arbitrary index
type $\iota$. -/
theorem subsetCount_lower_tail_le {ι : Type*} (u : Set ι) (p : unitInterval)
    (ℱ : Finset (Finset ι)) (hΔ : 0 < jansonDeltaBar u p ℱ id) {a : ℝ} (ha : 0 ≤ a) :
    (setBer(u, p)).real {S : Set ι | subsetCount ℱ S ≤ jansonMean u p ℱ id - a} ≤
      Real.exp (-a ^ 2 / (2 * jansonDeltaBar u p ℱ id)) := by
  have hset : {S : Set ι | subsetCount ℱ S ≤ jansonMean u p ℱ id - a} =
      {S : Set ι | jansonCount ℱ id S ≤ jansonMean u p ℱ id - a} := by
    ext S; simp only [Set.mem_ofPred_eq, jansonCount_id_eq_subsetCount]
  rw [hset]
  exact janson_lower_tail_le u p ℱ id hΔ ha

end RiordanWarnkeLowerTail

/-! ### 3. Non-vacuity witness -/

section NonVacuityWitness

/-- Concrete `[Nontrivial]` witness for `janson_lower_tail_le` on `Fin 3` at $p = 1/2$: for
$B_0 = \{0, 1\}$, $B_1 = \{1, 2\}$, and deviation $a = 1/2$, one has $\mu = 1/2$,
$\overline{\Delta} = 3/4 > 0$, lower-tail probability
$\mathbb{P}(X \le \mu - a) = \mathbb{P}(X = 0) = 5/8$, and
$\exp(-a^2 / (2 \overline{\Delta})) = e^{-1/6} < 1$. -/
theorem exists_nontrivial_janson_lower_tail_witness :
    ∃ (p : unitInterval) (B : Fin 2 → Finset (Fin 3)) (a : ℝ),
      0 < a ∧
      jansonMean (Set.univ : Set (Fin 3)) p Finset.univ B = 1 / 2 ∧
      jansonDeltaBar (Set.univ : Set (Fin 3)) p Finset.univ B = 3 / 4 ∧
      (setBer((Set.univ : Set (Fin 3)), p)).real
          {S : Set (Fin 3) | jansonCount Finset.univ B S ≤
            jansonMean (Set.univ : Set (Fin 3)) p Finset.univ B - a} = 5 / 8 ∧
      Real.exp (-a ^ 2 / (2 * jansonDeltaBar (Set.univ : Set (Fin 3)) p Finset.univ B)) < 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let B : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
  have hB0_card : #(B 0) = 2 := by decide
  have hB1_card : #(B 1) = 2 := by decide
  have hB01_card : #(B 0 ∪ B 1) = 3 := by decide
  have hB10_card : #(B 1 ∪ B 0) = 3 := by decide
  have hnd00 : ¬ Disjoint (B 0) (B 0) := by decide
  have hnd01 : ¬ Disjoint (B 0) (B 1) := by decide
  have hnd10 : ¬ Disjoint (B 1) (B 0) := by decide
  have hnd11 : ¬ Disjoint (B 1) (B 1) := by decide
  have hμ : jansonMean (Set.univ : Set (Fin 3)) half Finset.univ B = 1 / 2 := by
    rw [jansonMean_eq_sum_pow half (fun _ _ ↦ Set.subset_univ _), Fin.sum_univ_two,
      hB0_card, hB1_card]
    norm_num [half]
  have hΔbar : jansonDeltaBar (Set.univ : Set (Fin 3)) half Finset.univ B = 3 / 4 := by
    rw [jansonDeltaBar_eq_sum_pow half (fun _ _ ↦ Set.subset_univ _)]
    classical
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [ite_eq_left hnd00, ite_eq_left hnd01, ite_eq_left hnd10, ite_eq_left hnd11,
      Finset.union_self, Finset.union_self,
      hB0_card, hB01_card, hB10_card, hB1_card]
    norm_num [half]
  refine ⟨half, B, 1 / 2, by norm_num, hμ, hΔbar, ?_, ?_⟩
  · let E0 : Set (Set (Fin 3)) := {S | (B 0 : Set (Fin 3)) ⊆ S}
    let E1 : Set (Set (Fin 3)) := {S | (B 1 : Set (Fin 3)) ⊆ S}
    have hset : {S : Set (Fin 3) | jansonCount Finset.univ B S ≤
          jansonMean (Set.univ : Set (Fin 3)) half Finset.univ B - 1 / 2} = (E0 ∪ E1)ᶜ := by
      rw [hμ]
      ext S
      simp only [Set.mem_ofPred_eq, sub_self, jansonCount_def, Fin.sum_univ_two,
        Set.mem_compl_iff, Set.mem_union, E0, E1, not_or]
      by_cases h0 : (B 0 : Set (Fin 3)) ⊆ S <;> by_cases h1 : (B 1 : Set (Fin 3)) ⊆ S <;>
        simp [h0, h1]
    have hE01 : E0 ∩ E1 = {S | ((B 0 ∪ B 1 : Finset (Fin 3)) : Set (Fin 3)) ⊆ S} := by
      ext S; simp [E0, E1, Finset.coe_union]
    have hinc := measureReal_union_add_inter (μ := setBer((Set.univ : Set (Fin 3)), half))
      (s := E0) (measurableSet_subset_finset (B 1))
    have hp0 : (setBer((Set.univ : Set (Fin 3)), half)).real E0 = 1 / 4 := by
      rw [setBernoulli_real_subset_finset half (Set.subset_univ _), hB0_card]; norm_num [half]
    have hp1 : (setBer((Set.univ : Set (Fin 3)), half)).real E1 = 1 / 4 := by
      rw [setBernoulli_real_subset_finset half (Set.subset_univ _), hB1_card]; norm_num [half]
    have hp01 : (setBer((Set.univ : Set (Fin 3)), half)).real (E0 ∩ E1) = 1 / 8 := by
      rw [hE01, setBernoulli_real_subset_finset half (Set.subset_univ _), hB01_card]
      norm_num [half]
    rw [hset, probReal_compl_eq_one_sub
      ((measurableSet_subset_finset (B 0)).union (measurableSet_subset_finset (B 1)))]
    linarith
  · rw [hΔbar, Real.exp_lt_one_iff]; norm_num

end NonVacuityWitness

end ProbabilityTheory
