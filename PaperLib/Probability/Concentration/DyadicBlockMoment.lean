module

public import PaperLib.Probability.Concentration.MomentMcDiarmid

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Dyadic Block Conditional Expectations and $L^q$ Step Bounds

This module develops the block conditional expectation operator and the dyadic block telescoping
machinery underlying the Bousquet--Klochkov--Zhivotovskiy $L^q$-moment inequality on finite
product probability spaces of size $2^k$.

## Main declarations

* `ProbabilityTheory.condBlockExpect`: conditional expectation integrating out coordinates in a
  subset `S : Finset (Fin N)` of a product probability space (`condBlockExpect_def`,
  `condBlockExpect_apply`, `condBlockExpect_empty`, `measurable_condBlockExpect`,
  `abs_condBlockExpect_le`, `condBlockExpect_univ_erase_eq_integral_update`).
* `ProbabilityTheory.dyadicBlock`, `ProbabilityTheory.dyadicBlockIdx`: dyadic blocks of size $2^l$
  in `Fin (2 ^ k)` and block-index map (`mem_dyadicBlock`, `dyadicBlock_split`,
  `dyadicBlock_disjoint`, `dyadicBlockIdx_def`, `dyadicBlockIdx_lt`, `mem_dyadicBlock_self`,
  `dyadicBlockIdx_eq_of_mem`).
* `ProbabilityTheory.dyadicLevelFun`: level-$l$ conditional block expectation `G_i^{(l)}`
  integrating out all coordinates in `dyadicBlock k l (dyadicBlockIdx l i) \ {i}`
  (`dyadicLevelFun_def`, `dyadicLevelFun_zero`, `dyadicLevelFun_top`).
* `ProbabilityTheory.moment_dyadic_step_item_le`: single-coordinate $L^q$-moment bound
  `‖G_i^{(l-1)} - G_i^{(l)}‖_{L^q} ≤ 2 ^ (1 / q) * √(2 * bblmKappa * q * 2 ^ (l - 1)) * β`
  for `i` in the left half-block `dyadicBlock k (l - 1) (2 * r)`.
* `ProbabilityTheory.moment_dyadic_half_sum_le`: collective half-block $L^q$-moment bound for sums
  over `S ⊆ dyadicBlock k (l - 1) (2 * r)`.
* `ProbabilityTheory.exists_nontrivial_dyadicBlock_step_witness`: `[Nontrivial]` two-coordinate
  product Rademacher witness with coupled bilinear interaction showing strictly positive unit $L^q$
  dyadic increment for all `q ≥ 2`.

## References

* Nikita Puchkin, Nikita Zhivotovskiy, *Exploring Local Norms in Exp-concave Statistical
  Learning*, arXiv:2302.10726 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Elementary Moment and Block-Expectation Helpers -/

private lemma rpow_add_rpow_le_two_mul {a b R q : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hq0 : 0 < q)
    (ha : a ≤ R) (hb : b ≤ R) :
    (a ^ q + b ^ q) ^ (1 / q) ≤ (2 : ℝ) ^ (1 / q) * R := by
  have hR0 : 0 ≤ R := ha0.trans ha
  have hsum : a ^ q + b ^ q ≤ 2 * R ^ q := by
    linarith [Real.rpow_le_rpow ha0 ha hq0.le, Real.rpow_le_rpow hb0 hb hq0.le]
  calc (a ^ q + b ^ q) ^ (1 / q)
      ≤ (2 * R ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (by positivity) hsum (one_div_nonneg.mpr hq0.le)
    _ = (2 : ℝ) ^ (1 / q) * (R ^ q) ^ (1 / q) :=
        Real.mul_rpow zero_le_two (Real.rpow_nonneg hR0 q)
    _ = (2 : ℝ) ^ (1 / q) * R := by
        rw [← Real.rpow_mul hR0, mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- Block conditional expectation of `h` on a finite product probability space `Measure.pi μ`
obtained by integrating out the coordinates in `S : Finset (Fin N)` while holding the
complement `Sᶜ` fixed at `z`. -/
noncomputable def condBlockExpect {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (S : Finset (Fin N)) (h : (∀ i, α i) → ℝ) (z : ∀ i, α i) : ℝ :=
  ∫ y : ∀ i : S, α i,
    h (fun i : Fin N ↦ if hi : i ∈ S then y ⟨i, hi⟩ else z i)
    ∂(Measure.pi fun i : S ↦ μ i)

/-- Function-level defining equation for `condBlockExpect`. -/
theorem condBlockExpect_def {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (S : Finset (Fin N)) (h : (∀ i, α i) → ℝ) :
    condBlockExpect μ S h = fun z ↦
      ∫ y : ∀ i : S, α i,
        h (fun i : Fin N ↦ if hi : i ∈ S then y ⟨i, hi⟩ else z i)
        ∂(Measure.pi fun i : S ↦ μ i) := by rfl

/-- Pointwise defining equation for `condBlockExpect`. -/
theorem condBlockExpect_apply {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (S : Finset (Fin N)) (h : (∀ i, α i) → ℝ) (z : ∀ i, α i) :
    condBlockExpect μ S h z =
      ∫ y : ∀ i : S, α i,
        h (fun i : Fin N ↦ if hi : i ∈ S then y ⟨i, hi⟩ else z i)
        ∂(Measure.pi fun i : S ↦ μ i) := by rfl

/-- Integrating out the empty coordinate block leaves `h` unchanged. -/
@[simp] theorem condBlockExpect_empty {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (h : (∀ i, α i) → ℝ) (z : ∀ i, α i) :
    condBlockExpect μ ∅ h z = h z := by
  simp [condBlockExpect]

/-- Measurability of the block conditional expectation `condBlockExpect μ S h` when `h` is
measurable. -/
theorem measurable_condBlockExpect {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset (Fin N))
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) :
    Measurable (condBlockExpect μ S h) := by
  let φ : (∀ i, α i) → (∀ i : S, α i) → (∀ i, α i) := fun z y i ↦
    if hi : i ∈ S then y ⟨i, hi⟩ else z i
  have hφ : Measurable (Function.uncurry φ) := Measurable.of_eval fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [Function.uncurry, φ, hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, hi⟩ : S)).comp measurable_snd
    · simp only [Function.uncurry, φ, hi, ↓reduceDIte]
      exact (measurable_pi_apply i).comp measurable_fst
  have hsm : StronglyMeasurable (Function.uncurry fun z y ↦ h (φ z y)) :=
    (hh.comp hφ).stronglyMeasurable
  exact hsm.integral_prod_right.measurable

/-- Pointwise bound `|condBlockExpect μ S h z| ≤ M` inherited from a uniform bound `|h z| ≤ M`. -/
theorem abs_condBlockExpect_le {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset (Fin N))
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {M : ℝ} (hbdd : ∀ z, |h z| ≤ M)
    (z : ∀ i, α i) :
    |condBlockExpect μ S h z| ≤ M := by
  let ψ : (∀ i : S, α i) → (∀ i, α i) := fun y i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else z i
  have hψ : Measurable ψ := Measurable.of_eval fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [ψ, hi, ↓reduceDIte]; exact measurable_pi_apply (⟨i, hi⟩ : S)
    · simp only [ψ, hi, ↓reduceDIte]; exact measurable_const
  have hint : Integrable (fun y ↦ h (ψ y)) (Measure.pi fun i : S ↦ μ i) :=
    Integrable.of_bound (hh.comp hψ).aestronglyMeasurable M (ae_of_all _ fun y ↦ hbdd (ψ y))
  calc |condBlockExpect μ S h z|
      ≤ ∫ y, |h (ψ y)| ∂(Measure.pi fun i : S ↦ μ i) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ∀ i : S, α i, M ∂(Measure.pi fun i : S ↦ μ i) :=
        integral_mono hint.abs (integrable_const M) fun y ↦ hbdd (ψ y)
    _ = M := by rw [integral_const, probReal_univ, one_smul]

private lemma condBlockExpect_update_of_mem {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (S : Finset (Fin N)) (h : (∀ i, α i) → ℝ) (z : ∀ i, α i) {j : Fin N} (hj : j ∈ S)
    (w : α j) :
    condBlockExpect μ S h (Function.update z j w) = condBlockExpect μ S h z := by
  simp only [condBlockExpect]
  congr 1 with y; congr 1 with i
  by_cases hi : i ∈ S
  · simp [hi]
  · have hij : i ≠ j := fun h' ↦ hi (h' ▸ hj)
    simp [hi, hij]

private lemma condBlockExpect_diff_le {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset (Fin N))
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {M : ℝ} (hbdd : ∀ z, |h z| ≤ M)
    {j : Fin N} {β : ℝ} (hβ : 0 ≤ β)
    (hdiff : ∀ (z : ∀ i, α i) (w : α j), |h (Function.update z j w) - h z| ≤ β)
    (z : ∀ i, α i) (w : α j) :
    |condBlockExpect μ S h (Function.update z j w) - condBlockExpect μ S h z| ≤ β := by
  by_cases hj : j ∈ S
  · rw [condBlockExpect_update_of_mem μ S h z hj w, sub_self, abs_zero]; exact hβ
  · let ψ : (∀ i : S, α i) → (∀ i, α i) := fun y i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else z i
    have hψ : Measurable ψ := Measurable.of_eval fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [ψ, hi, ↓reduceDIte]; exact measurable_pi_apply (⟨i, hi⟩ : S)
      · simp only [ψ, hi, ↓reduceDIte]; exact measurable_const
    have hupd_eq : ∀ y : ∀ i : S, α i,
        (fun i : Fin N ↦ if hi : i ∈ S then y ⟨i, hi⟩ else Function.update z j w i) =
          Function.update (ψ y) j w := by
      intro y; ext i
      by_cases hi : i ∈ S
      · have hij : i ≠ j := fun h' ↦ hj (h' ▸ hi)
        simp [ψ, hi, hij]
      · by_cases hij : i = j
        · subst hij; simp [ψ, hi]
        · simp [ψ, hi, hij]
    have hint1 : Integrable (fun y ↦ h (Function.update (ψ y) j w))
        (Measure.pi fun i : S ↦ μ i) :=
      Integrable.of_bound (hh.comp (measurable_update' (a := j) |>.comp
        (hψ.prodMk measurable_const))).aestronglyMeasurable M (ae_of_all _ fun y ↦ hbdd _)
    have hint2 : Integrable (fun y ↦ h (ψ y)) (Measure.pi fun i : S ↦ μ i) :=
      Integrable.of_bound (hh.comp hψ).aestronglyMeasurable M (ae_of_all _ fun y ↦ hbdd _)
    have hrew : condBlockExpect μ S h (Function.update z j w) - condBlockExpect μ S h z =
        ∫ y, (h (Function.update (ψ y) j w) - h (ψ y)) ∂(Measure.pi fun i : S ↦ μ i) := by
      simp only [condBlockExpect, hupd_eq]
      exact (integral_sub hint1 hint2).symm
    rw [hrew]
    calc |∫ y, (h (Function.update (ψ y) j w) - h (ψ y)) ∂(Measure.pi fun i : S ↦ μ i)|
        ≤ ∫ y, |h (Function.update (ψ y) j w) - h (ψ y)| ∂(Measure.pi fun i : S ↦ μ i) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : ∀ i : S, α i, β ∂(Measure.pi fun i : S ↦ μ i) :=
          integral_mono (hint1.sub hint2).abs (integrable_const β) fun y ↦ hdiff (ψ y) w
      _ = β := by rw [integral_const, probReal_univ, one_smul]

private lemma condBlockExpect_union_disjoint {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {S T : Finset (Fin N)} (hdisj : Disjoint S T)
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {M : ℝ} (hbdd : ∀ z, |h z| ≤ M)
    (z : ∀ i, α i) :
    condBlockExpect μ (S ∪ T) h z = condBlockExpect μ T (condBlockExpect μ S h) z := by
  let e : (∀ i : S, α i) × (∀ i : T, α i) ≃ᵐ (∀ i : (S ∪ T : Finset (Fin N)), α i) :=
    MeasurableEquiv.piFinsetUnion α hdisj
  have hmp : MeasurePreserving e
      ((Measure.pi fun i : S ↦ μ i).prod (Measure.pi fun i : T ↦ μ i))
      (Measure.pi fun i : (S ∪ T : Finset (Fin N)) ↦ μ i) :=
    measurePreserving_piFinsetUnion hdisj μ
  let F : (∀ i : S, α i) × (∀ i : T, α i) → ℝ := fun p ↦
    h (fun i : Fin N ↦
      if hiS : i ∈ S then p.1 ⟨i, hiS⟩
      else if hiT : i ∈ T then p.2 ⟨i, hiT⟩
      else z i)
  have hF_meas : Measurable F := by
    refine hh.comp (Measurable.of_eval fun i ↦ ?_)
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, hiS⟩ : S)).comp measurable_fst
    · by_cases hiT : i ∈ T
      · simp only [hiS, hiT, ↓reduceDIte]
        exact (measurable_pi_apply (⟨i, hiT⟩ : T)).comp measurable_snd
      · simp only [hiS, hiT, ↓reduceDIte]; exact measurable_const
  have hF_int : Integrable F ((Measure.pi fun i : S ↦ μ i).prod (Measure.pi fun i : T ↦ μ i)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M (ae_of_all _ fun p ↦ hbdd _)
  have hcomp : ∀ p : (∀ i : S, α i) × (∀ i : T, α i),
      h (fun i : Fin N ↦ if hi : i ∈ S ∪ T then e p ⟨i, hi⟩ else z i) = F p := by
    intro p; dsimp only [F]; congr 1 with i
    by_cases hiS : i ∈ S
    · have hiST : i ∈ S ∪ T := Finset.mem_union_left T hiS
      have he : e p ⟨i, hiST⟩ = p.1 ⟨i, hiS⟩ :=
        Equiv.piFinsetUnion_left α hdisj hiS hiST
      simp only [hiST, ↓reduceDIte, hiS, he]
    · by_cases hiT : i ∈ T
      · have hiST : i ∈ S ∪ T := Finset.mem_union_right S hiT
        have he : e p ⟨i, hiST⟩ = p.2 ⟨i, hiT⟩ :=
          Equiv.piFinsetUnion_right α hdisj hiT hiST
        simp only [hiST, ↓reduceDIte, hiS, hiT, he]
      · have hiST : i ∉ S ∪ T := Finset.notMem_union.mpr ⟨hiS, hiT⟩
        simp [hiS, hiT, hiST]
  simp only [condBlockExpect]
  rw [← hmp.integral_comp' (fun y ↦
    h (fun i : Fin N ↦ if hi : i ∈ S ∪ T then y ⟨i, hi⟩ else z i))]
  simp_rw [hcomp]
  rw [integral_prod_symm F hF_int]

/-- Leave-one-out block conditional expectation `condBlockExpect μ (Finset.univ.erase i) h z`
equals the expectation over all independent coordinates with coordinate `i` pinned to `z i`. -/
theorem condBlockExpect_univ_erase_eq_integral_update {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {h : (∀ i, α i) → ℝ} (hh : Measurable h)
    {M : ℝ} (hbdd : ∀ z, |h z| ≤ M) (i : Fin N) (z : ∀ j, α j) :
    condBlockExpect μ (Finset.univ.erase i) h z =
      ∫ z', h (Function.update z' i (z i)) ∂(Measure.pi μ) := by
  let S : Finset (Fin N) := Finset.univ.erase i
  have hdisj : Disjoint ({i} : Finset (Fin N)) S :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)
  have hunion : ({i} : Finset (Fin N)) ∪ S = Finset.univ := by
    rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ i)]
  let e1 : (∀ j : ({i} : Finset (Fin N)), α j) ≃ᵐ α i :=
    MeasurableEquiv.piUnique (fun j : ({i} : Finset (Fin N)) ↦ α j)
  let eU : (∀ j : ({i} : Finset (Fin N)), α j) × (∀ j : S, α j) ≃ᵐ
      (∀ j : (({i} : Finset (Fin N)) ∪ S : Finset (Fin N)), α j) :=
    MeasurableEquiv.piFinsetUnion α hdisj
  let eAll : (∀ j : (({i} : Finset (Fin N)) ∪ S : Finset (Fin N)), α j) ≃ᵐ (∀ j, α j) :=
    MeasurableEquiv.piCongrLeft α
      (Equiv.subtypeUnivEquiv (fun j : Fin N ↦ by rw [hunion]; exact Finset.mem_univ j))
  let e : α i × (∀ j : S, α j) ≃ᵐ (∀ j, α j) :=
    ((e1.symm.prodCongr (MeasurableEquiv.refl _)).trans eU).trans eAll
  have hmp : MeasurePreserving e ((μ i).prod (Measure.pi fun j : S ↦ μ j)) (Measure.pi μ) := by
    have hmp1 : MeasurePreserving e1.symm (μ i)
        (Measure.pi fun j : ({i} : Finset (Fin N)) ↦ μ j) :=
      (measurePreserving_piUnique (fun j : ({i} : Finset (Fin N)) ↦ μ j)).symm
    have hmpU : MeasurePreserving eU
        ((Measure.pi fun j : ({i} : Finset (Fin N)) ↦ μ j).prod (Measure.pi fun j : S ↦ μ j))
        (Measure.pi fun j : (({i} : Finset (Fin N)) ∪ S : Finset (Fin N)) ↦ μ j) :=
      measurePreserving_piFinsetUnion hdisj μ
    have hmpAll : MeasurePreserving eAll
        (Measure.pi fun j : (({i} : Finset (Fin N)) ∪ S : Finset (Fin N)) ↦ μ j)
        (Measure.pi μ) :=
      measurePreserving_piCongrLeft μ
        (Equiv.subtypeUnivEquiv (fun j : Fin N ↦ by rw [hunion]; exact Finset.mem_univ j))
    exact ((hmp1.prod (MeasurePreserving.id _)).trans hmpU).trans hmpAll
  have he_upd : ∀ (w : α i) (y : ∀ j : S, α j),
      Function.update (e (w, y)) i (z i) =
        fun j : Fin N ↦ if hj : j ∈ S then y ⟨j, hj⟩ else z j := by
    intro w y; ext j
    by_cases hji : j = i
    · subst hji; simp [S]
    · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have he_eq : e (w, y) j = y ⟨j, hjS⟩ := by
        have hjU : j ∈ ({i} ∪ S : Finset (Fin N)) := by rw [hunion]; exact Finset.mem_univ j
        have heAll := MeasurableEquiv.piCongrLeft_apply_apply
          (Equiv.subtypeUnivEquiv (fun m : Fin N ↦ by rw [hunion]; exact Finset.mem_univ m))
          (eU (e1.symm w, y)) ⟨j, hjU⟩
        exact heAll.trans (Equiv.piFinsetUnion_right α hdisj hjS _)
      simp [Function.update_of_ne hji, hjS, he_eq]
  rw [← hmp.integral_comp' (fun z' ↦ h (Function.update z' i (z i)))]
  have hcomp_eq : (fun p : α i × (∀ j : S, α j) ↦ h (Function.update (e p) i (z i))) =
      fun p ↦ h (fun j : Fin N ↦ if hj : j ∈ S then p.2 ⟨j, hj⟩ else z j) := by
    funext ⟨w, y⟩; exact congrArg h (he_upd w y)
  rw [hcomp_eq]
  have hint : Integrable
      (fun p : α i × (∀ j : S, α j) ↦
        h (fun j : Fin N ↦ if hj : j ∈ S then p.2 ⟨j, hj⟩ else z j))
      ((μ i).prod (Measure.pi fun j : S ↦ μ j)) := by
    refine Integrable.of_bound (hh.comp (Measurable.of_eval fun j ↦ ?_)).aestronglyMeasurable
      M (ae_of_all _ fun _ ↦ hbdd _)
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : S)).comp measurable_snd
    · simp only [hj, ↓reduceDIte]; exact measurable_const
  rw [integral_prod _ hint]
  dsimp only
  rw [integral_const, probReal_univ, one_smul]
  rfl

private lemma triangle_eLpNorm_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ i ∈ s, ∀ ω, |f i ω| ≤ M)
    {q : ℝ} (hq : 1 ≤ q) :
    (∫ ω, |∑ i ∈ s, f i ω| ^ q ∂μ) ^ (1 / q) ≤
      ∑ i ∈ s, (∫ ω, |f i ω| ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  have hmem : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) μ := fun i hi ↦
    MemLp.of_bound (hf i hi).aestronglyMeasurable M (ae_of_all _ fun ω ↦ hbdd i hi ω)
  have htri : eLpNorm (∑ i ∈ s, f i) (ENNReal.ofReal q) μ ≤
      ∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal q) μ :=
    eLpNorm_sum_le (s := s) (f := f)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq)
  have hconv : ∀ (g : Ω → ℝ), Measurable g → (∃ B, 0 ≤ B ∧ ∀ ω, |g ω| ≤ B) →
      (eLpNorm g (ENNReal.ofReal q) μ).toReal = (∫ ω, |g ω| ^ q ∂μ) ^ (1 / q) := by
    intro g hg ⟨B, _, hgb⟩
    have hg_mem : MemLp g (ENNReal.ofReal q) μ :=
      MemLp.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun ω ↦ hgb ω)
    rw [hg_mem.eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs, one_div]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _)
  have hsum_meas : Measurable (∑ i ∈ s, f i) := by
    convert Finset.measurable_sum s hf using 1
    ext ω; simp
  have hsum_bdd : ∃ B, 0 ≤ B ∧ ∀ ω, |(∑ i ∈ s, f i) ω| ≤ B := by
    refine ⟨(s.card : ℝ) * M, by positivity, fun ω ↦ ?_⟩
    rw [Finset.sum_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i hi ↦ hbdd i hi ω).trans (by simp)
  have hle_toReal : (eLpNorm (∑ i ∈ s, f i) (ENNReal.ofReal q) μ).toReal ≤
      ∑ i ∈ s, (eLpNorm (f i) (ENNReal.ofReal q) μ).toReal := by
    rw [← ENNReal.toReal_sum (fun i hi ↦ (hmem i hi).eLpNorm_ne_top)]
    exact ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun i hi ↦ (hmem i hi).eLpNorm_ne_top) htri
  rw [hconv _ hsum_meas hsum_bdd] at hle_toReal
  have hrew_sum : (∑ i ∈ s, (eLpNorm (f i) (ENNReal.ofReal q) μ).toReal) =
      ∑ i ∈ s, (∫ ω, |f i ω| ^ q ∂μ) ^ (1 / q) :=
    Finset.sum_congr rfl fun i hi ↦ hconv (f i) (hf i hi) ⟨M, hM, hbdd i hi⟩
  rw [hrew_sum] at hle_toReal
  simpa only [Finset.sum_apply] using hle_toReal

/-! ### 2. Dyadic Blocks and Conditional Expectation Telescope -/

/-- The `r`-th dyadic block at level `l` inside `Fin (2 ^ k)`, consisting of indices `i` with
`r * 2 ^ l ≤ i < (r + 1) * 2 ^ l`. -/
def dyadicBlock (k l r : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun i : Fin (2 ^ k) ↦ r * 2 ^ l ≤ i.val ∧ i.val < (r + 1) * 2 ^ l

/-- Membership characterization for `dyadicBlock`. -/
@[simp] theorem mem_dyadicBlock {k l r : ℕ} {i : Fin (2 ^ k)} :
    i ∈ dyadicBlock k l r ↔ r * 2 ^ l ≤ i.val ∧ i.val < (r + 1) * 2 ^ l := by
  simp [dyadicBlock]

private lemma card_dyadicBlock_le {k l r : ℕ} :
    (dyadicBlock k l r).card ≤ 2 ^ l := by
  have hsub : (dyadicBlock k l r).image Fin.val ⊆ Finset.Ico (r * 2 ^ l) ((r + 1) * 2 ^ l) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_dyadicBlock] at hi
    exact Finset.mem_Ico.mpr hi
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hcard
  have hdiff : (r + 1) * 2 ^ l - r * 2 ^ l = 2 ^ l := by
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  omega

/-- For `1 ≤ l`, the level-`l` block `dyadicBlock k l r` splits as the union of its left and
right level-`(l - 1)` half-blocks. -/
theorem dyadicBlock_split {k l r : ℕ} (hl : 1 ≤ l) :
    dyadicBlock k l r = dyadicBlock k (l - 1) (2 * r) ∪ dyadicBlock k (l - 1) (2 * r + 1) := by
  ext i
  simp only [mem_dyadicBlock, Finset.mem_union]
  have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
  have hmul1 : (2 * r) * 2 ^ (l - 1) = r * 2 ^ l := by rw [hpow]; ring
  have hmul2 : (2 * r + 1) * 2 ^ (l - 1) = r * 2 ^ l + 2 ^ (l - 1) := by rw [hpow]; ring
  have hmul3 : (2 * r + 1 + 1) * 2 ^ (l - 1) = (r + 1) * 2 ^ l := by rw [hpow]; ring
  have hmul4 : (r + 1) * 2 ^ l = r * 2 ^ l + 2 ^ (l - 1) + 2 ^ (l - 1) := by rw [hpow]; ring
  rw [hmul1, hmul2, hmul3, hmul4]
  omega

/-- Adjacent sibling dyadic blocks `dyadicBlock k l (2 * r)` and `dyadicBlock k l (2 * r + 1)` are
disjoint. -/
theorem dyadicBlock_disjoint {k l r : ℕ} :
    Disjoint (dyadicBlock k l (2 * r)) (dyadicBlock k l (2 * r + 1)) := by
  rw [Finset.disjoint_left]
  intro i hi0 hi1
  rw [mem_dyadicBlock] at hi0 hi1
  omega

private lemma dyadicBlock_zero_eq_singleton {k r : ℕ} (hr : r < 2 ^ k) :
    dyadicBlock k 0 r = {⟨r, hr⟩} := by
  ext i
  simp only [mem_dyadicBlock, pow_zero, mul_one, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma dyadicBlock_top_eq_univ {k : ℕ} :
    dyadicBlock k k 0 = Finset.univ := by
  ext i
  simp only [mem_dyadicBlock, zero_mul, zero_add, one_mul, Finset.mem_univ, iff_true]
  exact ⟨Nat.zero_le _, i.isLt⟩

/-- Level-`l` dyadic block index `i.1 / 2 ^ l` containing `i : Fin (2 ^ k)`. -/
def dyadicBlockIdx {k : ℕ} (l : ℕ) (i : Fin (2 ^ k)) : ℕ :=
  i.val / 2 ^ l

/-- Defining equation for `dyadicBlockIdx`. -/
@[simp, grind =]
theorem dyadicBlockIdx_def {k : ℕ} (l : ℕ) (i : Fin (2 ^ k)) :
    dyadicBlockIdx l i = i.val / 2 ^ l := by rfl

/-- When `l ≤ k`, the level-`l` block index of `i : Fin (2 ^ k)` satisfies
`dyadicBlockIdx l i < 2 ^ (k - l)`. -/
theorem dyadicBlockIdx_lt {k l : ℕ} (hl : l ≤ k) (i : Fin (2 ^ k)) :
    dyadicBlockIdx l i < 2 ^ (k - l) := by
  rw [dyadicBlockIdx, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)]
  have hpow : 2 ^ (k - l) * 2 ^ l = 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [hpow]; exact i.isLt

/-- Every index `i : Fin (2 ^ k)` belongs to its own level-`l` dyadic block
`dyadicBlock k l (dyadicBlockIdx l i)`. -/
theorem mem_dyadicBlock_self {k l : ℕ} (i : Fin (2 ^ k)) :
    i ∈ dyadicBlock k l (dyadicBlockIdx l i) := by
  rw [mem_dyadicBlock, dyadicBlockIdx]
  have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
  have h1 : i.val / 2 ^ l * 2 ^ l ≤ i.val := Nat.div_mul_le_self i.val (2 ^ l)
  have h2 : i.val < (i.val / 2 ^ l + 1) * 2 ^ l := by
    rw [Nat.add_mul, one_mul]
    have hmod := Nat.div_add_mod i.val (2 ^ l)
    have hlt := Nat.mod_lt i.val hpos
    linarith [mul_comm (2 ^ l) (i.val / 2 ^ l)]
  exact ⟨h1, h2⟩

/-- Membership `i ∈ dyadicBlock k l r` uniquely determines `dyadicBlockIdx l i = r`. -/
theorem dyadicBlockIdx_eq_of_mem {k l r : ℕ} {i : Fin (2 ^ k)}
    (hi : i ∈ dyadicBlock k l r) : dyadicBlockIdx l i = r := by
  rw [mem_dyadicBlock] at hi
  rw [dyadicBlockIdx, Nat.div_eq_iff (Nat.two_pow_pos l)]
  have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
  have hadd : (r + 1) * 2 ^ l = r * 2 ^ l + 2 ^ l := by ring
  omega

/-- Level-`l` conditional block expectation `G_i^{(l)}` of `g i` obtained by integrating out
all coordinates in the level-`l` dyadic block of `i` other than `i` itself. -/
noncomputable def dyadicLevelFun {k : ℕ} {α : Fin (2 ^ k) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (g : Fin (2 ^ k) → (∀ i, α i) → ℝ) (l : ℕ) (i : Fin (2 ^ k)) :
    (∀ j, α j) → ℝ :=
  condBlockExpect μ ((dyadicBlock k l (dyadicBlockIdx l i)).erase i) (g i)

/-- Function-level defining equation for `dyadicLevelFun`. -/
theorem dyadicLevelFun_def {k : ℕ} {α : Fin (2 ^ k) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (g : Fin (2 ^ k) → (∀ i, α i) → ℝ) (l : ℕ) (i : Fin (2 ^ k)) :
    dyadicLevelFun μ g l i =
      condBlockExpect μ ((dyadicBlock k l (dyadicBlockIdx l i)).erase i) (g i) := by rfl

/-- Pointwise defining equation for `dyadicLevelFun`. -/
theorem dyadicLevelFun_apply {k : ℕ} {α : Fin (2 ^ k) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (g : Fin (2 ^ k) → (∀ i, α i) → ℝ) (l : ℕ) (i : Fin (2 ^ k)) (z : ∀ j, α j) :
    dyadicLevelFun μ g l i z =
      condBlockExpect μ ((dyadicBlock k l (dyadicBlockIdx l i)).erase i) (g i) z := by rfl

/-- At level `0`, `dyadicLevelFun μ g 0 i z = g i z`. -/
@[simp] theorem dyadicLevelFun_zero {k : ℕ} {α : Fin (2 ^ k) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (g : Fin (2 ^ k) → (∀ i, α i) → ℝ) (i : Fin (2 ^ k)) (z : ∀ j, α j) :
    dyadicLevelFun μ g 0 i z = g i z := by
  have hidx : dyadicBlockIdx 0 i = i.val := by simp [dyadicBlockIdx]
  have hblk : dyadicBlock k 0 (dyadicBlockIdx 0 i) = {i} := by
    rw [hidx]; exact dyadicBlock_zero_eq_singleton i.isLt
  rw [dyadicLevelFun, hblk, Finset.erase_singleton, condBlockExpect_empty]

/-- At the top level `k`, `dyadicLevelFun μ g k i z` integrates out all coordinates in
`Finset.univ.erase i`. -/
theorem dyadicLevelFun_top {k : ℕ} {α : Fin (2 ^ k) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (g : Fin (2 ^ k) → (∀ i, α i) → ℝ) (i : Fin (2 ^ k)) (z : ∀ j, α j) :
    dyadicLevelFun μ g k i z =
      condBlockExpect μ (Finset.univ.erase i) (g i) z := by
  have hidx : dyadicBlockIdx k i = 0 := by
    have hlt := dyadicBlockIdx_lt le_rfl i
    rw [Nat.sub_self, pow_zero] at hlt
    exact Nat.lt_one_iff.mp hlt
  unfold dyadicLevelFun
  rw [hidx, dyadicBlock_top_eq_univ]

private lemma dyadicLevelFun_step_half0 {k l r : ℕ} (hl : 1 ≤ l)
    {α : Fin (2 ^ k) → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {g : Fin (2 ^ k) → (∀ i, α i) → ℝ}
    (hg : ∀ i, Measurable (g i)) {M : ℝ} (hbdd : ∀ i z, |g i z| ≤ M)
    {i : Fin (2 ^ k)} (hi : i ∈ dyadicBlock k (l - 1) (2 * r)) (z : ∀ j, α j) :
    dyadicLevelFun μ g l i z =
      condBlockExpect μ (dyadicBlock k (l - 1) (2 * r + 1))
        (dyadicLevelFun μ g (l - 1) i) z := by
  have hi_l : i ∈ dyadicBlock k l r := by
    rw [dyadicBlock_split hl]; exact Finset.mem_union_left _ hi
  have hidx_l : dyadicBlockIdx l i = r := dyadicBlockIdx_eq_of_mem hi_l
  have hidx_l1 : dyadicBlockIdx (l - 1) i = 2 * r := dyadicBlockIdx_eq_of_mem hi
  have herase_split : (dyadicBlock k l r).erase i =
      (dyadicBlock k (l - 1) (2 * r)).erase i ∪ dyadicBlock k (l - 1) (2 * r + 1) := by
    rw [dyadicBlock_split hl]
    ext j; simp only [Finset.mem_erase, Finset.mem_union]
    refine ⟨fun ⟨hne, hmem⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · rcases hmem with h0 | h1
      · exact Or.inl ⟨hne, h0⟩
      · exact Or.inr h1
    · rcases hmem with ⟨hne, h0⟩ | h1
      · exact ⟨hne, Or.inl h0⟩
      · exact ⟨fun hji ↦ Finset.disjoint_left.mp dyadicBlock_disjoint hi (hji ▸ h1), Or.inr h1⟩
  have hdisj : Disjoint ((dyadicBlock k (l - 1) (2 * r)).erase i)
      (dyadicBlock k (l - 1) (2 * r + 1)) :=
    Finset.disjoint_of_subset_left (Finset.erase_subset _ _) dyadicBlock_disjoint
  unfold dyadicLevelFun
  rw [hidx_l, hidx_l1, herase_split, condBlockExpect_union_disjoint μ hdisj (hg i) (hbdd i)]

/-! ### 3. Single-Item and Half-Block Dyadic Moment Bounds -/

private noncomputable def blockSplice {N : ℕ} {α : Fin N → Type*} (B : Finset (Fin N))
    (y1 : ∀ j : B, α j) (y0 : ∀ j : (Bᶜ : Finset (Fin N)), α j) (j : Fin N) : α j :=
  if hj : j ∈ B then y1 ⟨j, hj⟩ else y0 ⟨j, Finset.mem_compl.mpr hj⟩

private lemma measurable_blockSplice {N : ℕ} {α : Fin N → Type*} [∀ i, MeasurableSpace (α i)]
    (B : Finset (Fin N)) :
    Measurable (Function.uncurry (blockSplice (α := α) B)) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : j ∈ B
  · simp only [Function.uncurry, blockSplice, hj, ↓reduceDIte]
    exact (measurable_pi_apply (⟨j, hj⟩ : B)).comp measurable_fst
  · simp only [Function.uncurry, blockSplice, hj, ↓reduceDIte]
    exact (measurable_pi_apply (⟨j, Finset.mem_compl.mpr hj⟩ : (Bᶜ : Finset _))).comp
      measurable_snd

private noncomputable def blockSplitEquiv {N : ℕ} (α : Fin N → Type*)
    [∀ i, MeasurableSpace (α i)] (B : Finset (Fin N)) :
    (∀ j : B, α j) × (∀ j : (Bᶜ : Finset (Fin N)), α j) ≃ᵐ (∀ j, α j) :=
  (MeasurableEquiv.piFinsetUnion α (disjoint_compl_right : Disjoint B Bᶜ)).trans
    (MeasurableEquiv.piCongrLeft α
      (Equiv.subtypeUnivEquiv (fun j : Fin N ↦ Finset.mem_union.mpr (by simp [em]))))

private lemma measurePreserving_blockSplitEquiv {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (B : Finset (Fin N)) :
    MeasurePreserving (blockSplitEquiv α B)
      ((Measure.pi fun j : B ↦ μ j).prod
        (Measure.pi fun j : (Bᶜ : Finset (Fin N)) ↦ μ j))
      (Measure.pi μ) :=
  (measurePreserving_piFinsetUnion (disjoint_compl_right : Disjoint B Bᶜ) μ).trans
    (measurePreserving_piCongrLeft μ
      (Equiv.subtypeUnivEquiv (fun j : Fin N ↦ Finset.mem_union.mpr (by simp [em]))))

private lemma blockSplitEquiv_apply {N : ℕ} {α : Fin N → Type*} [∀ i, MeasurableSpace (α i)]
    (B : Finset (Fin N))
    (p : (∀ j : B, α j) × (∀ j : (Bᶜ : Finset (Fin N)), α j)) :
    blockSplitEquiv α B p = blockSplice B p.1 p.2 := by
  ext j
  have hjU : j ∈ B ∪ Bᶜ := Finset.mem_union.mpr (by simp [em])
  have heAll := MeasurableEquiv.piCongrLeft_apply_apply
    (Equiv.subtypeUnivEquiv (fun m : Fin N ↦ Finset.mem_union.mpr (by simp [em])))
    (MeasurableEquiv.piFinsetUnion α (disjoint_compl_right : Disjoint B Bᶜ) p)
    ⟨j, hjU⟩
  refine heAll.trans ?_
  by_cases hj : j ∈ B
  · simp only [blockSplice, hj, ↓reduceDIte]
    exact Equiv.piFinsetUnion_left α (disjoint_compl_right : Disjoint B Bᶜ) hj _
  · simp only [blockSplice, hj, ↓reduceDIte]
    exact Equiv.piFinsetUnion_right α (disjoint_compl_right : Disjoint B Bᶜ)
      (Finset.mem_compl.mpr hj) _

/-- Single-coordinate one-step $L^q$-moment bound for `i` in the left half-block
`dyadicBlock k (l - 1) (2 * r)`:
`‖G_i^{(l - 1)} - G_i^{(l)}‖_{L^q} ≤ 2 ^ (1 / q) * √(2 * bblmKappa * q * 2 ^ (l - 1)) * β`. -/
theorem moment_dyadic_step_item_le {k l r : ℕ} (hl : 1 ≤ l)
    {α : Fin (2 ^ k) → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {g : Fin (2 ^ k) → (∀ i, α i) → ℝ}
    (hg : ∀ i, Measurable (g i)) {M : ℝ} (hbdd : ∀ i z, |g i z| ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    (hdiff : ∀ (i j : Fin (2 ^ k)) (z : ∀ m, α m) (w : α j),
      j ≠ i → |g i (Function.update z j w) - g i z| ≤ β)
    {q : ℝ} (hq : 2 ≤ q) {i : Fin (2 ^ k)} (hi : i ∈ dyadicBlock k (l - 1) (2 * r)) :
    (∫ z, |dyadicLevelFun μ g (l - 1) i z - dyadicLevelFun μ g l i z| ^ q ∂(Measure.pi μ)) ^
        (1 / q) ≤
      (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β := by
  have hq0 : 0 < q := by linarith
  let B1 := dyadicBlock k (l - 1) (2 * r + 1)
  let h : (∀ j, α j) → ℝ := dyadicLevelFun μ g (l - 1) i
  have hh_meas : Measurable h := measurable_condBlockExpect μ _ (hg i)
  have hh_bdd : ∀ z, |h z| ≤ M := abs_condBlockExpect_le μ _ (hg i) (hbdd i)
  have hh_diff : ∀ (j : Fin (2 ^ k)) (z : ∀ m, α m) (w : α j),
      j ∈ B1 → |h (Function.update z j w) - h z| ≤ β := by
    intro j z w hj1
    have hji : j ≠ i := fun h' ↦ Finset.disjoint_left.mp dyadicBlock_disjoint hi (h' ▸ hj1)
    exact condBlockExpect_diff_le μ _ (hg i) (hbdd i) hβ
      (fun z' w' ↦ hdiff i j z' w' hji) z w
  let e_inv := blockSplitEquiv α B1
  let e := e_inv.symm
  have hmp_inv := measurePreserving_blockSplitEquiv μ B1
  have hsplice_meas : Measurable (Function.uncurry (blockSplice (α := α) B1)) :=
    measurable_blockSplice B1
  have he_inv_eq : ∀ p, e_inv p = blockSplice B1 p.1 p.2 := blockSplitEquiv_apply B1
  have hstep_e : ∀ z : ∀ j, α j,
      dyadicLevelFun μ g l i z =
        ∫ y₁, h (blockSplice B1 y₁ (e z).2) ∂(Measure.pi fun j : B1 ↦ μ j) := by
    intro z
    rw [dyadicLevelFun_step_half0 hl μ hg hbdd hi z]
    simp only [condBlockExpect, h]
    congr 1 with y₁
  let P1 := Measure.pi fun j : B1 ↦ μ j
  let P0 := Measure.pi fun j : (B1ᶜ : Finset (Fin (2 ^ k))) ↦ μ j
  have hcond_fiber : ∀ y₀ : ∀ j : (B1ᶜ : Finset (Fin (2 ^ k))), α j,
      (∫ y₁, |h (blockSplice B1 y₁ y₀) -
          ∫ y₁', h (blockSplice B1 y₁' y₀) ∂P1| ^ q ∂P1) ^ (1 / q) ≤
        (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β := by
    intro y₀
    let f₀ : (∀ j : B1, α j) → ℝ := fun y₁ ↦ h (blockSplice B1 y₁ y₀)
    have hf₀_meas : Measurable f₀ :=
      hh_meas.comp (hsplice_meas.comp (measurable_id.prodMk measurable_const))
    have hf₀_diff : ∀ (u : B1) (y₁ : ∀ j : B1, α j) (w : α u.val),
        |f₀ (Function.update y₁ u w) - f₀ y₁| ≤ β := by
      intro u y₁ w
      have hupd : blockSplice B1 (Function.update y₁ u w) y₀ =
          Function.update (blockSplice B1 y₁ y₀) u.val w := by
        ext j
        by_cases hju : j = u.val
        · subst hju; simp [blockSplice, u.property]
        · by_cases hj : j ∈ B1
          · have hne_sub : (⟨j, hj⟩ : B1) ≠ u := fun h' ↦ hju (congrArg Subtype.val h')
            simp [blockSplice, hj, hju, hne_sub]
          · simp [blockSplice, hj, hju]
      dsimp only [f₀]; rw [hupd]; exact hh_diff u.val (blockSplice B1 y₁ y₀) w u.property
    have hmc := moment_efronStein_boundedDiff_pi (fun j : B1 ↦ μ j) hf₀_meas
      (c := fun _ : B1 ↦ β) (fun _ ↦ hβ) hf₀_diff hq
    have hsum_sq : ∑ _ : B1, β ^ 2 ≤ (2 : ℝ) ^ (l - 1) * β ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg β)
      have hcard : (B1.card : ℝ) ≤ ((2 ^ (l - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr card_dyadicBlock_le
      simpa using hcard
    have hsqrt_le : Real.sqrt (2 * bblmKappa * q * ∑ _ : B1, β ^ 2) ≤
        Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β := by
      have h1 : 2 * bblmKappa * q * ∑ _ : B1, β ^ 2 ≤
          2 * bblmKappa * q * (2 : ℝ) ^ (l - 1) * β ^ 2 := by
        have hpos : 0 ≤ 2 * bblmKappa * q := by have := bblmKappa_pos; positivity
        calc 2 * bblmKappa * q * ∑ _ : B1, β ^ 2
            ≤ 2 * bblmKappa * q * ((2 : ℝ) ^ (l - 1) * β ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_sq hpos
          _ = 2 * bblmKappa * q * (2 : ℝ) ^ (l - 1) * β ^ 2 := by ring
      calc Real.sqrt (2 * bblmKappa * q * ∑ _ : B1, β ^ 2)
          ≤ Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1) * β ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * Real.sqrt (β ^ 2) :=
            Real.sqrt_mul (by have := bblmKappa_pos; positivity) _
        _ = Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β := by rw [Real.sqrt_sq hβ]
    exact hmc.trans ((mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq (by ring))
  let C := (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β
  have hC0 : 0 ≤ C := by positivity
  have hfiber_pow : ∀ y₀ : ∀ j : (B1ᶜ : Finset (Fin (2 ^ k))), α j,
      ∫ y₁, |h (blockSplice B1 y₁ y₀) - ∫ y₁', h (blockSplice B1 y₁' y₀) ∂P1| ^ q ∂P1 ≤ C ^ q := by
    intro y₀
    have hbase : 0 ≤ ∫ y₁, |h (blockSplice B1 y₁ y₀) -
        ∫ y₁', h (blockSplice B1 y₁' y₀) ∂P1| ^ q ∂P1 :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) (hcond_fiber y₀) hq0.le
    rwa [← Real.rpow_mul hbase, one_div_mul_cancel hq0.ne', Real.rpow_one] at h1
  let G : (∀ j : B1, α j) × (∀ j : (B1ᶜ : Finset (Fin (2 ^ k))), α j) → ℝ := fun p ↦
    |h (blockSplice B1 p.1 p.2) - ∫ y₁', h (blockSplice B1 y₁' p.2) ∂P1| ^ q
  have hG_meas : Measurable G := by
    have h1 : Measurable (fun p : (∀ j : B1, α j) × (∀ j : (B1ᶜ : Finset (Fin (2 ^ k))), α j) ↦
        h (blockSplice B1 p.1 p.2)) := hh_meas.comp hsplice_meas
    have h2 : Measurable (fun p : (∀ j : B1, α j) × (∀ j : (B1ᶜ : Finset (Fin (2 ^ k))), α j) ↦
        ∫ y₁', h (blockSplice B1 y₁' p.2) ∂P1) := by
      let K : (∀ j : (B1ᶜ : Finset (Fin (2 ^ k))), α j) → (∀ j : B1, α j) → ℝ :=
        fun y₀ y₁ ↦ h (blockSplice B1 y₁ y₀)
      have hK : StronglyMeasurable (Function.uncurry K) :=
        (hh_meas.comp (hsplice_meas.comp
          (measurable_snd.prodMk measurable_fst))).stronglyMeasurable
      exact hK.integral_prod_right.measurable.comp measurable_snd
    exact (h1.sub h2).norm.pow_const q
  have hG_bdd : ∀ p, ‖G p‖ ≤ (2 * M) ^ q := fun p ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
    have hint1 : Integrable (fun y₁' ↦ h (blockSplice B1 y₁' p.2)) P1 :=
      Integrable.of_bound
        (hh_meas.comp
          (hsplice_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        M (ae_of_all _ fun y₁' ↦ hh_bdd _)
    have hmean_le : |∫ y₁', h (blockSplice B1 y₁' p.2) ∂P1| ≤ M := by
      calc |∫ y₁', h (blockSplice B1 y₁' p.2) ∂P1|
          ≤ ∫ y₁', |h (blockSplice B1 y₁' p.2)| ∂P1 := abs_integral_le_integral_abs
        _ ≤ ∫ _ : ∀ j : B1, α j, M ∂P1 :=
            integral_mono hint1.abs (integrable_const M) fun y₁' ↦ hh_bdd _
        _ = M := by rw [integral_const, probReal_univ, one_smul]
    linarith [abs_sub (h (blockSplice B1 p.1 p.2)) (∫ y₁', h (blockSplice B1 y₁' p.2) ∂P1),
      hh_bdd (blockSplice B1 p.1 p.2)]
  have hG_int : Integrable G (P1.prod P0) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable ((2 * M) ^ q) (ae_of_all _ hG_bdd)
  have hrew_int : ∫ z, |dyadicLevelFun μ g (l - 1) i z - dyadicLevelFun μ g l i z| ^ q
        ∂(Measure.pi μ) =
      ∫ p, G p ∂(P1.prod P0) := by
    rw [← hmp_inv.integral_comp'
      (fun z ↦ |dyadicLevelFun μ g (l - 1) i z - dyadicLevelFun μ g l i z| ^ q)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply, G]
    have hstep_p : dyadicLevelFun μ g l i (e_inv p) =
        ∫ y₁', h (blockSplice B1 y₁' p.2) ∂P1 := by
      rw [hstep_e (e_inv p)]
      have hp2 : (e (e_inv p)).2 = p.2 := congrArg Prod.snd (e_inv.symm_apply_apply p)
      rw [hp2]
    rw [hstep_p, he_inv_eq]
  have hint_prod_le : ∫ p, G p ∂(P1.prod P0) ≤ C ^ q := by
    rw [integral_prod_symm G hG_int]
    calc ∫ y₀, ∫ y₁, G (y₁, y₀) ∂P1 ∂P0
        ≤ ∫ _ : ∀ j : (B1ᶜ : Finset (Fin (2 ^ k))), α j, C ^ q ∂P0 :=
          integral_mono hG_int.swap.integral_prod_left (integrable_const _) hfiber_pow
      _ = C ^ q := by rw [integral_const, probReal_univ, one_smul]
  rw [hrew_int]
  calc (∫ p, G p ∂(P1.prod P0)) ^ (1 / q)
      ≤ (C ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
          hint_prod_le (one_div_nonneg.mpr hq0.le)
    _ = C := by
        rw [← Real.rpow_mul hC0, mul_one_div_cancel hq0.ne', Real.rpow_one]

private lemma moment_posPart_sum_indep_le {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {φ : ∀ i, α i → ℝ} (hφ_meas : ∀ i, Measurable (φ i))
    {B : ℝ} (hφ_bdd : ∀ i w, |φ i w| ≤ B)
    (hmean : ∫ y, (∑ i : ι, φ i (y i)) ∂(Measure.pi μ) = 0)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ y, (max (∑ i : ι, φ i (y i)) 0) ^ q ∂(Measure.pi μ)) ^ (1 / q) ≤
      Real.sqrt (4 * bblmKappa * q) *
        (∫ y, (∑ i : ι, (φ i (y i) ^ 2 + ∫ w : α i, φ i w ^ 2 ∂(μ i))) ^ (q / 2)
          ∂(Measure.pi μ)) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  let P := Measure.pi μ
  let F : (∀ i, α i) → ℝ := fun y ↦ ∑ i : ι, φ i (y i)
  have hF_meas : Measurable F :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (hφ_meas i).comp (measurable_pi_apply i)
  have hF_memLp : MemLp F (ENNReal.ofReal q) P :=
    MemLp.of_bound hF_meas.aestronglyMeasurable ((Fintype.card ι : ℝ) * B)
      (ae_of_all _ fun y ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hφ_bdd i (y i)).trans (by simp))
  let Vsum : (∀ i, α i) → ℝ := fun y ↦
    ∑ i : ι, (φ i (y i) ^ 2 + ∫ w : α i, φ i w ^ 2 ∂(μ i))
  have hVsum_nn : ∀ y, 0 ≤ Vsum y := fun y ↦
    Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hVsum_meas : Measurable Vsum :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((hφ_meas i).comp (measurable_pi_apply i)).pow_const 2).add measurable_const
  have hVsum_bdd : ∀ y, Vsum y ≤ (Fintype.card ι : ℝ) * (2 * B ^ 2) := fun y ↦ by
    dsimp only [Vsum]
    calc ∑ i : ι, (φ i (y i) ^ 2 + ∫ w : α i, φ i w ^ 2 ∂(μ i))
        ≤ ∑ _i : ι, (2 * B ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : φ i (y i) ^ 2 ≤ B ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd i (y i)) 2
          have hint : Integrable (fun w : α i ↦ φ i w ^ 2) (μ i) :=
            Integrable.of_bound ((hφ_meas i).pow_const 2).aestronglyMeasurable (B ^ 2)
              (ae_of_all _ fun w ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd i w) 2)
          have h2 : ∫ w : α i, φ i w ^ 2 ∂(μ i) ≤ B ^ 2 := by
            calc ∫ w : α i, φ i w ^ 2 ∂(μ i)
                ≤ ∫ _ : α i, B ^ 2 ∂(μ i) :=
                  integral_mono hint (integrable_const _) fun w ↦ by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd i w) 2
              _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]
          linarith
      _ = (Fintype.card ι : ℝ) * (2 * B ^ 2) := by simp
  have hV_le : ∀ y, Real.sqrt (efronSteinVPlus μ F y) ≤ Real.sqrt (2 * Vsum y) := by
    intro y
    refine Real.sqrt_le_sqrt ?_
    rw [efronSteinVPlus_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hupd_diff : ∀ w : α i, F y - F (Function.update y i w) = φ i (y i) - φ i w := by
      intro w; dsimp only [F]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Function.update_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hpt : ∀ w : α i, (max (F y - F (Function.update y i w)) 0) ^ 2 ≤
        2 * (φ i (y i) ^ 2 + φ i w ^ 2) := fun w ↦ by
      rw [hupd_diff w]
      have h1 : max (φ i (y i) - φ i w) 0 ≤ |φ i (y i)| + |φ i w| :=
        max_le ((le_abs_self _).trans (abs_sub _ _)) (by positivity)
      have h2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
      nlinarith [sq_nonneg (|φ i (y i)| - |φ i w|), sq_abs (φ i (y i)), sq_abs (φ i w)]
    have hint_lhs : Integrable (fun w : α i ↦ (max (F y - F (Function.update y i w)) 0) ^ 2)
        (μ i) :=
      Integrable.of_bound
        (((measurable_const.sub (hF_meas.comp (measurable_update' (a := i) |>.comp
          (measurable_const.prodMk measurable_id)))).max measurable_const).pow_const
          2).aestronglyMeasurable
        (2 * (B ^ 2 + B ^ 2)) (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine (hpt w).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two)
          · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd i (y i)) 2
          · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd i w) 2)
    have hint_rhs : Integrable (fun w : α i ↦ φ i w ^ 2) (μ i) :=
      Integrable.of_bound ((hφ_meas i).pow_const 2).aestronglyMeasurable (B ^ 2)
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd i w) 2)
    calc ∫ w : α i, (max (F y - F (Function.update y i w)) 0) ^ 2 ∂(μ i)
        ≤ ∫ w : α i, 2 * (φ i (y i) ^ 2 + φ i w ^ 2) ∂(μ i) :=
          integral_mono hint_lhs (((integrable_const _).add hint_rhs).const_mul 2) hpt
      _ = 2 * (φ i (y i) ^ 2 + ∫ w : α i, φ i w ^ 2 ∂(μ i)) := by
          rw [integral_const_mul, integral_add (integrable_const _) hint_rhs,
            integral_const, probReal_univ, one_smul]
  have hVbound_bdd : ∀ y, Real.sqrt (2 * Vsum y) ≤
      Real.sqrt (2 * ((Fintype.card ι : ℝ) * (2 * B ^ 2))) := fun y ↦
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hVsum_bdd y) zero_le_two)
  have hV_memLp : MemLp (fun y ↦ Real.sqrt (efronSteinVPlus μ F y)) (ENNReal.ofReal q) P :=
    MemLp.of_bound ((measurable_efronSteinVPlus μ hF_meas).sqrt).aestronglyMeasurable
      (Real.sqrt (2 * ((Fintype.card ι : ℝ) * (2 * B ^ 2)))) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact (hV_le y).trans (hVbound_bdd y))
  have hpos := moment_efronStein_posPart_pi μ hq hF_meas hF_memLp hV_memLp
  rw [show ∫ y, F y ∂P = 0 from hmean] at hpos
  simp only [sub_zero] at hpos
  have hVbound_pow : ∀ y, Real.sqrt (2 * Vsum y) ^ q = (2 : ℝ) ^ (q / 2) * Vsum y ^ (q / 2) :=
    fun y ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith [hVsum_nn y]),
        Real.mul_rpow zero_le_two (hVsum_nn y), show (1 / 2 : ℝ) * q = q / 2 by ring]
  have hint1 : Integrable (fun y ↦ Real.sqrt (efronSteinVPlus μ F y) ^ q) P :=
    Integrable.of_bound
      (((measurable_efronSteinVPlus μ hF_meas).sqrt).pow_const q).aestronglyMeasurable
      (Real.sqrt (2 * ((Fintype.card ι : ℝ) * (2 * B ^ 2))) ^ q) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) q)]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) ((hV_le y).trans (hVbound_bdd y)) hq0.le)
  have hint2 : Integrable (fun y ↦ Real.sqrt (2 * Vsum y) ^ q) P :=
    Integrable.of_bound ((hVsum_meas.const_mul 2).sqrt.pow_const q).aestronglyMeasurable
      (Real.sqrt (2 * ((Fintype.card ι : ℝ) * (2 * B ^ 2))) ^ q) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) q)]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hVbound_bdd y) hq0.le)
  have hV_int_le : (∫ y, Real.sqrt (efronSteinVPlus μ F y) ^ q ∂P) ^ (1 / q) ≤
      Real.sqrt 2 * (∫ y, Vsum y ^ (q / 2) ∂P) ^ (1 / q) := by
    calc (∫ y, Real.sqrt (efronSteinVPlus μ F y) ^ q ∂P) ^ (1 / q)
        ≤ (∫ y, Real.sqrt (2 * Vsum y) ^ q ∂P) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) q)
            (integral_mono hint1 hint2 fun y ↦
              Real.rpow_le_rpow (Real.sqrt_nonneg _) (hV_le y) hq0.le)
            (one_div_nonneg.mpr hq0.le)
      _ = ((2 : ℝ) ^ (q / 2) * ∫ y, Vsum y ^ (q / 2) ∂P) ^ (1 / q) := by
          simp_rw [hVbound_pow]; rw [integral_const_mul]
      _ = ((2 : ℝ) ^ (q / 2)) ^ (1 / q) * (∫ y, Vsum y ^ (q / 2) ∂P) ^ (1 / q) :=
          Real.mul_rpow (Real.rpow_nonneg zero_le_two _)
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (hVsum_nn _) _)
      _ = Real.sqrt 2 * (∫ y, Vsum y ^ (q / 2) ∂P) ^ (1 / q) := by
          rw [← Real.rpow_mul zero_le_two, Real.sqrt_eq_rpow]; congr 2; field_simp
  have hsqrt_prod : Real.sqrt (2 * bblmKappa * q) * Real.sqrt 2 =
      Real.sqrt (4 * bblmKappa * q) := by
    rw [← Real.sqrt_mul (by have := bblmKappa_pos; positivity)]; congr 1; ring
  exact (hpos.trans (mul_le_mul_of_nonneg_left hV_int_le (Real.sqrt_nonneg _))).trans_eq
    (by rw [← mul_assoc, hsqrt_prod])

/-- Half-block $L^q$-moment bound for a subset `S ⊆ dyadicBlock k (l - 1) (2 * r)` in the left
half-block: `‖∑_{i ∈ S} (G_i^{(l - 1)} - G_i^{(l)})‖_{L^q} ≤`
`2 * (2 ^ (1 / q) * √(2 * bblmKappa * q * |S|) *`
`(2 ^ (1 / q) * √(2 * bblmKappa * q * 2 ^ (l - 1)) * β))`. -/
theorem moment_dyadic_half_sum_le {k l r : ℕ} (hl : 1 ≤ l)
    {α : Fin (2 ^ k) → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {g : Fin (2 ^ k) → (∀ i, α i) → ℝ}
    (hg : ∀ i, Measurable (g i)) {M : ℝ} (hbdd : ∀ i z, |g i z| ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    (hdiff : ∀ (i j : Fin (2 ^ k)) (z : ∀ m, α m) (w : α j),
      j ≠ i → |g i (Function.update z j w) - g i z| ≤ β)
    (hmean : ∀ (i : Fin (2 ^ k)) (z : ∀ j, α j),
      ∫ w : α i, g i (Function.update z i w) ∂(μ i) = 0)
    {q : ℝ} (hq : 2 ≤ q) (S : Finset (Fin (2 ^ k))) (hS : S ⊆ dyadicBlock k (l - 1) (2 * r)) :
    (∫ z, |∑ i ∈ S, (dyadicLevelFun μ g (l - 1) i z - dyadicLevelFun μ g l i z)| ^ q
        ∂(Measure.pi μ)) ^ (1 / q) ≤
      2 * ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (S.card : ℝ)) *
        ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β)) := by
  have hq0 : 0 < q := by linarith
  let h : Fin (2 ^ k) → (∀ j, α j) → ℝ := fun i z ↦
    dyadicLevelFun μ g (l - 1) i z - dyadicLevelFun μ g l i z
  have hh_meas : ∀ i, Measurable (h i) := fun i ↦
    (measurable_condBlockExpect μ _ (hg i)).sub (measurable_condBlockExpect μ _ (hg i))
  have hh_bdd : ∀ i z, |h i z| ≤ 2 * M := fun i z ↦ by
    dsimp only [h, dyadicLevelFun]
    linarith [abs_sub
        (condBlockExpect μ ((dyadicBlock k (l - 1) (dyadicBlockIdx (l - 1) i)).erase i) (g i) z)
        (condBlockExpect μ ((dyadicBlock k l (dyadicBlockIdx l i)).erase i) (g i) z),
      abs_condBlockExpect_le μ ((dyadicBlock k (l - 1) (dyadicBlockIdx (l - 1) i)).erase i)
        (hg i) (hbdd i) z,
      abs_condBlockExpect_le μ ((dyadicBlock k l (dyadicBlockIdx l i)).erase i)
        (hg i) (hbdd i) z]
  let e_inv := blockSplitEquiv α S
  have hmp_inv := measurePreserving_blockSplitEquiv μ S
  have hsplice_meas : Measurable (Function.uncurry (blockSplice (α := α) S)) :=
    measurable_blockSplice S
  have he_inv_eq : ∀ p, e_inv p = blockSplice S p.1 p.2 := blockSplitEquiv_apply S
  have hdep_only_i : ∀ (i : Fin (2 ^ k)) (hiS : i ∈ S)
      (yS yS' : ∀ j : S, α j) (yC : ∀ j : (Sᶜ : Finset (Fin (2 ^ k))), α j),
      yS ⟨i, hiS⟩ = yS' ⟨i, hiS⟩ →
        h i (blockSplice S yS yC) = h i (blockSplice S yS' yC) := by
    intro i hiS yS yS' yC heq_i
    have hi0 : i ∈ dyadicBlock k (l - 1) (2 * r) := hS hiS
    have hi_l : i ∈ dyadicBlock k l r := by
      rw [dyadicBlock_split hl]; exact Finset.mem_union_left _ hi0
    have hidx_l1 : dyadicBlockIdx (k := k) (l := l - 1) i = 2 * r := dyadicBlockIdx_eq_of_mem hi0
    have hidx_l : dyadicBlockIdx (k := k) (l := l) i = r := dyadicBlockIdx_eq_of_mem hi_l
    have hcongr : ∀ (T : Finset (Fin (2 ^ k))),
        (∀ j ∈ S, j ≠ i → j ∈ T) →
        condBlockExpect μ T (g i) (blockSplice S yS yC) =
          condBlockExpect μ T (g i) (blockSplice S yS' yC) := by
      intro T hST; simp only [condBlockExpect]; congr 1 with u; congr 1 with j
      by_cases hjT : j ∈ T
      · simp [hjT]
      · by_cases hjS : j ∈ S
        · have hji : j = i := by by_contra hne; exact hjT (hST j hjS hne)
          subst hji; simp [hjT, blockSplice, hiS, heq_i]
        · simp [hjT, blockSplice, hjS]
    dsimp only [h, dyadicLevelFun]; rw [hidx_l1, hidx_l]; congr 1
    · exact hcongr _ fun j hjS hji ↦ Finset.mem_erase.mpr ⟨hji, hS hjS⟩
    · exact hcongr _ fun j hjS hji ↦ Finset.mem_erase.mpr ⟨hji, by
        rw [dyadicBlock_split hl]; exact Finset.mem_union_left _ (hS hjS)⟩
  let PS := Measure.pi fun j : S ↦ μ j
  let PC := Measure.pi fun j : (Sᶜ : Finset (Fin (2 ^ k))) ↦ μ j
  have hnonempty : ∀ j : S, Nonempty (α j) := fun j ↦ nonempty_of_isProbabilityMeasure (μ j)
  let yS₀ : ∀ j : S, α j := fun j ↦ Classical.choice (hnonempty j)
  have hfiber_moment : ∀ yC : ∀ j : (Sᶜ : Finset (Fin (2 ^ k))), α j,
      ∫ yS, |∑ i ∈ S, h i (blockSplice S yS yC)| ^ q ∂PS ≤
        ((2 : ℝ) ^ (1 / q) * Real.sqrt (4 * bblmKappa * q)) ^ q *
          ∫ yS, (∑ u : S, (h u.val (blockSplice S yS yC) ^ 2 +
            ∫ w : α u.val,
              h u.val (blockSplice S (Function.update yS u w) yC) ^ 2 ∂(μ u.val))) ^ (q / 2)
            ∂PS := by
    intro yC
    let φ : ∀ u : S, α u.val → ℝ := fun u w ↦
      h u.val (Function.update (blockSplice S yS₀ yC) u.val w)
    have hφ_eq : ∀ (u : S) (yS : ∀ j : S, α j), h u.val (blockSplice S yS yC) = φ u (yS u) :=
      fun u yS ↦ by
        dsimp only [φ]
        have hupd : Function.update (blockSplice S yS₀ yC) u.val (yS u) =
            blockSplice S (Function.update yS₀ u (yS u)) yC := by
          ext j
          by_cases hju : j = u.val
          · subst hju; simp [blockSplice, u.property]
          · by_cases hjS : j ∈ S
            · have hne_sub : (⟨j, hjS⟩ : S) ≠ u := fun h' ↦ hju (congrArg Subtype.val h')
              simp [blockSplice, hjS, hju, hne_sub]
            · simp [blockSplice, hjS, hju]
        rw [hupd]
        exact hdep_only_i u.val u.property yS (Function.update yS₀ u (yS u)) yC (by simp)
    have hφ_meas : ∀ u : S, Measurable (φ u) := fun u ↦
      (hh_meas u.val).comp (measurable_update' (a := u.val) |>.comp
        (measurable_const.prodMk measurable_id))
    have hφ_bdd : ∀ (u : S) (w : α u.val), |φ u w| ≤ 2 * M := fun u w ↦ hh_bdd u.val _
    have hφ_mean_zero : ∀ u : S, ∫ w : α u.val, φ u w ∂(μ u.val) = 0 := by
      intro u
      have hi0 : u.val ∈ dyadicBlock k (l - 1) (2 * r) := hS u.property
      have hi_l : u.val ∈ dyadicBlock k l r := by
        rw [dyadicBlock_split hl]; exact Finset.mem_union_left _ hi0
      have hidx_l1 : dyadicBlockIdx (k := k) (l := l - 1) u.val = 2 * r :=
        dyadicBlockIdx_eq_of_mem hi0
      have hidx_l : dyadicBlockIdx (k := k) (l := l) u.val = r := dyadicBlockIdx_eq_of_mem hi_l
      have hzero_term : ∀ (T : Finset (Fin (2 ^ k))), u.val ∉ T →
          ∫ w : α u.val, condBlockExpect μ T (g u.val)
            (Function.update (blockSplice S yS₀ yC) u.val w) ∂(μ u.val) = 0 := by
        intro T hiT
        let ψ : (∀ m : T, α m) → (∀ m, α m) := fun v m ↦
          if hm : m ∈ T then v ⟨m, hm⟩ else blockSplice S yS₀ yC m
        have hψ_meas : Measurable ψ := Measurable.of_eval fun m ↦ by
          by_cases hm : m ∈ T
          · simp only [ψ, hm, ↓reduceDIte]; exact measurable_pi_apply (⟨m, hm⟩ : T)
          · simp only [ψ, hm, ↓reduceDIte]; exact measurable_const
        have hupd_comm : ∀ (w : α u.val) (v : ∀ m : T, α m),
            (fun m : Fin (2 ^ k) ↦
              if hm : m ∈ T then v ⟨m, hm⟩
              else Function.update (blockSplice S yS₀ yC) u.val w m) =
            Function.update (ψ v) u.val w := by
          intro w v; ext m
          by_cases hm : m ∈ T
          · have hmi : m ≠ u.val := fun h' ↦ hiT (h' ▸ hm)
            simp [ψ, hm, hmi]
          · by_cases hmi : m = u.val
            · subst hmi; simp [ψ, hm]
            · simp [ψ, hm, hmi]
        let K : α u.val × (∀ m : T, α m) → ℝ := fun p ↦ g u.val (Function.update (ψ p.2) u.val p.1)
        have hK_meas : Measurable K :=
          (hg u.val).comp (measurable_update' (a := u.val) |>.comp
            ((hψ_meas.comp measurable_snd).prodMk measurable_fst))
        have hK_int : Integrable K ((μ u.val).prod (Measure.pi fun m : T ↦ μ m)) :=
          Integrable.of_bound hK_meas.aestronglyMeasurable M (ae_of_all _ fun _ ↦ hbdd u.val _)
        simp only [condBlockExpect, hupd_comm]
        rw [← integral_prod _ hK_int, integral_prod_symm _ hK_int]
        exact integral_eq_zero_of_ae (ae_of_all _ fun v ↦ hmean u.val (ψ v))
      dsimp only [φ, h, dyadicLevelFun]; rw [hidx_l1, hidx_l]
      have hint_sub : ∀ (T : Finset (Fin (2 ^ k))),
          Integrable (fun w : α u.val ↦ condBlockExpect μ T (g u.val)
            (Function.update (blockSplice S yS₀ yC) u.val w)) (μ u.val) := fun T ↦
        Integrable.of_bound
          ((measurable_condBlockExpect μ T (hg u.val)).comp
            (measurable_update' (a := u.val) |>.comp
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          M (ae_of_all _ fun _ ↦ abs_condBlockExpect_le μ T (hg u.val) (hbdd u.val) _)
      rw [integral_sub (hint_sub _) (hint_sub _), hzero_term _ (Finset.notMem_erase _ _),
        hzero_term _ (Finset.notMem_erase _ _), sub_zero]
    have hF_mean : ∫ yS, (∑ u : S, φ u (yS u)) ∂PS = 0 := by
      have hint_u : ∀ u ∈ (Finset.univ : Finset S), Integrable (fun yS ↦ φ u (yS u)) PS :=
        fun u _ ↦ Integrable.of_bound
          ((hφ_meas u).comp (measurable_pi_apply u)).aestronglyMeasurable
          (2 * M) (ae_of_all _ fun yS ↦ hφ_bdd u (yS u))
      rw [integral_finsetSum _ hint_u]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hmap : PS.map (fun yS : ∀ j : S, α j ↦ yS u) = μ u.val :=
        (measurePreserving_eval (fun j : S ↦ μ j) u).map_eq
      have hsm : AEStronglyMeasurable (φ u) (PS.map (fun yS : ∀ j : S, α j ↦ yS u)) := by
        rw [hmap]; exact (hφ_meas u).aestronglyMeasurable
      rw [← integral_map (measurable_pi_apply u).aemeasurable hsm, hmap, hφ_mean_zero u]
    have hFneg_mean : ∫ yS, (∑ u : S, (-φ u) (yS u)) ∂PS = 0 := by
      simp_rw [Pi.neg_apply, Finset.sum_neg_distrib, integral_neg, hF_mean, neg_zero]
    have hpos0 := moment_posPart_sum_indep_le (fun u : S ↦ μ u.val) hφ_meas (B := 2 * M)
      hφ_bdd hF_mean hq
    have hneg0 := moment_posPart_sum_indep_le (fun u : S ↦ μ u.val) (fun u ↦ (hφ_meas u).neg)
      (B := 2 * M) (fun u w ↦ by simpa using hφ_bdd u w) hFneg_mean hq
    simp_rw [Pi.neg_apply, neg_sq, Finset.sum_neg_distrib] at hneg0
    let F : (∀ u : S, α u.val) → ℝ := fun yS ↦ ∑ u : S, φ u (yS u)
    have hF_meas : Measurable F :=
      Finset.measurable_sum Finset.univ fun u _ ↦ (hφ_meas u).comp (measurable_pi_apply u)
    have hF_bdd : ∀ yS, |F yS| ≤ (S.card : ℝ) * (2 * M) := fun yS ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun u _ ↦ hφ_bdd u (yS u)).trans (by simp)
    have hF_int : Integrable (fun yS ↦ |F yS| ^ q) PS :=
      Integrable.of_bound (hF_meas.norm.pow_const q).aestronglyMeasurable
        (((S.card : ℝ) * (2 * M)) ^ q) (ae_of_all _ fun yS ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hF_bdd yS) hq0.le)
    have hint_pos : Integrable (fun yS ↦ (max (F yS) 0) ^ q) PS :=
      hF_int.mono' ((hF_meas.max measurable_const).pow_const q).aestronglyMeasurable
        (ae_of_all _ fun yS ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) q)]
          exact Real.rpow_le_rpow (le_max_right _ _)
            (max_le (le_abs_self _) (abs_nonneg _)) hq0.le)
    have hint_neg : Integrable (fun yS ↦ (max (-F yS) 0) ^ q) PS :=
      hF_int.mono' ((hF_meas.neg.max measurable_const).pow_const q).aestronglyMeasurable
        (ae_of_all _ fun yS ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) q)]
          exact Real.rpow_le_rpow (le_max_right _ _)
            (max_le (by rw [← abs_neg]; exact le_abs_self _) (abs_nonneg _)) hq0.le)
    have hsplit : ∫ yS, |F yS| ^ q ∂PS ≤
        ((∫ yS, (max (F yS) 0) ^ q ∂PS) ^ (1 / q)) ^ q +
        ((∫ yS, (max (-F yS) 0) ^ q ∂PS) ^ (1 / q)) ^ q := by
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) q),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) q),
        one_div_mul_cancel hq0.ne', Real.rpow_one, Real.rpow_one,
        ← integral_add hint_pos hint_neg]
      refine integral_mono hF_int (hint_pos.add hint_neg) fun yS ↦ ?_
      rcases le_total 0 (F yS) with hF | hF
      · rw [abs_of_nonneg hF, max_eq_left hF, max_eq_right (by linarith),
          Real.zero_rpow hq0.ne', add_zero]
      · rw [abs_of_nonpos hF, max_eq_right hF, max_eq_left (by linarith),
          Real.zero_rpow hq0.ne', zero_add]
    have hcomb : (∫ yS, |F yS| ^ q ∂PS) ^ (1 / q) ≤
        ((2 : ℝ) ^ (1 / q) * Real.sqrt (4 * bblmKappa * q)) *
          (∫ yS, (∑ u : S, (φ u (yS u) ^ 2 + ∫ w : α u.val, φ u w ^ 2 ∂(μ u.val))) ^ (q / 2) ∂PS) ^
            (1 / q) := by
      have h1 := (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
        hsplit (one_div_nonneg.mpr hq0.le)).trans
        (rpow_add_rpow_le_two_mul
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) q) _)
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) q) _)
          hq0 hpos0 hneg0)
      linarith [show (2 : ℝ) ^ (1 / q) * (Real.sqrt (4 * bblmKappa * q) *
          (∫ yS, (∑ u : S, (φ u (yS u) ^ 2 + ∫ w : α u.val, φ u w ^ 2 ∂(μ u.val))) ^ (q / 2) ∂PS) ^
            (1 / q)) =
          ((2 : ℝ) ^ (1 / q) * Real.sqrt (4 * bblmKappa * q)) *
            (∫ yS,
              (∑ u : S, (φ u (yS u) ^ 2 + ∫ w : α u.val, φ u w ^ 2 ∂(μ u.val))) ^ (q / 2) ∂PS) ^
              (1 / q) by ring]
    have hraise := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _)
      hcomb hq0.le
    have hVsum_nn : ∀ yS : ∀ u : S, α u.val,
        0 ≤ ∑ u : S, (φ u (yS u) ^ 2 + ∫ w : α u.val, φ u w ^ 2 ∂(μ u.val)) := fun yS ↦
      Finset.sum_nonneg fun u _ ↦ add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
      one_div_mul_cancel hq0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (hVsum_nn _) _) _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (hVsum_nn _) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one] at hraise
    have hlhs_eq : ∀ yS, F yS = ∑ i ∈ S, h i (blockSplice S yS yC) := fun yS ↦ by
      dsimp only [F]
      rw [← Finset.sum_coe_sort S (fun i ↦ h i (blockSplice S yS yC))]
      exact Finset.sum_congr rfl fun u _ ↦ (hφ_eq u yS).symm
    have hrhs_eq : ∀ yS,
        (∑ u : S, (φ u (yS u) ^ 2 + ∫ w : α u.val, φ u w ^ 2 ∂(μ u.val))) =
        ∑ u : S, (h u.val (blockSplice S yS yC) ^ 2 +
          ∫ w : α u.val, h u.val (blockSplice S (Function.update yS u w) yC) ^ 2 ∂(μ u.val)) :=
      fun yS ↦ by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hφ_eq u yS]; congr 1
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        dsimp only
        rw [hφ_eq u (Function.update yS u w), Function.update_self]
    simp_rw [hlhs_eq, hrhs_eq] at hraise
    exact hraise
  let G_lhs : (∀ u : S, α u.val) × (∀ j : (Sᶜ : Finset (Fin (2 ^ k))), α j) → ℝ := fun p ↦
    |∑ i ∈ S, h i (blockSplice S p.1 p.2)| ^ q
  have hGlhs_meas : Measurable G_lhs :=
    ((Finset.measurable_sum S fun i _ ↦ (hh_meas i).comp hsplice_meas).norm).pow_const q
  have hGlhs_int : Integrable G_lhs (PS.prod PC) :=
    Integrable.of_bound hGlhs_meas.aestronglyMeasurable (((S.card : ℝ) * (2 * M)) ^ q)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
        exact (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ hh_bdd i _).trans (by simp))
  let term : Fin (2 ^ k) → (∀ z, α z) → ℝ := fun i z ↦
    h i z ^ 2 + ∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)
  have hterm_nn : ∀ i z, 0 ≤ term i z := fun i z ↦
    add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hupd_i_meas : ∀ (i : Fin (2 ^ k)) (z : ∀ j, α j),
      Measurable (fun w : α i ↦ h i (Function.update z i w)) := fun i z ↦
    (hh_meas i).comp (measurable_update' (a := i) |>.comp (measurable_const.prodMk measurable_id))
  have hint_w : ∀ (i : Fin (2 ^ k)) (z : ∀ j, α j),
      Integrable (fun w : α i ↦ h i (Function.update z i w) ^ 2) (μ i) := fun i z ↦
    Integrable.of_bound ((hupd_i_meas i z).pow_const 2).aestronglyMeasurable ((2 * M) ^ 2)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i _) 2)
  have hupd_sq_le : ∀ (i : Fin (2 ^ k)) (z : ∀ j, α j),
      ∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i) ≤ (2 * M) ^ 2 := fun i z ↦ by
    calc ∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)
        ≤ ∫ _ : α i, (2 * M) ^ 2 ∂(μ i) :=
          integral_mono (hint_w i z) (integrable_const _) fun w ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i _) 2
      _ = (2 * M) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hterm_meas : ∀ i, Measurable (term i) := fun i ↦
    ((hh_meas i).pow_const 2).add
      (((hh_meas i).comp (measurable_update' (a := i))).pow_const 2
        ).stronglyMeasurable.integral_prod_right.measurable
  have hterm_bdd : ∀ i z, term i z ≤ 2 * (2 * M) ^ 2 := fun i z ↦ by
    dsimp only [term]
    have h1 : h i z ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i z) 2
    linarith [hupd_sq_le i z]
  let G_rhs : (∀ u : S, α u.val) × (∀ j : (Sᶜ : Finset (Fin (2 ^ k))), α j) → ℝ := fun p ↦
    (∑ i ∈ S, term i (blockSplice S p.1 p.2)) ^ (q / 2)
  have hGrhs_meas : Measurable G_rhs :=
    (Finset.measurable_sum S fun i _ ↦ (hterm_meas i).comp hsplice_meas).pow_const (q / 2)
  have hGrhs_int : Integrable G_rhs (PS.prod PC) :=
    Integrable.of_bound hGrhs_meas.aestronglyMeasurable
      (((S.card : ℝ) * (2 * (2 * M) ^ 2)) ^ (q / 2)) (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg
          (Finset.sum_nonneg fun i _ ↦ hterm_nn i _) _)]
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ hterm_nn i _)
          ((Finset.sum_le_sum fun i _ ↦ hterm_bdd i _).trans (by simp)) (by positivity))
  have hfull_pow : ∫ z, |∑ i ∈ S, h i z| ^ q ∂(Measure.pi μ) ≤
      ((2 : ℝ) ^ (1 / q) * Real.sqrt (4 * bblmKappa * q)) ^ q *
        ∫ z, (∑ i ∈ S, term i z) ^ (q / 2) ∂(Measure.pi μ) := by
    have hrew1 : ∫ z, |∑ i ∈ S, h i z| ^ q ∂(Measure.pi μ) = ∫ p, G_lhs p ∂(PS.prod PC) := by
      rw [← hmp_inv.integral_comp' (fun z ↦ |∑ i ∈ S, h i z| ^ q)]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.comp_apply, G_lhs]; rw [he_inv_eq p]
    have hrew2 : ∫ z, (∑ i ∈ S, term i z) ^ (q / 2) ∂(Measure.pi μ) =
        ∫ p, G_rhs p ∂(PS.prod PC) := by
      rw [← hmp_inv.integral_comp' (fun z ↦ (∑ i ∈ S, term i z) ^ (q / 2))]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.comp_apply, G_rhs]; rw [he_inv_eq p]
    rw [hrew1, hrew2, integral_prod_symm G_lhs hGlhs_int, integral_prod_symm G_rhs hGrhs_int,
      ← integral_const_mul]
    refine integral_mono hGlhs_int.swap.integral_prod_left
      (hGrhs_int.swap.integral_prod_left.const_mul _) fun yC ↦ ?_
    have hfib := hfiber_moment yC
    have heq_rhs : (∫ yS, (∑ u : S, (h u.val (blockSplice S yS yC) ^ 2 +
        ∫ w : α u.val,
          h u.val (blockSplice S (Function.update yS u w) yC) ^ 2 ∂(μ u.val))) ^ (q / 2)
          ∂PS) =
        ∫ yS, G_rhs (yS, yC) ∂PS := by
      refine integral_congr_ae (ae_of_all _ fun yS ↦ ?_)
      dsimp only [G_rhs, term]; congr 1; symm
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      have hupd_sp : Function.update (blockSplice S yS yC) u.val w =
          blockSplice S (Function.update yS u w) yC := by
        ext j
        by_cases hji : j = u.val
        · subst hji; simp [blockSplice, u.property]
        · by_cases hjS : j ∈ S
          · have hne_sub : (⟨j, hjS⟩ : S) ≠ u := fun h' ↦ hji (congrArg Subtype.val h')
            simp [blockSplice, hjS, hji, hne_sub]
          · simp [blockSplice, hjS, hji]
      dsimp only; rw [hupd_sp]
    rwa [heq_rhs] at hfib
  have hfull_norm : (∫ z, |∑ i ∈ S, h i z| ^ q ∂(Measure.pi μ)) ^ (1 / q) ≤
      (2 : ℝ) ^ (1 / q) * Real.sqrt (4 * bblmKappa * q) *
        (∫ z, (∑ i ∈ S, term i z) ^ (q / 2) ∂(Measure.pi μ)) ^ (1 / q) := by
    have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
      hfull_pow (one_div_nonneg.mpr hq0.le)
    rw [Real.mul_rpow (by positivity)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ hterm_nn i _) _),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at h1
    exact h1
  have hterm_sum_le : (∫ z, (∑ i ∈ S, term i z) ^ (q / 2) ∂(Measure.pi μ)) ^ (1 / q) ≤
      Real.sqrt (∑ i ∈ S, (∫ z, term i z ^ (q / 2) ∂(Measure.pi μ)) ^ (2 / q)) := by
    have hq2 : 1 ≤ q / 2 := by linarith
    have htri := triangle_eLpNorm_finset_sum (μ := Measure.pi μ) S (fun i _ ↦ hterm_meas i)
      (M := 2 * (2 * M) ^ 2) (by positivity)
      (fun i _ z ↦ by rw [abs_of_nonneg (hterm_nn i z)]; exact hterm_bdd i z) hq2
    have habs_eq : ∀ z, |∑ i ∈ S, term i z| ^ (q / 2) = (∑ i ∈ S, term i z) ^ (q / 2) :=
      fun z ↦ by rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hterm_nn i z)]
    have habs_i : ∀ i, ∀ z, |term i z| ^ (q / 2) = term i z ^ (q / 2) := fun i z ↦ by
      rw [abs_of_nonneg (hterm_nn i z)]
    simp_rw [habs_eq, habs_i] at htri
    rw [one_div_div] at htri
    have hraise2 := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ ↦ hterm_nn i _) _) _) htri (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ ↦ hterm_nn i _) _),
      ← Real.sqrt_eq_rpow] at hraise2
    convert hraise2 using 2; field_simp
  have hterm_each : ∀ i ∈ S, (∫ z, term i z ^ (q / 2) ∂(Measure.pi μ)) ^ (2 / q) ≤
      2 * ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β) ^ 2 := by
    intro i hiS
    let C₁ := (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β
    have hC₁0 : 0 ≤ C₁ := by positivity
    have hbase := moment_dyadic_step_item_le hl μ hg hbdd hβ hdiff hq (hS hiS)
    have hbase_pow : ∫ z, |h i z| ^ q ∂(Measure.pi μ) ≤ C₁ ^ q := by
      have hint_nn : 0 ≤ ∫ z, |h i z| ^ q ∂(Measure.pi μ) :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn (1 / q)) hbase hq0.le
      rwa [← Real.rpow_mul hint_nn, one_div_mul_cancel hq0.ne', Real.rpow_one] at h1
    have hq2_pos : 0 < q / 2 := by linarith
    have hq2_ge1 : 1 ≤ q / 2 := by linarith
    have hupd_same : ∫ z, (∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)) ^ (q / 2)
        ∂(Measure.pi μ) ≤ ∫ z, |h i z| ^ q ∂(Measure.pi μ) := by
      have hjens : ∀ z, (∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)) ^ (q / 2) ≤
          ∫ w : α i, |h i (Function.update z i w)| ^ q ∂(μ i) := fun z ↦ by
        have hint_wq : Integrable (fun w : α i ↦ (h i (Function.update z i w) ^ 2) ^ (q / 2))
            (μ i) :=
          Integrable.of_bound
            (((hupd_i_meas i z).pow_const 2).pow_const (q / 2)).aestronglyMeasurable
            (((2 * M) ^ 2) ^ (q / 2)) (ae_of_all _ fun w ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
              refine Real.rpow_le_rpow (sq_nonneg _) ?_ hq2_pos.le
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i _) 2)
        have hj := ConvexOn.map_integral_le (convexOn_rpow hq2_ge1)
          (Real.continuous_rpow_const hq2_pos.le).continuousOn isClosed_Ici
          (ae_of_all _ fun _ ↦ sq_nonneg _) (hint_w i z) hint_wq
        refine hj.trans_eq (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
        dsimp only
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; field_simp
      have hint_lhs : Integrable (fun z : ∀ j, α j ↦
          (∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)) ^ (q / 2)) (Measure.pi μ) := by
        have hmeas_inner : Measurable (fun z : ∀ j, α j ↦
            ∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)) :=
          (((hh_meas i).comp (measurable_update' (a := i))).pow_const 2
            ).stronglyMeasurable.integral_prod_right.measurable
        exact Integrable.of_bound (hmeas_inner.pow_const (q / 2)).aestronglyMeasurable
          (((2 * M) ^ 2) ^ (q / 2)) (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
            exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _)
              (hupd_sq_le i z) hq2_pos.le)
      have hint_rhs : Integrable (fun z : ∀ j, α j ↦
          ∫ w : α i, |h i (Function.update z i w)| ^ q ∂(μ i)) (Measure.pi μ) := by
        have hK_meas : Measurable (fun p : (∀ j, α j) × α i ↦
            |h i (Function.update p.1 i p.2)| ^ q) :=
          (((hh_meas i).comp (measurable_update' (a := i))).norm).pow_const q
        exact Integrable.of_bound
          hK_meas.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable
          ((2 * M) ^ q) (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)]
            have hint_w' : Integrable (fun w : α i ↦ |h i (Function.update z i w)| ^ q) (μ i) :=
              Integrable.of_bound
                (((hupd_i_meas i z).norm).pow_const q).aestronglyMeasurable
                ((2 * M) ^ q) (ae_of_all _ fun w ↦ by
                  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
                  exact Real.rpow_le_rpow (abs_nonneg _) (hh_bdd i _) hq0.le)
            calc ∫ w : α i, |h i (Function.update z i w)| ^ q ∂(μ i)
                ≤ ∫ _ : α i, (2 * M) ^ q ∂(μ i) :=
                  integral_mono hint_w' (integrable_const _) fun w ↦
                    Real.rpow_le_rpow (abs_nonneg _) (hh_bdd i _) hq0.le
              _ = (2 * M) ^ q := by rw [integral_const, probReal_univ, one_smul])
      have hint_hi : Integrable (fun z ↦ |h i z| ^ q) (Measure.pi μ) :=
        Integrable.of_bound ((hh_meas i).norm.pow_const q).aestronglyMeasurable ((2 * M) ^ q)
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
            exact Real.rpow_le_rpow (abs_nonneg _) (hh_bdd i z) hq0.le)
      exact (integral_mono hint_lhs hint_rhs hjens).trans_eq
        (TauCeti.integral_integral_update_pi μ i hint_hi)
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have htri_i := triangle_eLpNorm_finset_sum (μ := Measure.pi μ) ({0, 1} : Finset (Fin 2))
      (f := fun idx : Fin 2 ↦ fun z ↦
        if idx = 0 then h i z ^ 2 else ∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i))
      (fun idx _ ↦ by
        fin_cases idx
        · exact (hh_meas i).pow_const 2
        · exact (((hh_meas i).comp (measurable_update' (a := i))).pow_const 2
            ).stronglyMeasurable.integral_prod_right.measurable)
      (M := (2 * M) ^ 2) (by positivity)
      (fun idx _ z ↦ by
        fin_cases idx
        · have h0_eq : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
          simp only [h0_eq, ↓reduceIte]
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i z) 2
        · have h1_ne : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
          simp only [h1_ne, ↓reduceIte]
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hupd_sq_le i z)
      hq2_ge1
    simp only [Finset.sum_pair h01, ↓reduceIte, h01.symm, one_div_div] at htri_i
    have habs_term : ∀ z, |h i z ^ 2 + ∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)| ^
        (q / 2) = term i z ^ (q / 2) := fun z ↦ by rw [abs_of_nonneg (hterm_nn i z)]
    have habs_a : ∀ z, |h i z ^ 2| ^ (q / 2) = |h i z| ^ q := fun z ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast,
        ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    have habs_b : ∀ z, |∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)| ^ (q / 2) =
        (∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)) ^ (q / 2) := fun z ↦ by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp_rw [habs_term, habs_a, habs_b] at htri_i
    have hb_le : (∫ z, (∫ w : α i, h i (Function.update z i w) ^ 2 ∂(μ i)) ^ (q / 2)
        ∂(Measure.pi μ)) ^ (2 / q) ≤ (∫ z, |h i z| ^ q ∂(Measure.pi μ)) ^ (2 / q) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦
        Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) hupd_same (by positivity)
    have ha_le : (∫ z, |h i z| ^ q ∂(Measure.pi μ)) ^ (2 / q) ≤ C₁ ^ 2 := by
      calc (∫ z, |h i z| ^ q ∂(Measure.pi μ)) ^ (2 / q)
          ≤ (C₁ ^ q) ^ (2 / q) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
              hbase_pow (by positivity)
        _ = C₁ ^ 2 := by
            rw [← Real.rpow_mul hC₁0, show q * (2 / q) = (2 : ℝ) by field_simp, Real.rpow_two]
    linarith
  let C₁ := (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β
  have hsum_terms : Real.sqrt (∑ i ∈ S, (∫ z, term i z ^ (q / 2) ∂(Measure.pi μ)) ^ (2 / q)) ≤
      Real.sqrt ((S.card : ℝ) * (2 * C₁ ^ 2)) :=
    Real.sqrt_le_sqrt ((Finset.sum_le_sum hterm_each).trans (by simp [C₁]))
  calc (∫ z, |∑ i ∈ S, (dyadicLevelFun μ g (l - 1) i z - dyadicLevelFun μ g l i z)| ^ q
        ∂(Measure.pi μ)) ^ (1 / q)
      ≤ (2 : ℝ) ^ (1 / q) * Real.sqrt (4 * bblmKappa * q) *
          Real.sqrt ((S.card : ℝ) * (2 * C₁ ^ 2)) :=
        hfull_norm.trans
          (mul_le_mul_of_nonneg_left (hterm_sum_le.trans hsum_terms) (by positivity))
    _ = 2 * ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (S.card : ℝ)) *
          ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β)) := by
        have hsq : Real.sqrt (4 * bblmKappa * q) * Real.sqrt ((S.card : ℝ) * (2 * C₁ ^ 2)) =
            2 * Real.sqrt (2 * bblmKappa * q * (S.card : ℝ)) * C₁ := by
          rw [← Real.sqrt_mul (by have := bblmKappa_pos; positivity),
            show 4 * bblmKappa * q * ((S.card : ℝ) * (2 * C₁ ^ 2)) =
              (2 * bblmKappa * q * (S.card : ℝ)) * (2 * C₁) ^ 2 by ring,
            Real.sqrt_mul (by have := bblmKappa_pos; positivity), Real.sqrt_sq (by positivity)]
          ring
        rw [mul_assoc, hsq, ← mul_assoc, ← mul_assoc]; ring

/-! ### 4. Domain-Authentic Non-Vacuity Witness -/

/-- Domain-authentic `[Nontrivial]` non-vacuity witness on the two-coordinate product Rademacher
space `Fin (2 ^ 1) → ℝ`: the coupled bounded function `g 0 z = clip(z 0) * clip(z 1)` (with
`g 1 = 0`) satisfies all conditional-mean-zero and bounded-difference hypotheses with `M = 1` and
`β = 2`, while its level-`1` dyadic increment has exact $L^q$ norm `1 > 0` for all `q ≥ 2`. -/
theorem exists_nontrivial_dyadicBlock_step_witness :
    ∃ g : Fin (2 ^ 1) → (Fin (2 ^ 1) → ℝ) → ℝ,
      (∀ i, Measurable (g i)) ∧
      (∀ i z, |g i z| ≤ 1) ∧
      (∀ (i j : Fin (2 ^ 1)) (z : Fin (2 ^ 1) → ℝ) (w : ℝ),
        j ≠ i → |g i (Function.update z j w) - g i z| ≤ 2) ∧
      (∀ (i : Fin (2 ^ 1)) (z : Fin (2 ^ 1) → ℝ),
        ∫ w : ℝ, g i (Function.update z i w) ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      ∀ q : ℝ, 2 ≤ q →
        (∫ z, |dyadicLevelFun (fun _ ↦ TauCeti.Probability.rademacherMeasure) g 0 0 z -
            dyadicLevelFun (fun _ ↦ TauCeti.Probability.rademacherMeasure) g 1 0 z| ^ q
          ∂(Measure.pi fun _ : Fin (2 ^ 1) ↦ TauCeti.Probability.rademacherMeasure)) ^ (1 / q) =
          1 := by
  let clip : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hclip_meas : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  have hclip_abs : ∀ t, |clip t| ≤ 1 := fun t ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclip_int : ∫ w : ℝ, clip w ∂TauCeti.Probability.rademacherMeasure = 0 := by
    simp only [clip, TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]; norm_num
  let g : Fin (2 ^ 1) → (Fin (2 ^ 1) → ℝ) → ℝ := fun i z ↦
    if i.val = 0 then clip (z 0) * clip (z 1) else 0
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
    fin_cases i
    · exact (hclip_meas.comp (measurable_pi_apply 0)).mul (hclip_meas.comp (measurable_pi_apply 1))
    · exact measurable_const
  have hg_bdd : ∀ i z, |g i z| ≤ 1 := fun i z ↦ by
    fin_cases i
    · dsimp only [g]; simp only [↓reduceIte, abs_mul]
      calc |clip (z 0)| * |clip (z 1)|
          ≤ 1 * 1 := mul_le_mul (hclip_abs _) (hclip_abs _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · dsimp only [g]
      simp only [Nat.one_ne_zero, ↓reduceIte, abs_zero, zero_le_one]
  refine ⟨g, hg_meas, hg_bdd, fun i j z w _ ↦ ?_, fun i z ↦ ?_, fun q _ ↦ ?_⟩
  · linarith [abs_sub (g i (Function.update z j w)) (g i z),
      hg_bdd i (Function.update z j w), hg_bdd i z]
  · fin_cases i
    · change ∫ w : ℝ, g 0 (Function.update z 0 w) ∂TauCeti.Probability.rademacherMeasure = 0
      have h10 : (1 : Fin (2 ^ 1)) ≠ 0 := by decide
      simp only [g, Fin.val_zero, ↓reduceIte, Function.update_self, Function.update_of_ne h10,
        integral_mul_const, hclip_int, zero_mul]
    · simp [g]
  · let μ : Fin (2 ^ 1) → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
    let P : Measure (Fin (2 ^ 1) → ℝ) := Measure.pi μ
    have htop0 : ∀ z, dyadicLevelFun μ g 1 0 z = 0 := fun z ↦ by
      rw [dyadicLevelFun_top, condBlockExpect_univ_erase_eq_integral_update μ (hg_meas 0)
        (hg_bdd 0) 0 z]
      have hupd : ∀ z' : Fin (2 ^ 1) → ℝ,
          g 0 (Function.update z' 0 (z 0)) = clip (z 0) * clip (z' 1) := fun z' ↦ by
        simp [g, Function.update_self]
      simp_rw [hupd, integral_const_mul]
      have hmap : P.map (fun z' : Fin (2 ^ 1) → ℝ ↦ z' 1) =
          TauCeti.Probability.rademacherMeasure :=
        (measurePreserving_eval μ 1).map_eq
      have hsm : AEStronglyMeasurable clip (P.map (fun z' : Fin (2 ^ 1) → ℝ ↦ z' 1)) := by
        rw [hmap]; exact hclip_meas.aestronglyMeasurable
      have hint1 : ∫ z' : Fin (2 ^ 1) → ℝ, clip (z' 1) ∂P = 0 := by
        rw [← integral_map (measurable_pi_apply (1 : Fin (2 ^ 1))).aemeasurable hsm,
          hmap, hclip_int]
      change clip (z 0) * ∫ z' : Fin (2 ^ 1) → ℝ, clip (z' 1) ∂P = 0
      rw [hint1, mul_zero]
    have hrad_ae : ∀ i : Fin (2 ^ 1), ∀ᵐ z ∂P, z i = -1 ∨ z i = 1 := by
      intro i
      have h1 : TauCeti.Probability.rademacherMeasure {(-1 : ℝ), 1} = 1 := by
        rw [TauCeti.Probability.rademacherMeasure_eq]
        simp only [one_div, add_apply, smul_apply, measurableSet_insert,
          MeasurableSet.singleton, Measure.dirac_apply', mem_insert_iff, mem_singleton_iff,
          true_or, indicator_of_mem, Pi.one_apply, ENNReal.smul_one, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_ofNat, or_true]
        exact ENNReal.inv_two_add_inv_two
      have hae0 : ∀ᵐ y ∂TauCeti.Probability.rademacherMeasure, y ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
        rw [ae_iff]
        change TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ)ᶜ = 0
        rw [prob_compl_eq_one_sub (by measurability), h1, tsub_self]
      exact (measurePreserving_eval μ i).quasiMeasurePreserving.ae
        (hae0.mono fun y hy ↦ by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy)
    have hae1 : (fun z ↦ |dyadicLevelFun μ g 0 0 z - dyadicLevelFun μ g 1 0 z| ^ q) =ᵐ[P]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hrad_ae 0, hrad_ae 1] with z hz0 hz1
      rw [dyadicLevelFun_zero, htop0 z, sub_zero]
      have hc0 : |clip (z 0)| = 1 := by rcases hz0 with h | h <;> norm_num [clip, h]
      have hc1 : |clip (z 1)| = 1 := by rcases hz1 with h | h <;> norm_num [clip, h]
      simp only [g, Fin.val_zero, ↓reduceIte, abs_mul, hc0, hc1, mul_one, Real.one_rpow]
    change (∫ z, |dyadicLevelFun μ g 0 0 z - dyadicLevelFun μ g 1 0 z| ^ q ∂P) ^ (1 / q) = 1
    rw [integral_congr_ae hae1, integral_const, probReal_univ, one_smul, Real.one_rpow]

end ProbabilityTheory

end
