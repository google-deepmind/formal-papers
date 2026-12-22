module

public import PaperLib.Statistics.Resampling.PermutationTest
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Exchangeability.Family

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Full and Inductive (Split) Conformal Prediction

Distribution-free finite-sample coverage theory for full (transductive) and inductive (split)
conformal prediction under exchangeability, under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.IsPermSymmetric`, `ProbabilityTheory.fullConformalScore`,
  `ProbabilityTheory.fullConformalPValue`, `ProbabilityTheory.fullConformalRegion`,
  `ProbabilityTheory.splitConformalPValue`, `ProbabilityTheory.splitConformalRegion`.
- `ProbabilityTheory.measureReal_mem_fullConformalRegion_{ge_sub_div_natFloor,ge,eq,le}`,
  `ProbabilityTheory.measureReal_mem_splitConformalRegion_{ge,le}`,
  `ProbabilityTheory.measureReal_indepFun_mem_splitConformalRegion_{ge,le}`,
  `ProbabilityTheory.conformalUniformAbsResidual_exact_coverage`,
  `ProbabilityTheory.exists_not_isPermSymmetric_fullConformal_coverage_lt`.

## References

* Davidson Lova Razafindrakoto, Alain Celisse, Jérôme Lacaille, *Approximate full conformal
  prediction in an RKHS*, arXiv:2601.13102 (2026) (source licensed under CC BY 4.0).
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace ProbabilityTheory

/-! ### Permutation-symmetric training rules and exchangeable law bridge -/

section PermSymmetric
variable {Z F G M : Type*} {m : ℕ}

/-- A training rule `A : (Fin m → Z) → F` is permutation-symmetric if `A (z ∘ σ) = A z`. -/
def IsPermSymmetric (A : (Fin m → Z) → F) : Prop := ∀ (σ : Equiv.Perm (Fin m)) z, A (z ∘ σ) = A z

/-- Definitional equation for `IsPermSymmetric`. -/
theorem isPermSymmetric_def (A : (Fin m → Z) → F) :
    IsPermSymmetric A = ∀ (σ : Equiv.Perm (Fin m)) (z : Fin m → Z), A (z ∘ σ) = A z := rfl

/-- Characterization of `IsPermSymmetric A` via permutations of `Fin m`. -/
@[simp, grind =] theorem isPermSymmetric_iff {A : (Fin m → Z) → F} :
    IsPermSymmetric A ↔ ∀ (σ : Equiv.Perm (Fin m)) (z : Fin m → Z), A (z ∘ σ) = A z := Iff.rfl

/-- Apply permutation symmetry to a sample reindexed by `σ : Equiv.Perm (Fin m)`. -/
theorem IsPermSymmetric.comp_perm {A : (Fin m → Z) → F} (hA : IsPermSymmetric A)
    (σ : Equiv.Perm (Fin m)) (z : Fin m → Z) : A (z ∘ σ) = A z := hA σ z

/-- Invariance of a permutation-symmetric rule under `DomMulAct (Equiv.Perm (Fin m))`. -/
theorem IsPermSymmetric.domMulAct_smul {A : (Fin m → Z) → F} (hA : IsPermSymmetric A)
    (g : DomMulAct (Equiv.Perm (Fin m))) (z : Fin m → Z) : A (g • z) = A z := hA _ z

/-- Constant training rules are permutation-symmetric. -/
theorem isPermSymmetric_const (f : F) : IsPermSymmetric (fun _ : Fin m → Z ↦ f) :=
  fun _ _ ↦ rfl

/-- Post-composition preserves permutation symmetry. -/
theorem IsPermSymmetric.comp {A : (Fin m → Z) → F} (hA : IsPermSymmetric A) (g : F → G) :
    IsPermSymmetric (g ∘ A) := fun σ z ↦ congrArg g (hA σ z)

/-- Coordinatewise sums into an additive commutative monoid are permutation-symmetric. -/
theorem isPermSymmetric_sum [AddCommMonoid M] (φ : Z → M) :
    IsPermSymmetric (fun z : Fin m → Z ↦ ∑ i : Fin m, φ (z i)) :=
  fun σ z ↦ Equiv.sum_comp σ fun i ↦ φ (z i)

/-- Joint law of a finite exchangeable family is `DomMulAct (Equiv.Perm (Fin m))`-invariant. -/
theorem isGroupInvariantLaw_domMulAct_map_of_exchangeableFamily {Ω α : Type*} {m : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} {Z : Fin m → Ω → α}
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hZ : ∀ j : Fin m, AEMeasurable (Z j) μ) :
    IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin m))) (μ.map fun ω j ↦ Z j ω) := fun g ↦ by
  let σ : Equiv.Perm (Fin m) := DomMulAct.mk.symm g
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_const_smul g).aemeasurable
    (AEMeasurable.of_eval hZ),
    show ((fun z : Fin m → α ↦ g • z) ∘ fun ω j ↦ Z j ω) = fun ω j ↦ Z (σ j) ω from rfl]
  simpa only [TauCeti.Probability.blockLaw_def, id_eq] using
    hexch.blockLaw_eq σ id σ.injective Function.injective_id
end PermSymmetric

/-! ### Private combinatorial and measure-theoretic engines -/

section PrivateHelpers
private lemma measurable_card_filter_fin {α : Type*} [MeasurableSpace α] {k : ℕ}
    {P : α → Fin k → Prop} (hP : ∀ i, MeasurableSet {a : α | P a i}) : Measurable fun a : α ↦
      (by classical exact (Finset.univ.filter fun i : Fin k ↦ P a i).card) := by
  classical rw [show (fun a : α ↦ (Finset.univ.filter fun i : Fin k ↦ P a i).card) =
    fun a ↦ ∑ i : Fin k, if P a i then 1 else 0 by ext a; simp [Finset.sum_boole]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hP i) measurable_const measurable_const

private lemma measurableSet_injective_fin {α : Type*} [MeasurableSpace α] {k : ℕ}
    {f : Fin k → α → ℝ} (hf : ∀ j : Fin k, Measurable (f j)) :
    MeasurableSet {a : α | Function.Injective fun j : Fin k ↦ f j a} := by
  rw [show {a : α | Function.Injective fun j : Fin k ↦ f j a} =
      ⋂ (i : Fin k) (j : Fin k) (_ : i ≠ j), {a | f i a ≠ f j a} by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j hij heq ↦ hij (h heq), fun h i j heq ↦ by_contra fun hij ↦ h i j hij heq⟩]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_eq_fun (hf i) (hf j)).compl

private lemma perm_swap_integral_eq {α : Type*} {k : ℕ} [MeasurableSpace α]
    {P : Measure (Fin (k + 1) → α)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (k + 1)))) P)
    {E : Set (Fin (k + 1) → α)} (hE : MeasurableSet E) :
    ((k + 1 : ℕ) : ℝ) * P.real E = ∫ z, ((by classical exact (Finset.univ.filter fun i :
        Fin (k + 1) ↦ z ∘ Equiv.swap i (Fin.last k) ∈ E).card : ℕ) : ℝ) ∂P := by
  classical
  let Φ : Fin (k + 1) → (Fin (k + 1) → α) → (Fin (k + 1) → α) :=
    fun i z ↦ DomMulAct.mk (Equiv.swap i (Fin.last k)) • z
  have hΦm : ∀ i, Measurable (Φ i) := fun _ ↦ measurable_const_smul _
  have hΦr : ∀ i, P.real (Φ i ⁻¹' E) = P.real E := fun i ↦
    hP.measureReal_preimage_smul (DomMulAct.mk (Equiv.swap i (Fin.last k))) E
  calc ((k + 1 : ℕ) : ℝ) * P.real E = ∑ i : Fin (k + 1), P.real (Φ i ⁻¹' E) := by simp [hΦr]
    _ = ∑ i : Fin (k + 1), ∫ z, (Φ i ⁻¹' E).indicator (1 : (Fin (k + 1) → α) → ℝ) z ∂P :=
        Finset.sum_congr rfl fun i _ ↦ (integral_indicator_one (hE.preimage (hΦm i))).symm
    _ = ∫ z, (∑ i : Fin (k + 1), (Φ i ⁻¹' E).indicator (1 : (Fin (k + 1) → α) → ℝ) z) ∂P :=
        (integral_finsetSum Finset.univ fun i _ ↦
          (integrable_const (1 : ℝ)).indicator (hE.preimage (hΦm i))).symm
    _ = _ := by congr 1; ext z; simp [Φ, Set.indicator_apply, Finset.sum_boole]; rfl

private lemma measureReal_le_of_perm_bound {α : Type*} {k : ℕ} [MeasurableSpace α]
    {P : Measure (Fin (k + 1) → α)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (k + 1)))) P)
    {E : Set (Fin (k + 1) → α)} (hE : MeasurableSet E) {K : ℝ}
    (hpt : ∀ z : Fin (k + 1) → α, ((by classical exact (Finset.univ.filter fun i : Fin (k + 1) ↦
        z ∘ Equiv.swap i (Fin.last k) ∈ E).card : ℕ) : ℝ) ≤ K) :
    P.real E ≤ K / ((k + 1 : ℕ) : ℝ) := by
  classical
  have hm : Measurable fun z : Fin (k + 1) → α ↦ ((Finset.univ.filter fun i : Fin (k + 1) ↦
      z ∘ Equiv.swap i (Fin.last k) ∈ E).card : ℝ) :=
    (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (measurable_card_filter_fin fun i ↦
      hE.preimage (measurable_const_smul (DomMulAct.mk (Equiv.swap i (Fin.last k)))))
  have hint : Integrable (fun z : Fin (k + 1) → α ↦ ((Finset.univ.filter fun i : Fin (k + 1) ↦
      z ∘ Equiv.swap i (Fin.last k) ∈ E).card : ℝ)) P :=
    Integrable.of_bound hm.aestronglyMeasurable ((k + 1 : ℕ) : ℝ) (Filter.Eventually.of_forall
      fun z ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (k + 1))) _
        : _ ≤ k + 1))
  have hle := integral_mono hint (integrable_const K) hpt
  rw [← perm_swap_integral_eq hP hE, integral_const, probReal_univ, one_smul] at hle
  rw [le_div_iff₀ (by positivity), mul_comm]; exact hle

private lemma measureReal_eq_of_perm_ae_eq {α : Type*} {k : ℕ} [MeasurableSpace α]
    {P : Measure (Fin (k + 1) → α)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (k + 1)))) P)
    {E : Set (Fin (k + 1) → α)} (hE : MeasurableSet E) {K : ℝ}
    (hae : ∀ᵐ z ∂P, ((by classical exact (Finset.univ.filter fun i : Fin (k + 1) ↦
        z ∘ Equiv.swap i (Fin.last k) ∈ E).card : ℕ) : ℝ) = K) :
    P.real E = K / ((k + 1 : ℕ) : ℝ) := by
  rw [eq_div_iff (by positivity), mul_comm, perm_swap_integral_eq hP hE, integral_congr_ae hae,
    integral_const, probReal_univ, one_smul]

private lemma card_upper_rank_le_natFloor {k : ℕ} (r : Fin (k + 1) → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact (Finset.univ.filter fun i : Fin (k + 1) ↦ ((Finset.univ.filter fun j :
      Fin (k + 1) ↦ r i ≤ r j).card : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ α).card) ≤
        ⌊α * ((k + 1 : ℕ) : ℝ)⌋₊ := by
  classical have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  let S := Finset.univ.filter fun i : Fin (k + 1) ↦
    ((Finset.univ.filter fun j : Fin (k + 1) ↦ r i ≤ r j).card : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ α
  refine Nat.le_floor ?_; change (S.card : ℝ) ≤ α * ((k + 1 : ℕ) : ℝ)
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using mul_nonneg hα hpos.le
  · obtain ⟨i₀, hi₀S, hi₀⟩ := S.exists_min_image r hS
    exact (Nat.cast_le.2 (Finset.card_le_card fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hi₀ j hj⟩)).trans ((div_le_iff₀ hpos).1 (Finset.mem_filter.1 hi₀S).2)

private lemma card_upper_rank_gt_of_injective {k : ℕ} {r : Fin (k + 1) → ℝ}
    (hr : Function.Injective r) {α : ℝ} (hα0 : 0 ≤ α) :
    (by classical exact (Finset.univ.filter fun i : Fin (k + 1) ↦ α < ((Finset.univ.filter fun j :
      Fin (k + 1) ↦ r i ≤ r j).card : ℝ) / ((k + 1 : ℕ) : ℝ)).card) =
        (k + 1) - ⌊α * ((k + 1 : ℕ) : ℝ)⌋₊ := by
  classical have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  let ltC : Fin (k + 1) → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin (k + 1) ↦ r j < r i).card
  have hlt_lt : ∀ i, ltC i < k + 1 := fun i ↦ by
    simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (Finset.filter_subset _ _) |>.2 ⟨i, Finset.mem_univ _, by simp⟩)
  have hmono : ∀ a b, r a < r b → ltC a < ltC b := fun a b hlt ↦ Finset.card_lt_card
    (Finset.ssubset_iff_of_subset (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 hj).2.trans hlt⟩) |>.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
      by simp⟩)
  let e : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective (fun i ↦ ⟨ltC i, hlt_lt i⟩)
    (Finite.injective_iff_bijective.1 fun i₁ i₂ h ↦ by_contra fun hne ↦ by
      rcases lt_or_gt_of_ne (hr.ne hne) with hlt | hlt
      · exact (hmono i₁ i₂ hlt).ne (congrArg Fin.val h)
      · exact (hmono i₂ i₁ hlt).ne (congrArg Fin.val h).symm)
  have hcomp : ∀ i : Fin (k + 1), (Finset.univ.filter fun j : Fin (k + 1) ↦ r i ≤ r j).card =
      k + 1 - (e i).val := fun i ↦ by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j ↦ r j < r i)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hsum
    have : (e i).val = ltC i := rfl; dsimp only [ltC] at this; omega
  set m := ⌊α * ((k + 1 : ℕ) : ℝ)⌋₊
  simp_rw [show ∀ i : Fin (k + 1), α < ((Finset.univ.filter fun j : Fin (k + 1) ↦ r i ≤ r j).card :
      ℝ) / ((k + 1 : ℕ) : ℝ) ↔ (e i).val < (k + 1) - m from fun i ↦ by
    rw [lt_div_iff₀ hpos, hcomp i, ← Nat.floor_lt (mul_nonneg hα0 hpos.le)]
    have := (e i).isLt; change m < k + 1 - (e i).val ↔ _; omega]
  exact (Finset.card_bij (fun (i : Fin (k + 1)) _ ↦ (e i).val)
    (fun _ hi ↦ Finset.mem_range.2 (Finset.mem_filter.1 hi).2) (fun _ _ _ _ h ↦ e.injective
    (Fin.ext h)) (fun q hq ↦ ⟨e.symm ⟨q, lt_of_lt_of_le (Finset.mem_range.1 hq) (Nat.sub_le _ _)⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using Finset.mem_range.1 hq⟩, by simp⟩)).trans
    (Finset.card_range _)

private lemma snoc_init_last {α : Type*} {n : ℕ} (Z : Fin (n + 1) → α) :
    Fin.snoc (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)) = Z :=
  funext fun j ↦ Fin.lastCases (by simp [Fin.snoc_last]) (fun i ↦ by simp [Fin.snoc_castSucc]) j

private lemma isProbabilityMeasure_map_of_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → α} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measureReal_map_setOf {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {f : Ω → α} (hf : AEMeasurable f μ) {P : α → Prop}
    (hP : MeasurableSet {a : α | P a}) : (μ.map f).real {a : α | P a} = μ.real {ω | P (f ω)} := by
  rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hf hP]; rfl

private lemma measureReal_prefixLaw_setOf {Ω α : Type*} {k : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {Z : ℕ → Ω → α} (hZ : ∀ j : Fin k, AEMeasurable (Z j.val) μ)
    {P : (Fin k → α) → Prop} (hP : MeasurableSet {z : Fin k → α | P z}) :
    (TauCeti.Probability.prefixLaw μ Z k).real {z | P z} = μ.real {ω | P (fun j ↦ Z j.val ω)} := by
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  exact measureReal_map_setOf (AEMeasurable.of_eval hZ) hP

private lemma isProbabilityMeasure_prefixLaw_of_ae {Ω α : Type*} {k : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : ℕ → Ω → α}
    (hZ : ∀ j : Fin k, AEMeasurable (Z j.val) μ) :
    IsProbabilityMeasure (TauCeti.Probability.prefixLaw μ Z k) := by
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  exact isProbabilityMeasure_map_of_ae μ (AEMeasurable.of_eval hZ)
end PrivateHelpers

/-! ### Full (transductive) conformal prediction -/

section FullConformal
variable {X Y U : Type*} {n : ℕ}
variable (s : Y → U → ℝ) (A : (Fin (n + 1) → X × Y) → (X → U)) (D : Fin n → X × Y) (x_new : X)

/-- Augmented full conformal nonconformity score on `Fin.snoc D (x_new, y)`. -/
def fullConformalScore (y : Y) (j : Fin (n + 1)) : ℝ :=
  let Z : Fin (n + 1) → X × Y := Fin.snoc D (x_new, y); s (Z j).2 (A Z (Z j).1)

/-- Definitional equation for `fullConformalScore`. -/
theorem fullConformalScore_def (y : Y) (j : Fin (n + 1)) : fullConformalScore s A D x_new y j =
    let Z : Fin (n + 1) → X × Y := Fin.snoc D (x_new, y); s (Z j).2 (A Z (Z j).1) := rfl

/-- Evaluation of `fullConformalScore` at a training index `i.castSucc`. -/
@[simp, grind =] theorem fullConformalScore_castSucc (y : Y) (i : Fin n) :
    fullConformalScore s A D x_new y i.castSucc =
      s (D i).2 (A (Fin.snoc D (x_new, y)) (D i).1) := by simp [fullConformalScore_def]

/-- Evaluation of `fullConformalScore` at the terminal test index `Fin.last n`. -/
@[simp, grind =] theorem fullConformalScore_last (y : Y) :
    fullConformalScore s A D x_new y (Fin.last n) = s y (A (Fin.snoc D (x_new, y)) x_new) := by
  simp [fullConformalScore_def]

/-- On `(fun i ↦ Z i.castSucc, Z (Fin.last n))`, `fullConformalScore` equals direct evaluation. -/
theorem fullConformalScore_init_last (Z : Fin (n + 1) → X × Y) (j : Fin (n + 1)) :
    fullConformalScore s A (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 (Z (Fin.last n)).2 j =
      s (Z j).2 (A Z (Z j).1) := by rw [fullConformalScore_def]; dsimp only; rw [snoc_init_last Z]

/-- Full conformal $p$-value `(1 + #{i : R_n ≤ R_i}) / (n + 1)`. -/
noncomputable def fullConformalPValue (y : Y) : ℝ := by
  classical exact ((1 : ℝ) + ((Finset.univ.filter fun i : Fin n ↦ fullConformalScore s A D x_new y
    (Fin.last n) ≤ fullConformalScore s A D x_new y i.castSucc).card : ℝ)) / ((n + 1 : ℕ) : ℝ)

/-- Definitional equation for `fullConformalPValue`. -/
theorem fullConformalPValue_def (y : Y) : fullConformalPValue s A D x_new y = (by classical exact
    ((1 : ℝ) + ((Finset.univ.filter fun i : Fin n ↦ fullConformalScore s A D x_new y (Fin.last n) ≤
      fullConformalScore s A D x_new y i.castSucc).card : ℝ)) / ((n + 1 : ℕ) : ℝ)) := rfl

/-- Full-index rank form of `fullConformalPValue` over `j : Fin (n + 1)`. -/
theorem fullConformalPValue_eq_card_univ_div (y : Y) : fullConformalPValue s A D x_new y = (by
    classical exact ((Finset.univ.filter fun j : Fin (n + 1) ↦ fullConformalScore s A D x_new y
      (Fin.last n) ≤ fullConformalScore s A D x_new y j).card : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  classical rw [fullConformalPValue_def]; congr 1
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc,
    ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Nat.cast_add, Nat.cast_one, add_comm]

/-- Scaled identity `(n + 1) * fullConformalPValue = #{j : R_n ≤ R_j}`. -/
theorem mul_fullConformalPValue_eq_card (y : Y) : ((n + 1 : ℕ) : ℝ) *
    fullConformalPValue s A D x_new y = (by classical exact ((Finset.univ.filter fun j : Fin (n + 1)
      ↦ fullConformalScore s A D x_new y (Fin.last n) ≤
        fullConformalScore s A D x_new y j).card : ℝ)) := by
  rw [fullConformalPValue_eq_card_univ_div, mul_div_cancel₀ _ (by positivity)]

/-- Lower bound `(n + 1)⁻¹ ≤ fullConformalPValue`. -/
theorem one_div_le_fullConformalPValue (y : Y) :
    1 / ((n + 1 : ℕ) : ℝ) ≤ fullConformalPValue s A D x_new y := by
  classical rw [fullConformalPValue_def]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)

/-- `fullConformalPValue` is strictly positive. -/
theorem fullConformalPValue_pos (y : Y) : 0 < fullConformalPValue s A D x_new y :=
  lt_of_lt_of_le (by positivity) (one_div_le_fullConformalPValue s A D x_new y)

/-- `fullConformalPValue` is nonnegative. -/
theorem fullConformalPValue_nonneg (y : Y) : 0 ≤ fullConformalPValue s A D x_new y :=
  (fullConformalPValue_pos ..).le

/-- Upper bound `fullConformalPValue ≤ 1`. -/
theorem fullConformalPValue_le_one (y : Y) : fullConformalPValue s A D x_new y ≤ 1 := by
  classical rw [fullConformalPValue_eq_card_univ_div, div_le_one (by positivity)]
  exact_mod_cast (by simpa [Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) _ : _ ≤ n + 1)

/-- For a constant score, `fullConformalPValue` equals `1`. -/
@[simp] theorem fullConformalPValue_const_score (c : ℝ) (y : Y) :
    fullConformalPValue (fun _ _ ↦ c) A D x_new y = 1 := by
  classical rw [fullConformalPValue_eq_card_univ_div]
  simp only [fullConformalScore_def, le_refl, Finset.filter_true, Finset.card_univ,
    Fintype.card_fin]; exact div_self (by positivity)

/-- Full conformal prediction region `{y : Y | α < fullConformalPValue s A D x_new y}`. -/
def fullConformalRegion (α : ℝ) : Set Y := {y : Y | α < fullConformalPValue s A D x_new y}

/-- Definitional equation for `fullConformalRegion`. -/
theorem fullConformalRegion_def (α : ℝ) :
    fullConformalRegion s A D x_new α = {y : Y | α < fullConformalPValue s A D x_new y} := rfl

/-- Membership characterization for `fullConformalRegion`. -/
@[simp, grind =] theorem mem_fullConformalRegion_iff (α : ℝ) (y : Y) :
    y ∈ fullConformalRegion s A D x_new α ↔ α < fullConformalPValue s A D x_new y := Iff.rfl

/-- For `α ≤ 0`, `fullConformalRegion` is `Set.univ`. -/
theorem fullConformalRegion_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    fullConformalRegion s A D x_new α = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ lt_of_le_of_lt hα (fullConformalPValue_pos ..)

/-- For `1 ≤ α`, `fullConformalRegion` is empty. -/
theorem fullConformalRegion_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    fullConformalRegion s A D x_new α = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ↦ not_lt_of_ge ((fullConformalPValue_le_one ..).trans hα)

/-- Full conformal prediction regions are antitone in `α`. -/
theorem fullConformalRegion_anti : Antitone (fullConformalRegion s A D x_new) :=
  fun _ _ h _ hy ↦ lt_of_le_of_lt h hy

private lemma fullConformalPValue_init_last (Z : Fin (n + 1) → X × Y) :
    fullConformalPValue s A (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 (Z (Fin.last n)).2 =
      (by classical exact ((Finset.univ.filter fun j : Fin (n + 1) ↦ s (Z (Fin.last n)).2
        (A Z (Z (Fin.last n)).1) ≤ s (Z j).2 (A Z (Z j).1)).card : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  classical rw [fullConformalPValue_eq_card_univ_div]; simp_rw [fullConformalScore_init_last]

private lemma fullConformalPValue_comp_swap {s : Y → U → ℝ} {A : (Fin (n + 1) → X × Y) → (X → U)}
    (hA : IsPermSymmetric A) (Z : Fin (n + 1) → X × Y) (k : Fin (n + 1)) :
    let Z' := Z ∘ Equiv.swap k (Fin.last n)
    fullConformalPValue s A (fun i : Fin n ↦ Z' i.castSucc) (Z' (Fin.last n)).1
      (Z' (Fin.last n)).2 = (by classical exact ((Finset.univ.filter fun j : Fin (n + 1) ↦
        s (Z k).2 (A Z (Z k).1) ≤ s (Z j).2 (A Z (Z j).1)).card : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  classical dsimp only; let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap k (Fin.last n)
  rw [fullConformalPValue_init_last]; congr 1
  exact_mod_cast Finset.card_bij (fun (j : Fin (n + 1)) _ ↦ τ j)
    (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa only [Function.comp_apply, hA τ Z, τ, Equiv.swap_apply_right] using
        (Finset.mem_filter.1 hj).2⟩) (fun _ _ _ _ h ↦ τ.injective h)
    (fun j hj ↦ ⟨τ j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa only [Function.comp_apply, hA τ Z, τ, Equiv.swap_apply_right, Equiv.swap_apply_self]
        using (Finset.mem_filter.1 hj).2⟩, Equiv.swap_apply_self k (Fin.last n) j⟩)
end FullConformal

section FullConformalCoverage
variable {X Y U : Type*} {n : ℕ} [MeasurableSpace X] [MeasurableSpace Y]
variable {s : Y → U → ℝ} {A : (Fin (n + 1) → X × Y) → (X → U)}
variable {P : Measure (Fin (n + 1) → X × Y)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Joint measurability of `s` and `A` implies measurability of each realized score. -/
theorem measurable_fullConformalScore_of_uncurry [MeasurableSpace U]
    (hs : Measurable (Function.uncurry s)) (hA : Measurable (Function.uncurry A))
    (j : Fin (n + 1)) : Measurable fun Z : Fin (n + 1) → X × Y ↦ s (Z j).2 (A Z (Z j).1) :=
  hs.comp ((measurable_snd.comp (measurable_pi_apply j)).prodMk
    (hA.comp (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply j)))))

private lemma measurable_fullConformalPValue_eval
    (hscore : ∀ j : Fin (n + 1), Measurable fun Z : Fin (n + 1) → X × Y ↦
      s (Z j).2 (A Z (Z j).1)) : Measurable fun Z : Fin (n + 1) → X × Y ↦ fullConformalPValue s A
      (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 (Z (Fin.last n)).2 := by
  classical simp_rw [fullConformalPValue_init_last]
  exact ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (measurable_card_filter_fin fun j ↦
    measurableSet_le (hscore (Fin.last n)) (hscore j))).div_const _

private lemma measurableSet_fullConformal_mem (hscore : ∀ j : Fin (n + 1),
    Measurable fun Z : Fin (n + 1) → X × Y ↦ s (Z j).2 (A Z (Z j).1)) (α : ℝ) :
    MeasurableSet {Z : Fin (n + 1) → X × Y | (Z (Fin.last n)).2 ∈ fullConformalRegion s A
      (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α} :=
  measurableSet_lt measurable_const (measurable_fullConformalPValue_eval hscore)

/-- Grid lower coverage `1 - ⌊α * (n + 1)⌋₊ / (n + 1)` of full conformal prediction. -/
theorem measureReal_mem_fullConformalRegion_ge_sub_div_natFloor [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1)))) P) (hA : IsPermSymmetric A)
    (hscore : ∀ j : Fin (n + 1), Measurable fun Z : Fin (n + 1) → X × Y ↦ s (Z j).2 (A Z (Z j).1))
    {α : ℝ} (hα : 0 ≤ α) : 1 - (⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      P.real {Z : Fin (n + 1) → X × Y | (Z (Fin.last n)).2 ∈ fullConformalRegion s A
        (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α} := by
  classical
  let E_fail : Set (Fin (n + 1) → X × Y) := {Z | fullConformalPValue s A
    (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 (Z (Fin.last n)).2 ≤ α}
  have hE : MeasurableSet E_fail :=
    measurableSet_le (measurable_fullConformalPValue_eval hscore) measurable_const
  have hcompl : {Z : Fin (n + 1) → X × Y | (Z (Fin.last n)).2 ∈ fullConformalRegion s A
      (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α} = E_failᶜ := by ext Z; simp [E_fail]
  have hfail : P.real E_fail ≤ (⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    refine measureReal_le_of_perm_bound hP hE fun Z ↦ ?_
    simp_rw [show ∀ k : Fin (n + 1), Z ∘ Equiv.swap k (Fin.last n) ∈ E_fail ↔
      ((Finset.univ.filter fun j : Fin (n + 1) ↦ s (Z k).2 (A Z (Z k).1) ≤
        s (Z j).2 (A Z (Z j).1)).card : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ α from fun k ↦ by
      change fullConformalPValue _ _ _ _ _ ≤ α ↔ _; rw [fullConformalPValue_comp_swap hA Z k]]
    exact_mod_cast card_upper_rank_le_natFloor (fun j ↦ s (Z j).2 (A Z (Z j).1)) hα
  rw [hcompl, probReal_compl_eq_one_sub hE]; linarith

/-- Distribution-free finite-sample lower coverage `1 - α` of full conformal prediction. -/
theorem measureReal_mem_fullConformalRegion_ge [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1)))) P) (hA : IsPermSymmetric A)
    (hscore : ∀ j : Fin (n + 1), Measurable fun Z : Fin (n + 1) → X × Y ↦ s (Z j).2 (A Z (Z j).1))
    {α : ℝ} (hα : 0 ≤ α) : 1 - α ≤ P.real {Z : Fin (n + 1) → X × Y | (Z (Fin.last n)).2 ∈
      fullConformalRegion s A (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α} := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hfl : (⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ α :=
    (div_le_iff₀ hpos).2 (Nat.floor_le (mul_nonneg hα hpos.le))
  linarith [measureReal_mem_fullConformalRegion_ge_sub_div_natFloor hP hA hscore hα]

/-- Exchangeable-family lower coverage corollary for full conformal prediction. -/
theorem measureReal_mem_fullConformalRegion_ge_of_exchangeableFamily [IsProbabilityMeasure μ]
    {Z : Fin (n + 1) → Ω → X × Y} (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hZ : ∀ j : Fin (n + 1), AEMeasurable (Z j) μ) (hA : IsPermSymmetric A)
    (hscore : ∀ j : Fin (n + 1), Measurable fun z : Fin (n + 1) → X × Y ↦ s (z j).2 (A z (z j).1))
    {α : ℝ} (hα : 0 ≤ α) : 1 - α ≤ μ.real {ω : Ω | (Z (Fin.last n) ω).2 ∈
      fullConformalRegion s A (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} := by
  have hmap := AEMeasurable.of_eval hZ; have := isProbabilityMeasure_map_of_ae μ hmap
  rw [← measureReal_map_setOf hmap (measurableSet_fullConformal_mem hscore α)]
  exact measureReal_mem_fullConformalRegion_ge
    (isGroupInvariantLaw_domMulAct_map_of_exchangeableFamily hexch hZ) hA hscore hα

/-- Prefix-law lower coverage corollary for a sequence satisfying `ExchangeableAt μ Z (n + 1)`. -/
theorem measureReal_mem_fullConformalRegion_ge_of_exchangeable [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X × Y} (hexch : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ : ∀ j : Fin (n + 1), AEMeasurable (Z j.val) μ) (hA : IsPermSymmetric A)
    (hscore : ∀ j : Fin (n + 1), Measurable fun z : Fin (n + 1) → X × Y ↦ s (z j).2 (A z (z j).1))
    {α : ℝ} (hα : 0 ≤ α) : 1 - α ≤ μ.real {ω : Ω |
      (Z n ω).2 ∈ fullConformalRegion s A (fun i : Fin n ↦ Z i.val ω) (Z n ω).1 α} := by
  have := isProbabilityMeasure_prefixLaw_of_ae μ hZ
  exact (measureReal_mem_fullConformalRegion_ge (isGroupInvariantLaw_domMulAct_prefixLaw hexch hZ)
    hA hscore hα).trans_eq (measureReal_prefixLaw_setOf hZ (measurableSet_fullConformal_mem hscore
      α))

/-- Exact distinct-score calibration of full conformal prediction for `α ∈ [0, 1]`. -/
theorem measureReal_mem_fullConformalRegion_eq [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1)))) P) (hA : IsPermSymmetric A)
    (hscore : ∀ j : Fin (n + 1), Measurable fun Z : Fin (n + 1) → X × Y ↦ s (Z j).2 (A Z (Z j).1))
    (hinj : ∀ᵐ Z ∂P, Function.Injective fun j : Fin (n + 1) ↦ s (Z j).2 (A Z (Z j).1))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : P.real {Z : Fin (n + 1) → X × Y | (Z (Fin.last n)).2 ∈
      fullConformalRegion s A (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α} =
        1 - (⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  classical have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let E : Set (Fin (n + 1) → X × Y) := {Z | (Z (Fin.last n)).2 ∈ fullConformalRegion s A
    (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α}
  have hm_le : ⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ ≤ n + 1 :=
    Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hα1 hpos.le)
  have hEq : P.real E = (((n + 1 - ⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
    refine measureReal_eq_of_perm_ae_eq hP (E := E) (measurableSet_fullConformal_mem hscore α)
      (hinj.mono fun Z hZ ↦ ?_)
    simp_rw [show ∀ k : Fin (n + 1), Z ∘ Equiv.swap k (Fin.last n) ∈ E ↔
      α < ((Finset.univ.filter fun j : Fin (n + 1) ↦ s (Z k).2 (A Z (Z k).1) ≤
        s (Z j).2 (A Z (Z j).1)).card : ℝ) / ((n + 1 : ℕ) : ℝ) from fun k ↦ by
      change α < fullConformalPValue _ _ _ _ _ ↔ _; rw [fullConformalPValue_comp_swap hA Z k]]
    exact_mod_cast card_upper_rank_gt_of_injective hZ hα0
  rw [hEq, Nat.cast_sub hm_le, sub_div, div_self hpos.ne']

/-- Distinct-score upper coverage bound `1 - α + (n + 1)⁻¹` for full conformal prediction. -/
theorem measureReal_mem_fullConformalRegion_le [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1)))) P) (hA : IsPermSymmetric A)
    (hscore : ∀ j : Fin (n + 1), Measurable fun Z : Fin (n + 1) → X × Y ↦ s (Z j).2 (A Z (Z j).1))
    (hinj : ∀ᵐ Z ∂P, Function.Injective fun j : Fin (n + 1) ↦ s (Z j).2 (A Z (Z j).1))
    {α : ℝ} (hα1 : α ≤ 1) : P.real {Z : Fin (n + 1) → X × Y | (Z (Fin.last n)).2 ∈
      fullConformalRegion s A (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α} ≤
        1 - α + 1 / ((n + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rcases le_or_gt 0 α with hα0 | hαneg
  · rw [measureReal_mem_fullConformalRegion_eq hP hA hscore hinj hα0 hα1]
    have hdiv : α - 1 / ((n + 1 : ℕ) : ℝ) ≤ (⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpos, sub_mul, one_div_mul_cancel hpos.ne']
      linarith [Nat.lt_floor_add_one (α * ((n + 1 : ℕ) : ℝ))]
    linarith
  · have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith [measureReal_le_one (μ := P) (s := {Z : Fin (n + 1) → X × Y | (Z (Fin.last n)).2 ∈
      fullConformalRegion s A (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α})]

/-- Exchangeable-family distinct-score upper coverage corollary for full conformal prediction. -/
theorem measureReal_mem_fullConformalRegion_le_of_exchangeableFamily [IsProbabilityMeasure μ]
    {Z : Fin (n + 1) → Ω → X × Y} (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hZ : ∀ j : Fin (n + 1), AEMeasurable (Z j) μ) (hA : IsPermSymmetric A)
    (hscore : ∀ j : Fin (n + 1), Measurable fun z : Fin (n + 1) → X × Y ↦ s (z j).2 (A z (z j).1))
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun j : Fin (n + 1) ↦
      s (Z j ω).2 (A (fun i ↦ Z i ω) (Z j ω).1)) {α : ℝ} (hα1 : α ≤ 1) :
    μ.real {ω : Ω | (Z (Fin.last n) ω).2 ∈ fullConformalRegion s A
      (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} ≤ 1 - α + 1 / ((n + 1 : ℕ) : ℝ) := by
  have hmap := AEMeasurable.of_eval hZ; have := isProbabilityMeasure_map_of_ae μ hmap
  rw [← measureReal_map_setOf hmap (measurableSet_fullConformal_mem hscore α)]
  exact measureReal_mem_fullConformalRegion_le
    (isGroupInvariantLaw_domMulAct_map_of_exchangeableFamily hexch hZ) hA hscore
    ((ae_map_iff hmap (measurableSet_injective_fin hscore)).2 hinj) hα1

/-- Prefix-law distinct-score upper coverage corollary for `ExchangeableAt μ Z (n + 1)`. -/
theorem measureReal_mem_fullConformalRegion_le_of_exchangeable [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X × Y} (hexch : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ : ∀ j : Fin (n + 1), AEMeasurable (Z j.val) μ) (hA : IsPermSymmetric A)
    (hscore : ∀ j : Fin (n + 1), Measurable fun z : Fin (n + 1) → X × Y ↦ s (z j).2 (A z (z j).1))
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun j : Fin (n + 1) ↦
      s (Z j.val ω).2 (A (fun i : Fin (n + 1) ↦ Z i.val ω) (Z j.val ω).1)) {α : ℝ} (hα1 : α ≤ 1) :
    μ.real {ω : Ω | (Z n ω).2 ∈ fullConformalRegion s A (fun i : Fin n ↦ Z i.val ω) (Z n ω).1 α} ≤
      1 - α + 1 / ((n + 1 : ℕ) : ℝ) := by
  have := isProbabilityMeasure_prefixLaw_of_ae μ hZ
  have hinj' : ∀ᵐ z ∂TauCeti.Probability.prefixLaw μ Z (n + 1),
      Function.Injective fun j : Fin (n + 1) ↦ s (z j).2 (A z (z j).1) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    exact (ae_map_iff (AEMeasurable.of_eval hZ) (measurableSet_injective_fin hscore)).2 hinj
  exact (measureReal_prefixLaw_setOf hZ (measurableSet_fullConformal_mem hscore α)).symm.trans_le
    (measureReal_mem_fullConformalRegion_le (isGroupInvariantLaw_domMulAct_prefixLaw hexch hZ)
      hA hscore hinj' hα1)
end FullConformalCoverage

/-! ### Inductive (split) conformal prediction -/

section SplitConformal
variable {X Y U : Type*} {n_cal : ℕ}
variable (s : Y → U → ℝ) (f_hat : X → U) (D_cal : Fin n_cal → X × Y) (x_new : X)
/-- Split (inductive) conformal $p$-value for `f_hat : X → U` and calibration `D_cal`. -/
noncomputable def splitConformalPValue (y : Y) : ℝ := by
  classical exact ((1 : ℝ) + ((Finset.univ.filter fun i : Fin n_cal ↦
    s y (f_hat x_new) ≤ s (D_cal i).2 (f_hat (D_cal i).1)).card : ℝ)) / ((n_cal + 1 : ℕ) : ℝ)

/-- Definitional equation for `splitConformalPValue`. -/
theorem splitConformalPValue_def (y : Y) : splitConformalPValue s f_hat D_cal x_new y = (by
    classical exact ((1 : ℝ) + ((Finset.univ.filter fun i : Fin n_cal ↦ s y (f_hat x_new) ≤
      s (D_cal i).2 (f_hat (D_cal i).1)).card : ℝ)) / ((n_cal + 1 : ℕ) : ℝ)) := rfl

/-- Split conformal $p$-values equal constant-learner full conformal $p$-values. -/
theorem splitConformalPValue_eq_fullConformalPValue (y : Y) : splitConformalPValue s f_hat D_cal
    x_new y = fullConformalPValue s (fun _ : Fin (n_cal + 1) → X × Y ↦ f_hat) D_cal x_new y := by
  classical simp [splitConformalPValue_def, fullConformalPValue_def]

/-- Lower bound `(n_cal + 1)⁻¹ ≤ splitConformalPValue`. -/
theorem one_div_le_splitConformalPValue (y : Y) : 1 / ((n_cal + 1 : ℕ) : ℝ) ≤
    splitConformalPValue s f_hat D_cal x_new y :=
  (splitConformalPValue_eq_fullConformalPValue ..).symm ▸ one_div_le_fullConformalPValue ..

/-- `splitConformalPValue` is strictly positive. -/
theorem splitConformalPValue_pos (y : Y) : 0 < splitConformalPValue s f_hat D_cal x_new y :=
  (splitConformalPValue_eq_fullConformalPValue ..).symm ▸ fullConformalPValue_pos ..

/-- Upper bound `splitConformalPValue ≤ 1`. -/
theorem splitConformalPValue_le_one (y : Y) : splitConformalPValue s f_hat D_cal x_new y ≤ 1 :=
  (splitConformalPValue_eq_fullConformalPValue ..).symm ▸ fullConformalPValue_le_one ..

/-- Split (inductive) conformal prediction region `{y | α < splitConformalPValue ... y}`. -/
def splitConformalRegion (α : ℝ) : Set Y := {y : Y | α < splitConformalPValue s f_hat D_cal x_new y}

/-- Definitional equation for `splitConformalRegion`. -/
theorem splitConformalRegion_def (α : ℝ) : splitConformalRegion s f_hat D_cal x_new α =
    {y : Y | α < splitConformalPValue s f_hat D_cal x_new y} := rfl

/-- Membership characterization for `splitConformalRegion`. -/
@[simp, grind =] theorem mem_splitConformalRegion_iff (α : ℝ) (y : Y) :
    y ∈ splitConformalRegion s f_hat D_cal x_new α ↔
      α < splitConformalPValue s f_hat D_cal x_new y := Iff.rfl

/-- Split conformal regions equal constant-learner full conformal regions. -/
theorem splitConformalRegion_eq_fullConformalRegion (α : ℝ) : splitConformalRegion s f_hat D_cal
    x_new α = fullConformalRegion s (fun _ : Fin (n_cal + 1) → X × Y ↦ f_hat) D_cal x_new α := by
  ext y; simp [splitConformalPValue_eq_fullConformalPValue]
end SplitConformal

section SplitConformalCoverage
variable {X Y U : Type*} {n_cal : ℕ} [MeasurableSpace X] [MeasurableSpace Y]
variable {s : Y → U → ℝ} {f_hat : X → U} {P : Measure (Fin (n_cal + 1) → X × Y)}
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure Ω}
/-- Grid lower coverage of split conformal prediction for a fixed predictor `f_hat`. -/
theorem measureReal_mem_splitConformalRegion_ge_sub_div_natFloor [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n_cal + 1)))) P)
    (hscore : Measurable fun z : X × Y ↦ s z.2 (f_hat z.1)) {α : ℝ} (hα : 0 ≤ α) :
    1 - (⌊α * ((n_cal + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n_cal + 1 : ℕ) : ℝ) ≤ P.real {Z : Fin (n_cal + 1) →
      X × Y | (Z (Fin.last n_cal)).2 ∈ splitConformalRegion s f_hat (fun i : Fin n_cal ↦
        Z i.castSucc) (Z (Fin.last n_cal)).1 α} := by
  simp_rw [splitConformalRegion_eq_fullConformalRegion]
  exact measureReal_mem_fullConformalRegion_ge_sub_div_natFloor hP (isPermSymmetric_const _)
    (fun j ↦ hscore.comp (measurable_pi_apply j)) hα

/-- Distribution-free finite-sample lower coverage `1 - α` of split conformal prediction. -/
theorem measureReal_mem_splitConformalRegion_ge [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n_cal + 1)))) P)
    (hscore : Measurable fun z : X × Y ↦ s z.2 (f_hat z.1)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {Z : Fin (n_cal + 1) → X × Y | (Z (Fin.last n_cal)).2 ∈ splitConformalRegion s
      f_hat (fun i : Fin n_cal ↦ Z i.castSucc) (Z (Fin.last n_cal)).1 α} := by
  simp_rw [splitConformalRegion_eq_fullConformalRegion]
  exact measureReal_mem_fullConformalRegion_ge hP (isPermSymmetric_const _)
    (fun j ↦ hscore.comp (measurable_pi_apply j)) hα

/-- Exact distinct-score calibration of split conformal prediction for `α ∈ [0, 1]`. -/
theorem measureReal_mem_splitConformalRegion_eq [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n_cal + 1)))) P)
    (hscore : Measurable fun z : X × Y ↦ s z.2 (f_hat z.1))
    (hinj : ∀ᵐ Z ∂P, Function.Injective fun j : Fin (n_cal + 1) ↦ s (Z j).2 (f_hat (Z j).1))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : P.real {Z : Fin (n_cal + 1) → X × Y |
      (Z (Fin.last n_cal)).2 ∈ splitConformalRegion s f_hat (fun i : Fin n_cal ↦ Z i.castSucc)
        (Z (Fin.last n_cal)).1 α} = 1 - (⌊α * ((n_cal + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n_cal + 1 : ℕ) :
      ℝ) := by
  simp_rw [splitConformalRegion_eq_fullConformalRegion]
  exact measureReal_mem_fullConformalRegion_eq hP (isPermSymmetric_const _)
    (fun j ↦ hscore.comp (measurable_pi_apply j)) hinj hα0 hα1

/-- Distinct-score upper coverage `1 - α + (n_cal + 1)⁻¹` of split conformal prediction. -/
theorem measureReal_mem_splitConformalRegion_le [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n_cal + 1)))) P)
    (hscore : Measurable fun z : X × Y ↦ s z.2 (f_hat z.1))
    (hinj : ∀ᵐ Z ∂P, Function.Injective fun j : Fin (n_cal + 1) ↦ s (Z j).2 (f_hat (Z j).1))
    {α : ℝ} (hα1 : α ≤ 1) : P.real {Z : Fin (n_cal + 1) → X × Y | (Z (Fin.last n_cal)).2 ∈
      splitConformalRegion s f_hat (fun i : Fin n_cal ↦ Z i.castSucc) (Z (Fin.last n_cal)).1 α} ≤
        1 - α + 1 / ((n_cal + 1 : ℕ) : ℝ) := by
  simp_rw [splitConformalRegion_eq_fullConformalRegion]
  exact measureReal_mem_fullConformalRegion_le hP (isPermSymmetric_const _)
    (fun j ↦ hscore.comp (measurable_pi_apply j)) hinj hα1

/-- Exchangeable-family lower coverage corollary for split conformal prediction. -/
theorem measureReal_mem_splitConformalRegion_ge_of_exchangeableFamily [IsProbabilityMeasure μ]
    {Z : Fin (n_cal + 1) → Ω → X × Y} (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hZ : ∀ j : Fin (n_cal + 1), AEMeasurable (Z j) μ)
    (hscore : Measurable fun z : X × Y ↦ s z.2 (f_hat z.1)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ μ.real {ω : Ω | (Z (Fin.last n_cal) ω).2 ∈ splitConformalRegion s f_hat
      (fun i : Fin n_cal ↦ Z i.castSucc ω) (Z (Fin.last n_cal) ω).1 α} := by
  simp_rw [splitConformalRegion_eq_fullConformalRegion]
  exact measureReal_mem_fullConformalRegion_ge_of_exchangeableFamily hexch hZ
    (isPermSymmetric_const _) (fun j ↦ hscore.comp (measurable_pi_apply j)) hα

/-- Exchangeable-family distinct-score upper coverage corollary for split conformal prediction. -/
theorem measureReal_mem_splitConformalRegion_le_of_exchangeableFamily [IsProbabilityMeasure μ]
    {Z : Fin (n_cal + 1) → Ω → X × Y} (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hZ : ∀ j : Fin (n_cal + 1), AEMeasurable (Z j) μ)
    (hscore : Measurable fun z : X × Y ↦ s z.2 (f_hat z.1))
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun j : Fin (n_cal + 1) ↦ s (Z j ω).2 (f_hat (Z j ω).1))
    {α : ℝ} (hα1 : α ≤ 1) : μ.real {ω : Ω | (Z (Fin.last n_cal) ω).2 ∈ splitConformalRegion s f_hat
      (fun i : Fin n_cal ↦ Z i.castSucc ω) (Z (Fin.last n_cal) ω).1 α} ≤
        1 - α + 1 / ((n_cal + 1 : ℕ) : ℝ) := by
  simp_rw [splitConformalRegion_eq_fullConformalRegion]
  exact measureReal_mem_fullConformalRegion_le_of_exchangeableFamily hexch hZ
    (isPermSymmetric_const _) (fun j ↦ hscore.comp (measurable_pi_apply j)) hinj hα1

private lemma measurableSet_splitConformal_joint {A_train : T → X → U}
    (hscore : Measurable fun p : T × (X × Y) ↦ s p.2.2 (A_train p.1 p.2.1)) (α : ℝ) :
    MeasurableSet {p : T × (Fin (n_cal + 1) → X × Y) | (p.2 (Fin.last n_cal)).2 ∈
      splitConformalRegion s (A_train p.1) (fun i : Fin n_cal ↦ p.2 i.castSucc)
        (p.2 (Fin.last n_cal)).1 α} := by
  classical
  have hc : ∀ j : Fin (n_cal + 1), Measurable fun p : T × (Fin (n_cal + 1) → X × Y) ↦
      s (p.2 j).2 (A_train p.1 (p.2 j).1) := fun j ↦
    hscore.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact measurableSet_lt measurable_const ((measurable_const.add ((measurable_from_top
    (f := (Nat.cast : ℕ → ℝ))).comp (measurable_card_filter_fin fun i ↦
      measurableSet_le (hc (Fin.last n_cal)) (hc i.castSucc)))).div_const _)

private lemma measurableSet_splitConformal_injective {A_train : T → X → U}
    (hscore : Measurable fun p : T × (X × Y) ↦ s p.2.2 (A_train p.1 p.2.1)) :
    MeasurableSet {p : T × (Fin (n_cal + 1) → X × Y) | Function.Injective fun j : Fin (n_cal + 1) ↦
      s (p.2 j).2 (A_train p.1 (p.2 j).1)} :=
  measurableSet_injective_fin (α := T × (Fin (n_cal + 1) → X × Y)) fun j ↦
    hscore.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

private lemma prod_measureReal_setOf_eq_integral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {P : α → β → Prop} (hP : MeasurableSet {p : α × β | P p.1 p.2}) :
    (μ.prod ν).real {p : α × β | P p.1 p.2} = ∫ a, ν.real {b | P a b} ∂μ ∧
      Integrable (fun a ↦ ν.real {b | P a b}) μ := by
  have hm : Measurable fun a ↦ ν.real {b | P a b} :=
    (measurable_measure_prodMk_left hP).ennreal_toReal
  refine ⟨?_, Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)⟩
  rw [Measure.real, Measure.prod_apply hP, ← integral_toReal (measurable_measure_prodMk_left
    hP).aemeasurable (Filter.Eventually.of_forall fun _ ↦ measure_lt_top ν _)]; rfl

/-- Joint training–calibration–test lower coverage (product law) for split conformal prediction. -/
theorem measureReal_prod_mem_splitConformalRegion_ge {A_train : T → X → U} {P_train : Measure T}
    [IsProbabilityMeasure P_train] {P_cal : Measure (Fin (n_cal + 1) → X × Y)}
    [IsProbabilityMeasure P_cal]
    (hP_cal : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n_cal + 1)))) P_cal)
    (hscore : Measurable fun p : T × (X × Y) ↦ s p.2.2 (A_train p.1 p.2.1)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (P_train.prod P_cal).real {p : T × (Fin (n_cal + 1) → X × Y) |
      (p.2 (Fin.last n_cal)).2 ∈ splitConformalRegion s (A_train p.1)
        (fun i : Fin n_cal ↦ p.2 i.castSucc) (p.2 (Fin.last n_cal)).1 α} := by
  obtain ⟨hton, hint⟩ := prod_measureReal_setOf_eq_integral (μ := P_train) (ν := P_cal)
    (P := fun d Z ↦ (Z (Fin.last n_cal)).2 ∈ splitConformalRegion s (A_train d)
      (fun i : Fin n_cal ↦ Z i.castSucc) (Z (Fin.last n_cal)).1 α)
    (measurableSet_splitConformal_joint hscore α)
  rw [hton, show 1 - α = ∫ _ : T, (1 - α) ∂P_train by rw [integral_const, probReal_univ, one_smul]]
  exact integral_mono (integrable_const _) hint fun d ↦ measureReal_mem_splitConformalRegion_ge
    hP_cal (hscore.comp (measurable_const.prodMk measurable_id)) hα

/-- Joint training–calibration–test upper coverage (product law) for split conformal prediction. -/
theorem measureReal_prod_mem_splitConformalRegion_le {A_train : T → X → U} {P_train : Measure T}
    [IsProbabilityMeasure P_train] {P_cal : Measure (Fin (n_cal + 1) → X × Y)}
    [IsProbabilityMeasure P_cal]
    (hP_cal : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n_cal + 1)))) P_cal)
    (hscore : Measurable fun p : T × (X × Y) ↦ s p.2.2 (A_train p.1 p.2.1))
    (hinj : ∀ᵐ p ∂(P_train.prod P_cal), Function.Injective fun j : Fin (n_cal + 1) ↦
      s (p.2 j).2 (A_train p.1 (p.2 j).1)) {α : ℝ} (hα1 : α ≤ 1) :
    (P_train.prod P_cal).real {p : T × (Fin (n_cal + 1) → X × Y) | (p.2 (Fin.last n_cal)).2 ∈
      splitConformalRegion s (A_train p.1) (fun i : Fin n_cal ↦ p.2 i.castSucc)
        (p.2 (Fin.last n_cal)).1 α} ≤ 1 - α + 1 / ((n_cal + 1 : ℕ) : ℝ) := by
  obtain ⟨hton, hint⟩ := prod_measureReal_setOf_eq_integral (μ := P_train) (ν := P_cal)
    (P := fun d Z ↦ (Z (Fin.last n_cal)).2 ∈ splitConformalRegion s (A_train d)
      (fun i : Fin n_cal ↦ Z i.castSucc) (Z (Fin.last n_cal)).1 α)
    (measurableSet_splitConformal_joint hscore α)
  rw [hton, show 1 - α + 1 / ((n_cal + 1 : ℕ) : ℝ) = ∫ _ : T, (1 - α + 1 / ((n_cal + 1 : ℕ) : ℝ))
    ∂P_train by rw [integral_const, probReal_univ, one_smul]]
  exact integral_mono_ae hint (integrable_const _) (((Measure.ae_prod_iff_ae_ae
    (measurableSet_splitConformal_injective hscore)).1 hinj).mono fun d hd ↦
      measureReal_mem_splitConformalRegion_le hP_cal
        (hscore.comp (measurable_const.prodMk measurable_id)) hd hα1)

/-- Joint training–calibration–test lower coverage under `IndepFun` for split conformal. -/
theorem measureReal_indepFun_mem_splitConformalRegion_ge [IsProbabilityMeasure μ]
    {D_train : Ω → T} (hD : AEMeasurable D_train μ) {Z_cal : Fin (n_cal + 1) → Ω → X × Y}
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z_cal)
    (hZ : ∀ j : Fin (n_cal + 1), AEMeasurable (Z_cal j) μ)
    (hindep : IndepFun D_train (fun ω j ↦ Z_cal j ω) μ) {A_train : T → X → U}
    (hscore : Measurable fun p : T × (X × Y) ↦ s p.2.2 (A_train p.1 p.2.1)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ μ.real {ω : Ω | (Z_cal (Fin.last n_cal) ω).2 ∈ splitConformalRegion s
      (A_train (D_train ω)) (fun i : Fin n_cal ↦ Z_cal i.castSucc ω)
        (Z_cal (Fin.last n_cal) ω).1 α} := by
  have hZm := AEMeasurable.of_eval hZ; have := isProbabilityMeasure_map_of_ae μ hD
  have := isProbabilityMeasure_map_of_ae μ hZm
  rw [← measureReal_map_setOf (hD.prodMk hZm) (measurableSet_splitConformal_joint hscore α),
    hindep.map_prod_eq_prod_map_map hD hZm]
  exact measureReal_prod_mem_splitConformalRegion_ge
    (isGroupInvariantLaw_domMulAct_map_of_exchangeableFamily hexch hZ) hscore hα

/-- Joint training–calibration–test upper coverage under `IndepFun` with distinct scores. -/
theorem measureReal_indepFun_mem_splitConformalRegion_le [IsProbabilityMeasure μ]
    {D_train : Ω → T} (hD : AEMeasurable D_train μ) {Z_cal : Fin (n_cal + 1) → Ω → X × Y}
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z_cal)
    (hZ : ∀ j : Fin (n_cal + 1), AEMeasurable (Z_cal j) μ)
    (hindep : IndepFun D_train (fun ω j ↦ Z_cal j ω) μ) {A_train : T → X → U}
    (hscore : Measurable fun p : T × (X × Y) ↦ s p.2.2 (A_train p.1 p.2.1))
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun j : Fin (n_cal + 1) ↦
      s (Z_cal j ω).2 (A_train (D_train ω) (Z_cal j ω).1)) {α : ℝ} (hα1 : α ≤ 1) :
    μ.real {ω : Ω | (Z_cal (Fin.last n_cal) ω).2 ∈ splitConformalRegion s (A_train (D_train ω))
      (fun i : Fin n_cal ↦ Z_cal i.castSucc ω) (Z_cal (Fin.last n_cal) ω).1 α} ≤
        1 - α + 1 / ((n_cal + 1 : ℕ) : ℝ) := by
  have hZm := AEMeasurable.of_eval hZ; have := isProbabilityMeasure_map_of_ae μ hD
  have := isProbabilityMeasure_map_of_ae μ hZm; have hprod := hindep.map_prod_eq_prod_map_map hD hZm
  rw [← measureReal_map_setOf (hD.prodMk hZm) (measurableSet_splitConformal_joint hscore α), hprod]
  exact measureReal_prod_mem_splitConformalRegion_le
    (isGroupInvariantLaw_domMulAct_map_of_exchangeableFamily hexch hZ) hscore (by
      rw [← hprod]; exact (ae_map_iff (hD.prodMk hZm) (measurableSet_splitConformal_injective
        hscore)).2 hinj) hα1
end SplitConformalCoverage

/-! ### Continuous calibration and sharpness of permutation symmetry -/

section Witnesses
/-- Non-symmetric first-coordinate memorization rule `D ↦ (fun _ ↦ (D 0).2)`. -/
def firstSamplePredictor {k : ℕ} (D : Fin (k + 1) → ℝ × ℝ) (_ : ℝ) : ℝ := (D 0).2

/-- Definitional equation for `firstSamplePredictor`. -/
theorem firstSamplePredictor_def {k : ℕ} (D : Fin (k + 1) → ℝ × ℝ) (x : ℝ) :
    firstSamplePredictor D x = (D 0).2 := rfl

/-- Pointwise evaluation of `firstSamplePredictor`. -/
@[simp, grind =] theorem firstSamplePredictor_apply {k : ℕ} (D : Fin (k + 1) → ℝ × ℝ) (x : ℝ) :
    firstSamplePredictor D x = (D 0).2 := rfl

/-- For `k + 2 ≥ 2`, `firstSamplePredictor` is not permutation-symmetric. -/
theorem not_isPermSymmetric_firstSamplePredictor {k : ℕ} :
    ¬ IsPermSymmetric (firstSamplePredictor (k := k + 1)) := fun h ↦ by
  simpa using congrFun (h (Equiv.swap 0 1) (Function.update (fun _ ↦ (0, 0)) 0 (0, 1))) 0

private lemma uniformMeasure_zero_one_singleton (c : ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 {c} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]

private lemma uniformProd_pair_null {S : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hS : MeasurableSet S)
    (hsec : ∀ a : ℝ × ℝ, ∀ x' : ℝ,
      TauCeti.Probability.uniformMeasure 0 1 {y : ℝ | (a, (x', y)) ∈ S} = 0) :
    let μ₀ := (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
    (μ₀.prod μ₀) S = 0 := by
  intro μ₀; rw [Measure.prod_apply hS]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun a ↦ ?_)
  change μ₀ (Prod.mk a ⁻¹' S) = 0; rw [Measure.prod_apply (measurable_prodMk_left hS)]
  exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x' ↦ hsec a x')

/-- Exact distinct-score calibration witness on product uniform data with `|y - x|`. -/
theorem conformalUniformAbsResidual_exact_coverage (n : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let μ₀ := (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
    let P := Measure.pi fun _ : Fin (n + 1) ↦ μ₀
    let s : ℝ → ℝ → ℝ := fun y u ↦ |y - u|
    P.real {Z : Fin (n + 1) → ℝ × ℝ | (Z (Fin.last n)).2 ∈ splitConformalRegion s id
        (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α} =
      1 - (⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) ∧
      1 - α ≤ P.real {Z : Fin (n + 1) → ℝ × ℝ | (Z (Fin.last n)).2 ∈ splitConformalRegion s id
        (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α} ∧
      P.real {Z : Fin (n + 1) → ℝ × ℝ | (Z (Fin.last n)).2 ∈ splitConformalRegion s id
        (fun i : Fin n ↦ Z i.castSucc) (Z (Fin.last n)).1 α} ≤
        1 - α + 1 / ((n + 1 : ℕ) : ℝ) := by
  intro μ₀ P s; have hP := isGroupInvariantLaw_domMulAct_pi (n := n + 1) μ₀
  have hs : Measurable fun z : ℝ × ℝ ↦ s z.2 (id z.1) :=
    continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)
  have hS : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | |p.1.2 - p.1.1| = |p.2.2 - p.2.1|} :=
    measurableSet_eq_fun (hs.comp measurable_fst) (hs.comp measurable_snd)
  have hpair : (μ₀.prod μ₀) {p | |p.1.2 - p.1.1| = |p.2.2 - p.2.1|} = 0 :=
    uniformProd_pair_null hS fun a x' ↦ measure_mono_null
      (t := ({x' + |a.2 - a.1|} : Set ℝ) ∪ {x' - |a.2 - a.1|}) (fun y hy ↦ by
        rcases eq_or_eq_neg_of_abs_eq (Eq.symm hy) with h | h <;> [left; right] <;>
          (simp only [Set.mem_singleton_iff]; dsimp at h; linarith))
      (measure_union_null (uniformMeasure_zero_one_singleton _)
        (uniformMeasure_zero_one_singleton _))
  have hinj : ∀ᵐ Z ∂P, Function.Injective fun j : Fin (n + 1) ↦ s (Z j).2 (id (Z j).1) := by
    refine ((ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_) : ∀ᵐ Z ∂P, ∀ i j : Fin (n + 1),
      i ≠ j → |(Z i).2 - (Z i).1| ≠ |(Z j).2 - (Z j).1|).mono fun _ hZ i j heq ↦
        by_contra fun hij ↦ hZ i j hij heq
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
    · let e : Fin 2 ↪ Fin (n + 1) := ⟨![i, j], fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp [hij, Ne.symm hij] at hab ⊢⟩
      have h0 : P {Z | |(Z i).2 - (Z i).1| = |(Z j).2 - (Z j).1|} = 0 :=
        (((MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ₀)).comp
          (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (n + 1) ↦ μ₀)
            e)).measure_preimage hS.nullMeasurableSet).trans hpair
      exact (ae_iff.2 (by simpa [Set.compl_def] using h0)).mono fun _ h _ ↦ h
  exact ⟨measureReal_mem_splitConformalRegion_eq hP hs hinj hα0 hα1,
    measureReal_mem_splitConformalRegion_ge hP hs hα0,
    measureReal_mem_splitConformalRegion_le hP hs hinj hα1⟩

/-- Sharpness of permutation symmetry: `firstSamplePredictor` gives exact coverage `0` at `1/2`. -/
theorem fullConformal_firstSamplePredictor_coverage_eq_zero :
    let μ₀ := (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
    let P := Measure.pi fun _ : Fin 2 ↦ μ₀
    let s : ℝ → ℝ → ℝ := fun y u ↦ |y - u|
    P.real {Z : Fin 2 → ℝ × ℝ | (Z (Fin.last 1)).2 ∈ fullConformalRegion s firstSamplePredictor
      (fun i : Fin 1 ↦ Z i.castSucc) (Z (Fin.last 1)).1 (1 / 2)} = 0 := by
  classical intro μ₀ P s
  have hsub : {Z : Fin 2 → ℝ × ℝ | (Z (Fin.last 1)).2 ∈ fullConformalRegion s firstSamplePredictor
      (fun i : Fin 1 ↦ Z i.castSucc) (Z (Fin.last 1)).1 (1 / 2)} ⊆
      {Z : Fin 2 → ℝ × ℝ | (Z 1).2 = (Z 0).2} := fun Z hZ ↦ by
    simp only [Set.mem_ofPred_eq, mem_fullConformalRegion_iff, fullConformalPValue_def] at hZ
    simp_rw [fullConformalScore_init_last] at hZ; by_contra hne
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ |(Z (Fin.last 1)).2 - (Z 0).2| ≤
        |(Z i.castSucc).2 - (Z 0).2|) = ∅ := Finset.filter_eq_empty_iff.2 fun i _ ↦ by
      rw [Fin.eq_zero i]; simpa using abs_pos.2 (sub_ne_zero.2 hne)
    change (1 / 2 : ℝ) < (1 + ((Finset.univ.filter fun i : Fin 1 ↦ |(Z (Fin.last 1)).2 - (Z 0).2|
      ≤ |(Z i.castSucc).2 - (Z 0).2|).card : ℝ)) / ((1 + 1 : ℕ) : ℝ) at hZ
    rw [hfilt] at hZ; norm_num at hZ
  have hS : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.2 = p.1.2} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_fst)
  rw [Measure.real, measure_mono_null hsub (((MeasureTheory.measurePreserving_piFinTwo
    (fun _ : Fin 2 ↦ μ₀)).measure_preimage hS.nullMeasurableSet).trans (uniformProd_pair_null hS
      fun a _ ↦ uniformMeasure_zero_one_singleton a.2)), ENNReal.toReal_zero]

/-- Negative witness: non-symmetric rule violates `1 - α` coverage on exchangeable data. -/
theorem exists_not_isPermSymmetric_fullConformal_coverage_lt :
    ∃ (P : Measure (Fin 2 → ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (s : ℝ → ℝ → ℝ) (A : (Fin 2 → ℝ × ℝ) → (ℝ → ℝ)) (α : ℝ),
      IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin 2))) P ∧ ¬ IsPermSymmetric A ∧
      0 ≤ α ∧ α < 1 ∧ P.real {Z : Fin 2 → ℝ × ℝ | (Z (Fin.last 1)).2 ∈ fullConformalRegion s A
        (fun i : Fin 1 ↦ Z i.castSucc) (Z (Fin.last 1)).1 α} < 1 - α := by
  let μ₀ := (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
  refine ⟨Measure.pi fun _ : Fin 2 ↦ μ₀, inferInstance, fun y u ↦ |y - u|, firstSamplePredictor,
    1 / 2, isGroupInvariantLaw_domMulAct_pi μ₀, not_isPermSymmetric_firstSamplePredictor,
    by norm_num, by norm_num, by rw [fullConformal_firstSamplePredictor_coverage_eq_zero]; norm_num⟩
end Witnesses

end ProbabilityTheory
