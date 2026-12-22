module

public import PaperLib.Probability.EmpiricalProcess.Generalization

/-!
# Oscillation-Based Rademacher Generalization Inequalities

Sharp non-asymptotic Rademacher concentration and PAC generalization inequalities for
interval-bounded (`[a, b]`-valued and `[0, 1]`-valued) pointwise-separable function classes,
following Boucheron, Bousquet, and Lugosi (2005, Theorem 3.2).

Unlike uniform-norm bounds routed through `absPopulationRademacherComplexity` under `0 ∈ ℱ` (which
lose a factor of `2` in the sub-Gaussian fluctuation term on `[0, 1]`-valued classes), combining
one-sided Gini–Vapnik–Chervonenkis symmetrization (`integral_empiricalSupExcess_le_two_mul_of_bdd`),
oscillation McDiarmid concentration (`measureReal_empiricalSupExcess_sub_ge_le_of_osc` with
width `b - a`), and negation invariance (`populationRademacherComplexity_neg`) yields the exact
`(b - a) * √(log (2 / δ) / (2 * n))` confidence term without assuming `0 ∈ ℱ` or `-ℱ = ℱ`.

## Main declarations

- `ProbabilityTheory.populationRademacherComplexity_neg`,
  `ProbabilityTheory.measurable_empiricalSupDiscrepancy_of_pointwiseDense`,
  `ProbabilityTheory.measurable_empiricalSupExcess_of_pointwiseDense`,
  `ProbabilityTheory.empiricalSupDiscrepancy_eq_max_empiricalSupExcess_of_osc`:
  negation invariance of one-sided population Rademacher complexity, product Borel measurability on
  pointwise-separable bounded classes, and two-sided discrepancy decomposition into `ℱ` and `-ℱ`.
- `ProbabilityTheory.measureReal_empiricalSupExcess_ge_two_mul_rad_add_le_of_mem_Icc`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_ge_two_mul_rad_add_le_of_mem_Icc`:
  one-sided and two-sided oscillation McDiarmid–symmetrization tail bounds on `[a, b]`-valued
  pointwise-separable classes.
- `ProbabilityTheory.measureReal_empiricalSupExcess_le_two_mul_rad_add_ge_of_mem_Icc`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_of_mem_Icc`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_fin_of_mem_Icc`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_le_two_mul_rad_add_ge_unit`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_unit`:
  high-probability oscillation Rademacher confidence bounds on `[a, b]` and `[0, 1]`, including
  the degenerate case `a = b`.
- `ProbabilityTheory.populationRademacherComplexity_singleton_one_lt_abs`,
  `ProbabilityTheory.absPopulationRademacherComplexity_singleton_one_fin_one`,
  `ProbabilityTheory.exists_oscillation_rademacher_pac_witness`:
  constant-class sharpness separating `populationRademacherComplexity` from
  `absPopulationRademacherComplexity`, and a concrete non-symmetric `[0, 1]`-valued parametric
  example not containing `0`.

## References

* Gang Li, Wendi Yu, Yao Yao, Wei Tong, Yingbin Liang, et al., *A Retention-Centric Framework
  for Continual Learning with Guaranteed Model Developmental Safety*, arXiv:2410.03955 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Negation Invariance, Pointwise-Separable Measurability, and Excess Decomposition -/
section ExcessDecomposition

/-- Pointwise negation preserves one-sided population Rademacher complexity:
$\mathfrak{R}_{\kappa, P}(-\mathcal{F}) = \mathfrak{R}_{\kappa, P}(\mathcal{F})$. -/
theorem populationRademacherComplexity_neg {α : Type*} [MeasurableSpace α]
    (κ : Type*) [Fintype κ] (P : Measure α) (ℱ : Set (α → ℝ)) :
    populationRademacherComplexity κ P ((-·) '' ℱ) = populationRademacherComplexity κ P ℱ := by
  simp_rw [populationRademacherComplexity_def, empiricalRademacherComplexity_neg]

/-- Product Borel measurability of `empiricalSupDiscrepancy` on uniformly bounded
pointwise-separable measurable classes. -/
theorem measurable_empiricalSupDiscrepancy_of_pointwiseDense {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) :
    Measurable (empiricalSupDiscrepancy P ℱ : (κ → α) → ℝ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have heq : (empiricalSupDiscrepancy P ℱ : (κ → α) → ℝ) = empiricalSupDiscrepancy P ℱ₀ :=
    funext fun x ↦ empiricalSupDiscrepancy_eq_of_pointwiseDense P hsub hmeas hbdd hlim x
  rw [heq]
  exact measurable_empiricalSupDiscrepancy P hcnt fun f hf ↦ hmeas f (hsub hf)

/-- Product Borel measurability of `empiricalSupExcess` on uniformly bounded pointwise-separable
measurable classes. -/
theorem measurable_empiricalSupExcess_of_pointwiseDense {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) :
    Measurable (empiricalSupExcess P ℱ : (κ → α) → ℝ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have heq : (empiricalSupExcess P ℱ : (κ → α) → ℝ) = empiricalSupExcess P ℱ₀ :=
    funext fun x ↦ empiricalSupExcess_eq_of_pointwiseDense P hsub hmeas hbdd hlim x
  rw [heq]
  exact measurable_empiricalSupExcess P hcnt fun f hf ↦ hmeas f (hsub hf)

/-- For any class of `P`-integrable functions with pairwise oscillation at most `B` on a nonempty
sample index `κ`, the two-sided empirical supremum discrepancy equals the maximum of the one-sided
empirical supremum excesses over `ℱ` and `-ℱ`. -/
theorem empiricalSupDiscrepancy_eq_max_empiricalSupExcess_of_osc {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hint : ∀ f ∈ ℱ, Integrable f P) {B : ℝ} (hosc : ∀ f ∈ ℱ, ∀ u v : α, |f u - f v| ≤ B)
    (x : κ → α) :
    empiricalSupDiscrepancy P ℱ x =
      max (empiricalSupExcess P ℱ x) (empiricalSupExcess P ((-·) '' ℱ) x) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hint_neg : ∀ g ∈ (-·) '' ℱ, Integrable g P := by
      rintro _ ⟨f, hf, rfl⟩; exact (hint f hf).neg
    have hosc_neg : ∀ g ∈ (-·) '' ℱ, ∀ u v : α, |g u - g v| ≤ B := by
      rintro _ ⟨f, hf, rfl⟩ u v
      dsimp only [Pi.neg_apply]
      rw [show -f u - -f v = -(f u - f v) by ring, abs_neg]
      exact hosc f hf u v
    have hbdd_disc := bddAbove_empiricalSupDiscrepancy_of_osc P hint hosc x
    have hbdd_pos := bddAbove_empiricalSupExcess_of_osc P hint hosc x
    have hbdd_neg := bddAbove_empiricalSupExcess_of_osc P hint_neg hosc_neg x
    refine le_antisymm ?_ (max_le (empiricalSupExcess_le_empiricalSupDiscrepancy hne hbdd_disc) ?_)
    · rw [empiricalSupDiscrepancy_def]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      refine abs_le'.mpr ⟨(le_empiricalSupExcess hbdd_pos hf).trans (le_max_left _ _), ?_⟩
      have hneg_eq : -(empiricalExpectation x f - ∫ a, f a ∂P) =
          empiricalExpectation x (-f) - ∫ a, (-f) a ∂P := by
        rw [Pi.neg_def, empiricalExpectation_neg, integral_neg]; ring
      rw [hneg_eq]
      exact (le_empiricalSupExcess hbdd_neg (mem_image_of_mem _ hf)).trans (le_max_right _ _)
    · rw [empiricalSupExcess_le_iff (hne.image _) hbdd_neg]
      rintro _ ⟨f, hf, rfl⟩
      have hneg_eq : empiricalExpectation x (-f) - ∫ a, (-f) a ∂P =
          -(empiricalExpectation x f - ∫ a, f a ∂P) := by
        rw [Pi.neg_def, empiricalExpectation_neg, integral_neg]; ring
      rw [hneg_eq]
      exact (neg_le_abs _).trans (abs_sub_le_empiricalSupDiscrepancy hbdd_disc hf)

end ExcessDecomposition

/-! ### 2. Oscillation-Based Rademacher Tail and PAC Generalization Bounds -/
section OscillationPAC

private lemma abs_le_max_abs_of_mem_Icc {a b y : ℝ} (hy : y ∈ Icc a b) :
    |y| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [hy.1, neg_abs_le a, le_max_left |a| |b|],
    (hy.2.trans (le_abs_self b)).trans (le_max_right |a| |b|)⟩

private lemma osc_le_sub_of_mem_Icc {a b u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    |u - v| ≤ b - a :=
  abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

private lemma measureReal_compl_ge_one_sub_osc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  have hun : 1 ≤ μ.real A + μ.real B := (probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

/-- One-sided Boucheron–Bousquet–Lugosi oscillation Rademacher tail bound on `[a, b]`-valued
pointwise-separable classes (`a < b`), attaining McDiarmid exponent `-2 |κ| t² / (b - a)²`. -/
theorem measureReal_empiricalSupExcess_ge_two_mul_rad_add_le_of_mem_Icc {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {a b : ℝ} (hab : a < b) (hbdd : ∀ f ∈ ℱ, ∀ z, f z ∈ Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ P).real
        {x : κ → α | 2 * populationRademacherComplexity κ P ℱ + t ≤ empiricalSupExcess P ℱ x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := (abs_nonneg a).trans (le_max_left _ _)
  have hM_bdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ M := fun f hf z ↦ abs_le_max_abs_of_mem_Icc (hbdd f hf z)
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hM₀ : ∀ f ∈ ℱ₀, ∀ z, |f z| ≤ M := fun f hf ↦ hM_bdd f (hsub hf)
  have hint₀ : ∀ f ∈ ℱ₀, Integrable f P := fun f hf ↦
    Integrable.of_bound (hm₀ f hf).aestronglyMeasurable M
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hM₀ f hf z))
  have hosc₀ : ∀ f ∈ ℱ₀, ∀ u v : α, |f u - f v| ≤ b - a := fun f hf u v ↦
    osc_le_sub_of_mem_Icc (hbdd f (hsub hf) u) (hbdd f (hsub hf) v)
  have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := κ) P hcnt hm₀ hM hM₀
  have hmc := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := κ) P hcnt hm₀ hint₀
    (sub_pos.mpr hab) hosc₀ ht
  have heq_exc := empiricalSupExcess_eq_of_pointwiseDense (κ := κ) P hsub hmeas hM_bdd hlim
  have heq_rad := populationRademacherComplexity_eq_of_pointwiseDense P κ hsub hM_bdd hlim
  have hset : {x : κ → α |
      2 * populationRademacherComplexity κ P ℱ + t ≤ empiricalSupExcess P ℱ x} ⊆
      {x : κ → α | t ≤ empiricalSupExcess P ℱ₀ x -
        ∫ y, empiricalSupExcess P ℱ₀ y ∂Measure.pi (fun _ : κ ↦ P)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, heq_exc, heq_rad] at hx ⊢
    linarith
  exact (measureReal_mono hset).trans hmc

/-- Two-sided Boucheron–Bousquet–Lugosi oscillation Rademacher tail bound on `[a, b]`-valued
pointwise-separable classes (`a < b`), attaining `2 * exp (-2 |κ| t² / (b - a)²)` without
requiring `0 ∈ ℱ` or `-ℱ = ℱ`. -/
theorem measureReal_empiricalSupDiscrepancy_ge_two_mul_rad_add_le_of_mem_Icc {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {a b : ℝ} (hab : a < b) (hbdd : ∀ f ∈ ℱ, ∀ z, f z ∈ Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ P).real
        {x : κ → α |
          2 * populationRademacherComplexity κ P ℱ + t ≤ empiricalSupDiscrepancy P ℱ x} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  let M : ℝ := max |a| |b|
  have hint : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦
    Integrable.of_bound (hmeas f hf).aestronglyMeasurable M
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (abs_le_max_abs_of_mem_Icc (hbdd f hf z)))
  have hosc : ∀ f ∈ ℱ, ∀ u v : α, |f u - f v| ≤ b - a := fun f hf u v ↦
    osc_le_sub_of_mem_Icc (hbdd f hf u) (hbdd f hf v)
  have hpos := measureReal_empiricalSupExcess_ge_two_mul_rad_add_le_of_mem_Icc (κ := κ) P hsep
    hmeas hab hbdd ht
  have hmeas_neg : ∀ g ∈ (-·) '' ℱ, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact (hmeas f hf).neg
  have hbdd_neg : ∀ g ∈ (-·) '' ℱ, ∀ z, g z ∈ Icc (-b) (-a) := by
    rintro _ ⟨f, hf, rfl⟩ z
    exact ⟨neg_le_neg (hbdd f hf z).2, neg_le_neg (hbdd f hf z).1⟩
  have hneg := measureReal_empiricalSupExcess_ge_two_mul_rad_add_le_of_mem_Icc (κ := κ) P hsep.neg
    hmeas_neg (neg_lt_neg hab) hbdd_neg ht
  rw [populationRademacherComplexity_neg, show -a - -b = b - a by ring] at hneg
  have hset : {x : κ → α |
      2 * populationRademacherComplexity κ P ℱ + t ≤ empiricalSupDiscrepancy P ℱ x} ⊆
      {x : κ → α | 2 * populationRademacherComplexity κ P ℱ + t ≤ empiricalSupExcess P ℱ x} ∪
        {x : κ → α |
          2 * populationRademacherComplexity κ P ℱ + t ≤ empiricalSupExcess P ((-·) '' ℱ) x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq,
      empiricalSupDiscrepancy_eq_max_empiricalSupExcess_of_osc P hint hosc x, le_max_iff] at hx
    exact hx
  exact ((measureReal_mono hset).trans (measureReal_union_le _ _)).trans
    ((add_le_add hpos hneg).trans_eq (by ring))

private lemma const_class_excess_and_rad_zero {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} {a : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, f z ∈ Icc a a) :
    (∀ x : κ → α, empiricalSupExcess P ℱ x = 0) ∧
      (∀ x : κ → α, empiricalSupDiscrepancy P ℱ x = 0) ∧
      populationRademacherComplexity κ P ℱ = 0 := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨fun _ ↦ empiricalSupExcess_empty P _, fun _ ↦ empiricalSupDiscrepancy_empty P _,
      populationRademacherComplexity_empty κ P⟩
  · have hconst : ∀ f ∈ ℱ, f = fun _ ↦ a := fun f hf ↦
      funext fun z ↦ le_antisymm (hbdd f hf z).2 (hbdd f hf z).1
    have hℱ_eq : ℱ = {fun _ ↦ a} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hconst f₀ hf₀ ▸ hf₀, hconst⟩
    rw [hℱ_eq]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, populationRademacherComplexity_singleton κ P _⟩
    · rw [empiricalSupExcess_singleton, empiricalExpectation_const, integral_const, probReal_univ,
        one_smul, sub_self]
    · rw [empiricalSupDiscrepancy_singleton, empiricalExpectation_const, integral_const,
        probReal_univ, one_smul, sub_self, abs_zero]

/-- High-probability one-sided oscillation Rademacher confidence bound on `[a, b]`-valued
pointwise-separable classes (`a ≤ b`, including the degenerate case `a = b`). -/
theorem measureReal_empiricalSupExcess_le_two_mul_rad_add_ge_of_mem_Icc {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {a b : ℝ} (hab : a ≤ b) (hbdd : ∀ f ∈ ℱ, ∀ z, f z ∈ Icc a b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | empiricalSupExcess P ℱ x ≤
        2 * populationRademacherComplexity κ P ℱ +
          (b - a) * √(Real.log (1 / δ) / (2 * (Fintype.card κ : ℝ)))} := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨hexc0, _, hrad0⟩ := const_class_excess_and_rad_zero (κ := κ) P hbdd
    have huniv : {x : κ → α | empiricalSupExcess P ℱ x ≤
        2 * populationRademacherComplexity κ P ℱ +
          (a - a) * √(Real.log (1 / δ) / (2 * (Fintype.card κ : ℝ)))} = univ := by
      ext x; simp [hexc0 x, hrad0]
    rw [huniv, probReal_univ]; linarith
  · let t : ℝ := (b - a) * √(Real.log (1 / δ) / (2 * (Fintype.card κ : ℝ)))
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    have ht_nn : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)
    have hexp : Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / (b - a) ^ 2) = δ := by
      have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
      have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
      have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab_lt).ne'
      have harg : -2 * (Fintype.card κ : ℝ) * t ^ 2 / (b - a) ^ 2 = -Real.log (1 / δ) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
        field_simp
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]; field_simp
    exact measureReal_compl_ge_one_sub_osc
      (fun x _ ↦ (le_total (empiricalSupExcess P ℱ x) _).elim Or.inl Or.inr)
      ((measureReal_empiricalSupExcess_ge_two_mul_rad_add_le_of_mem_Icc (κ := κ) P hsep hmeas
        hab_lt hbdd ht_nn).trans_eq hexp)

/-- High-probability two-sided oscillation Rademacher confidence bound on `[a, b]`-valued
pointwise-separable classes (`a ≤ b`, including the degenerate case `a = b`), giving confidence
term `(b - a) * √(log (2 / δ) / (2 * |κ|))`. -/
theorem measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_of_mem_Icc {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {a b : ℝ} (hab : a ≤ b) (hbdd : ∀ f ∈ ℱ, ∀ z, f z ∈ Icc a b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | empiricalSupDiscrepancy P ℱ x ≤
        2 * populationRademacherComplexity κ P ℱ +
          (b - a) * √(Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)))} := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨_, hdisc0, hrad0⟩ := const_class_excess_and_rad_zero (κ := κ) P hbdd
    have huniv : {x : κ → α | empiricalSupDiscrepancy P ℱ x ≤
        2 * populationRademacherComplexity κ P ℱ +
          (a - a) * √(Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)))} = univ := by
      ext x; simp [hdisc0 x, hrad0]
    rw [huniv, probReal_univ]; linarith
  · let t : ℝ := (b - a) * √(Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)))
    have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    have ht_nn : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)
    have hexp : 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / (b - a) ^ 2) = δ := by
      have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
      have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
      have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab_lt).ne'
      have harg : -2 * (Fintype.card κ : ℝ) * t ^ 2 / (b - a) ^ 2 = -Real.log (2 / δ) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
        field_simp
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]; field_simp
    exact measureReal_compl_ge_one_sub_osc
      (fun x _ ↦ (le_total (empiricalSupDiscrepancy P ℱ x) _).elim Or.inl Or.inr)
      ((measureReal_empiricalSupDiscrepancy_ge_two_mul_rad_add_le_of_mem_Icc (κ := κ) P hsep hmeas
        hab_lt hbdd ht_nn).trans_eq hexp)

/-- Sample-size `Fin n` (`0 < n`) specialization of the two-sided `[a, b]` oscillation Rademacher
confidence bound. -/
theorem measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_fin_of_mem_Icc {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {a b : ℝ} (hab : a ≤ b) (hbdd : ∀ f ∈ ℱ, ∀ z, f z ∈ Icc a b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupDiscrepancy P ℱ x ≤
        2 * populationRademacherComplexity (Fin n) P ℱ +
          (b - a) * √(Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [Fintype.card_fin] using
    measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_of_mem_Icc (κ := Fin n) P hsep hmeas
      hab hbdd hδ hδ1

/-- Sharp one-sided Rademacher confidence bound for `[0, 1]`-valued pointwise-separable classes on
`Fin n` (`0 < n`), matching Boucheron–Bousquet–Lugosi (2005, Theorem 3.2). -/
theorem measureReal_empiricalSupExcess_le_two_mul_rad_add_ge_unit {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hbdd : ∀ f ∈ ℱ, ∀ z, f z ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupExcess P ℱ x ≤
        2 * populationRademacherComplexity (Fin n) P ℱ +
          √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [Fintype.card_fin, sub_zero, one_mul] using
    measureReal_empiricalSupExcess_le_two_mul_rad_add_ge_of_mem_Icc (κ := Fin n) P hsep hmeas
      zero_le_one hbdd hδ hδ1

/-- Sharp two-sided Rademacher confidence bound for `[0, 1]`-valued pointwise-separable classes on
`Fin n` (`0 < n`), giving exact `2 * populationRademacherComplexity (Fin n) P ℱ +
√(log (2 / δ) / (2 * n))` without requiring `0 ∈ ℱ` or `-ℱ = ℱ`. -/
theorem measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_unit {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hbdd : ∀ f ∈ ℱ, ∀ z, f z ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupDiscrepancy P ℱ x ≤
        2 * populationRademacherComplexity (Fin n) P ℱ +
          √(Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  simpa only [sub_zero, one_mul] using
    measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_fin_of_mem_Icc P hn hsep hmeas
      zero_le_one hbdd hδ hδ1

end OscillationPAC

/-! ### 3. Sharpness Separation and Concrete Examples -/
section Examples

/-- Sharpness separation on the `[0, 1]`-valued constant singleton class `{(1 : α → ℝ)}`:
`populationRademacherComplexity` vanishes identically for every `n`, whereas
`absPopulationRademacherComplexity` is strictly positive for every `0 < n`. -/
theorem populationRademacherComplexity_singleton_one_lt_abs {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    (∀ f ∈ ({(1 : α → ℝ)} : Set (α → ℝ)), ∀ z, f z ∈ Icc (0 : ℝ) 1) ∧
      populationRademacherComplexity (Fin n) P ({(1 : α → ℝ)} : Set (α → ℝ)) = 0 ∧
      0 < absPopulationRademacherComplexity (Fin n) P ({(1 : α → ℝ)} : Set (α → ℝ)) := by
  refine ⟨by rintro _ rfl _; exact ⟨zero_le_one, le_rfl⟩,
    populationRademacherComplexity_singleton (Fin n) P _, ?_⟩
  let _ := Classical.decEq (Fin n)
  let c : ℝ := absRademacherComplexity ({(1 : Fin n → ℝ)} : Set (Fin n → ℝ))
  have hc_eq : ∀ x : Fin n → α,
      absEmpiricalRademacherComplexity ({(1 : α → ℝ)} : Set (α → ℝ)) x = c := fun x ↦ by
    rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity, image_singleton]; rfl
  have hpop_eq : absPopulationRademacherComplexity (Fin n) P ({(1 : α → ℝ)} : Set (α → ℝ)) = c := by
    rw [absPopulationRademacherComplexity_def]
    simp_rw [hc_eq]
    rw [integral_const, probReal_univ, one_smul]
  rw [hpop_eq]
  dsimp only [c]
  rw [absRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  refine div_pos ?_ hcard_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine Finset.sum_pos' (fun ε _ ↦ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _)
    ⟨fun _ : Fin n ↦ (1 : ℤˣ), Finset.mem_univ _, ?_⟩
  simp only [image_singleton, csSup_singleton, Fintype.card_fin, Units.val_one, Int.cast_one,
    Pi.one_apply, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel₀ hn_ne, abs_one]
  exact zero_lt_one

/-- Exact unit-sample value `absPopulationRademacherComplexity (Fin 1) P {(1 : α → ℝ)} = 1`. -/
theorem absPopulationRademacherComplexity_singleton_one_fin_one {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] :
    absPopulationRademacherComplexity (Fin 1) P ({(1 : α → ℝ)} : Set (α → ℝ)) = 1 := by
  rw [absPopulationRademacherComplexity_def]
  have h1 : ∀ x : Fin 1 → α,
      absEmpiricalRademacherComplexity ({(1 : α → ℝ)} : Set (α → ℝ)) x = 1 := fun x ↦
    (absEmpiricalRademacherComplexity_singleton_one_counterexample univ x).2.2
  simp_rw [h1]
  rw [integral_const, probReal_univ, one_smul]

/-- Concrete `[0, 1]`-valued parametric example on `ℝ` equipped with
`TauCeti.Probability.rademacherMeasure`: the continuous class
`θ ↦ (1 + θ * max (-1) (min 1 ·)) / 2` over `θ ∈ [-1, 1]` satisfies neither `0 ∈ ℱ` nor
`-ℱ = ℱ`, has strictly positive empirical Rademacher complexity on `Fin 4`, and satisfies the
`[0, 1]` oscillation Rademacher PAC bound. -/
theorem exists_oscillation_rademacher_pac_witness :
    Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      let ℱ : Set (ℝ → ℝ) :=
        (fun θ z ↦ (1 + θ * max (-1 : ℝ) (min 1 z)) / 2) '' Icc (-1 : ℝ) 1
      HasCountablePointwiseDense ℱ ∧ (0 : ℝ → ℝ) ∉ ℱ ∧ (-·) '' ℱ ≠ ℱ ∧
        0 < empiricalRademacherComplexity ℱ (fun _ : Fin 4 ↦ (1 : ℝ)) ∧
        1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure).real
          {x : Fin 4 → ℝ |
            empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure ℱ x ≤
              2 * populationRademacherComplexity (Fin 4) TauCeti.Probability.rademacherMeasure ℱ +
                √(Real.log (2 / (1 / 2 : ℝ)) / (2 * (4 : ℝ)))} := by
  let φ : ℝ → ℝ → ℝ := fun θ z ↦ (1 + θ * max (-1 : ℝ) (min 1 z)) / 2
  let ℱ : Set (ℝ → ℝ) := φ '' Icc (-1 : ℝ) 1
  have hsep : HasCountablePointwiseDense ℱ :=
    hasCountablePointwiseDense_image_of_continuous (Icc (-1 : ℝ) 1) φ fun _ ↦
      (continuous_const.add (continuous_id.mul continuous_const)).div_const 2
  have h0_not : (0 : ℝ → ℝ) ∉ ℱ := by
    rintro ⟨θ, _, hθ0⟩
    have hval := congrFun hθ0 0
    norm_num [φ] at hval
  have hnot_sym : (-·) '' ℱ ≠ ℱ := by
    intro hsym
    have hmem : φ 0 ∈ (-·) '' ℱ := hsym.symm ▸ ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    rcases hmem with ⟨_, ⟨θ, _, rfl⟩, hneg⟩
    have hval := congrFun hneg 0
    norm_num [φ] at hval
  have hmeas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨θ, _, rfl⟩
    exact (measurable_const.add
      (measurable_const.mul (measurable_const.max (measurable_const.min measurable_id)))).div_const
      2
  have hbdd : ∀ f ∈ ℱ, ∀ z, f z ∈ Icc (0 : ℝ) 1 := by
    rintro _ ⟨θ, hθ, rfl⟩ z
    have hcz : |max (-1 : ℝ) (min 1 z)| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hprod : |θ * max (-1 : ℝ) (min 1 z)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr hθ) hcz (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [abs_le] at hprod
    exact ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hrad_pos : 0 < empiricalRademacherComplexity ℱ (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    let _ := Classical.decEq (Fin 4)
    rw [empiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin 4 → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
    refine div_pos ?_ hcard_pos
    let x₀ : Fin 4 → ℝ := fun _ ↦ 1
    have hb_sup : ∀ ε : Fin 4 → ℤˣ, BddAbove
        ((fun f : ℝ → ℝ ↦ (Fintype.card (Fin 4) : ℝ)⁻¹ *
          ∑ i, ((ε i : ℤ) : ℝ) * f (x₀ i)) '' ℱ) := fun ε ↦ by
      refine ⟨1, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : |f 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hbdd f hf 1).1], (hbdd f hf 1).2⟩
      have hterm : ∀ i : Fin 4, |((ε i : ℤ) : ℝ) * f (x₀ i)| ≤ 1 := fun i ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, x₀, hf1]
      calc (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ i : Fin 4, ((ε i : ℤ) : ℝ) * f (x₀ i)
          ≤ (4 : ℝ)⁻¹ * ∑ i : Fin 4, |((ε i : ℤ) : ℝ) * f (x₀ i)| := by
            rw [Fintype.card_fin]
            exact mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)) (by norm_num)
        _ ≤ (4 : ℝ)⁻¹ * ∑ _ : Fin 4, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by norm_num)
        _ = 1 := by norm_num
    have hnn_sup : ∀ ε : Fin 4 → ℤˣ, 0 ≤ sSup
        ((fun f : ℝ → ℝ ↦ (Fintype.card (Fin 4) : ℝ)⁻¹ *
          ∑ i, ((ε i : ℤ) : ℝ) * f (x₀ i)) '' ℱ) := fun ε ↦ by
      have hm1 : φ (-1) ∈ ℱ := ⟨-1, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hz : (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * φ (-1) (x₀ i) = 0 := by
        simp [φ, x₀]
      exact hz.symm.le.trans (le_csSup (hb_sup ε) (mem_image_of_mem _ hm1))
    refine Finset.sum_pos' (fun ε _ ↦ hnn_sup ε) ⟨fun _ ↦ 1, Finset.mem_univ _, ?_⟩
    have hp1 : φ 1 ∈ ℱ := ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hv1 : (Fintype.card (Fin 4) : ℝ)⁻¹ *
        ∑ i : Fin 4, (((1 : ℤˣ) : ℤ) : ℝ) * φ 1 (x₀ i) = 1 := by
      norm_num [φ, x₀]
    exact zero_lt_one.trans_le (hv1.symm.le.trans (le_csSup (hb_sup _) (mem_image_of_mem _ hp1)))
  exact ⟨inferInstance, inferInstance, hsep, h0_not, hnot_sym, hrad_pos,
    measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_unit
      TauCeti.Probability.rademacherMeasure (by decide : 0 < 4) hsep hmeas hbdd
      (by norm_num) (by norm_num)⟩

end Examples

end ProbabilityTheory
