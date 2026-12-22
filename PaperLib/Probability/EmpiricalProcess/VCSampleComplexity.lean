module

public import PaperLib.Probability.EmpiricalProcess.Shattering

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import PaperLib.Probability.EmpiricalProcess.Chaining

/-!
# Empirical Frequency, $(\varepsilon, \delta)$-Approximation, and VC Sample Complexity

This module develops distribution-free $(\varepsilon, \delta)$-approximation theory for set
families of finite Vapnik–Chervonenkis dimension via Haussler's sphere-packing bound and dyadic
chaining, proved unconditionally under standard Lean axioms:

1. **Empirical frequency and $(\varepsilon, \delta)$-approximation**:
   - `ProbabilityTheory.empiricalSetFreq`: empirical frequency
     $\hat{\phi}^X(A) = \frac{1}{|\kappa|} \sum_{j \in \kappa} \mathbf{1}_A(X_j)$ of a subset
     $A \subseteq D$ on a finite sample $X : \kappa \to D$.
   - `ProbabilityTheory.IsEmpiricalEpsApprox`: deterministic uniform $\varepsilon$-approximation
     $\sup_{A \in \mathcal{R}} |\phi(A) - \hat{\phi}^X(A)| \le \varepsilon$.
   - `ProbabilityTheory.IsEpsDeltaApprox`: probabilistic $(\varepsilon, \delta)$-approximation of
     $(\mathcal{R}, \phi)$ by an i.i.d. sample of size $k$ drawn from $\phi^{\otimes k}$.
2. **Logarithm-free Vapnik–Chervonenkis Rademacher and uniform discrepancy bounds**:
   - `ProbabilityTheory.HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt`:
     $\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{R}}) \le 48 \sqrt{d / |\kappa|}$
     for $1 \le d$, removing the $\sqrt{\log |\kappa|}$ factor of Sauer–Shelah–Perles + Massart
     by combining Haussler's packing lemma with dyadic subgaussian chaining.
   - `ProbabilityTheory.HasVCDimLe.absPopulationRademacherComplexity_indicatorClass_le_sqrt`,
     `ProbabilityTheory.HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_le_sqrt`, and
     `HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le_of_sqrt`:
     population Rademacher bound $48\sqrt{d/|\kappa|}$, expected uniform discrepancy bound
     $96\sqrt{d/|\kappa|}$, and non-asymptotic McDiarmid Gaussian tail bound
     $\exp(-2|\kappa|t^2)$.
3. **Vapnik–Chervonenkis sample complexity bound**:
   - `ProbabilityTheory.vcSampleComplexityConst`: explicit universal sample complexity constant
     $c = 4 \cdot 96^2 = 36864 > 0$.
   - `ProbabilityTheory.HasVCDimLe.isEpsDeltaApprox_of_vcSampleComplexity` and
     `ProbabilityTheory.exists_vc_sample_complexity_bound`: for any countable family $\mathcal{R}$
     of measurable subsets of $D$ with `HasVCDimLe ℛ d` ($1 \le d$), any probability measure $\phi$
     on $D$, and $\varepsilon, \delta \in (0, 1)$, every sample size
     $k \ge \frac{c}{\varepsilon^2}(d + \ln\frac{1}{\delta})$ gives an
     $(\varepsilon, \delta)$-approximation of $(\mathcal{R}, \phi)$.
4. **Non-vacuity and sharpness witnesses**:
   - `ProbabilityTheory.ratClosedLeftHalfRays`,
     `ProbabilityTheory.isEmpiricalEpsApprox_closedLeftHalfRays_iff_ratClosedLeftHalfRays`, and
     `ProbabilityTheory.isEpsDeltaApprox_closedLeftHalfRays`: non-vacuity witness on
     `closedLeftHalfRays` on $\mathbb{R}$ ($d = 1$) for arbitrary Borel probability measures via
     right-continuity and rational density.
   - `ProbabilityTheory.exists_counterexample_vc_sample_complexity_zero`: concrete $d = 0$
     counterexample on `Bool` showing that the condition $1 \le d$ in the sample complexity bound
     cannot be omitted.

## Literature

- V. N. Vapnik and A. Ya. Chervonenkis, *On the uniform convergence of relative frequencies of
  events to their probabilities*, Theory Probab. Appl. 16 (1971), 264–280.
- M. Talagrand, *Sharper bounds for Gaussian and empirical processes*, Ann. Probab. 22 (1994),
  28–76.
- D. Haussler, *Sphere packing numbers for subsets of the Boolean $n$-cube with bounded
  Vapnik–Chervonenkis dimension*, J. Combin. Theory Ser. A 69 (1995), 217–232.
- Y. Li, P. M. Long, and A. Srinivasan, *Improved bounds on the sample complexity of learning*,
  J. Comput. System Sci. 62 (2001), 516–527.
- M. Riondato and E. Upfal, *Fast approximation of betweenness centrality through sampling*,
  ACM Trans. Knowl. Discov. Data 10 (2016), Art. 39.

## Main declarations

- `ProbabilityTheory.empiricalSetFreq`, `ProbabilityTheory.IsEmpiricalEpsApprox`,
  `ProbabilityTheory.IsEpsDeltaApprox`
- `ProbabilityTheory.HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt`,
  `ProbabilityTheory.HasVCDimLe.absPopulationRademacherComplexity_indicatorClass_le_sqrt`,
  `ProbabilityTheory.HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_le_sqrt`,
  `ProbabilityTheory.HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le_of_sqrt`
- `ProbabilityTheory.vcSampleComplexityConst`,
  `ProbabilityTheory.HasVCDimLe.isEpsDeltaApprox_of_vcSampleComplexity`,
  `ProbabilityTheory.exists_vc_sample_complexity_bound`
- `ProbabilityTheory.ratClosedLeftHalfRays`,
  `ProbabilityTheory.isEmpiricalEpsApprox_closedLeftHalfRays_iff_ratClosedLeftHalfRays`,
  `ProbabilityTheory.isEpsDeltaApprox_closedLeftHalfRays`,
  `ProbabilityTheory.exists_counterexample_vc_sample_complexity_zero`

## References

* Hamid Beigy, Mohammad Mahini, Salman Qadami, Morteza Saghafian, *Approximating Simplet
  Frequency Distribution for Simplicial Complexes*, arXiv:2402.16777 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory symmDiff Topology

namespace ProbabilityTheory

/-! ### 1. Empirical Frequency and $(\varepsilon, \delta)$-Approximation -/

section EmpiricalFrequency
variable {D κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- The empirical frequency $\hat{\phi}^X(A) := \frac{1}{|\kappa|} \sum_{j \in \kappa}
\mathbf{1}_A(X_j)$ of a subset $A \subseteq D$ on a finite sample $X : \kappa \to D$ ($0$ when
$\kappa$ is empty). -/
def empiricalSetFreq (X : κ → D) (A : Set D) : ℝ :=
  empiricalExpectation X (A.indicator (1 : D → ℝ))

/-- Definitional expansion of `empiricalSetFreq`. -/
lemma empiricalSetFreq_def (X : κ → D) (A : Set D) :
    empiricalSetFreq X A = empiricalExpectation X (A.indicator (1 : D → ℝ)) := by rfl

/-- Explicit sum expansion of `empiricalSetFreq`. -/
theorem empiricalSetFreq_eq_inv_card_mul_sum (X : κ → D) (A : Set D) :
    empiricalSetFreq X A =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : κ, A.indicator (1 : D → ℝ) (X j) := by
  rw [empiricalSetFreq_def, empiricalExpectation_def]

/-- The empirical frequency of the empty set is `0`. -/
@[simp, grind =] theorem empiricalSetFreq_empty (X : κ → D) :
    empiricalSetFreq X (∅ : Set D) = 0 := by
  rw [empiricalSetFreq_def, empiricalExpectation_def]; simp

/-- On a nonempty finite index type, the empirical frequency of `Set.univ` is `1`. -/
@[simp] theorem empiricalSetFreq_univ [Nonempty κ] (X : κ → D) :
    empiricalSetFreq X (Set.univ : Set D) = 1 := by
  simp [empiricalSetFreq_def, Pi.one_def]

/-- On an empty index type, `empiricalSetFreq` vanishes. -/
@[simp, grind =] theorem empiricalSetFreq_of_isEmpty [IsEmpty κ] (X : κ → D) (A : Set D) :
    empiricalSetFreq X A = 0 := by simp [empiricalSetFreq_def]

/-- Reindexing a sample along an equivalence `e : κ' ≃ κ` preserves `empiricalSetFreq`. -/
@[simp, grind =] theorem empiricalSetFreq_comp_equiv (e : κ' ≃ κ) (X : κ → D) (A : Set D) :
    empiricalSetFreq (X ∘ e) A = empiricalSetFreq X A :=
  empiricalExpectation_comp_equiv e X _

/-- `empiricalSetFreq X A` is unconditionally nonnegative. -/
theorem empiricalSetFreq_nonneg (X : κ → D) (A : Set D) : 0 ≤ empiricalSetFreq X A := by
  rw [empiricalSetFreq_def, ← empiricalExpectation_zero X]
  exact empiricalExpectation_mono fun j ↦ Set.indicator_nonneg (fun _ _ ↦ by simp) (X j)

/-- `empiricalSetFreq X A` is at most `1`. -/
theorem empiricalSetFreq_le_one (X : κ → D) (A : Set D) : empiricalSetFreq X A ≤ 1 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  · rw [empiricalSetFreq_def, ← empiricalExpectation_const X (1 : ℝ)]
    exact empiricalExpectation_mono fun j ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (X j)

/-- Monotonicity of `empiricalSetFreq` with respect to set inclusion $A \subseteq B$. -/
theorem empiricalSetFreq_mono (X : κ → D) {A B : Set D} (hAB : A ⊆ B) :
    empiricalSetFreq X A ≤ empiricalSetFreq X B :=
  empiricalExpectation_mono fun j ↦
    Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) (X j)

/-- Finite additivity of `empiricalSetFreq` on disjoint subsets $A, B \subseteq D$. -/
theorem empiricalSetFreq_disjoint_union (X : κ → D) {A B : Set D} (h : Disjoint A B) :
    empiricalSetFreq X (A ∪ B) = empiricalSetFreq X A + empiricalSetFreq X B := by
  rw [empiricalSetFreq_def, Set.indicator_union_of_disjoint h]
  exact empiricalExpectation_add X (A.indicator (1 : D → ℝ)) (B.indicator (1 : D → ℝ))

/-- Borel measurability of $X \mapsto \hat{\phi}^X(A)$ for a measurable subset $A \subseteq D$. -/
theorem measurable_empiricalSetFreq [MeasurableSpace D] {A : Set D} (hA : MeasurableSet A) :
    Measurable (fun X : κ → D ↦ empiricalSetFreq X A) :=
  measurable_empiricalExpectation (measurable_one.indicator hA)

end EmpiricalFrequency

section EpsDeltaApproximation
variable {D κ : Type*} [MeasurableSpace D] [Fintype κ]

/-- For a measurable subset $A \subseteq D$ and any measure $\phi$ on $D$, the centered empirical
expectation of $\mathbf{1}_A$ equals $|\hat{\phi}^X(A) - \phi(A)| = |\phi(A) - \hat{\phi}^X(A)|$. -/
theorem abs_empiricalExpectation_indicator_sub_integral_eq (φ : Measure D) {A : Set D}
    (hA : MeasurableSet A) (X : κ → D) :
    |empiricalExpectation X (A.indicator (1 : D → ℝ)) - ∫ a, A.indicator (1 : D → ℝ) a ∂φ| =
      |φ.real A - empiricalSetFreq X A| := by
  rw [integral_indicator_one hA, abs_sub_comm, empiricalSetFreq_def]

/-- For any family $\mathcal{R} \subseteq \mathcal{P}(D)$ of measurable sets,
`empiricalSupDiscrepancy φ (indicatorClass ℛ) X` equals
$\sup_{A \in \mathcal{R}} |\phi(A) - \hat{\phi}^X(A)|$. -/
theorem empiricalSupDiscrepancy_indicatorClass_eq_sSup (φ : Measure D) {ℛ : Set (Set D)}
    (hmeas : ∀ A ∈ ℛ, MeasurableSet A) (X : κ → D) :
    empiricalSupDiscrepancy φ (indicatorClass ℛ) X =
      sSup ((fun A : Set D ↦ |φ.real A - empiricalSetFreq X A|) '' ℛ) := by
  rw [empiricalSupDiscrepancy_def, indicatorClass_def, ← Set.image_comp]
  congr 1; ext y; simp only [Set.mem_image, Function.comp_apply]
  refine exists_congr fun A ↦ and_congr_right fun hA ↦ ?_
  rw [abs_empiricalExpectation_indicator_sub_integral_eq φ (hmeas A hA) X]

/-- Least-upper-bound characterization of `empiricalSupDiscrepancy φ (indicatorClass ℛ) X ≤ ε`
for a probability measure $\phi$ and family $\mathcal{R}$ of measurable sets when
$\varepsilon \ge 0$. -/
theorem empiricalSupDiscrepancy_indicatorClass_le_iff [Nonempty κ] (φ : Measure D)
    [IsProbabilityMeasure φ] {ℛ : Set (Set D)} (hmeas : ∀ A ∈ ℛ, MeasurableSet A)
    (X : κ → D) {ε : ℝ} (hε : 0 ≤ ε) :
    empiricalSupDiscrepancy φ (indicatorClass ℛ) X ≤ ε ↔
      ∀ A ∈ ℛ, |φ.real A - empiricalSetFreq X A| ≤ ε := by
  have hint : ∀ f ∈ indicatorClass ℛ, Integrable f φ := fun f hf ↦
    (integrable_const (1 : ℝ)).mono'
      (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable
      (ae_of_all φ fun a ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf a))
  have hbdd := bddAbove_empiricalSupDiscrepancy_of_osc φ hint
    (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) X
  rw [empiricalSupDiscrepancy_le_iff hε hbdd]
  refine ⟨fun h A hA ↦ ?_, fun h f hf ↦ ?_⟩
  · rw [← abs_empiricalExpectation_indicator_sub_integral_eq φ (hmeas A hA) X]
    exact h _ (indicator_mem_indicatorClass hA)
  · obtain ⟨A, hA, rfl⟩ := mem_indicatorClass_iff.mp hf
    rw [abs_empiricalExpectation_indicator_sub_integral_eq φ (hmeas A hA) X]
    exact h A hA

/-- Deterministic uniform $\varepsilon$-approximation: a sample $X : \kappa \to D$ is an
$\varepsilon$-approximation of $(\mathcal{R}, \phi)$ if
$\|\hat{P}_X - \phi\|_{\mathcal{I}_{\mathcal{R}}} \le \varepsilon$. -/
def IsEmpiricalEpsApprox (ℛ : Set (Set D)) (φ : Measure D) (ε : ℝ) (X : κ → D) : Prop :=
  empiricalSupDiscrepancy φ (indicatorClass ℛ) X ≤ ε

/-- Definitional expansion of `IsEmpiricalEpsApprox`. -/
lemma isEmpiricalEpsApprox_def (ℛ : Set (Set D)) (φ : Measure D) (ε : ℝ) (X : κ → D) :
    IsEmpiricalEpsApprox ℛ φ ε X = (empiricalSupDiscrepancy φ (indicatorClass ℛ) X ≤ ε) := by rfl

/-- Simp characterization of `IsEmpiricalEpsApprox`. -/
@[simp, grind =] theorem isEmpiricalEpsApprox_iff {ℛ : Set (Set D)} {φ : Measure D}
    {ε : ℝ} {X : κ → D} :
    IsEmpiricalEpsApprox ℛ φ ε X ↔ empiricalSupDiscrepancy φ (indicatorClass ℛ) X ≤ ε := Iff.rfl

/-- Elementwise characterization of `IsEmpiricalEpsApprox` for measurable set families and
$\varepsilon \ge 0$. -/
theorem isEmpiricalEpsApprox_iff_forall_abs_sub_le [Nonempty κ] (φ : Measure D)
    [IsProbabilityMeasure φ] {ℛ : Set (Set D)} (hmeas : ∀ A ∈ ℛ, MeasurableSet A)
    (X : κ → D) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEmpiricalEpsApprox ℛ φ ε X ↔ ∀ A ∈ ℛ, |φ.real A - empiricalSetFreq X A| ≤ ε :=
  empiricalSupDiscrepancy_indicatorClass_le_iff φ hmeas X hε

/-- Every member $A \in \mathcal{R}$ of a measurable set family has empirical frequency within
$\varepsilon$ of $\phi(A)$ under `IsEmpiricalEpsApprox ℛ φ ε X`. -/
theorem IsEmpiricalEpsApprox.abs_sub_le [Nonempty κ] {φ : Measure D} [IsProbabilityMeasure φ]
    {ℛ : Set (Set D)} {ε : ℝ} {X : κ → D} (h : IsEmpiricalEpsApprox ℛ φ ε X)
    (hmeas : ∀ A ∈ ℛ, MeasurableSet A) {A : Set D} (hA : A ∈ ℛ) :
    |φ.real A - empiricalSetFreq X A| ≤ ε := by
  have hε : 0 ≤ ε := (empiricalSupDiscrepancy_nonneg φ (indicatorClass ℛ) X).trans h
  exact (isEmpiricalEpsApprox_iff_forall_abs_sub_le φ hmeas X hε).mp h A hA

/-- Monotonicity of `IsEmpiricalEpsApprox` in the error tolerance $\varepsilon_1 \le \varepsilon_2$.
-/
theorem IsEmpiricalEpsApprox.mono_eps {ℛ : Set (Set D)} {φ : Measure D} {ε₁ ε₂ : ℝ} {X : κ → D}
    (h : IsEmpiricalEpsApprox ℛ φ ε₁ X) (hε : ε₁ ≤ ε₂) :
    IsEmpiricalEpsApprox ℛ φ ε₂ X := le_trans h hε

/-- Probabilistic $(\varepsilon, \delta)$-approximation of $(\mathcal{R}, \phi)$ at sample size $k$:
an i.i.d. sample $X \sim \phi^{\otimes k}$ satisfies
$\sup_{A \in \mathcal{R}} |\phi(A) - \hat{\phi}^X(A)| \le \varepsilon$ with probability at least
$1 - \delta$. -/
def IsEpsDeltaApprox (ℛ : Set (Set D)) (φ : Measure D) (ε δ : ℝ) (k : ℕ) : Prop :=
  1 - δ ≤ (Measure.pi fun _ : Fin k ↦ φ).real {X : Fin k → D | IsEmpiricalEpsApprox ℛ φ ε X}

/-- Definitional expansion of `IsEpsDeltaApprox`. -/
lemma isEpsDeltaApprox_def (ℛ : Set (Set D)) (φ : Measure D) (ε δ : ℝ) (k : ℕ) :
    IsEpsDeltaApprox ℛ φ ε δ k =
      (1 - δ ≤ (Measure.pi fun _ : Fin k ↦ φ).real
        {X : Fin k → D | IsEmpiricalEpsApprox ℛ φ ε X}) := by rfl

/-- Simp characterization of `IsEpsDeltaApprox`. -/
@[simp, grind =] theorem isEpsDeltaApprox_iff {ℛ : Set (Set D)} {φ : Measure D}
    {ε δ : ℝ} {k : ℕ} :
    IsEpsDeltaApprox ℛ φ ε δ k ↔
      1 - δ ≤ (Measure.pi fun _ : Fin k ↦ φ).real
        {X : Fin k → D | IsEmpiricalEpsApprox ℛ φ ε X} := Iff.rfl

/-- Under `IsEpsDeltaApprox ℛ φ ε δ k` ($k \ge 1$), the uniform approximation event
$\{\forall A \in \mathcal{R},\ |\phi(A) - \hat{\phi}^X(A)| \le \varepsilon\}$ has probability at
least $1 - \delta$. -/
theorem IsEpsDeltaApprox.le_measureReal_forall_abs_sub_le {φ : Measure D} [IsProbabilityMeasure φ]
    {ℛ : Set (Set D)} (hmeas : ∀ A ∈ ℛ, MeasurableSet A) {ε δ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h : IsEpsDeltaApprox ℛ φ ε δ k) :
    1 - δ ≤ (Measure.pi fun _ : Fin k ↦ φ).real
      {X : Fin k → D | ∀ A ∈ ℛ, |φ.real A - empiricalSetFreq X A| ≤ ε} := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact h.trans (measureReal_mono fun _ hX _ hA ↦ IsEmpiricalEpsApprox.abs_sub_le hX hmeas hA)

/-- Monotonicity of `IsEpsDeltaApprox` in the accuracy parameter $\varepsilon_1 \le \varepsilon_2$.
-/
theorem IsEpsDeltaApprox.mono_eps {ℛ : Set (Set D)} {φ : Measure D} [IsFiniteMeasure φ]
    {ε₁ ε₂ δ : ℝ} {k : ℕ} (h : IsEpsDeltaApprox ℛ φ ε₁ δ k) (hε : ε₁ ≤ ε₂) :
    IsEpsDeltaApprox ℛ φ ε₂ δ k :=
  h.trans (measureReal_mono fun _ hX ↦ hX.mono_eps hε)

/-- Monotonicity of `IsEpsDeltaApprox` in the confidence parameter $\delta_1 \le \delta_2$. -/
theorem IsEpsDeltaApprox.mono_delta {ℛ : Set (Set D)} {φ : Measure D} {ε δ₁ δ₂ : ℝ} {k : ℕ}
    (h : IsEpsDeltaApprox ℛ φ ε δ₁ k) (hδ : δ₁ ≤ δ₂) :
    IsEpsDeltaApprox ℛ φ ε δ₂ k :=
  (sub_le_sub_left hδ 1).trans h

end EpsDeltaApproximation

/-! ### 2. Logarithm-Free VC Rademacher Bound via Haussler Packing and Dyadic Chaining -/

section VCDyadicChaining

private lemma vcDim_insert_le {α : Type*} [DecidableEq α] (B : Finset α)
    (𝒜 : Finset (Finset α)) : (insert B 𝒜).vcDim ≤ 𝒜.vcDim + 1 := by
  rw [Finset.vcDim]
  refine Finset.sup_le fun I hI ↦ ?_
  have hshat : (insert B 𝒜).Shatters I := Finset.mem_shatterer.mp hI
  rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hshat_erase : 𝒜.Shatters (I.erase a) := fun T hT ↦ by
      have hTI : T ⊆ I := hT.trans (Finset.erase_subset a I)
      have haT : a ∉ T := fun ha' ↦ Finset.notMem_erase a I (hT ha')
      obtain ⟨A₁, hA₁, hIA₁⟩ := hshat hTI
      obtain ⟨A₂, hA₂, hIA₂⟩ := hshat (Finset.insert_subset ha hTI)
      have hne : T ≠ insert a T := fun h ↦ haT (h.symm ▸ Finset.mem_insert_self a T)
      have hA₁_or_A₂ : (A₁ ∈ 𝒜 ∧ I ∩ A₁ = T) ∨ (A₂ ∈ 𝒜 ∧ I ∩ A₂ = insert a T) := by
        rcases Finset.mem_insert.mp hA₁ with rfl | hA₁'
        · rcases Finset.mem_insert.mp hA₂ with rfl | hA₂'
          · exact (hne (hIA₁.symm.trans hIA₂)).elim
          · exact Or.inr ⟨hA₂', hIA₂⟩
        · exact Or.inl ⟨hA₁', hIA₁⟩
      rcases hA₁_or_A₂ with ⟨hA, hIA⟩ | ⟨hA, hIA⟩
      · refine ⟨A₁, hA, ?_⟩
        rw [show I.erase a ∩ A₁ = I.erase a ∩ (I ∩ A₁) by
          rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr (Finset.erase_subset a I)],
          hIA, Finset.inter_eq_right.mpr hT]
      · refine ⟨A₂, hA, ?_⟩
        rw [show I.erase a ∩ A₂ = I.erase a ∩ (I ∩ A₂) by
          rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr (Finset.erase_subset a I)], hIA]
        ext y; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨⟨hya, _⟩, hy⟩ ↦ hy.resolve_left hya,
          fun hy ↦ ⟨⟨fun h ↦ haT (h ▸ hy), hTI hy⟩, Or.inr hy⟩⟩
    have hle : (I.erase a).card ≤ 𝒜.vcDim := hshat_erase.card_le_vcDim
    have hcard : (I.erase a).card + 1 = I.card := Finset.card_erase_add_one ha
    omega

private lemma shatters_tupleTrace_imp {α κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq α]
    {𝒞 : Set (Set α)} {x : κ → α} {I : Finset κ} (hshat : (tupleTrace 𝒞 x).Shatters I) :
    Set.InjOn x (I : Set κ) ∧ ShattersSet 𝒞 ((I.image x : Finset α) : Set α) := by
  have hinj : Set.InjOn x (I : Set κ) := fun i hi j hj hxeq ↦ by
    by_contra hij
    obtain ⟨A, hA, hIA⟩ := hshat (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hi))
    obtain ⟨C, _, hC⟩ := mem_tupleTrace_iff.mp hA
    have hiA : i ∈ A := (Finset.mem_inter.mp (hIA.symm ▸ Finset.mem_singleton_self i)).2
    have hjI : j ∈ I ∩ A := Finset.mem_inter.mpr
      ⟨Finset.mem_coe.mp hj, (hC j).mpr (hxeq ▸ (hC i).mp hiA)⟩
    rw [hIA, Finset.mem_singleton] at hjI
    exact hij hjI.symm
  refine ⟨hinj, fun T hT ↦ ?_⟩
  let S : Finset α := I.image x
  let J : Finset κ := let _ := Classical.propDecidable; I.filter fun k ↦ x k ∈ T
  obtain ⟨A, hA, hIA⟩ := hshat (by
    let _ := Classical.propDecidable; exact Finset.filter_subset (fun k ↦ x k ∈ T) I : J ⊆ I)
  obtain ⟨C, hC, hCiff⟩ := mem_tupleTrace_iff.mp hA
  refine ⟨C, hC, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyS, hyC⟩
    obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyS)
    have hkIA : k ∈ I ∩ A := Finset.mem_inter.mpr ⟨hkI, (hCiff k).mpr hyC⟩
    rw [hIA] at hkIA
    let _ := Classical.propDecidable
    exact (@Finset.mem_filter _ (fun k ↦ x k ∈ T) _ I k).mp hkIA |>.2
  · intro y hyT
    obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hyT))
    have hkJ : k ∈ J := by
      let _ := Classical.propDecidable
      exact (@Finset.mem_filter _ (fun k ↦ x k ∈ T) _ I k).mpr ⟨hkI, hyT⟩
    rw [← hIA] at hkJ
    exact ⟨hT hyT, (hCiff k).mp (Finset.mem_inter.mp hkJ).2⟩

private lemma vcDim_tupleTrace_le {α κ : Type*} [Fintype κ] [DecidableEq κ]
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (x : κ → α) :
    (tupleTrace 𝒞 x).vcDim ≤ d := by
  classical
  rw [Finset.vcDim]
  refine Finset.sup_le fun I hI ↦ ?_
  by_contra! hgt
  obtain ⟨hinj, hshat⟩ := shatters_tupleTrace_imp (Finset.mem_shatterer.mp hI)
  have hcard : (I.image x).card = I.card := Finset.card_image_of_injOn hinj
  exact hasVCDimLe_iff_forall_card_gt.mp hvc (I.image x) (hcard.symm ▸ hgt) hshat

private def indVec {κ : Type*} [DecidableEq κ] (s : Finset κ) : κ → ℝ :=
  fun i ↦ if i ∈ s then 1 else 0

private lemma indVec_injective {κ : Type*} [DecidableEq κ] :
    Function.Injective (indVec : Finset κ → (κ → ℝ)) := fun s₁ s₂ h ↦ by
  ext i; have hi := congrFun h i
  by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp_all [indVec]

private def indVecEmb {κ : Type*} [DecidableEq κ] : Finset κ ↪ (κ → ℝ) :=
  ⟨indVec, indVec_injective⟩

private def indVecL2Emb {κ : Type*} [DecidableEq κ] :
    Finset κ ↪ EmpiricalL2 (id : κ → κ) :=
  indVecEmb.trans (toEmpiricalL2 (id : κ → κ)).toEmbedding

private lemma indVec_empty {κ : Type*} [DecidableEq κ] :
    indVec (∅ : Finset κ) = (0 : κ → ℝ) := by ext i; simp [indVec]

private lemma indVecEmb_apply {κ : Type*} [DecidableEq κ] (s : Finset κ) :
    indVecEmb s = indVec s := rfl

private lemma indVecL2Emb_apply {κ : Type*} [DecidableEq κ] (s : Finset κ) :
    indVecL2Emb s = toEmpiricalL2 (id : κ → κ) (indVec s) := rfl

private lemma abs_indVec_le_one {κ : Type*} [DecidableEq κ] (s : Finset κ) (i : κ) :
    |indVec s i| ≤ 1 := by by_cases hi : i ∈ s <;> simp [indVec, hi]

private lemma empiricalL2Dist_id_indVec_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (s t : Finset κ) :
    empiricalL2Dist (id : κ → κ) (indVec s) (indVec t) ^ 2 =
      ((symmDiff s t).card : ℝ) / (Fintype.card κ : ℝ) := by
  rw [empiricalL2Dist_sq, empiricalExpectation_def, div_eq_inv_mul]; congr 1
  have hterm : ∀ i : κ, (indVec s i - indVec t i) ^ 2 =
      if i ∈ symmDiff s t then (1 : ℝ) else 0 := fun i ↦ by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [indVec, Finset.mem_symmDiff, hs, ht]
  simp_rw [id_eq, hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma dist_indVecL2Emb_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (s t : Finset κ) : dist (indVecL2Emb s) (indVecL2Emb t) ≤ 1 := by
  rw [indVecL2Emb_apply, indVecL2Emb_apply, dist_toEmpiricalL2,
    ← Real.sqrt_sq (empiricalL2Dist_nonneg _ _ _), empiricalL2Dist_id_indVec_sq]
  refine Real.sqrt_le_one.mpr ?_
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
      (Nat.cast_le.mpr (Finset.card_le_univ _))

private lemma dist_indVecL2Emb_le_of_card_symmDiff_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] [Nonempty κ] {s t : Finset κ} {r : ℝ} (hr : 0 ≤ r)
    (hcard : ((symmDiff s t).card : ℝ) ≤ r ^ 2 * (Fintype.card κ : ℝ)) :
    dist (indVecL2Emb s) (indVecL2Emb t) ≤ r := by
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [indVecL2Emb_apply, indVecL2Emb_apply, dist_toEmpiricalL2,
    ← Real.sqrt_sq (empiricalL2Dist_nonneg _ _ _), empiricalL2Dist_id_indVec_sq,
    ← Real.sqrt_sq hr]
  exact Real.sqrt_le_sqrt ((div_le_iff₀ hpos).mpr hcard)

private lemma sum_Icc_div_two_pow_eq (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * (k : ℝ)) = 2 - ((K : ℝ) + 2) / (2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]; push_cast; rw [pow_succ]; ring

private lemma sum_Icc_div_two_pow_le_two (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * (k : ℝ)) ≤ 2 := by
  rw [sum_Icc_div_two_pow_eq]
  have hnn : 0 ≤ ((K : ℝ) + 2) / (2 : ℝ) ^ K := by positivity
  linarith

private lemma two_mul_haussler_le_exp {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    2 * (Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1) * (2 * Real.exp 1 * (4 : ℝ) ^ k) ^ (d + 1)) ≤
      Real.exp (16 * (d : ℝ) * (k : ℝ)) := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
  have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul h2_le_exp h2_le_exp zero_le_two (Real.exp_pos 1).le
      _ = Real.exp 2 := by rw [← Real.exp_add, one_add_one_eq_two]
  have h4k_le : (4 : ℝ) ^ k ≤ Real.exp (2 * (k : ℝ)) := by
    calc (4 : ℝ) ^ k ≤ (Real.exp 2) ^ k := pow_le_pow_left₀ (by norm_num) h4_le_exp2 k
      _ = Real.exp ((k : ℝ) * 2) := (exp_natCast_mul k 2).symm
      _ = Real.exp (2 * (k : ℝ)) := by ring_nf
  have hbase_le : 2 * Real.exp 1 * (4 : ℝ) ^ k ≤ Real.exp (4 * (k : ℝ)) := by
    calc 2 * Real.exp 1 * (4 : ℝ) ^ k
        ≤ Real.exp 1 * Real.exp 1 * Real.exp (2 * (k : ℝ)) := by gcongr
      _ = Real.exp (1 + 1 + 2 * (k : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (4 * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hpow_le : (2 * Real.exp 1 * (4 : ℝ) ^ k) ^ (d + 1) ≤ Real.exp (8 * (d : ℝ) * (k : ℝ)) := by
    calc (2 * Real.exp 1 * (4 : ℝ) ^ k) ^ (d + 1)
        ≤ (Real.exp (4 * (k : ℝ))) ^ (d + 1) :=
          pow_le_pow_left₀ (by positivity) hbase_le (d + 1)
      _ = Real.exp (((d + 1 : ℕ) : ℝ) * (4 * (k : ℝ))) :=
          (exp_natCast_mul (d + 1) (4 * (k : ℝ))).symm
      _ ≤ Real.exp (8 * (d : ℝ) * (k : ℝ)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith)
  have hd2_le : ((d + 1 : ℕ) : ℝ) + 1 ≤ Real.exp ((d : ℝ) + 1) :=
    (by push_cast; rfl : ((d + 1 : ℕ) : ℝ) + 1 = ((d : ℝ) + 1) + 1).trans_le
      (Real.add_one_le_exp ((d : ℝ) + 1))
  have hpref_le : 2 * Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1) ≤
      Real.exp (8 * (d : ℝ) * (k : ℝ)) := by
    calc 2 * Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1)
        ≤ Real.exp 1 * Real.exp 1 * Real.exp ((d : ℝ) + 1) := by gcongr
      _ = Real.exp (1 + 1 + ((d : ℝ) + 1)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (8 * (d : ℝ) * (k : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  calc 2 * (Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1) * (2 * Real.exp 1 * (4 : ℝ) ^ k) ^ (d + 1))
      = (2 * Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1)) *
          (2 * Real.exp 1 * (4 : ℝ) ^ k) ^ (d + 1) := by ring
    _ ≤ Real.exp (8 * (d : ℝ) * (k : ℝ)) * Real.exp (8 * (d : ℝ) * (k : ℝ)) :=
        mul_le_mul hpref_le hpow_le (by positivity) (Real.exp_pos _).le
    _ = Real.exp (16 * (d : ℝ) * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

private lemma coveringNumber_indVec_le_haussler {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {𝒜₀ : Finset (Finset κ)} {d : ℕ} (hvc : 𝒜₀.vcDim ≤ d + 1) (k : ℕ) :
    ((Metric.coveringNumber (Real.toNNReal (1 / (2 : ℝ) ^ k))
        ((𝒜₀.map indVecL2Emb : Finset (EmpiricalL2 (id : κ → κ))) :
          Set (EmpiricalL2 (id : κ → κ)))).toNat : ℝ) ≤
      Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1) * (2 * Real.exp 1 * (4 : ℝ) ^ k) ^ (d + 1) := by
  let S : Finset (EmpiricalL2 (id : κ → κ)) := 𝒜₀.map indVecL2Emb
  let r : ℝ := 1 / (2 : ℝ) ^ k
  have hr_pos : 0 < r := by positivity
  have hr_le_one : r ≤ 1 := div_le_one_of_le₀
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let sham : ℝ := r ^ 2 * (Fintype.card κ : ℝ)
  have hsham_pos : 0 < sham := mul_pos (sq_pos_of_pos hr_pos) hcard_pos
  have hsham_le : sham ≤ 2 * Real.exp 1 * ((Finset.univ : Finset κ).card : ℝ) := by
    rw [Finset.card_univ]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hexp1 : (1 : ℝ) ≤ 2 * Real.exp 1 := by
      linarith [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)]
    exact mul_le_mul_of_nonneg_right (hr2.trans hexp1) hcard_pos.le
  obtain ⟨ℳ, hℳ_sub, hℳ_sep, hℳ_cov⟩ :=
    Finset.exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le 𝒜₀ hsham_pos
  have hℳ_univ : ℳ ⊆ (Finset.univ : Finset κ).powerset := fun _ _ ↦
    Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hℳ_vc : ℳ.vcDim ≤ d + 1 := (Finset.vcDim_mono hℳ_sub).trans hvc
  have hℳ_card := hℳ_sep.card_le_haussler hℳ_univ hℳ_vc hsham_pos hsham_le
  let C : Finset (EmpiricalL2 (id : κ → κ)) := ℳ.map indVecL2Emb
  have hCS : (C : Set (EmpiricalL2 (id : κ → κ))) ⊆ (S : Set (EmpiricalL2 (id : κ → κ))) :=
    Finset.coe_subset.mpr (Finset.map_subset_map.mpr hℳ_sub)
  have hC_cov : Metric.IsCover (Real.toNNReal r)
      (S : Set (EmpiricalL2 (id : κ → κ))) (C : Set (EmpiricalL2 (id : κ → κ))) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro u hu
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨M, hM, hAM⟩ := hℳ_cov A hA
    refine Set.mem_iUnion₂.mpr ⟨indVecL2Emb M,
      Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨M, hM, rfl⟩), ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal r hr_pos.le]
    exact dist_indVecL2Emb_le_of_card_symmDiff_le hr_pos.le hAM
  have hcov_enc : Metric.coveringNumber (Real.toNNReal r) (S : Set (EmpiricalL2 (id : κ → κ))) ≤
      (C.card : ℕ∞) :=
    (hC_cov.coveringNumber_le_encard hCS).trans_eq (Set.encard_coe_eq_coe_finsetCard C)
  have hcov_nat : (Metric.coveringNumber (Real.toNNReal r)
      (S : Set (EmpiricalL2 (id : κ → κ)))).toNat ≤ ℳ.card :=
    ((ENat.toNat_le_toNat hcov_enc (ENat.natCast_ne_top C.card)).trans_eq
      (ENat.toNat_natCast C.card)).trans_eq (Finset.card_map _)
  have hratio : 2 * Real.exp 1 * ((Finset.univ : Finset κ).card : ℝ) / sham =
      2 * Real.exp 1 * (4 : ℝ) ^ k := by
    rw [Finset.card_univ]; dsimp [sham, r]
    have hne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
    have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    field_simp [hne]; rw [h4]
  rw [hratio] at hℳ_card
  exact (Nat.cast_le.mpr hcov_nat).trans hℳ_card

private lemma sqrt_log_two_mul_coveringNumber_indVec_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {𝒜₀ : Finset (Finset κ)} {d k : ℕ} (hd : 1 ≤ d) (hvc : 𝒜₀.vcDim ≤ d + 1)
    (hk : 1 ≤ k) :
    √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal (1 / (2 : ℝ) ^ k))
        ((𝒜₀.map indVecL2Emb : Finset (EmpiricalL2 (id : κ → κ))) :
          Set (EmpiricalL2 (id : κ → κ)))).toNat : ℝ))) ≤
      4 * √(d : ℝ) * (k : ℝ) := by
  let S : Finset (EmpiricalL2 (id : κ → κ)) := 𝒜₀.map indVecL2Emb
  let Nk : ℕ := (Metric.coveringNumber (Real.toNNReal (1 / (2 : ℝ) ^ k))
    (S : Set (EmpiricalL2 (id : κ → κ)))).toNat
  have hlog_le : Real.log (2 * (Nk : ℝ)) ≤ 16 * (d : ℝ) * (k : ℝ) := by
    rcases Nat.eq_zero_or_pos Nk with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero]; positivity
    · have h2Nk : 2 * (Nk : ℝ) ≤ Real.exp (16 * (d : ℝ) * (k : ℝ)) :=
        (mul_le_mul_of_nonneg_left (coveringNumber_indVec_le_haussler hvc k) zero_le_two).trans
          (two_mul_haussler_le_exp hd hk)
      exact (Real.log_le_log (by positivity) h2Nk).trans_eq (Real.log_exp _)
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hsq : 16 * (d : ℝ) * (k : ℝ) ≤ (4 * √(d : ℝ) * (k : ℝ)) ^ 2 := by
    rw [show (4 * √(d : ℝ) * (k : ℝ)) ^ 2 = 16 * (d : ℝ) * (k : ℝ) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_nn]; ring]
    nlinarith
  exact (Real.sqrt_le_sqrt (hlog_le.trans hsq)).trans_eq (Real.sqrt_sq (by positivity))

private lemma le_of_dyadic_limit {I B C : ℝ}
    (hstep : ∀ K : ℕ, I ≤ B + C * (1 / (2 : ℝ)) ^ K) : I ≤ B :=
  ge_of_tendsto (f := fun K : ℕ ↦ B + C * (1 / (2 : ℝ)) ^ K)
    (by simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / (2 : ℝ))) (by norm_num) (by norm_num)).const_mul C))
    (Filter.Eventually.of_forall hstep)

/-- **Logarithm-free Vapnik–Chervonenkis empirical Rademacher bound** over any nonempty finite
index type $\kappa$: if `HasVCDimLe ℛ d` with $1 \le d$, then
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{R}}) \le
48 \sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt {D κ : Type*}
    [Fintype κ] [Nonempty κ] {ℛ : Set (Set D)} {d : ℕ} (hvc : HasVCDimLe ℛ d) (hd : 1 ≤ d)
    (x : κ → D) :
    absEmpiricalRademacherComplexity (indicatorClass ℛ) x ≤
      48 * √((d : ℝ) / (Fintype.card κ : ℝ)) := by
  let _ := Classical.decEq κ
  let 𝒜₀ : Finset (Finset κ) := insert ∅ (tupleTrace ℛ x)
  have h𝒜₀_vc : 𝒜₀.vcDim ≤ d + 1 :=
    (vcDim_insert_le ∅ (tupleTrace ℛ x)).trans (Nat.add_le_add_right (vcDim_tupleTrace_le hvc x) 1)
  let ℱ₀ : Finset (κ → ℝ) := 𝒜₀.map indVecEmb
  have h0_mem : (0 : κ → ℝ) ∈ ℱ₀ := by
    rw [← indVec_empty, ← indVecEmb_apply]
    exact Finset.mem_map.mpr ⟨∅, Finset.mem_insert_self ∅ _, rfl⟩
  have hℱ₀ : ℱ₀.Nonempty := ⟨0, h0_mem⟩
  have hsub : (fun f : D → ℝ ↦ fun i : κ ↦ f (x i)) '' indicatorClass ℛ ⊆
      (ℱ₀ : Set (κ → ℝ)) := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    have hfilt := filter_mem_tupleTrace hA x; dsimp only at hfilt
    refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, Finset.mem_insert_of_mem hfilt, ?_⟩)
    ext i; let _ := Classical.propDecidable
    by_cases hi : x i ∈ A <;> simp [indVecEmb_apply, indVec, hi]
  have hrad_id : ∀ T : Set (κ → ℝ),
      absRademacherComplexity T = absEmpiricalRademacherComplexity T (id : κ → κ) := fun T ↦ by
    rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity]; simp
  have hmono : absEmpiricalRademacherComplexity (indicatorClass ℛ) x ≤
      absRademacherComplexity (ℱ₀ : Set (κ → ℝ)) := by
    rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity, hrad_id,
      hrad_id (ℱ₀ : Set (κ → ℝ))]
    exact absEmpiricalRademacherComplexity_mono hsub ⟨1, fun v hv i ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact abs_indVec_le_one s i⟩
  let S : Finset (EmpiricalL2 (id : κ → κ)) := 𝒜₀.map indVecL2Emb
  have h0_S : (0 : EmpiricalL2 (id : κ → κ)) ∈ S := by
    have h0_eq : indVecL2Emb (∅ : Finset κ) = 0 := by
      rw [indVecL2Emb_apply, indVec_empty, toEmpiricalL2_zero]
    rw [← h0_eq]; exact Finset.mem_map.mpr ⟨∅, Finset.mem_insert_self ∅ _, rfl⟩
  have hS : S.Nonempty := ⟨0, h0_S⟩
  let Z : EmpiricalL2 (id : κ → κ) → (κ → ℝ) → ℝ :=
    fun u ↦ normalizedRademacherProcess (id : κ → κ) ((toEmpiricalL2 (id : κ → κ)).symm u)
  have hZ : IsSubgaussianIncrementProcess Z 1
      (Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) :=
    isSubgaussianIncrementProcess_normalizedRademacherProcess (id : κ → κ)
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 ≤ (√(Fintype.card κ : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hint_le : ∫ ω, S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|)
      ∂Measure.pi (fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) ≤ 48 * √(d : ℝ) := by
    refine le_of_dyadic_limit (C := √(2 * Real.log (2 * S.card))) fun K ↦ ?_
    have hdy := hZ.integral_sup'_abs_sub_le_dyadicSum hS h0_S zero_lt_one (fun u hu v hv ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hv
      exact dist_indVecL2Emb_le_one s t) K
    rw [NNReal.coe_one, mul_one, one_mul] at hdy
    have hsum_le : 6 * (∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) *
        √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal (1 / (2 : ℝ) ^ k))
          (S : Set (EmpiricalL2 (id : κ → κ)))).toNat : ℝ)))) ≤ 48 * √(d : ℝ) := by
      have hterm_eq : (∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * (4 * √(d : ℝ) * (k : ℝ))) =
          4 * √(d : ℝ) * (∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * (k : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      calc 6 * (∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) *
          √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal (1 / (2 : ℝ) ^ k))
            (S : Set (EmpiricalL2 (id : κ → κ)))).toNat : ℝ))))
          ≤ 6 * (∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * (4 * √(d : ℝ) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦
              mul_le_mul_of_nonneg_left
                (sqrt_log_two_mul_coveringNumber_indVec_le hd h𝒜₀_vc (Finset.mem_Icc.mp hk).1)
                (by positivity)) (by norm_num)
        _ = 24 * √(d : ℝ) * (∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * (k : ℝ)) := by
            rw [hterm_eq]; ring
        _ ≤ 24 * √(d : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left (sum_Icc_div_two_pow_le_two K) (by positivity)
        _ = 48 * √(d : ℝ) := by ring
    refine (hdy.trans (add_le_add hsum_le le_rfl)).trans_eq ?_
    rw [one_div (2 : ℝ), inv_pow, one_div]; ring
  have hbr := integral_pi_rademacherMeasure_eq_expect (κ := κ)
    (fun ω ↦ S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|))
  dsimp only at hbr; rw [hbr] at hint_le
  have hcard_inv : (Fintype.card κ : ℝ)⁻¹ =
      (√(Fintype.card κ : ℝ))⁻¹ * (√(Fintype.card κ : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have hsup_eq : ∀ ε : κ → ℤˣ,
      ℱ₀.sup' hℱ₀ (fun v ↦ |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i|) =
        (√(Fintype.card κ : ℝ))⁻¹ *
          S.sup' hS
            (fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|) := by
    intro ε; rw [Finset.mul₀_sup' hc _ S hS]
    have hval (s : Finset κ) :
        |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * indVecEmb s i| =
          (√(Fintype.card κ : ℝ))⁻¹ *
            |Z (indVecL2Emb s) (fun i ↦ ((ε i : ℤ) : ℝ)) -
              Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))| := by
      simp only [Z, indVecEmb_apply, indVecL2Emb_apply, toEmpiricalL2_symm_zero,
        normalizedRademacherProcess_zero, sub_zero, Equiv.symm_apply_apply]
      rw [normalizedRademacherProcess_def, hcard_inv, mul_assoc, abs_mul, abs_of_nonneg hc]; rfl
    refine le_antisymm (Finset.sup'_le hℱ₀ _ fun v hv ↦ ?_) (Finset.sup'_le hS _ fun u hu ↦ ?_)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hv; rw [hval s]
      exact Finset.le_sup' (s := S) (fun u ↦ (√(Fintype.card κ : ℝ))⁻¹ *
        |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|)
        (Finset.mem_map.mpr ⟨s, hs, rfl⟩)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hu; rw [← hval s]
      exact Finset.le_sup' (s := ℱ₀)
        (fun v ↦ |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i|)
        (Finset.mem_map.mpr ⟨s, hs, rfl⟩)
  have hrad_le : absRademacherComplexity (ℱ₀ : Set (κ → ℝ)) ≤
      48 * √((d : ℝ) / (Fintype.card κ : ℝ)) := by
    have h1 := absRademacherComplexity_coe_finset ℱ₀ hℱ₀; dsimp only at h1
    rw [h1]; simp_rw [hsup_eq, ← Finset.mul_expect]
    rw [Real.sqrt_div (Nat.cast_nonneg d), div_eq_inv_mul, ← mul_assoc,
      mul_comm 48 (√(Fintype.card κ : ℝ))⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left hint_le hc
  exact hmono.trans hrad_le

/-- **Logarithm-free Vapnik–Chervonenkis population Rademacher bound** for countable measurable VC
classes with $1 \le d$:
$\mathfrak{R}_{\kappa, \phi}^{\mathrm{abs}}(\mathcal{I}_{\mathcal{R}}) \le
48 \sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.absPopulationRademacherComplexity_indicatorClass_le_sqrt {D κ : Type*}
    [MeasurableSpace D] [Fintype κ] [Nonempty κ] (φ : Measure D) [IsProbabilityMeasure φ]
    {ℛ : Set (Set D)} {d : ℕ} (hvc : HasVCDimLe ℛ d) (hd : 1 ≤ d)
    (hcount : ℛ.Countable) (hmeas : ∀ A ∈ ℛ, MeasurableSet A) :
    absPopulationRademacherComplexity κ φ (indicatorClass ℛ) ≤
      48 * √((d : ℝ) / (Fintype.card κ : ℝ)) := by
  rw [absPopulationRademacherComplexity_def]
  refine (integral_mono
    (integrable_absEmpiricalRademacherComplexity_of_bdd φ hcount.indicatorClass
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a))
    (integrable_const _) fun x ↦
      hvc.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt hd x).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **Logarithm-free Vapnik–Chervonenkis expected uniform discrepancy bound** over $\kappa$:
if `HasVCDimLe ℛ d` with $1 \le d$, then
$\mathbb{E}_{\phi^{\otimes \kappa}}\|\hat{P}_X - \phi\|_{\mathcal{I}_{\mathcal{R}}} \le
96 \sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_le_sqrt {D κ : Type*}
    [MeasurableSpace D] [Fintype κ] [Nonempty κ] (φ : Measure D) [IsProbabilityMeasure φ]
    {ℛ : Set (Set D)} {d : ℕ} (hvc : HasVCDimLe ℛ d) (hd : 1 ≤ d)
    (hcount : ℛ.Countable) (hmeas : ∀ A ∈ ℛ, MeasurableSet A) :
    ∫ x : κ → D, empiricalSupDiscrepancy φ (indicatorClass ℛ) x ∂Measure.pi (fun _ : κ ↦ φ) ≤
      96 * √((d : ℝ) / (Fintype.card κ : ℝ)) := by
  calc ∫ x : κ → D, empiricalSupDiscrepancy φ (indicatorClass ℛ) x ∂Measure.pi (fun _ : κ ↦ φ)
      ≤ 2 * absPopulationRademacherComplexity κ φ (indicatorClass ℛ) :=
        integral_empiricalSupDiscrepancy_le_two_mul_of_bdd φ hcount.indicatorClass
          (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
          (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)
    _ ≤ 2 * (48 * √((d : ℝ) / (Fintype.card κ : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (hvc.absPopulationRademacherComplexity_indicatorClass_le_sqrt φ hd hcount hmeas)
          zero_le_two
    _ = 96 * √((d : ℝ) / (Fintype.card κ : ℝ)) := by ring

/-- **Logarithm-free Vapnik–Chervonenkis non-asymptotic Gaussian tail bound** over $\kappa$:
for every $t \ge 0$ and $1 \le d$,
$\phi^{\otimes \kappa}(\|\hat{P}_X - \phi\|_{\mathcal{I}_{\mathcal{R}}} \ge
96 \sqrt{d / |\kappa|} + t) \le \exp(-2 |\kappa| t^2)$. -/
theorem HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le_of_sqrt {D κ : Type*}
    [MeasurableSpace D] [Fintype κ] [Nonempty κ] (φ : Measure D) [IsProbabilityMeasure φ]
    {ℛ : Set (Set D)} {d : ℕ} (hvc : HasVCDimLe ℛ d) (hd : 1 ≤ d)
    (hcount : ℛ.Countable) (hmeas : ∀ A ∈ ℛ, MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ φ).real {x : κ → D |
      96 * √((d : ℝ) / (Fintype.card κ : ℝ)) + t ≤
        empiricalSupDiscrepancy φ (indicatorClass ℛ) x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2) := by
  have hmean := hvc.integral_empiricalSupDiscrepancy_indicatorClass_le_sqrt (κ := κ) φ hd hcount
    hmeas
  have hint : ∀ f ∈ indicatorClass ℛ, Integrable f φ := fun f hf ↦
    (integrable_const (1 : ℝ)).mono'
      (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable
      (ae_of_all φ fun a ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf a))
  have hsub : {x : κ → D |
      96 * √((d : ℝ) / (Fintype.card κ : ℝ)) + t ≤
        empiricalSupDiscrepancy φ (indicatorClass ℛ) x} ⊆
      {x : κ → D | t ≤ empiricalSupDiscrepancy φ (indicatorClass ℛ) x -
        ∫ y, empiricalSupDiscrepancy φ (indicatorClass ℛ) y ∂Measure.pi (fun _ : κ ↦ φ)} :=
    fun _ hx ↦ by dsimp at hx ⊢; linarith
  refine (measureReal_mono hsub).trans ?_
  simpa using measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc (κ := κ) φ hcount.indicatorClass
    (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) hint zero_lt_one
    (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) ht

end VCDyadicChaining

/-! ### 3. Vapnik–Chervonenkis Sample Complexity Bound -/

section VCSampleComplexity

/-- Explicit universal sample complexity constant $c = 4 \cdot 96^2 = 36864$ for
Vapnik–Chervonenkis uniform empirical approximation. -/
def vcSampleComplexityConst : ℝ := 36864

/-- Definitional expansion of `vcSampleComplexityConst`. -/
lemma vcSampleComplexityConst_def : vcSampleComplexityConst = 36864 := by rfl

/-- Strict positivity of `vcSampleComplexityConst`. -/
theorem vcSampleComplexityConst_pos : 0 < vcSampleComplexityConst := by
  rw [vcSampleComplexityConst_def]; norm_num

/-- **Vapnik–Chervonenkis Sample Complexity Bound**:
Let $D$ be a measurable space, $\mathcal{R}$ be a countable family of measurable subsets of $D$
with `HasVCDimLe ℛ d` ($1 \le d$), and $\phi$ be a probability measure on $D$. For every
$\varepsilon, \delta \in (0, 1)$, every i.i.d. sample size $k \in \mathbb{N}$ satisfying
$k \ge \frac{c}{\varepsilon^2}(d + \ln\frac{1}{\delta})$ (with
$c = \mathrm{vcSampleComplexityConst}$) is an $(\varepsilon, \delta)$-approximation of
$(\mathcal{R}, \phi)$. -/
theorem HasVCDimLe.isEpsDeltaApprox_of_vcSampleComplexity {D : Type*} [MeasurableSpace D]
    {ℛ : Set (Set D)} {d : ℕ} (hvc : HasVCDimLe ℛ d) (hd : 1 ≤ d)
    (hcount : ℛ.Countable) (hmeas : ∀ A ∈ ℛ, MeasurableSet A)
    (φ : Measure D) [IsProbabilityMeasure φ]
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    {k : ℕ} (hk : vcSampleComplexityConst / ε ^ 2 * ((d : ℝ) + Real.log (1 / δ)) ≤ (k : ℝ)) :
    IsEpsDeltaApprox ℛ φ ε δ k := by
  have hε_pos : 0 < ε := hε.1
  have hδ_pos : 0 < δ := hδ.1
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ_pos).mpr hδ.2)
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_pos : 0 < vcSampleComplexityConst := vcSampleComplexityConst_pos
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos_real)
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  have hk_mul : 36864 * ((d : ℝ) + Real.log (1 / δ)) ≤ (k : ℝ) * ε ^ 2 := by
    have hk' : 36864 * ((d : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (k : ℝ) := by
      simpa only [vcSampleComplexityConst_def, div_mul_eq_mul_div] using hk
    exact (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp hk'
  have hdk_le : (d : ℝ) / (k : ℝ) ≤ (ε / 192) ^ 2 := by
    rw [div_pow, show (192 : ℝ) ^ 2 = 36864 by norm_num,
      div_le_div_iff₀ hk_pos_real (by norm_num)]
    linarith
  have hsqrt_le : √((d : ℝ) / (k : ℝ)) ≤ ε / 192 :=
    (Real.sqrt_le_sqrt hdk_le).trans_eq (Real.sqrt_sq (by positivity))
  have hmean_le : 96 * √((d : ℝ) / (k : ℝ)) ≤ ε / 2 := by linarith
  let t : ℝ := ε - 96 * √((d : ℝ) / (k : ℝ))
  have ht_ge : ε / 2 ≤ t := by dsimp [t]; linarith
  have ht_nn : 0 ≤ t := (half_pos hε_pos).le.trans ht_ge
  have ht_sq : (ε / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (half_pos hε_pos).le ht_ge 2
  have hexp_le_δ : Real.exp (-2 * (k : ℝ) * t ^ 2) ≤ δ := by
    rw [← Real.exp_log hδ_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_inv : Real.log (1 / δ) = -Real.log δ := by simp
    have h4 : (k : ℝ) * (ε / 2) ^ 2 ≤ (k : ℝ) * t ^ 2 :=
      mul_le_mul_of_nonneg_left ht_sq hk_pos_real.le
    linarith
  let μ : Measure (Fin k → D) := Measure.pi fun _ : Fin k ↦ φ
  let E : Set (Fin k → D) := {X : Fin k → D | IsEmpiricalEpsApprox ℛ φ ε X}
  have hE_meas : MeasurableSet E := measurableSet_le
    (measurable_empiricalSupDiscrepancy φ hcount.indicatorClass
      fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) measurable_const
  have hcompl_sub : Eᶜ ⊆ {X : Fin k → D |
      96 * √((d : ℝ) / (Fintype.card (Fin k) : ℝ)) + t ≤
        empiricalSupDiscrepancy φ (indicatorClass ℛ) X} := fun X hX ↦ by
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, isEmpiricalEpsApprox_iff, not_le] at hX
    simp only [Set.mem_ofPred_eq, Fintype.card_fin]; dsimp [t]; linarith
  have htail := (measureReal_mono hcompl_sub).trans
    (hvc.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le_of_sqrt (κ := Fin k) φ hd hcount
      hmeas ht_nn)
  rw [Fintype.card_fin] at htail
  have hcompl_le : μ.real Eᶜ ≤ δ := htail.trans hexp_le_δ
  have hprob_compl : μ.real Eᶜ = 1 - μ.real E := by rw [measureReal_compl hE_meas, probReal_univ]
  rw [isEpsDeltaApprox_iff]; change 1 - δ ≤ μ.real E; linarith

/-- Existential-constant formulation of the Vapnik–Chervonenkis sample complexity bound:
there exists a positive universal constant $c > 0$ such that for every measurable space $D$,
countable measurable family $\mathcal{R} \subseteq \mathcal{P}(D)$ with `HasVCDimLe ℛ d`
($1 \le d$), probability measure $\phi$ on $D$, and $\varepsilon, \delta \in (0, 1)$, every sample
size $k \ge \frac{c}{\varepsilon^2}(d + \ln\frac{1}{\delta})$ yields an
$(\varepsilon, \delta)$-approximation of $(\mathcal{R}, \phi)$. -/
theorem exists_vc_sample_complexity_bound :
    ∃ c > 0, ∀ {D : Type*} [MeasurableSpace D] {ℛ : Set (Set D)} {d : ℕ},
      HasVCDimLe ℛ d → 1 ≤ d → ℛ.Countable → (∀ A ∈ ℛ, MeasurableSet A) →
      ∀ (φ : Measure D) [IsProbabilityMeasure φ] {ε δ : ℝ},
        ε ∈ Set.Ioo 0 1 → δ ∈ Set.Ioo 0 1 →
        ∀ {k : ℕ}, c / ε ^ 2 * ((d : ℝ) + Real.log (1 / δ)) ≤ (k : ℝ) →
          IsEpsDeltaApprox ℛ φ ε δ k :=
  ⟨vcSampleComplexityConst, vcSampleComplexityConst_pos,
    fun hvc hd hcount hmeas φ _ _ _ hε hδ _ hk ↦
      hvc.isEpsDeltaApprox_of_vcSampleComplexity hd hcount hmeas φ hε hδ hk⟩

end VCSampleComplexity

/-! ### 4. Non-Vacuity Witness on `closedLeftHalfRays` and $d = 0$ Sharpness Counterexample -/

section Witnesses

/-- Countable family of rational closed left half-rays $\mathcal{H}_{\mathbb{Q}} :=
\{(-\infty, q] : q \in \mathbb{Q}\}$ on $\mathbb{R}$. -/
def ratClosedLeftHalfRays : Set (Set ℝ) :=
  Set.range (fun q : ℚ ↦ Set.Iic (q : ℝ))

/-- Definitional expansion of `ratClosedLeftHalfRays`. -/
lemma ratClosedLeftHalfRays_def :
    ratClosedLeftHalfRays = Set.range (fun q : ℚ ↦ Set.Iic (q : ℝ)) := by rfl

/-- Membership characterization for `ratClosedLeftHalfRays`. -/
@[simp, grind =] theorem mem_ratClosedLeftHalfRays_iff {A : Set ℝ} :
    A ∈ ratClosedLeftHalfRays ↔ ∃ q : ℚ, Set.Iic (q : ℝ) = A := Iff.rfl

/-- `ratClosedLeftHalfRays` is a subfamily of `closedLeftHalfRays`. -/
theorem ratClosedLeftHalfRays_subset_closedLeftHalfRays :
    ratClosedLeftHalfRays ⊆ closedLeftHalfRays := by
  rintro _ ⟨q, rfl⟩; exact ⟨(q : ℝ), rfl⟩

/-- `ratClosedLeftHalfRays` is countable. -/
theorem countable_ratClosedLeftHalfRays : ratClosedLeftHalfRays.Countable :=
  Set.countable_range _

/-- Every member of `ratClosedLeftHalfRays` is a Borel measurable set in $\mathbb{R}$. -/
theorem measurableSet_of_mem_ratClosedLeftHalfRays {A : Set ℝ} (hA : A ∈ ratClosedLeftHalfRays) :
    MeasurableSet A := by obtain ⟨_, rfl⟩ := hA; exact measurableSet_Iic

/-- Every member of `closedLeftHalfRays` is a Borel measurable set in $\mathbb{R}$. -/
theorem measurableSet_of_mem_closedLeftHalfRays {A : Set ℝ} (hA : A ∈ closedLeftHalfRays) :
    MeasurableSet A := by obtain ⟨_, rfl⟩ := hA; exact measurableSet_Iic

/-- `ratClosedLeftHalfRays` has VC dimension at most $1$. -/
theorem hasVCDimLe_ratClosedLeftHalfRays_one : HasVCDimLe ratClosedLeftHalfRays 1 :=
  hasVCDimLe_closedLeftHalfRays_one.mono_left ratClosedLeftHalfRays_subset_closedLeftHalfRays

private lemma tendsto_indicator_Iic_of_rat_seq {t : ℝ} {q : ℕ → ℚ}
    (hq_gt : ∀ n, t < (q n : ℝ))
    (hq_lt : ∀ n, (q n : ℝ) < t + 1 / ((n : ℝ) + 1)) (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (Set.Iic (q n : ℝ)).indicator (1 : ℝ → ℝ) a) atTop
      (𝓝 ((Set.Iic t).indicator (1 : ℝ → ℝ) a)) := by
  by_cases hat : a ≤ t
  · have heq : ∀ n : ℕ, (Set.Iic (q n : ℝ)).indicator (1 : ℝ → ℝ) a =
        (Set.Iic t).indicator (1 : ℝ → ℝ) a := fun n ↦ by
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hat.trans (hq_gt n).le)),
        Set.indicator_of_mem (Set.mem_Iic.mpr hat)]
    simp [heq]
  · push Not at hat
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (a - t))
    have hev : (fun _ : ℕ ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) a) =ᶠ[atTop]
        (fun n : ℕ ↦ (Set.Iic (q n : ℝ)).indicator (1 : ℝ → ℝ) a) := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn_pos : 0 < (n : ℝ) + 1 := by positivity
      have hsub_pos : 0 < a - t := sub_pos.mpr hat
      have h1 : 1 / (a - t) < (n : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hn))
      have h2 : 1 / ((n : ℝ) + 1) < a - t :=
        (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hsub_pos).mp h1 |>.trans_eq (mul_comm _ _))
      have hqn_lt : (q n : ℝ) < a := (hq_lt n).trans (by linarith)
      rw [Set.indicator_of_notMem (by simp [hat]), Set.indicator_of_notMem (by simp [hqn_lt])]
    exact tendsto_const_nhds.congr' hev

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- By right-continuity of cumulative distribution functions and density of $\mathbb{Q}$ in
$\mathbb{R}$, deterministic $\varepsilon$-approximation on `closedLeftHalfRays` is equivalent to
deterministic $\varepsilon$-approximation on `ratClosedLeftHalfRays` for every probability measure
$\phi$ on $\mathbb{R}$ and every nonempty sample $X : \kappa \to \mathbb{R}$. -/
theorem isEmpiricalEpsApprox_closedLeftHalfRays_iff_ratClosedLeftHalfRays {κ : Type*}
    [Fintype κ] [Nonempty κ] (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (X : κ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEmpiricalEpsApprox closedLeftHalfRays φ ε X ↔
      IsEmpiricalEpsApprox ratClosedLeftHalfRays φ ε X := by
  rw [isEmpiricalEpsApprox_iff_forall_abs_sub_le φ
      (fun _ hA ↦ measurableSet_of_mem_closedLeftHalfRays hA) X hε,
    isEmpiricalEpsApprox_iff_forall_abs_sub_le φ
      (fun _ hA ↦ measurableSet_of_mem_ratClosedLeftHalfRays hA) X hε]
  refine ⟨fun h A hA ↦ h A (ratClosedLeftHalfRays_subset_closedLeftHalfRays hA),
    fun h A hA ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hA
  have hrat : ∀ n : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_rat_btwn (lt_add_of_pos_right t (by positivity))
  choose q hq_gt hq_lt using hrat
  have h_emp : Tendsto (fun n : ℕ ↦ empiricalSetFreq X (Set.Iic (q n : ℝ))) atTop
      (𝓝 (empiricalSetFreq X (Set.Iic t))) := by
    simp_rw [empiricalSetFreq_eq_inv_card_mul_sum]
    exact (tendsto_sum_finset Finset.univ fun j _ ↦
      tendsto_indicator_Iic_of_rat_seq hq_gt hq_lt (X j)).const_mul _
  have h_int : Tendsto (fun n : ℕ ↦ φ.real (Set.Iic (q n : ℝ))) atTop
      (𝓝 (φ.real (Set.Iic t))) := by
    simp_rw [← integral_indicator_one measurableSet_Iic]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all φ fun a ↦ by by_cases ha : a ∈ Set.Iic (q n : ℝ) <;> simp [ha])
      (ae_of_all φ fun a ↦ tendsto_indicator_Iic_of_rat_seq hq_gt hq_lt a)
  exact le_of_tendsto (h_int.sub h_emp).abs
    (Filter.Eventually.of_forall fun n ↦ h (Set.Iic (q n : ℝ)) ⟨q n, rfl⟩)

/-- **Non-vacuity witness on `closedLeftHalfRays` ($d = 1$)**: for every Borel probability measure
$\phi$ on $\mathbb{R}$, every $\varepsilon, \delta \in (0, 1)$, and every sample size
$k \ge \frac{c}{\varepsilon^2}(1 + \ln\frac{1}{\delta})$ (with
$c = \mathrm{vcSampleComplexityConst}$), an i.i.d. sample of size $k$ is an
$(\varepsilon, \delta)$-approximation of `(closedLeftHalfRays, φ)`. -/
theorem isEpsDeltaApprox_closedLeftHalfRays (φ : Measure ℝ) [IsProbabilityMeasure φ]
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    {k : ℕ} (hk : vcSampleComplexityConst / ε ^ 2 * ((1 : ℕ) + Real.log (1 / δ)) ≤ (k : ℝ)) :
    IsEpsDeltaApprox closedLeftHalfRays φ ε δ k := by
  have hrat := hasVCDimLe_ratClosedLeftHalfRays_one.isEpsDeltaApprox_of_vcSampleComplexity
    le_rfl countable_ratClosedLeftHalfRays
    (fun _ hA ↦ measurableSet_of_mem_ratClosedLeftHalfRays hA) φ hε hδ hk
  have hε_pos : 0 < ε := hε.1
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  have hc_pos : 0 < vcSampleComplexityConst := vcSampleComplexityConst_pos
  have h1_pos : (0 : ℝ) < ((1 : ℕ) : ℝ) := Nat.cast_pos.mpr Nat.one_pos
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have : Nonempty (Fin k) := ⟨⟨0, Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos_real)⟩⟩
  rw [isEpsDeltaApprox_iff] at hrat ⊢
  have hset_eq : {X : Fin k → ℝ | IsEmpiricalEpsApprox closedLeftHalfRays φ ε X} =
      {X : Fin k → ℝ | IsEmpiricalEpsApprox ratClosedLeftHalfRays φ ε X} := by
    ext X; exact isEmpiricalEpsApprox_closedLeftHalfRays_iff_ratClosedLeftHalfRays φ X hε.1.le
  rwa [hset_eq]

/-- **Sharpness counterexample at $d = 0$**:
for every positive constant $c > 0$, on $D = \mathrm{Bool}$ equipped with the uniform probability
measure $\phi = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$, the
singleton family $\mathcal{R} = \{\{\mathrm{true}\}\}$ is countable, measurable, and satisfies
`HasVCDimLe ℛ 0`, yet for $\varepsilon = 1/4 \in (0, 1)$,
$\delta = \exp(-1/(16c)) \in (0, 1)$, and
$k = 1 \ge \frac{c}{\varepsilon^2}(0 + \ln\frac{1}{\delta}) = 1$, an i.i.d. sample of size $k = 1$
is not an $(\varepsilon, \delta)$-approximation of $(\mathcal{R}, \phi)$. -/
theorem exists_counterexample_vc_sample_complexity_zero (c : ℝ) (hc : 0 < c) :
    ∃ (ℛ : Set (Set Bool)) (φ : Measure Bool) (ε δ : ℝ),
      ℛ.Countable ∧ (∀ A ∈ ℛ, MeasurableSet A) ∧ HasVCDimLe ℛ 0 ∧
      IsProbabilityMeasure φ ∧
      ε ∈ Set.Ioo 0 1 ∧ δ ∈ Set.Ioo 0 1 ∧
      c / ε ^ 2 * ((0 : ℕ) + Real.log (1 / δ)) ≤ ((1 : ℕ) : ℝ) ∧
      ¬ IsEpsDeltaApprox ℛ φ ε δ 1 := by
  let ℛ : Set (Set Bool) := {{true}}
  let φ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let ε : ℝ := 1 / 4
  let δ : ℝ := Real.exp (-1 / (16 * c))
  have hφ_prob : IsProbabilityMeasure φ := ⟨by
    simp only [φ, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hε_mem : ε ∈ Set.Ioo 0 1 := ⟨by norm_num [ε], by norm_num [ε]⟩
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt : δ < 1 := by
    dsimp [δ]; rw [Real.exp_lt_one_iff, neg_div]; exact neg_neg_of_pos (by positivity)
  have hδ_mem : δ ∈ Set.Ioo 0 1 := ⟨hδ_pos, hδ_lt⟩
  have hsample_ineq : c / ε ^ 2 * ((0 : ℕ) + Real.log (1 / δ)) ≤ ((1 : ℕ) : ℝ) := by
    have hinv_δ : 1 / δ = Real.exp (1 / (16 * c)) := by
      dsimp [δ]; rw [one_div, ← Real.exp_neg, neg_div, neg_neg]
    rw [hinv_δ, Real.log_exp]; dsimp [ε]
    have hc_ne : c ≠ 0 := hc.ne'
    push_cast; field_simp [hc_ne]; ring_nf; exact le_rfl
  have hφ_true : φ.real {true} = 1 / 2 := by
    simp only [φ, measureReal_def, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, Bool.false_eq_true,
      not_false_eq_true, Set.indicator_of_notMem, mul_zero, add_zero, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hempty : {X : Fin 1 → Bool | IsEmpiricalEpsApprox ℛ φ ε X} = ∅ := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hX
    have habs := hX.abs_sub_le (fun _ _ ↦ MeasurableSet.of_discrete) (Set.mem_singleton {true})
    rw [hφ_true, empiricalSetFreq_eq_inv_card_mul_sum, Fintype.card_fin, Nat.cast_one, inv_one,
      one_mul, Fin.sum_univ_one] at habs
    dsimp [ε] at habs
    cases h0 : X 0
    · rw [h0, Set.indicator_of_notMem (by simp)] at habs; norm_num at habs
    · rw [h0, Set.indicator_of_mem (Set.mem_singleton true), Pi.one_apply] at habs
      norm_num at habs
  have hnot_approx : ¬ IsEpsDeltaApprox ℛ φ ε δ 1 := by
    rw [isEpsDeltaApprox_iff, hempty, measureReal_empty]; linarith
  exact ⟨ℛ, φ, ε, δ, Set.countable_singleton _, fun _ _ ↦ MeasurableSet.of_discrete,
    hasVCDimLe_singleton {true} 0, hφ_prob, hε_mem, hδ_mem, hsample_ineq, hnot_approx⟩

end Witnesses

end ProbabilityTheory
