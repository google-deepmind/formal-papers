module

public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.Real

/-!
# Block Sub-σ-Algebras and Strong and Uniform Mixing Coefficients

This module develops Rosenblatt strong ($\alpha$-) and Ibragimov uniform ($\phi$-) mixing
coefficients between sub-$\sigma$-algebras and along $\mathbb{Z}$-indexed stochastic processes,
establishing their quantitative ordering, universal sharp bounds, independence characterizations,
and nontrivial sharpness and strict-separation witnesses.

## Main declarations

- `ProbabilityTheory.alphaMixing`, `ProbabilityTheory.phiMixing`: Rosenblatt strong ($\alpha$-)
  and Ibragimov uniform ($\phi$-) mixing coefficients between sub-$\sigma$-algebras.
- `ProbabilityTheory.pastSigma`, `ProbabilityTheory.futureSigma`,
  `ProbabilityTheory.processAlphaMixing`, `ProbabilityTheory.processPhiMixing`: canonical
  past/future block $\sigma$-algebras and lag-$k$ process mixing coefficients.
- `ProbabilityTheory.alphaMixing_comm`, `ProbabilityTheory.alphaMixing_mono`,
  `ProbabilityTheory.phiMixing_mono`, `ProbabilityTheory.two_mul_alphaMixing_le_phiMixing`,
  `ProbabilityTheory.phiMixing_le_one`, `ProbabilityTheory.alphaMixing_le_quarter`,
  `ProbabilityTheory.alphaMixing_eq_zero_iff_indep`,
  `ProbabilityTheory.phiMixing_eq_zero_iff_indep`: ordering, universal bounds, and independence.
- `ProbabilityTheory.alphaMixing_top_bool`, `ProbabilityTheory.phiMixing_top_bool`,
  `ProbabilityTheory.exists_nontrivial_mixing_sharp_and_separated`: sharp attainment and strict
  separation witnesses on `[Nontrivial]` probability spaces.

## References

* Henryk Zähle, *A definition of qualitative robustness for general point estimators, and
  examples*, arXiv:1406.7711 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Mixing coefficients between sub-$\sigma$-algebras -/

section SigmaAlgebraMixing

/-- Rosenblatt strong ($\alpha$-) mixing coefficient between two measurable space structures
`mA` and `mB` on `Ω` with respect to a measure `μ`:
$\alpha(\mathcal{A}, \mathcal{B}; \mu) = \sup_{A \in \mathcal{A},\, B \in \mathcal{B}}
|\mu(A \cap B) - \mu(A)\mu(B)|$. -/
noncomputable def alphaMixing {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ MeasurableSet[mB] B ∧
    r = |μ.real (A ∩ B) - μ.real A * μ.real B|}

/-- Definitional equality for `alphaMixing`. -/
lemma alphaMixing_def {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    alphaMixing mA mB μ =
      sSup {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ MeasurableSet[mB] B ∧
        r = |μ.real (A ∩ B) - μ.real A * μ.real B|} :=
  rfl

/-- Ibragimov uniform ($\phi$-) mixing coefficient between two measurable space structures
`mA` and `mB` on `Ω` with respect to a measure `μ`:
$\phi(\mathcal{A}, \mathcal{B}; \mu) = \sup_{A \in \mathcal{A},\, \mu(A) > 0,\, B \in \mathcal{B}}
|\mu(A \cap B) / \mu(A) - \mu(B)|$. -/
noncomputable def phiMixing {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ.real A ∧ MeasurableSet[mB] B ∧
    r = |μ.real (A ∩ B) / μ.real A - μ.real B|}

/-- Definitional equality for `phiMixing`. -/
lemma phiMixing_def {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    phiMixing mA mB μ =
      sSup {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ.real A ∧ MeasurableSet[mB] B ∧
        r = |μ.real (A ∩ B) / μ.real A - μ.real B|} :=
  rfl

end SigmaAlgebraMixing

section SigmaAlgebraMixingBasic

variable {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The defining set of `alphaMixing mA mB μ` is nonempty, since `A = ∅` and `B = ∅` witness `0`. -/
lemma nonempty_alphaMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ MeasurableSet[mB] B ∧
      r = |μ.real (A ∩ B) - μ.real A * μ.real B|}.Nonempty :=
  ⟨0, ∅, ∅, @MeasurableSet.empty Ω mA, @MeasurableSet.empty Ω mB, by simp⟩

private lemma abs_measureReal_inter_sub_mul_le_univ [IsFiniteMeasure μ] (A B : Set Ω) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤
      μ.real Set.univ + μ.real Set.univ * μ.real Set.univ := by
  have hAB : μ.real (A ∩ B) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have hmul : μ.real A * μ.real B ≤ μ.real Set.univ * μ.real Set.univ :=
    mul_le_mul (measureReal_mono (Set.subset_univ _)) (measureReal_mono (Set.subset_univ _))
      measureReal_nonneg measureReal_nonneg
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    linarith)

/-- Under a finite measure `μ`, the defining set of `alphaMixing mA mB μ` is bounded above. -/
lemma bddAbove_alphaMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    BddAbove {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ MeasurableSet[mB] B ∧
      r = |μ.real (A ∩ B) - μ.real A * μ.real B|} :=
  ⟨μ.real Set.univ + μ.real Set.univ * μ.real Set.univ,
    fun _ ⟨A, B, _, _, hr⟩ ↦ hr ▸ abs_measureReal_inter_sub_mul_le_univ A B⟩

/-- Pointwise upper bound on covariance-type event discrepancies by `alphaMixing mA mB μ`. -/
lemma le_alphaMixing [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ alphaMixing mA mB μ :=
  le_csSup (bddAbove_alphaMixing_set mA mB μ) ⟨A, B, hA, hB, rfl⟩

/-- Least-upper-bound characterization of `alphaMixing mA mB μ ≤ c` for a finite measure `μ`. -/
lemma alphaMixing_le_iff [IsFiniteMeasure μ] {c : ℝ} :
    alphaMixing mA mB μ ≤ c ↔
      ∀ A B : Set Ω, MeasurableSet[mA] A → MeasurableSet[mB] B →
        |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ c := by
  rw [alphaMixing_def, csSup_le_iff (bddAbove_alphaMixing_set mA mB μ)
    (nonempty_alphaMixing_set mA mB μ)]
  exact ⟨fun h A B hA hB ↦ h _ ⟨A, B, hA, hB, rfl⟩,
    fun h _ ⟨A, B, hA, hB, hr⟩ ↦ hr ▸ h A B hA hB⟩

private lemma abs_measureReal_div_sub_le_one_add_univ [IsFiniteMeasure μ]
    {A : Set Ω} (hApos : 0 < μ.real A) (B : Set Ω) :
    |μ.real (A ∩ B) / μ.real A - μ.real B| ≤ 1 + μ.real Set.univ := by
  have hdiv0 : 0 ≤ μ.real (A ∩ B) / μ.real A := div_nonneg measureReal_nonneg hApos.le
  have hdiv1 : μ.real (A ∩ B) / μ.real A ≤ 1 :=
    (div_le_one hApos).mpr (measureReal_mono Set.inter_subset_left)
  have hB : μ.real B ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg hdiv0, abs_of_nonneg measureReal_nonneg]; linarith)

/-- Under a finite measure `μ`, the defining set of `phiMixing mA mB μ` is bounded above. -/
lemma bddAbove_phiMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    BddAbove {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ.real A ∧ MeasurableSet[mB] B ∧
      r = |μ.real (A ∩ B) / μ.real A - μ.real B|} :=
  ⟨1 + μ.real Set.univ,
    fun _ ⟨_, B, _, hApos, _, hr⟩ ↦ hr ▸ abs_measureReal_div_sub_le_one_add_univ hApos B⟩

/-- Under a probability measure `μ`, the defining set of `phiMixing mA mB μ` is nonempty,
witnessed by `A = Set.univ` and `B = ∅`. -/
lemma nonempty_phiMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ.real A ∧ MeasurableSet[mB] B ∧
      r = |μ.real (A ∩ B) / μ.real A - μ.real B|}.Nonempty :=
  ⟨0, Set.univ, ∅, @MeasurableSet.univ Ω mA, by simp, @MeasurableSet.empty Ω mB, by simp⟩

/-- Pointwise upper bound on conditional probability discrepancies by `phiMixing mA mB μ`
whenever `0 < μ.real A`. -/
lemma le_phiMixing_of_pos [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet[mA] A) (hApos : 0 < μ.real A) (hB : MeasurableSet[mB] B) :
    |μ.real (A ∩ B) / μ.real A - μ.real B| ≤ phiMixing mA mB μ :=
  le_csSup (bddAbove_phiMixing_set mA mB μ) ⟨A, B, hA, hApos, hB, rfl⟩

/-- Division-free multiplicative $\phi$-mixing inequality
`|\mu(A \cap B) - \mu(A)\mu(B)| \le \phi(\mathcal{A}, \mathcal{B}; \mu)\mu(A)`, valid for every
`A ∈ mA` and `B ∈ mB` including null events `μ.real A = 0`. -/
lemma mul_le_phiMixing_mul [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ phiMixing mA mB μ * μ.real A := by
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ.real A) with hA0 | hApos
  · have hAB0 : μ.real (A ∩ B) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans hA0.symm.le) measureReal_nonneg
    simp [← hA0, hAB0]
  · have h := mul_le_mul_of_nonneg_right (le_phiMixing_of_pos hA hApos hB) hApos.le
    have hrewrite :
        |μ.real (A ∩ B) - μ.real A * μ.real B| =
          |μ.real (A ∩ B) / μ.real A - μ.real B| * μ.real A := by
      calc
        |μ.real (A ∩ B) - μ.real A * μ.real B|
            = |(μ.real (A ∩ B) / μ.real A - μ.real B) * μ.real A| := by
              rw [sub_mul, div_mul_cancel₀ _ hApos.ne', mul_comm]
        _ = |μ.real (A ∩ B) / μ.real A - μ.real B| * |μ.real A| := abs_mul _ _
        _ = |μ.real (A ∩ B) / μ.real A - μ.real B| * μ.real A := by rw [abs_of_pos hApos]
    linarith

/-- Least-upper-bound characterization of `phiMixing mA mB μ ≤ c` on a probability space. -/
lemma phiMixing_le_iff [IsProbabilityMeasure μ] {c : ℝ} :
    phiMixing mA mB μ ≤ c ↔
      ∀ A B : Set Ω, MeasurableSet[mA] A → 0 < μ.real A → MeasurableSet[mB] B →
        |μ.real (A ∩ B) / μ.real A - μ.real B| ≤ c := by
  rw [phiMixing_def, csSup_le_iff (bddAbove_phiMixing_set mA mB μ)
    (nonempty_phiMixing_set mA mB μ)]
  exact ⟨fun h A B hA hApos hB ↦ h _ ⟨A, B, hA, hApos, hB, rfl⟩,
    fun h _ ⟨A, B, hA, hApos, hB, hr⟩ ↦ hr ▸ h A B hA hApos hB⟩

/-- The strong mixing coefficient `alphaMixing mA mB 0` with respect to the zero measure
vanishes. -/
@[simp, grind =]
lemma alphaMixing_zero_measure (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] :
    alphaMixing mA mB (0 : Measure Ω) = 0 := by
  refine le_antisymm (alphaMixing_le_iff.mpr fun _ _ _ _ ↦ by simp) ?_
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- The uniform mixing coefficient `phiMixing mA mB 0` with respect to the zero measure
vanishes. -/
@[simp, grind =]
lemma phiMixing_zero_measure (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] :
    phiMixing mA mB (0 : Measure Ω) = 0 := by
  have hempty :
      {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧
        0 < (0 : Measure Ω).real A ∧ MeasurableSet[mB] B ∧
        r = |(0 : Measure Ω).real (A ∩ B) / (0 : Measure Ω).real A -
          (0 : Measure Ω).real B|} = ∅ := by ext; simp
  rw [phiMixing_def, hempty, Real.sSup_empty]

end SigmaAlgebraMixingBasic

/-! ### Ordering, universal bounds, and independence characterizations -/

section OrderingAndIndependence

variable {Ω : Type*} {mA mB mA₁ mA₂ mB₁ mB₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Symmetry of the strong ($\alpha$-) mixing coefficient in its two $\sigma$-algebra arguments. -/
theorem alphaMixing_comm (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    alphaMixing mA mB μ = alphaMixing mB mA μ := by
  rw [alphaMixing_def, alphaMixing_def]
  congr 1; ext r
  constructor <;> rintro ⟨A, B, hA, hB, rfl⟩ <;>
    exact ⟨B, A, hB, hA, by rw [Set.inter_comm, mul_comm]⟩

/-- Nonnegativity of `alphaMixing mA mB μ`. -/
theorem alphaMixing_nonneg (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    0 ≤ alphaMixing mA mB μ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Nonnegativity of `phiMixing mA mB μ`. -/
theorem phiMixing_nonneg (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    0 ≤ phiMixing mA mB μ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

private lemma alphaMixing_le_univ_add (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    alphaMixing mA mB μ ≤ μ.real Set.univ + μ.real Set.univ * μ.real Set.univ :=
  alphaMixing_le_iff.mpr fun A B _ _ ↦ abs_measureReal_inter_sub_mul_le_univ A B

private lemma phiMixing_le_one_add_univ (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    phiMixing mA mB μ ≤ 1 + μ.real Set.univ := by
  rw [phiMixing_def]
  set S := {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ.real A ∧ MeasurableSet[mB] B ∧
    r = |μ.real (A ∩ B) / μ.real A - μ.real B|}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]; linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
  · exact csSup_le hS fun _ ⟨_, B, _, hApos, _, hr⟩ ↦
      hr ▸ abs_measureReal_div_sub_le_one_add_univ hApos B

/-- Monotonicity of `alphaMixing` with respect to coarsening/refining sub-$\sigma$-algebras. -/
theorem alphaMixing_mono [IsFiniteMeasure μ] (hA : mA₁ ≤ mA₂) (hB : mB₁ ≤ mB₂) :
    alphaMixing mA₁ mB₁ μ ≤ alphaMixing mA₂ mB₂ μ :=
  alphaMixing_le_iff.mpr fun _ _ hmA hmB ↦ le_alphaMixing (hA _ hmA) (hB _ hmB)

/-- Monotonicity of `phiMixing` with respect to coarsening/refining sub-$\sigma$-algebras. -/
theorem phiMixing_mono [IsFiniteMeasure μ] (hA : mA₁ ≤ mA₂) (hB : mB₁ ≤ mB₂) :
    phiMixing mA₁ mB₁ μ ≤ phiMixing mA₂ mB₂ μ := by
  rw [phiMixing_def]
  set S₁ := {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA₁] A ∧ 0 < μ.real A ∧ MeasurableSet[mB₁] B ∧
    r = |μ.real (A ∩ B) / μ.real A - μ.real B|}
  rcases S₁.eq_empty_or_nonempty with hS₁ | hS₁
  · rw [hS₁, Real.sSup_empty]
    exact phiMixing_nonneg mA₂ mB₂ μ
  · refine csSup_le hS₁ ?_
    rintro r ⟨A, B, hmA, hApos, hmB, rfl⟩
    exact le_phiMixing_of_pos (hA A hmA) hApos (hB B hmB)

/-- Quantitative comparison `2 * alphaMixing mA mB μ ≤ phiMixing mA mB μ` on a probability space
when `mA ≤ mΩ`. -/
theorem two_mul_alphaMixing_le_phiMixing [IsProbabilityMeasure μ] (hmA : mA ≤ mΩ) :
    2 * alphaMixing mA mB μ ≤ phiMixing mA mB μ := by
  suffices h : alphaMixing mA mB μ ≤ phiMixing mA mB μ / 2 by linarith
  rw [alphaMixing_le_iff]
  intro A B hA hB
  have hAm : MeasurableSet A := hmA A hA
  have h1 := mul_le_phiMixing_mul (μ := μ) hA hB
  have h2 := mul_le_phiMixing_mul (μ := μ) hA.compl hB
  have hpart : μ.real (A ∩ B) + μ.real (Aᶜ ∩ B) = μ.real B := by
    have hsdiff : B \ A = Aᶜ ∩ B := by ext; simp [and_comm]
    simpa [Set.inter_comm, hsdiff] using measureReal_inter_add_sdiff (μ := μ) (s := B) hAm
  have hcompl : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hAm
  have hsum_phi : phiMixing mA mB μ * μ.real A + phiMixing mA mB μ * μ.real Aᶜ =
      phiMixing mA mB μ := by rw [hcompl]; ring
  have heq : |μ.real (Aᶜ ∩ B) - μ.real Aᶜ * μ.real B| =
      |μ.real (A ∩ B) - μ.real A * μ.real B| := by
    have hneg : μ.real (Aᶜ ∩ B) - μ.real Aᶜ * μ.real B =
        -(μ.real (A ∩ B) - μ.real A * μ.real B) := by rw [hcompl]; linarith
    rw [hneg, abs_neg]
  linarith

/-- Universal upper bound `phiMixing mA mB μ ≤ 1` on a probability space. -/
theorem phiMixing_le_one (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    phiMixing mA mB μ ≤ 1 := by
  rw [phiMixing_le_iff]
  intro A B _ hApos _
  have hdiv0 : 0 ≤ μ.real (A ∩ B) / μ.real A := div_nonneg measureReal_nonneg hApos.le
  have hdiv1 : μ.real (A ∩ B) / μ.real A ≤ 1 :=
    (div_le_one hApos).mpr (measureReal_mono Set.inter_subset_left)
  have hB0 : 0 ≤ μ.real B := measureReal_nonneg
  have hB1 : μ.real B ≤ 1 := (measureReal_mono (Set.subset_univ B)).trans probReal_univ.le
  rw [abs_le]
  constructor <;> linarith

/-- Sharp universal upper bound `alphaMixing mA mB μ ≤ 1 / 4` on a probability space when
`mA ≤ mΩ`. -/
theorem alphaMixing_le_quarter [IsProbabilityMeasure μ] (hmA : mA ≤ mΩ) :
    alphaMixing mA mB μ ≤ 1 / 4 := by
  rw [alphaMixing_le_iff]
  intro A B hA _
  have hAm : MeasurableSet A := hmA A hA
  set x := μ.real (A ∩ B)
  set p := μ.real A
  set q := μ.real B
  have hx0 : 0 ≤ x := measureReal_nonneg
  have hxp : x ≤ p := measureReal_mono Set.inter_subset_left
  have hxq : x ≤ q := measureReal_mono Set.inter_subset_right
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans probReal_univ.le
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := (measureReal_mono (Set.subset_univ B)).trans probReal_univ.le
  have hsum : p + q - 1 ≤ x := by
    have hpart : x + μ.real (B \ A) = q := by
      simpa [x, q, Set.inter_comm] using measureReal_inter_add_sdiff (μ := μ) (s := B) hAm
    have hdiff_le : μ.real (B \ A) ≤ 1 - p :=
      (measureReal_mono (show B \ A ⊆ Aᶜ from fun _ hω ↦ hω.2)).trans
        (probReal_compl_eq_one_sub hAm).le
    linarith
  have hsqp : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
  have hsqq : 0 ≤ (q - 1 / 2) ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor
  · rcases le_total (p + q) 1 with hpq | hpq
    · nlinarith [mul_le_mul_of_nonneg_left (show q ≤ 1 - p by linarith) hp0]
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 - q ≤ p by linarith)
        (show 0 ≤ 1 - p by linarith)]
  · rcases le_total p q with hpq | hpq
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 - q ≤ 1 - p by linarith) hp0]
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 - p ≤ 1 - q by linarith) hq0]

private lemma measureReal_inter_eq_mul_iff [IsFiniteMeasure μ] {A B : Set Ω} :
    μ.real (A ∩ B) = μ.real A * μ.real B ↔ μ (A ∩ B) = μ A * μ B := by
  constructor
  · intro h
    rw [← ofReal_measureReal (μ := μ) (s := A ∩ B), h, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal, ofReal_measureReal]
  · intro h
    have hlhs : ENNReal.ofReal (μ.real (A ∩ B)) = ENNReal.ofReal (μ.real A * μ.real B) := by
      rw [ofReal_measureReal, h, ENNReal.ofReal_mul measureReal_nonneg,
        ofReal_measureReal, ofReal_measureReal]
    exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg
      (mul_nonneg measureReal_nonneg measureReal_nonneg)).mp hlhs

/-- Strong mixing coefficient vanishes if and only if `mA` and `mB` are independent under `μ`. -/
theorem alphaMixing_eq_zero_iff_indep [IsProbabilityMeasure μ] :
    alphaMixing mA mB μ = 0 ↔ Indep mA mB μ := by
  rw [le_antisymm_iff, and_iff_left (alphaMixing_nonneg mA mB μ), alphaMixing_le_iff, Indep_iff]
  constructor
  · intro h A B hA hB
    exact measureReal_inter_eq_mul_iff.mp (sub_eq_zero.mp (abs_nonpos_iff.mp (h A B hA hB)))
  · intro h A B hA hB
    rw [measureReal_inter_eq_mul_iff.mpr (h A B hA hB), sub_self, abs_zero]

/-- Uniform mixing coefficient vanishes if and only if `mA` and `mB` are independent under `μ`. -/
theorem phiMixing_eq_zero_iff_indep [IsProbabilityMeasure μ] :
    phiMixing mA mB μ = 0 ↔ Indep mA mB μ := by
  rw [Indep_iff]
  constructor
  · intro h0 A B hA hB
    have hmul := mul_le_phiMixing_mul (μ := μ) hA hB
    rw [h0, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmul
    exact measureReal_inter_eq_mul_iff.mp hmul
  · intro hindep
    refine le_antisymm (phiMixing_le_iff.mpr fun A B hA hApos hB ↦ ?_) (phiMixing_nonneg mA mB μ)
    rw [measureReal_inter_eq_mul_iff.mpr (hindep A B hA hB),
      mul_div_cancel_left₀ _ hApos.ne', sub_self, abs_zero]

/-- The strong mixing coefficient `alphaMixing ⊥ mB μ` with the trivial $\sigma$-algebra on the
left vanishes on a probability space. -/
@[simp, grind =]
lemma alphaMixing_bot_left (mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    alphaMixing ⊥ mB μ = 0 :=
  alphaMixing_eq_zero_iff_indep.mpr (indep_bot_left mB)

/-- The strong mixing coefficient `alphaMixing mA ⊥ μ` with the trivial $\sigma$-algebra on the
right vanishes on a probability space. -/
@[simp, grind =]
lemma alphaMixing_bot_right (mA : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    alphaMixing mA ⊥ μ = 0 :=
  alphaMixing_eq_zero_iff_indep.mpr (indep_bot_right mA)

/-- The uniform mixing coefficient `phiMixing ⊥ mB μ` with the trivial $\sigma$-algebra on the
left vanishes on a probability space. -/
@[simp, grind =]
lemma phiMixing_bot_left (mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    phiMixing ⊥ mB μ = 0 :=
  phiMixing_eq_zero_iff_indep.mpr (indep_bot_left mB)

/-- The uniform mixing coefficient `phiMixing mA ⊥ μ` with the trivial $\sigma$-algebra on the
right vanishes on a probability space. -/
@[simp, grind =]
lemma phiMixing_bot_right (mA : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    phiMixing mA ⊥ μ = 0 :=
  phiMixing_eq_zero_iff_indep.mpr (indep_bot_right mA)

end OrderingAndIndependence

/-! ### Past/future block $\sigma$-algebras and lag-$k$ process mixing coefficients -/

section ProcessMixing

/-- Canonical past sub-$\sigma$-algebra $\mathcal{F}_{-\infty}^t = \bigvee_{s \le t} \sigma(X_s)$
generated by a $\mathbb{Z}$-indexed stochastic process `X` up to time `t`. -/
@[instance_reducible]
def pastSigma {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) : MeasurableSpace Ω :=
  sSup {m : MeasurableSpace Ω | ∃ s : ℤ, s ≤ t ∧ m = MeasurableSpace.comap (X s) inferInstance}

/-- Definitional equality for `pastSigma`. -/
lemma pastSigma_def {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) :
    pastSigma X t =
      sSup {m : MeasurableSpace Ω |
        ∃ s : ℤ, s ≤ t ∧ m = MeasurableSpace.comap (X s) inferInstance} :=
  rfl

/-- Canonical future sub-$\sigma$-algebra $\mathcal{F}_t^{\infty} = \bigvee_{s \ge t} \sigma(X_s)$
generated by a $\mathbb{Z}$-indexed stochastic process `X` from time `t` onwards. -/
@[instance_reducible]
def futureSigma {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) : MeasurableSpace Ω :=
  sSup {m : MeasurableSpace Ω | ∃ s : ℤ, t ≤ s ∧ m = MeasurableSpace.comap (X s) inferInstance}

/-- Definitional equality for `futureSigma`. -/
lemma futureSigma_def {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) :
    futureSigma X t =
      sSup {m : MeasurableSpace Ω |
        ∃ s : ℤ, t ≤ s ∧ m = MeasurableSpace.comap (X s) inferInstance} :=
  rfl

/-- Coordinate `X s` is measurable with respect to `pastSigma X t` whenever `s ≤ t`. -/
lemma measurable_pastSigma_of_le {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E)
    {s t : ℤ} (hst : s ≤ t) :
    Measurable[pastSigma X t] (X s) :=
  (comap_measurable (X s)).mono (le_sSup ⟨s, hst, rfl⟩) le_rfl

/-- Coordinate `X t` is measurable with respect to `pastSigma X t`. -/
lemma measurable_pastSigma_self {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) :
    Measurable[pastSigma X t] (X t) :=
  measurable_pastSigma_of_le X le_rfl

/-- Coordinate `X s` is measurable with respect to `futureSigma X t` whenever `t ≤ s`. -/
lemma measurable_futureSigma_of_le {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E)
    {s t : ℤ} (hts : t ≤ s) :
    Measurable[futureSigma X t] (X s) :=
  (comap_measurable (X s)).mono (le_sSup ⟨s, hts, rfl⟩) le_rfl

/-- Coordinate `X t` is measurable with respect to `futureSigma X t`. -/
lemma measurable_futureSigma_self {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) :
    Measurable[futureSigma X t] (X t) :=
  measurable_futureSigma_of_le X le_rfl

/-- `pastSigma X` is monotone (filtrating) in time `t`. -/
lemma pastSigma_mono {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) :
    Monotone (pastSigma X) := fun _ _ ht ↦
  sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ le_sSup ⟨s, hs.trans ht, rfl⟩

/-- `futureSigma X` is antitone in time `t`. -/
lemma futureSigma_anti {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) :
    Antitone (futureSigma X) := fun _ _ ht ↦
  sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ le_sSup ⟨s, ht.trans hs, rfl⟩

/-- If every coordinate `X s` is measurable with respect to an ambient measurable space `mΩ`, then
`pastSigma X t ≤ mΩ`. -/
lemma pastSigma_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {X : ℤ → Ω → E} (hX : ∀ s : ℤ, Measurable (X s)) (t : ℤ) :
    pastSigma X t ≤ mΩ := by
  refine sSup_le ?_
  rintro m ⟨s, -, rfl⟩
  exact (hX s).comap_le

/-- If every coordinate `X s` is measurable with respect to an ambient measurable space `mΩ`, then
`futureSigma X t ≤ mΩ`. -/
lemma futureSigma_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {X : ℤ → Ω → E} (hX : ∀ s : ℤ, Measurable (X s)) (t : ℤ) :
    futureSigma X t ≤ mΩ := by
  refine sSup_le ?_
  rintro m ⟨s, -, rfl⟩
  exact (hX s).comap_le

/-- The past sub-$\sigma$-algebra `pastSigma` of a constant process is the trivial
$\sigma$-algebra `⊥`. -/
@[simp]
lemma pastSigma_const {Ω E : Type*} [MeasurableSpace E] (c : E) (t : ℤ) :
    (pastSigma (fun _ _ ↦ c) t : MeasurableSpace Ω) = ⊥ := by
  refine le_antisymm (sSup_le ?_) bot_le
  rintro m ⟨s, -, rfl⟩
  exact (@measurable_const E Ω _ ⊥ c).comap_le

/-- The future sub-$\sigma$-algebra `futureSigma` of a constant process is the trivial
$\sigma$-algebra `⊥`. -/
@[simp]
lemma futureSigma_const {Ω E : Type*} [MeasurableSpace E] (c : E) (t : ℤ) :
    (futureSigma (fun _ _ ↦ c) t : MeasurableSpace Ω) = ⊥ := by
  refine le_antisymm (sSup_le ?_) bot_le
  rintro m ⟨s, -, rfl⟩
  exact (@measurable_const E Ω _ ⊥ c).comap_le

/-- The past sub-$\sigma$-algebra `pastSigma` of the time-invariant identity process
`fun _ ω ↦ ω` equals the ambient measurable space on `Ω`. -/
@[simp]
lemma pastSigma_id {Ω : Type*} [mΩ : MeasurableSpace Ω] (t : ℤ) :
    pastSigma (fun (_ : ℤ) (ω : Ω) ↦ ω) t = mΩ := by
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨t, le_rfl, MeasurableSpace.comap_id.symm⟩)
  rintro m ⟨_, -, rfl⟩
  exact MeasurableSpace.comap_id.le

/-- The future sub-$\sigma$-algebra `futureSigma` of the time-invariant identity process
`fun _ ω ↦ ω` equals the ambient measurable space on `Ω`. -/
@[simp]
lemma futureSigma_id {Ω : Type*} [mΩ : MeasurableSpace Ω] (t : ℤ) :
    futureSigma (fun (_ : ℤ) (ω : Ω) ↦ ω) t = mΩ := by
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨t, le_rfl, MeasurableSpace.comap_id.symm⟩)
  rintro m ⟨_, -, rfl⟩
  exact MeasurableSpace.comap_id.le

/-- Process lag-$k$ strong ($\alpha$-) mixing coefficient
$\alpha_X(k) = \sup_{t \in \mathbb{Z}} \alpha(\mathcal{F}_{-\infty}^t,
\mathcal{F}_{t+k}^{\infty}; \mu)$. -/
noncomputable def processAlphaMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) : ℝ :=
  sSup (Set.range fun t : ℤ ↦ alphaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ)

/-- Definitional equality for `processAlphaMixing`. -/
lemma processAlphaMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    processAlphaMixing X μ k =
      sSup (Set.range fun t : ℤ ↦ alphaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ) :=
  rfl

/-- Process lag-$k$ uniform ($\phi$-) mixing coefficient
$\phi_X(k) = \sup_{t \in \mathbb{Z}} \phi(\mathcal{F}_{-\infty}^t,
\mathcal{F}_{t+k}^{\infty}; \mu)$. -/
noncomputable def processPhiMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) : ℝ :=
  sSup (Set.range fun t : ℤ ↦ phiMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ)

/-- Definitional equality for `processPhiMixing`. -/
lemma processPhiMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    processPhiMixing X μ k =
      sSup (Set.range fun t : ℤ ↦ phiMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ) :=
  rfl

private lemma bddAbove_range_alphaMixing_pastSigma_futureSigma
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℕ) :
    BddAbove (Set.range fun t : ℤ ↦
      alphaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ) :=
  ⟨μ.real Set.univ + μ.real Set.univ * μ.real Set.univ,
    fun _ ⟨t, hr⟩ ↦ hr ▸ alphaMixing_le_univ_add (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ⟩

private lemma bddAbove_range_phiMixing_pastSigma_futureSigma
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℕ) :
    BddAbove (Set.range fun t : ℤ ↦
      phiMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ) :=
  ⟨1 + μ.real Set.univ,
    fun _ ⟨t, hr⟩ ↦ hr ▸ phiMixing_le_one_add_univ (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ⟩

/-- Every time-$t$ block strong mixing coefficient at lag `k` is bounded by
`processAlphaMixing X μ k`. -/
lemma alphaMixing_pastSigma_futureSigma_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) [IsFiniteMeasure μ] (t : ℤ) (k : ℕ) :
    alphaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ ≤ processAlphaMixing X μ k :=
  le_csSup (bddAbove_range_alphaMixing_pastSigma_futureSigma X μ k) ⟨t, rfl⟩

/-- Every time-$t$ block uniform mixing coefficient at lag `k` is bounded by
`processPhiMixing X μ k`. -/
lemma phiMixing_pastSigma_futureSigma_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) [IsFiniteMeasure μ] (t : ℤ) (k : ℕ) :
    phiMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ ≤ processPhiMixing X μ k :=
  le_csSup (bddAbove_range_phiMixing_pastSigma_futureSigma X μ k) ⟨t, rfl⟩

/-- Least-upper-bound characterization of `processAlphaMixing X μ k ≤ c`. -/
lemma processAlphaMixing_le_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ} {c : ℝ} :
    processAlphaMixing X μ k ≤ c ↔
      ∀ t : ℤ, alphaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ ≤ c := by
  rw [processAlphaMixing_def, csSup_le_iff
    (bddAbove_range_alphaMixing_pastSigma_futureSigma X μ k) (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-- Least-upper-bound characterization of `processPhiMixing X μ k ≤ c`. -/
lemma processPhiMixing_le_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ} {c : ℝ} :
    processPhiMixing X μ k ≤ c ↔
      ∀ t : ℤ, phiMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ ≤ c := by
  rw [processPhiMixing_def, csSup_le_iff
    (bddAbove_range_phiMixing_pastSigma_futureSigma X μ k) (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-- Nonnegativity of `processAlphaMixing X μ k`. -/
lemma processAlphaMixing_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    0 ≤ processAlphaMixing X μ k :=
  Real.sSup_nonneg fun _ ⟨t, ht⟩ ↦
    ht ▸ alphaMixing_nonneg (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ

/-- Nonnegativity of `processPhiMixing X μ k`. -/
lemma processPhiMixing_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    0 ≤ processPhiMixing X μ k :=
  Real.sSup_nonneg fun _ ⟨t, ht⟩ ↦
    ht ▸ phiMixing_nonneg (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ

/-- Process strong mixing coefficients `processAlphaMixing X μ` are antitone in the lag `k`. -/
theorem processAlphaMixing_anti {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Antitone (processAlphaMixing X μ) := fun _ _ hk ↦
  processAlphaMixing_le_iff.mpr fun t ↦
    (alphaMixing_mono le_rfl (futureSigma_anti X (by omega))).trans
      (alphaMixing_pastSigma_futureSigma_le X μ t _)

/-- Process uniform mixing coefficients `processPhiMixing X μ` are antitone in the lag `k`. -/
theorem processPhiMixing_anti {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Antitone (processPhiMixing X μ) := fun _ _ hk ↦
  processPhiMixing_le_iff.mpr fun t ↦
    (phiMixing_mono le_rfl (futureSigma_anti X (by omega))).trans
      (phiMixing_pastSigma_futureSigma_le X μ t _)

/-- Quantitative comparison `2 * processAlphaMixing X μ k ≤ processPhiMixing X μ k` for a
measurable process on a probability space. -/
theorem two_mul_processAlphaMixing_le_processPhiMixing
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : ∀ s : ℤ, Measurable (X s)) (k : ℕ) :
    2 * processAlphaMixing X μ k ≤ processPhiMixing X μ k := by
  suffices h : processAlphaMixing X μ k ≤ processPhiMixing X μ k / 2 by linarith
  rw [processAlphaMixing_le_iff]
  intro t
  have h1 := two_mul_alphaMixing_le_phiMixing (mB := futureSigma X (t + (k : ℤ)))
    (μ := μ) (pastSigma_le hX t)
  have h2 := phiMixing_pastSigma_futureSigma_le X μ t k
  linarith

/-- Universal bound `processPhiMixing X μ k ≤ 1` on a probability space. -/
theorem processPhiMixing_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    processPhiMixing X μ k ≤ 1 :=
  processPhiMixing_le_iff.mpr fun t ↦ phiMixing_le_one (pastSigma X t) (futureSigma X (t + k)) μ

/-- Sharp universal bound `processAlphaMixing X μ k ≤ 1 / 4` for a measurable process on a
probability space. -/
theorem processAlphaMixing_le_quarter {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : ∀ s : ℤ, Measurable (X s)) (k : ℕ) :
    processAlphaMixing X μ k ≤ 1 / 4 :=
  processAlphaMixing_le_iff.mpr fun t ↦ alphaMixing_le_quarter (pastSigma_le hX t)

/-- Every lag-$k$ strong mixing coefficient `processAlphaMixing` of a constant process vanishes
on a probability space. -/
@[simp]
lemma processAlphaMixing_const {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (c : E) (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    processAlphaMixing (fun _ _ ↦ c) μ k = 0 := by
  simp [processAlphaMixing_def]

/-- Every lag-$k$ uniform mixing coefficient `processPhiMixing` of a constant process vanishes
on a probability space. -/
@[simp]
lemma processPhiMixing_const {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (c : E) (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    processPhiMixing (fun _ _ ↦ c) μ k = 0 := by
  simp [processPhiMixing_def]

/-- Every lag-$k$ strong mixing coefficient `processAlphaMixing` of the time-invariant identity
process `fun _ ω ↦ ω` equals `alphaMixing mΩ mΩ μ`. -/
@[simp]
lemma processAlphaMixing_id {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) :
    processAlphaMixing (fun (_ : ℤ) (ω : Ω) ↦ ω) μ k = alphaMixing mΩ mΩ μ := by
  simp [processAlphaMixing_def]

/-- Every lag-$k$ uniform mixing coefficient `processPhiMixing` of the time-invariant identity
process `fun _ ω ↦ ω` equals `phiMixing mΩ mΩ μ`. -/
@[simp]
lemma processPhiMixing_id {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) :
    processPhiMixing (fun (_ : ℤ) (ω : Ω) ↦ ω) μ k = phiMixing mΩ mΩ μ := by
  simp [processPhiMixing_def]

end ProcessMixing

/-! ### Sharpness and separation witnesses on `Bool` -/

section SeparationWitnesses

private lemma set_bool_cases (S : Set Bool) :
    S = ∅ ∨ S = Set.univ ∨ S = {true} ∨ S = {false} := by
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · right; left; ext b; cases b <;> simp [ht, hf]
  · right; right; left; ext b; cases b <;> simp [ht, hf]
  · right; right; right; ext b; cases b <;> simp [ht, hf]
  · left; ext b; cases b <;> simp [ht, hf]

private lemma bool_probReal_false (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {false} = 1 - μ.real {true} := by
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [← hcompl, probReal_compl_eq_one_sub (MeasurableSet.singleton true)]

/-- Exact evaluation of `alphaMixing ⊤ ⊤ μ` for any probability measure `μ` on `Bool`:
$\alpha(\top, \top; \mu) = p(1 - p)$ with $p = \mu(\{\mathrm{true}\})$. -/
theorem alphaMixing_top_bool (μ : Measure Bool) [IsProbabilityMeasure μ] :
    alphaMixing (⊤ : MeasurableSpace Bool) ⊤ μ = μ.real {true} * (1 - μ.real {true}) := by
  set p := μ.real {true}
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := (measureReal_mono (Set.subset_univ {true})).trans probReal_univ.le
  have hfalse : μ.real {false} = 1 - p := bool_probReal_false μ
  have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  refine le_antisymm (alphaMixing_le_iff.mpr fun A B _ _ ↦ ?_) ?_
  · rcases set_bool_cases A with rfl | rfl | rfl | rfl
    · simpa using hp1p
    · rw [Set.univ_inter, probReal_univ, one_mul, sub_self, abs_zero]; exact hp1p
    · rcases set_bool_cases B with rfl | rfl | rfl | rfl
      · simpa using hp1p
      · rw [Set.inter_univ, probReal_univ, mul_one, sub_self, abs_zero]; exact hp1p
      · rw [Set.inter_self, show p - p * p = p * (1 - p) by ring, abs_of_nonneg hp1p]
      · rw [show ({true} ∩ {false} : Set Bool) = ∅ by ext b; cases b <;> simp,
          measureReal_empty, hfalse, zero_sub, abs_neg, abs_of_nonneg hp1p]
    · rcases set_bool_cases B with rfl | rfl | rfl | rfl
      · simpa using hp1p
      · rw [Set.inter_univ, probReal_univ, mul_one, sub_self, abs_zero]; exact hp1p
      · rw [show ({false} ∩ {true} : Set Bool) = ∅ by ext b; cases b <;> simp,
          measureReal_empty, hfalse, zero_sub, abs_neg, mul_comm, abs_of_nonneg hp1p]
      · rw [Set.inter_self, hfalse,
          show 1 - p - (1 - p) * (1 - p) = p * (1 - p) by ring, abs_of_nonneg hp1p]
  · have hle := le_alphaMixing (mA := (⊤ : MeasurableSpace Bool)) (mB := ⊤) (μ := μ)
      (A := {true}) (B := {true}) trivial trivial
    rwa [Set.inter_self, show p - p * p = p * (1 - p) by ring, abs_of_nonneg hp1p] at hle

/-- Exact evaluation of `phiMixing ⊤ ⊤ μ` for any non-degenerate probability measure `μ` on `Bool`:
$\phi(\top, \top; \mu) = \max(p, 1 - p)$ when $0 < p < 1$ with $p = \mu(\{\mathrm{true}\})$. -/
theorem phiMixing_top_bool (μ : Measure Bool) [IsProbabilityMeasure μ]
    (hp0 : 0 < μ.real {true}) (hp1 : μ.real {true} < 1) :
    phiMixing (⊤ : MeasurableSpace Bool) ⊤ μ = max (μ.real {true}) (1 - μ.real {true}) := by
  set p := μ.real {true}
  have hfalse : μ.real {false} = 1 - p := bool_probReal_false μ
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hmax0 : 0 ≤ max p (1 - p) := hp0.le.trans (le_max_left _ _)
  refine le_antisymm (phiMixing_le_iff.mpr fun A B _ hApos _ ↦ ?_) (max_le ?_ ?_)
  · rcases set_bool_cases A with rfl | rfl | rfl | rfl
    · simp at hApos
    · rw [Set.univ_inter, probReal_univ, div_one, sub_self, abs_zero]; exact hmax0
    · rcases set_bool_cases B with rfl | rfl | rfl | rfl
      · simpa using hmax0
      · rw [Set.inter_univ, div_self hp0.ne', probReal_univ, sub_self, abs_zero]; exact hmax0
      · rw [Set.inter_self, div_self hp0.ne', abs_of_pos hq0]; exact le_max_right _ _
      · rw [show ({true} ∩ {false} : Set Bool) = ∅ by ext b; cases b <;> simp,
          measureReal_empty, zero_div, hfalse, zero_sub, abs_neg, abs_of_pos hq0]
        exact le_max_right _ _
    · rcases set_bool_cases B with rfl | rfl | rfl | rfl
      · simpa using hmax0
      · rw [Set.inter_univ, hfalse, div_self hq0.ne', probReal_univ, sub_self, abs_zero]
        exact hmax0
      · rw [show ({false} ∩ {true} : Set Bool) = ∅ by ext b; cases b <;> simp,
          measureReal_empty, zero_div, zero_sub, abs_neg, abs_of_pos hp0]
        exact le_max_left _ _
      · rw [Set.inter_self, hfalse, div_self hq0.ne', show 1 - (1 - p) = p by ring,
          abs_of_pos hp0]
        exact le_max_left _ _
  · have hfalse_pos : 0 < μ.real {false} := by rwa [hfalse]
    have hle := le_phiMixing_of_pos (mA := (⊤ : MeasurableSpace Bool)) (mB := ⊤) (μ := μ)
      (A := {false}) (B := {true}) trivial hfalse_pos trivial
    rwa [show ({false} ∩ {true} : Set Bool) = ∅ by ext b; cases b <;> simp,
      measureReal_empty, zero_div, zero_sub, abs_neg, abs_of_pos hp0] at hle
  · have hle := le_phiMixing_of_pos (mA := (⊤ : MeasurableSpace Bool)) (mB := ⊤) (μ := μ)
      (A := {true}) (B := {true}) trivial hp0 trivial
    rwa [Set.inter_self, div_self hp0.ne', abs_of_pos hq0] at hle

private lemma measureReal_true_add_dirac_bool {a b : ℝ≥0∞} {p : ℝ}
    (hp : 0 ≤ p) (hprob : IsProbabilityMeasure (a • Measure.dirac true + b • Measure.dirac false))
    (ha : a = ENNReal.ofReal p) :
    (a • Measure.dirac true + b • Measure.dirac false).real {true} = p := by
  have hmeas : (a • Measure.dirac true + b • Measure.dirac false) {true} = ENNReal.ofReal p := by
    simp [ha]
  have hofReal :
      ENNReal.ofReal ((a • Measure.dirac true + b • Measure.dirac false).real {true}) =
        ENNReal.ofReal p := by rwa [ofReal_measureReal]
  exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg hp).mp hofReal

/-- The symmetric fair-coin Bernoulli measure
`(2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false` on `Bool` is a
probability measure. -/
lemma isProbabilityMeasure_fairCoinBool :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

private lemma measureReal_true_fairCoinBool :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false).real {true} =
      1 / 2 :=
  measureReal_true_add_dirac_bool (by norm_num) isProbabilityMeasure_fairCoinBool
    (by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat])

/-- On `Bool` equipped with the fair-coin measure, the trivial sub-$\sigma$-algebra `⊥` and `⊤`
satisfy `alphaMixing ⊥ ⊤ μ_fair = 0`. -/
theorem alphaMixing_bot_top_fairCoinBool :
    alphaMixing (⊥ : MeasurableSpace Bool) ⊤
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 0 := by
  have := isProbabilityMeasure_fairCoinBool
  exact alphaMixing_bot_left ⊤ _

/-- On `Bool` equipped with the fair-coin measure, the trivial sub-$\sigma$-algebra `⊥` and `⊤`
satisfy `phiMixing ⊥ ⊤ μ_fair = 0`. -/
theorem phiMixing_bot_top_fairCoinBool :
    phiMixing (⊥ : MeasurableSpace Bool) ⊤
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 0 := by
  have := isProbabilityMeasure_fairCoinBool
  exact phiMixing_bot_left ⊤ _

/-- On `Bool` equipped with the fair-coin measure, `alphaMixing ⊤ ⊤ μ_fair = 1 / 4`, witnessing
sharpness of the universal bound `alphaMixing ≤ 1 / 4`. -/
theorem alphaMixing_top_top_fairCoinBool :
    alphaMixing (⊤ : MeasurableSpace Bool) ⊤
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 1 / 4 := by
  have := isProbabilityMeasure_fairCoinBool
  rw [alphaMixing_top_bool, measureReal_true_fairCoinBool]; norm_num

/-- On `Bool` equipped with the fair-coin measure, `phiMixing ⊤ ⊤ μ_fair = 1 / 2`, witnessing
simultaneous sharpness of `2 * alphaMixing ≤ phiMixing` at `alphaMixing = 1 / 4`. -/
theorem phiMixing_top_top_fairCoinBool :
    phiMixing (⊤ : MeasurableSpace Bool) ⊤
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 1 / 2 := by
  have := isProbabilityMeasure_fairCoinBool
  have hp := measureReal_true_fairCoinBool
  rw [phiMixing_top_bool _ (by linarith) (by linarith), hp]; norm_num

/-- The biased `(1/4, 3/4)` Bernoulli measure
`(4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false` on `Bool` is a
probability measure. -/
lemma isProbabilityMeasure_biasedQuarterBool :
    IsProbabilityMeasure
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false) := by
  refine ⟨?_⟩
  have h1 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hsum : (4⁻¹ : ℝ≥0∞) + 3 / 4 = 1 := by
    rw [h1, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  simpa using hsum

private lemma measureReal_true_biasedQuarterBool :
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false).real {true} =
      1 / 4 :=
  measureReal_true_add_dirac_bool (by norm_num) isProbabilityMeasure_biasedQuarterBool
    (by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat])

/-- On `Bool` equipped with the `(1/4, 3/4)` biased-coin measure,
`alphaMixing ⊤ ⊤ μ_biased = 3 / 16`. -/
theorem alphaMixing_top_top_biasedQuarterBool :
    alphaMixing (⊤ : MeasurableSpace Bool) ⊤
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false) = 3 / 16 := by
  have := isProbabilityMeasure_biasedQuarterBool
  rw [alphaMixing_top_bool, measureReal_true_biasedQuarterBool]; norm_num

/-- On `Bool` equipped with the `(1/4, 3/4)` biased-coin measure,
`phiMixing ⊤ ⊤ μ_biased = 3 / 4`. -/
theorem phiMixing_top_top_biasedQuarterBool :
    phiMixing (⊤ : MeasurableSpace Bool) ⊤
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false) = 3 / 4 := by
  have := isProbabilityMeasure_biasedQuarterBool
  have hp := measureReal_true_biasedQuarterBool
  rw [phiMixing_top_bool _ (by linarith) (by linarith), hp]; norm_num

/-- Strict separation `2 * alphaMixing ⊤ ⊤ μ_biased < phiMixing ⊤ ⊤ μ_biased` (`3 / 8 < 3 / 4`)
on the nontrivial measurable space `Bool`. -/
theorem two_mul_alphaMixing_lt_phiMixing_biasedQuarterBool :
    2 * alphaMixing (⊤ : MeasurableSpace Bool) ⊤
        ((4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false) <
      phiMixing (⊤ : MeasurableSpace Bool) ⊤
        ((4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false) := by
  rw [alphaMixing_top_top_biasedQuarterBool, phiMixing_top_top_biasedQuarterBool]; norm_num

/-- Packaging of `[Nontrivial]` probability-space witnesses achieving simultaneous sharpness
`alphaMixing = 1 / 4`, `2 * alphaMixing = phiMixing = 1 / 2`, and strict separation
`2 * alphaMixing < phiMixing`. -/
theorem exists_nontrivial_mixing_sharp_and_separated :
    ∃ Ω : Type, Nontrivial Ω ∧ ∃ (mΩ : MeasurableSpace Ω) (μ₁ μ₂ : @Measure Ω mΩ),
      @IsProbabilityMeasure Ω mΩ μ₁ ∧ @IsProbabilityMeasure Ω mΩ μ₂ ∧
        @alphaMixing Ω ⊤ ⊤ mΩ μ₁ = 1 / 4 ∧ @phiMixing Ω ⊤ ⊤ mΩ μ₁ = 1 / 2 ∧
        2 * @alphaMixing Ω ⊤ ⊤ mΩ μ₂ < @phiMixing Ω ⊤ ⊤ mΩ μ₂ :=
  ⟨Bool, inferInstance, inferInstance,
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false,
    (4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false,
    isProbabilityMeasure_fairCoinBool, isProbabilityMeasure_biasedQuarterBool,
    alphaMixing_top_top_fairCoinBool, phiMixing_top_top_fairCoinBool,
    two_mul_alphaMixing_lt_phiMixing_biasedQuarterBool⟩

/-- Packaging of `[Nontrivial]` probability-space process-level witnesses achieving vanishing
process mixing (`processAlphaMixing = 0`, `processPhiMixing = 0`), simultaneous sharpness
(`processAlphaMixing = 1 / 4`, `processPhiMixing = 1 / 2`), and strict separation
(`2 * processAlphaMixing < processPhiMixing`) at every lag `k : ℕ`. -/
theorem exists_nontrivial_processMixing_sharp_and_separated :
    ∃ Ω : Type, Nontrivial Ω ∧ ∃ (mΩ : MeasurableSpace Ω) (μ₁ μ₂ : @Measure Ω mΩ)
      (X₀ X₁ : ℤ → Ω → Ω),
      @IsProbabilityMeasure Ω mΩ μ₁ ∧ @IsProbabilityMeasure Ω mΩ μ₂ ∧
        (∀ k : ℕ, @processAlphaMixing Ω Ω mΩ mΩ X₀ μ₁ k = 0 ∧
          @processPhiMixing Ω Ω mΩ mΩ X₀ μ₁ k = 0) ∧
        (∀ k : ℕ, @processAlphaMixing Ω Ω mΩ mΩ X₁ μ₁ k = 1 / 4 ∧
          @processPhiMixing Ω Ω mΩ mΩ X₁ μ₁ k = 1 / 2) ∧
        (∀ k : ℕ, 2 * @processAlphaMixing Ω Ω mΩ mΩ X₁ μ₂ k <
          @processPhiMixing Ω Ω mΩ mΩ X₁ μ₂ k) := by
  have h1 := isProbabilityMeasure_fairCoinBool
  have h2 := isProbabilityMeasure_biasedQuarterBool
  refine ⟨Bool, inferInstance, inferInstance,
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false,
    (4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false,
    fun _ _ ↦ true, fun _ b ↦ b, h1, h2, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact ⟨processAlphaMixing_const true _ k, processPhiMixing_const true _ k⟩
  · rw [processAlphaMixing_id, processPhiMixing_id]
    exact ⟨alphaMixing_top_top_fairCoinBool, phiMixing_top_top_fairCoinBool⟩
  · rw [processAlphaMixing_id, processPhiMixing_id]
    exact two_mul_alphaMixing_lt_phiMixing_biasedQuarterBool

end SeparationWitnesses

end ProbabilityTheory
