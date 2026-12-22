module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability

/-!
# Probabilistic Differential Privacy, Minimal Bad Regions, and Approximate Conversions

This module develops measure-theoretic $(\varepsilon, \delta)$-probabilistic indistinguishability
via measurable bad regions, canonical minimal bad regions via Radon--Nikodym derivatives against
$P + Q$, pointwise $\sigma$-finite Radon--Nikodym characterizations, quantitative conversions
between approximate and probabilistic indistinguishability, and `Bool` sharpness witnesses:

1. **Bad regions and probabilistic indistinguishability**: `IsProbabilisticBadRegion`,
   `IsOneSidedProbIndistinguishable`, and symmetric `IsProbIndistinguishable`.
2. **Probabilistic-to-approximate implication**: bad-region bounds imply
   $P(S) \le e^\varepsilon Q(S) + \delta$, and `IsProbIndistinguishable` implies
   `IsApproxIndistinguishable`.
3. **Canonical minimal bad region**: `lowerBadRegion`, `upperBadRegion`, and
   `minimalBadRegion ε P Q` via `P + Q`, with disjointness for $\varepsilon \ge 0$ and
   simultaneous $P$- and $Q$-measure minimality.
4. **Pointwise Radon--Nikodym characterization**: characterization of
   `IsProbabilisticBadRegion ε P Q B` under $P \ll \nu$ and $Q \ll \nu$ for $\sigma$-finite $\nu$
   (for both `Measure.rnDeriv` and explicit `withDensity` densities).
5. **Approximate-to-probabilistic conversion and sharpness**: `adpToPdpDelta` ($\varepsilon' >
   \varepsilon$) and `adpToPdpEpsilon` ($\delta' > \delta \ge 0$), plus `Bool` witnesses showing
   strict privacy-loss slack $\varepsilon' > \varepsilon$ is necessary for $\delta \in (0, 1)$.

## Main declarations

- `InformationTheory.IsProbabilisticBadRegion`,
  `InformationTheory.IsOneSidedProbIndistinguishable`, `InformationTheory.IsProbIndistinguishable`
- `InformationTheory.IsProbabilisticBadRegion.measureReal_le_exp_mul_add`,
  `InformationTheory.IsOneSidedProbIndistinguishable.measureReal_le_exp_mul_add`,
  `InformationTheory.IsProbIndistinguishable.isApproxIndistinguishable`
- `InformationTheory.lowerBadRegion`, `InformationTheory.upperBadRegion`,
  `InformationTheory.minimalBadRegion`,
  `InformationTheory.isProbabilisticBadRegion_minimalBadRegion`,
  `InformationTheory.measureReal_minimalBadRegion_le`
- `InformationTheory.isProbabilisticBadRegion_iff_ae_rnDeriv`,
  `InformationTheory.isProbabilisticBadRegion_withDensity_iff`
- `InformationTheory.adpToPdpDelta`, `InformationTheory.adpToPdpEpsilon`,
  `InformationTheory.measureReal_minimalBadRegion_le_adpToPdpDelta`,
  `InformationTheory.IsApproxIndistinguishable.isProbIndistinguishable`,
  `InformationTheory.lt_adpToPdpEpsilon`, `InformationTheory.adpToPdpDelta_adpToPdpEpsilon`,
  `InformationTheory.IsApproxIndistinguishable.isProbIndistinguishable_of_lt`
- `InformationTheory.exists_isProbIndistinguishable_bool`,
  `InformationTheory.exists_isApproxIndistinguishable_not_isProbIndistinguishable`,
  `InformationTheory.exists_isApproxIndistinguishable_zero_half_not_isProbIndistinguishable`

## References

* Jan Reiter Sørensen, Heidi Søgaard Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted,
  *Bounds on the Posterior-to-Prior Ratios for Inclusion Belief under Bounded Differential
  Privacy*, arXiv:2608.30473 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InformationTheory

/-! ### Bad regions and probabilistic indistinguishability -/

section BadRegions

variable {Y : Type*} [MeasurableSpace Y]

private lemma exp_neg_mul_le_iff {ε a b : ℝ} :
    Real.exp (-ε) * a ≤ b ↔ a ≤ Real.exp ε * b := by
  constructor <;> intro h
  · have h1 := mul_le_mul_of_nonneg_left h (Real.exp_nonneg ε)
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
  · have h1 := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-ε))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1

/-- A measurable set $B \subseteq Y$ is an $\varepsilon$-bad region for $(P, Q)$ if for every
measurable $S \subseteq Y$, $e^{-\varepsilon} Q(S \setminus B) \le P(S \setminus B) \le
e^\varepsilon Q(S \setminus B)$. -/
def IsProbabilisticBadRegion (ε : ℝ) (P Q : Measure Y) (B : Set Y) : Prop :=
  MeasurableSet B ∧
    ∀ S : Set Y, MeasurableSet S →
      Real.exp (-ε) * Q.real (S \ B) ≤ P.real (S \ B) ∧
        P.real (S \ B) ≤ Real.exp ε * Q.real (S \ B)

/-- Unfolding formula for `InformationTheory.IsProbabilisticBadRegion`. -/
lemma isProbabilisticBadRegion_def (ε : ℝ) (P Q : Measure Y) (B : Set Y) :
    IsProbabilisticBadRegion ε P Q B =
      (MeasurableSet B ∧
        ∀ S : Set Y, MeasurableSet S →
          Real.exp (-ε) * Q.real (S \ B) ≤ P.real (S \ B) ∧
            P.real (S \ B) ≤ Real.exp ε * Q.real (S \ B)) := rfl

@[simp, grind =] lemma isProbabilisticBadRegion_iff (ε : ℝ) (P Q : Measure Y) (B : Set Y) :
    IsProbabilisticBadRegion ε P Q B ↔
      MeasurableSet B ∧
        ∀ S : Set Y, MeasurableSet S →
          Real.exp (-ε) * Q.real (S \ B) ≤ P.real (S \ B) ∧
            P.real (S \ B) ≤ Real.exp ε * Q.real (S \ B) := Iff.rfl

/-- Measurability projection from `InformationTheory.IsProbabilisticBadRegion`. -/
lemma IsProbabilisticBadRegion.measurableSet {ε : ℝ} {P Q : Measure Y} {B : Set Y}
    (h : IsProbabilisticBadRegion ε P Q B) : MeasurableSet B := h.1

/-- Lower multiplicative bound on $S \setminus B$ from `IsProbabilisticBadRegion`. -/
lemma IsProbabilisticBadRegion.exp_neg_mul_le {ε : ℝ} {P Q : Measure Y} {B : Set Y}
    (h : IsProbabilisticBadRegion ε P Q B) {S : Set Y} (hS : MeasurableSet S) :
    Real.exp (-ε) * Q.real (S \ B) ≤ P.real (S \ B) := (h.2 S hS).1

/-- Upper multiplicative bound on $S \setminus B$ from `IsProbabilisticBadRegion`. -/
lemma IsProbabilisticBadRegion.le_exp_mul {ε : ℝ} {P Q : Measure Y} {B : Set Y}
    (h : IsProbabilisticBadRegion ε P Q B) {S : Set Y} (hS : MeasurableSet S) :
    P.real (S \ B) ≤ Real.exp ε * Q.real (S \ B) := (h.2 S hS).2

/-- The whole space `Set.univ` is trivially an $\varepsilon$-bad region. -/
lemma isProbabilisticBadRegion_univ (ε : ℝ) (P Q : Measure Y) :
    IsProbabilisticBadRegion ε P Q Set.univ :=
  ⟨MeasurableSet.univ, fun _ _ ↦ by simp⟩

/-- For finite $P, Q$, $\emptyset$ is an $\varepsilon$-bad region iff $P \approx_{\varepsilon, 0}
Q$. -/
lemma isProbabilisticBadRegion_empty_iff {ε : ℝ} {P Q : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsProbabilisticBadRegion ε P Q ∅ ↔ IsApproxIndistinguishable ε 0 P Q := by
  rw [isProbabilisticBadRegion_iff, isApproxIndistinguishable_iff_forall]
  refine ⟨fun ⟨_, h⟩ S hS ↦ ?_, fun h ↦ ⟨MeasurableSet.empty, fun S hS ↦ ?_⟩⟩
  · rcases h S hS with ⟨hlow, hhigh⟩
    simp only [Set.sdiff_empty] at hlow hhigh
    rw [approxIndistinguishableReal_iff, add_zero, add_zero]
    exact ⟨hhigh, exp_neg_mul_le_iff.mp hlow⟩
  · rcases (approxIndistinguishableReal_iff _ _ _ _).mp (h S hS) with ⟨hPQ, hQP⟩
    simp only [Set.sdiff_empty, add_zero] at hPQ hQP ⊢
    exact ⟨exp_neg_mul_le_iff.mpr hQP, hPQ⟩

/-- Parameter monotonicity for `InformationTheory.IsProbabilisticBadRegion`. -/
lemma IsProbabilisticBadRegion.mono {ε₁ ε₂ : ℝ} {P Q : Measure Y} {B : Set Y}
    (h : IsProbabilisticBadRegion ε₁ P Q B) (hε : ε₁ ≤ ε₂) :
    IsProbabilisticBadRegion ε₂ P Q B := by
  refine ⟨h.measurableSet, fun S hS ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hε))
      measureReal_nonneg).trans (h.exp_neg_mul_le hS)
  · exact (h.le_exp_mul hS).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε)
      measureReal_nonneg)

/-- Symmetry of `InformationTheory.IsProbabilisticBadRegion` in $(P, Q)$. -/
lemma IsProbabilisticBadRegion.symm {ε : ℝ} {P Q : Measure Y} {B : Set Y}
    (h : IsProbabilisticBadRegion ε P Q B) : IsProbabilisticBadRegion ε Q P B :=
  ⟨h.measurableSet, fun _ hS ↦
    ⟨exp_neg_mul_le_iff.mpr (h.le_exp_mul hS), exp_neg_mul_le_iff.mp (h.exp_neg_mul_le hS)⟩⟩

/-- Symmetry equivalence for `InformationTheory.IsProbabilisticBadRegion`. -/
lemma isProbabilisticBadRegion_comm (ε : ℝ) (P Q : Measure Y) (B : Set Y) :
    IsProbabilisticBadRegion ε P Q B ↔ IsProbabilisticBadRegion ε Q P B :=
  ⟨IsProbabilisticBadRegion.symm, IsProbabilisticBadRegion.symm⟩

/-- Any measurable superset of an $\varepsilon$-bad region is also an $\varepsilon$-bad region. -/
lemma IsProbabilisticBadRegion.superset {ε : ℝ} {P Q : Measure Y} {B B' : Set Y}
    (h : IsProbabilisticBadRegion ε P Q B) (hsub : B ⊆ B') (hB' : MeasurableSet B') :
    IsProbabilisticBadRegion ε P Q B' := by
  refine ⟨hB', fun S hS ↦ ?_⟩
  have heq : (S \ B') \ B = S \ B' := by
    ext y
    simp only [Set.mem_sdiff]
    exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, fun hyB ↦ hy.2 (hsub hyB)⟩⟩
  simpa [heq] using h.2 (S \ B') (hS.diff hB')

/-- One-sided $(\varepsilon, \delta)$-probabilistic indistinguishability: $P$ and $Q$ are finite
measures and there exists an $\varepsilon$-bad region $B$ with $P(B) \le \delta$. -/
def IsOneSidedProbIndistinguishable (ε δ : ℝ) (P Q : Measure Y) : Prop :=
  P Set.univ ≠ ⊤ ∧ Q Set.univ ≠ ⊤ ∧
    ∃ B : Set Y, IsProbabilisticBadRegion ε P Q B ∧ P.real B ≤ δ

/-- Unfolding formula for `InformationTheory.IsOneSidedProbIndistinguishable`. -/
lemma isOneSidedProbIndistinguishable_def (ε δ : ℝ) (P Q : Measure Y) :
    IsOneSidedProbIndistinguishable ε δ P Q =
      (P Set.univ ≠ ⊤ ∧ Q Set.univ ≠ ⊤ ∧
        ∃ B : Set Y, IsProbabilisticBadRegion ε P Q B ∧ P.real B ≤ δ) := rfl

@[grind =] lemma isOneSidedProbIndistinguishable_iff (ε δ : ℝ) (P Q : Measure Y) :
    IsOneSidedProbIndistinguishable ε δ P Q ↔
      P Set.univ ≠ ⊤ ∧ Q Set.univ ≠ ⊤ ∧
        ∃ B : Set Y, IsProbabilisticBadRegion ε P Q B ∧ P.real B ≤ δ := Iff.rfl

/-- Left finiteness projection from `IsOneSidedProbIndistinguishable`. -/
lemma IsOneSidedProbIndistinguishable.measure_univ_ne_top_left {ε δ : ℝ} {P Q : Measure Y}
    (h : IsOneSidedProbIndistinguishable ε δ P Q) : P Set.univ ≠ ⊤ := h.1

/-- Right finiteness projection from `IsOneSidedProbIndistinguishable`. -/
lemma IsOneSidedProbIndistinguishable.measure_univ_ne_top_right {ε δ : ℝ} {P Q : Measure Y}
    (h : IsOneSidedProbIndistinguishable ε δ P Q) : Q Set.univ ≠ ⊤ := h.2.1

/-- Left `IsFiniteMeasure` projection from `IsOneSidedProbIndistinguishable`. -/
lemma IsOneSidedProbIndistinguishable.isFiniteMeasure_left {ε δ : ℝ} {P Q : Measure Y}
    (h : IsOneSidedProbIndistinguishable ε δ P Q) : IsFiniteMeasure P :=
  ⟨h.measure_univ_ne_top_left.lt_top⟩

/-- Right `IsFiniteMeasure` projection from `IsOneSidedProbIndistinguishable`. -/
lemma IsOneSidedProbIndistinguishable.isFiniteMeasure_right {ε δ : ℝ} {P Q : Measure Y}
    (h : IsOneSidedProbIndistinguishable ε δ P Q) : IsFiniteMeasure Q :=
  ⟨h.measure_univ_ne_top_right.lt_top⟩

@[grind =] lemma isOneSidedProbIndistinguishable_iff_exists (ε δ : ℝ) (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsOneSidedProbIndistinguishable ε δ P Q ↔
      ∃ B : Set Y, IsProbabilisticBadRegion ε P Q B ∧ P.real B ≤ δ := by
  simp [isOneSidedProbIndistinguishable_iff]

/-- Parameter monotonicity for `InformationTheory.IsOneSidedProbIndistinguishable`. -/
lemma IsOneSidedProbIndistinguishable.mono {ε₁ ε₂ δ₁ δ₂ : ℝ} {P Q : Measure Y}
    (h : IsOneSidedProbIndistinguishable ε₁ δ₁ P Q) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsOneSidedProbIndistinguishable ε₂ δ₂ P Q := by
  rcases h with ⟨hP, hQ, B, hB, hPB⟩; exact ⟨hP, hQ, B, hB.mono hε, hPB.trans hδ⟩

/-- Reflexivity of `IsOneSidedProbIndistinguishable` for finite measures ($\varepsilon, \delta \ge
0$). -/
lemma isOneSidedProbIndistinguishable_refl (P : Measure Y) [IsFiniteMeasure P]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsOneSidedProbIndistinguishable ε δ P P := by
  refine ⟨measure_ne_top P Set.univ, measure_ne_top P Set.univ, ∅, ?_, by simpa using hδ⟩
  rw [isProbabilisticBadRegion_empty_iff]
  exact isApproxIndistinguishable_refl P hε le_rfl

/-- An infinite Dirac atom $(\infty \cdot \delta_{y_0})$ is never one-sided
$(\varepsilon, \delta)$-probabilistically indistinguishable from any measure $Q$. -/
lemma not_isOneSidedProbIndistinguishable_top_smul_dirac (ε δ : ℝ) (y₀ : Y) (Q : Measure Y) :
    ¬ IsOneSidedProbIndistinguishable ε δ ((⊤ : ℝ≥0∞) • Measure.dirac y₀) Q := by
  intro h; have := h.measure_univ_ne_top_left; simp at this

/-- Symmetric $(\varepsilon, \delta)$-probabilistic indistinguishability: both $(P, Q)$ and
$(Q, P)$ are one-sided $(\varepsilon, \delta)$-probabilistically indistinguishable. -/
def IsProbIndistinguishable (ε δ : ℝ) (P Q : Measure Y) : Prop :=
  IsOneSidedProbIndistinguishable ε δ P Q ∧ IsOneSidedProbIndistinguishable ε δ Q P

/-- Unfolding formula for `InformationTheory.IsProbIndistinguishable`. -/
lemma isProbIndistinguishable_def (ε δ : ℝ) (P Q : Measure Y) :
    IsProbIndistinguishable ε δ P Q =
      (IsOneSidedProbIndistinguishable ε δ P Q ∧ IsOneSidedProbIndistinguishable ε δ Q P) := rfl

@[grind =] lemma isProbIndistinguishable_iff (ε δ : ℝ) (P Q : Measure Y) :
    IsProbIndistinguishable ε δ P Q ↔
      IsOneSidedProbIndistinguishable ε δ P Q ∧ IsOneSidedProbIndistinguishable ε δ Q P := Iff.rfl

/-- Left one-sided projection from `InformationTheory.IsProbIndistinguishable`. -/
lemma IsProbIndistinguishable.oneSided_left {ε δ : ℝ} {P Q : Measure Y}
    (h : IsProbIndistinguishable ε δ P Q) : IsOneSidedProbIndistinguishable ε δ P Q := h.1

/-- Right one-sided projection from `InformationTheory.IsProbIndistinguishable`. -/
lemma IsProbIndistinguishable.oneSided_right {ε δ : ℝ} {P Q : Measure Y}
    (h : IsProbIndistinguishable ε δ P Q) : IsOneSidedProbIndistinguishable ε δ Q P := h.2

/-- Left finiteness projection from `InformationTheory.IsProbIndistinguishable`. -/
lemma IsProbIndistinguishable.measure_univ_ne_top_left {ε δ : ℝ} {P Q : Measure Y}
    (h : IsProbIndistinguishable ε δ P Q) : P Set.univ ≠ ⊤ := h.1.1

/-- Right finiteness projection from `InformationTheory.IsProbIndistinguishable`. -/
lemma IsProbIndistinguishable.measure_univ_ne_top_right {ε δ : ℝ} {P Q : Measure Y}
    (h : IsProbIndistinguishable ε δ P Q) : Q Set.univ ≠ ⊤ := h.1.2.1

/-- Left `IsFiniteMeasure` projection from `InformationTheory.IsProbIndistinguishable`. -/
lemma IsProbIndistinguishable.isFiniteMeasure_left {ε δ : ℝ} {P Q : Measure Y}
    (h : IsProbIndistinguishable ε δ P Q) : IsFiniteMeasure P := h.1.isFiniteMeasure_left

/-- Right `IsFiniteMeasure` projection from `InformationTheory.IsProbIndistinguishable`. -/
lemma IsProbIndistinguishable.isFiniteMeasure_right {ε δ : ℝ} {P Q : Measure Y}
    (h : IsProbIndistinguishable ε δ P Q) : IsFiniteMeasure Q := h.1.isFiniteMeasure_right

/-- Symmetry of `InformationTheory.IsProbIndistinguishable`. -/
lemma IsProbIndistinguishable.symm {ε δ : ℝ} {P Q : Measure Y}
    (h : IsProbIndistinguishable ε δ P Q) : IsProbIndistinguishable ε δ Q P := ⟨h.2, h.1⟩

/-- Symmetry equivalence for `InformationTheory.IsProbIndistinguishable`. -/
lemma isProbIndistinguishable_comm (ε δ : ℝ) (P Q : Measure Y) :
    IsProbIndistinguishable ε δ P Q ↔ IsProbIndistinguishable ε δ Q P :=
  ⟨IsProbIndistinguishable.symm, IsProbIndistinguishable.symm⟩

/-- Parameter monotonicity for `InformationTheory.IsProbIndistinguishable`. -/
lemma IsProbIndistinguishable.mono {ε₁ ε₂ δ₁ δ₂ : ℝ} {P Q : Measure Y}
    (h : IsProbIndistinguishable ε₁ δ₁ P Q) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsProbIndistinguishable ε₂ δ₂ P Q := ⟨h.1.mono hε hδ, h.2.mono hε hδ⟩

/-- Reflexivity of `IsProbIndistinguishable` for finite measures ($\varepsilon, \delta \ge 0$). -/
lemma isProbIndistinguishable_refl (P : Measure Y) [IsFiniteMeasure P]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsProbIndistinguishable ε δ P P :=
  ⟨isOneSidedProbIndistinguishable_refl P hε hδ, isOneSidedProbIndistinguishable_refl P hε hδ⟩

/-- Every finite measure $P$ is $(0, 0)$-probabilistically indistinguishable from itself. -/
lemma isProbIndistinguishable_zero_zero_refl (P : Measure Y) [IsFiniteMeasure P] :
    IsProbIndistinguishable 0 0 P P := isProbIndistinguishable_refl P le_rfl le_rfl

/-- An infinite Dirac atom $(\infty \cdot \delta_{y_0})$ is never
$(\varepsilon, \delta)$-probabilistically indistinguishable from any measure $Q$. -/
lemma not_isProbIndistinguishable_top_smul_dirac (ε δ : ℝ) (y₀ : Y) (Q : Measure Y) :
    ¬ IsProbIndistinguishable ε δ ((⊤ : ℝ≥0∞) • Measure.dirac y₀) Q :=
  fun h ↦ not_isOneSidedProbIndistinguishable_top_smul_dirac ε δ y₀ Q h.oneSided_left

/-! ### Probabilistic-to-approximate indistinguishability -/

/-- Any $\varepsilon$-bad region $B$ for finite measures $(P, Q)$ with $P(B) \le \delta$ implies
$P(S) \le e^\varepsilon Q(S) + \delta$ for every measurable set $S$. -/
theorem IsProbabilisticBadRegion.measureReal_le_exp_mul_add {ε δ : ℝ} {P Q : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {B : Set Y}
    (hB : IsProbabilisticBadRegion ε P Q B) (hPB : P.real B ≤ δ)
    {S : Set Y} (hS : MeasurableSet S) :
    P.real S ≤ Real.exp ε * Q.real S + δ := by
  have hsplit := measureReal_sdiff_add_inter (μ := P) (s := S) hB.measurableSet (measure_ne_top P S)
  have hQ : Q.real (S \ B) ≤ Q.real S := measureReal_mono Set.sdiff_subset (measure_ne_top Q S)
  have hP_inter : P.real (S ∩ B) ≤ P.real B :=
    measureReal_mono Set.inter_subset_right (measure_ne_top P B)
  have h_out := hB.le_exp_mul hS
  have hexp := mul_le_mul_of_nonneg_left hQ (Real.exp_nonneg ε)
  linarith

/-- One-sided $(\varepsilon, \delta)$-probabilistic indistinguishability implies
$P(S) \le e^\varepsilon Q(S) + \delta$ for every measurable set $S$. -/
theorem IsOneSidedProbIndistinguishable.measureReal_le_exp_mul_add {ε δ : ℝ} {P Q : Measure Y}
    (h : IsOneSidedProbIndistinguishable ε δ P Q) {S : Set Y} (hS : MeasurableSet S) :
    P.real S ≤ Real.exp ε * Q.real S + δ := by
  have _ : IsFiniteMeasure P := h.isFiniteMeasure_left
  have _ : IsFiniteMeasure Q := h.isFiniteMeasure_right
  rcases h with ⟨_, _, _, hB, hPB⟩
  exact hB.measureReal_le_exp_mul_add hPB hS

/-- Symmetric $(\varepsilon, \delta)$-probabilistic indistinguishability implies
$(\varepsilon, \delta)$-approximate indistinguishability. -/
theorem IsProbIndistinguishable.isApproxIndistinguishable {ε δ : ℝ} {P Q : Measure Y}
    (h : IsProbIndistinguishable ε δ P Q) : IsApproxIndistinguishable ε δ P Q := by
  rw [isApproxIndistinguishable_iff]
  refine ⟨h.measure_univ_ne_top_left, h.measure_univ_ne_top_right, fun S hS ↦ ?_⟩
  rw [approxIndistinguishableReal_iff]
  exact ⟨h.oneSided_left.measureReal_le_exp_mul_add hS,
    h.oneSided_right.measureReal_le_exp_mul_add hS⟩

/-- Any two $(0, 0)$-probabilistically indistinguishable measures are equal. -/
lemma IsProbIndistinguishable.eq_of_zero_zero {P Q : Measure Y}
    (h : IsProbIndistinguishable 0 0 P Q) : P = Q :=
  h.isApproxIndistinguishable.eq_of_zero_zero

end BadRegions

/-! ### Canonical minimal bad region and Radon--Nikodym characterization -/

section MinimalBadRegion

variable {Y : Type*} [MeasurableSpace Y]

private lemma measure_eq_zero_of_setIntegral_le {ν : Measure Y} {E : Set Y} (hEm : MeasurableSet E)
    {f g : Y → ℝ} (hf : IntegrableOn f E ν) (hg : IntegrableOn g E ν)
    (hlt : ∀ y ∈ E, f y < g y) (hle : ∫ y in E, g y ∂ν ≤ ∫ y in E, f y ∂ν) :
    ν E = 0 := by
  have hnonneg : ∀ᵐ y ∂(ν.restrict E), 0 ≤ g y - f y :=
    ae_restrict_of_forall_mem hEm fun y hy ↦ sub_nonneg.mpr (hlt y hy).le
  have hint_zero : ∫ y, (g y - f y) ∂(ν.restrict E) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnonneg)
    rw [integral_sub hg hf]; exact sub_nonpos.mpr hle
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hg.sub hf)).mp hint_zero
  have hae_false : ∀ᵐ y ∂(ν.restrict E), False := by
    filter_upwards [ae_restrict_mem hEm, hae_zero] with y hy hzero
    exact (sub_pos.mpr (hlt y hy)).ne' hzero
  rw [ae_iff] at hae_false
  simpa [Measure.restrict_apply_univ] using hae_false

private lemma mul_measureReal_le_measureReal_of_ae {P Q ν : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite ν]
    (hP : P ≪ ν) (hQ : Q ≪ ν) {E : Set Y} (hEm : MeasurableSet E) {c : ℝ}
    (hae : ∀ᵐ y ∂ν, y ∈ E → c * (Q.rnDeriv ν y).toReal ≤ (P.rnDeriv ν y).toReal) :
    c * Q.real E ≤ P.real E := by
  have hQ_int := Measure.integrableOn_toReal_rnDeriv (ν := ν) (measure_ne_top Q E)
  have hP_int := Measure.integrableOn_toReal_rnDeriv (ν := ν) (measure_ne_top P E)
  calc
    c * Q.real E = ∫ y in E, c * (Q.rnDeriv ν y).toReal ∂ν := by
      rw [← Measure.setIntegral_toReal_rnDeriv hQ E, ← integral_const_mul]
    _ ≤ ∫ y in E, (P.rnDeriv ν y).toReal ∂ν :=
      setIntegral_mono_ae_restrict (hQ_int.const_mul c) hP_int ((ae_restrict_iff' hEm).mpr hae)
    _ = P.real E := Measure.setIntegral_toReal_rnDeriv hP E

private lemma measureReal_le_mul_measureReal_of_ae {P Q ν : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite ν]
    (hP : P ≪ ν) (hQ : Q ≪ ν) {E : Set Y} (hEm : MeasurableSet E) {c : ℝ}
    (hae : ∀ᵐ y ∂ν, y ∈ E → (P.rnDeriv ν y).toReal ≤ c * (Q.rnDeriv ν y).toReal) :
    P.real E ≤ c * Q.real E := by
  have hQ_int := Measure.integrableOn_toReal_rnDeriv (ν := ν) (measure_ne_top Q E)
  have hP_int := Measure.integrableOn_toReal_rnDeriv (ν := ν) (measure_ne_top P E)
  calc
    P.real E = ∫ y in E, (P.rnDeriv ν y).toReal ∂ν :=
      (Measure.setIntegral_toReal_rnDeriv hP E).symm
    _ ≤ ∫ y in E, c * (Q.rnDeriv ν y).toReal ∂ν :=
      setIntegral_mono_ae_restrict hP_int (hQ_int.const_mul c) ((ae_restrict_iff' hEm).mpr hae)
    _ = c * Q.real E := by rw [integral_const_mul, Measure.setIntegral_toReal_rnDeriv hQ E]

private lemma measure_rnDeriv_lt_sdiff_eq_zero {ε : ℝ} {P Q ν : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite ν] (hP : P ≪ ν) (hQ : Q ≪ ν)
    {B : Set Y} (hBad : IsProbabilisticBadRegion ε P Q B) :
    ν ({y : Y | (P.rnDeriv ν y).toReal < Real.exp (-ε) * (Q.rnDeriv ν y).toReal} \ B) = 0 := by
  let E := {y : Y | (P.rnDeriv ν y).toReal < Real.exp (-ε) * (Q.rnDeriv ν y).toReal} \ B
  have hEm : MeasurableSet E :=
    (measurableSet_lt (Measure.measurable_rnDeriv P ν).ennreal_toReal
      ((Measure.measurable_rnDeriv Q ν).ennreal_toReal.const_mul (Real.exp (-ε)))).diff
      hBad.measurableSet
  have hE_diff : E \ B = E := by ext y; simp only [E, Set.mem_sdiff]; tauto
  have hlow := hBad.exp_neg_mul_le hEm
  rw [hE_diff, ← Measure.setIntegral_toReal_rnDeriv hQ E, ← Measure.setIntegral_toReal_rnDeriv hP E,
    ← integral_const_mul] at hlow
  exact measure_eq_zero_of_setIntegral_le hEm
    (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P E))
    ((Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q E)).const_mul _) (fun _ hy ↦ hy.1) hlow

private lemma measure_rnDeriv_gt_sdiff_eq_zero {ε : ℝ} {P Q ν : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite ν] (hP : P ≪ ν) (hQ : Q ≪ ν)
    {B : Set Y} (hBad : IsProbabilisticBadRegion ε P Q B) :
    ν ({y : Y | Real.exp ε * (Q.rnDeriv ν y).toReal < (P.rnDeriv ν y).toReal} \ B) = 0 := by
  let F := {y : Y | Real.exp ε * (Q.rnDeriv ν y).toReal < (P.rnDeriv ν y).toReal} \ B
  have hFm : MeasurableSet F :=
    (measurableSet_lt ((Measure.measurable_rnDeriv Q ν).ennreal_toReal.const_mul (Real.exp ε))
      (Measure.measurable_rnDeriv P ν).ennreal_toReal).diff hBad.measurableSet
  have hF_diff : F \ B = F := by ext y; simp only [F, Set.mem_sdiff]; tauto
  have hhigh := hBad.le_exp_mul hFm
  rw [hF_diff, ← Measure.setIntegral_toReal_rnDeriv hP F, ← Measure.setIntegral_toReal_rnDeriv hQ F,
    ← integral_const_mul] at hhigh
  exact measure_eq_zero_of_setIntegral_le hFm
    ((Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q F)).const_mul _)
    (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P F)) (fun _ hy ↦ hy.1) hhigh

/-- Lower privacy-loss violation region $\{y \mid p(y) < e^{-\varepsilon} q(y)\}$ wrt $P + Q$. -/
noncomputable def lowerBadRegion (ε : ℝ) (P Q : Measure Y) : Set Y :=
  {y : Y | (P.rnDeriv (P + Q) y).toReal < Real.exp (-ε) * (Q.rnDeriv (P + Q) y).toReal}

/-- Unfolding formula for `InformationTheory.lowerBadRegion`. -/
lemma lowerBadRegion_def (ε : ℝ) (P Q : Measure Y) :
    lowerBadRegion ε P Q =
      {y : Y | (P.rnDeriv (P + Q) y).toReal < Real.exp (-ε) * (Q.rnDeriv (P + Q) y).toReal} :=
  rfl

/-- Measurability of `InformationTheory.lowerBadRegion`. -/
lemma measurableSet_lowerBadRegion (ε : ℝ) (P Q : Measure Y) :
    MeasurableSet (lowerBadRegion ε P Q) :=
  measurableSet_lt (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal
    ((Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal.const_mul (Real.exp (-ε)))

/-- Upper privacy-loss violation region $\{y \mid e^\varepsilon q(y) < p(y)\}$ wrt $P + Q$. -/
noncomputable def upperBadRegion (ε : ℝ) (P Q : Measure Y) : Set Y :=
  {y : Y | Real.exp ε * (Q.rnDeriv (P + Q) y).toReal < (P.rnDeriv (P + Q) y).toReal}

/-- Unfolding formula for `InformationTheory.upperBadRegion`. -/
lemma upperBadRegion_def (ε : ℝ) (P Q : Measure Y) :
    upperBadRegion ε P Q =
      {y : Y | Real.exp ε * (Q.rnDeriv (P + Q) y).toReal < (P.rnDeriv (P + Q) y).toReal} :=
  rfl

/-- Measurability of `InformationTheory.upperBadRegion`. -/
lemma measurableSet_upperBadRegion (ε : ℝ) (P Q : Measure Y) :
    MeasurableSet (upperBadRegion ε P Q) :=
  measurableSet_lt ((Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal.const_mul (Real.exp ε))
    (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal

/-- Canonical minimal $\varepsilon$-bad region
$B^\star_\varepsilon(P, Q) := L_\varepsilon(P, Q) \cup U_\varepsilon(P, Q)$ for $\mu = P + Q$. -/
noncomputable def minimalBadRegion (ε : ℝ) (P Q : Measure Y) : Set Y :=
  lowerBadRegion ε P Q ∪ upperBadRegion ε P Q

/-- Unfolding formula for `InformationTheory.minimalBadRegion`. -/
lemma minimalBadRegion_def (ε : ℝ) (P Q : Measure Y) :
    minimalBadRegion ε P Q = lowerBadRegion ε P Q ∪ upperBadRegion ε P Q := rfl

/-- Measurability of `InformationTheory.minimalBadRegion`. -/
lemma measurableSet_minimalBadRegion (ε : ℝ) (P Q : Measure Y) :
    MeasurableSet (minimalBadRegion ε P Q) :=
  (measurableSet_lowerBadRegion ε P Q).union (measurableSet_upperBadRegion ε P Q)

/-- For $\varepsilon \ge 0$, `lowerBadRegion` and `upperBadRegion` are disjoint. -/
lemma disjoint_lowerBadRegion_upperBadRegion {ε : ℝ} (hε : 0 ≤ ε) (P Q : Measure Y) :
    Disjoint (lowerBadRegion ε P Q) (upperBadRegion ε P Q) := by
  rw [Set.disjoint_left]
  intro y hyL hyU
  rw [lowerBadRegion_def, Set.mem_ofPred_eq] at hyL
  rw [upperBadRegion_def, Set.mem_ofPred_eq] at hyU
  have hq : 0 ≤ (Q.rnDeriv (P + Q) y).toReal := ENNReal.toReal_nonneg
  have hexp : Real.exp (-ε) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right hexp hq]

/-- For $\varepsilon \ge 0$ and finite $P$, `P.real (minimalBadRegion ε P Q)` equals the sum of
the lower and upper bad-region measures. -/
lemma measureReal_minimalBadRegion_eq_add {ε : ℝ} (hε : 0 ≤ ε) (P Q : Measure Y)
    [IsFiniteMeasure P] :
    P.real (minimalBadRegion ε P Q) =
      P.real (lowerBadRegion ε P Q) + P.real (upperBadRegion ε P Q) := by
  rw [minimalBadRegion_def]
  exact measureReal_union (disjoint_lowerBadRegion_upperBadRegion hε P Q)
    (measurableSet_upperBadRegion ε P Q) (measure_ne_top P _) (measure_ne_top P _)

/-- Symmetry of the canonical minimal bad region: $B^\star_\varepsilon(Q, P) =
B^\star_\varepsilon(P, Q)$. -/
lemma minimalBadRegion_symm (ε : ℝ) (P Q : Measure Y) :
    minimalBadRegion ε Q P = minimalBadRegion ε P Q := by
  have hlt : ∀ {a b : ℝ}, a < Real.exp (-ε) * b ↔ Real.exp ε * a < b := fun {a b} ↦
    ⟨fun h ↦ lt_of_not_ge fun hge ↦ not_le_of_gt h (exp_neg_mul_le_iff.mpr hge),
     fun h ↦ lt_of_not_ge fun hge ↦ not_le_of_gt h (exp_neg_mul_le_iff.mp hge)⟩
  have hLU : lowerBadRegion ε Q P = upperBadRegion ε P Q := by
    ext y; simp only [lowerBadRegion_def, upperBadRegion_def, Set.mem_ofPred_eq, add_comm Q P]
    exact hlt
  have hUL : upperBadRegion ε Q P = lowerBadRegion ε P Q := by
    ext y; simp only [lowerBadRegion_def, upperBadRegion_def, Set.mem_ofPred_eq, add_comm Q P]
    exact hlt.symm
  rw [minimalBadRegion_def, minimalBadRegion_def, hLU, hUL, Set.union_comm]

/-- For finite measures $P$ and $Q$, `minimalBadRegion ε P Q` is an $\varepsilon$-bad region. -/
theorem isProbabilisticBadRegion_minimalBadRegion (ε : ℝ) (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsProbabilisticBadRegion ε P Q (minimalBadRegion ε P Q) := by
  have hP_ac : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ_ac : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  refine ⟨measurableSet_minimalBadRegion ε P Q, fun S hS ↦ ⟨?_, ?_⟩⟩
  · refine mul_measureReal_le_measureReal_of_ae hP_ac hQ_ac
      (hS.diff (measurableSet_minimalBadRegion ε P Q)) (ae_of_all _ fun y hy ↦ ?_)
    have hyL : y ∉ lowerBadRegion ε P Q := fun hL ↦ hy.2 (Or.inl hL)
    rwa [lowerBadRegion_def, Set.mem_ofPred_eq, not_lt] at hyL
  · refine measureReal_le_mul_measureReal_of_ae hP_ac hQ_ac
      (hS.diff (measurableSet_minimalBadRegion ε P Q)) (ae_of_all _ fun y hy ↦ ?_)
    have hyU : y ∉ upperBadRegion ε P Q := fun hU ↦ hy.2 (Or.inr hU)
    rwa [upperBadRegion_def, Set.mem_ofPred_eq, not_lt] at hyU

/-- $P$-measure minimality: for finite measures $P$ and $Q$, `minimalBadRegion ε P Q` minimizes
$P(B')$ over all $\varepsilon$-bad regions $B'$ for $(P, Q)$. -/
theorem measureReal_minimalBadRegion_le {ε : ℝ} {P Q : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {B' : Set Y}
    (hB' : IsProbabilisticBadRegion ε P Q B') :
    P.real (minimalBadRegion ε P Q) ≤ P.real B' := by
  have hP_ac : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ_ac : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hdiff_null : P (minimalBadRegion ε P Q \ B') = 0 := by
    refine hP_ac ?_
    rw [minimalBadRegion_def, Set.union_sdiff_distrib]
    exact measure_union_null (measure_rnDeriv_lt_sdiff_eq_zero hP_ac hQ_ac hB')
      (measure_rnDeriv_gt_sdiff_eq_zero hP_ac hQ_ac hB')
  have hP_le : P (minimalBadRegion ε P Q) ≤ P B' := by
    calc
      P (minimalBadRegion ε P Q) ≤ P (B' ∪ (minimalBadRegion ε P Q \ B')) :=
        measure_mono fun y hy ↦ by by_cases hyB' : y ∈ B' <;> simp [hy, hyB']
      _ ≤ P B' + P (minimalBadRegion ε P Q \ B') := measure_union_le _ _
      _ = P B' := by rw [hdiff_null, add_zero]
  exact ENNReal.toReal_mono (measure_ne_top P B') hP_le

/-- $Q$-measure minimality of `minimalBadRegion ε P Q` among all $\varepsilon$-bad regions. -/
theorem measureReal_minimalBadRegion_le_right {ε : ℝ} {P Q : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {B' : Set Y}
    (hB' : IsProbabilisticBadRegion ε P Q B') :
    Q.real (minimalBadRegion ε P Q) ≤ Q.real B' := by
  rw [← minimalBadRegion_symm]
  exact measureReal_minimalBadRegion_le hB'.symm

/-- For finite $P, Q$, `IsOneSidedProbIndistinguishable ε δ P Q` holds iff
$P(B^\star_\varepsilon(P, Q)) \le \delta$. -/
theorem isOneSidedProbIndistinguishable_iff_minimalBadRegion (ε δ : ℝ) (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsOneSidedProbIndistinguishable ε δ P Q ↔ P.real (minimalBadRegion ε P Q) ≤ δ := by
  rw [isOneSidedProbIndistinguishable_iff_exists]
  exact ⟨fun ⟨_, hB', hPB'⟩ ↦ (measureReal_minimalBadRegion_le hB').trans hPB',
    fun hle ↦ ⟨minimalBadRegion ε P Q, isProbabilisticBadRegion_minimalBadRegion ε P Q, hle⟩⟩

/-- Pointwise Radon--Nikodym characterization under domination by a $\sigma$-finite measure $\nu$:
a measurable set $B$ is an $\varepsilon$-bad region for finite $(P, Q)$ iff
$e^{-\varepsilon} \frac{dQ}{d\nu}(y) \le \frac{dP}{d\nu}(y) \le e^\varepsilon
\frac{dQ}{d\nu}(y)$ for $\nu$-almost every $y \notin B$. -/
theorem isProbabilisticBadRegion_iff_ae_rnDeriv {ε : ℝ} {P Q : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (ν : Measure Y) [SigmaFinite ν]
    (hP : P ≪ ν) (hQ : Q ≪ ν) {B : Set Y} (hB : MeasurableSet B) :
    IsProbabilisticBadRegion ε P Q B ↔
      ∀ᵐ y ∂ν, y ∉ B →
        Real.exp (-ε) * (Q.rnDeriv ν y).toReal ≤ (P.rnDeriv ν y).toReal ∧
          (P.rnDeriv ν y).toReal ≤ Real.exp ε * (Q.rnDeriv ν y).toReal := by
  refine ⟨fun hBad ↦ ?_, fun hae ↦ ?_⟩
  · have hEF : ∀ᵐ y ∂ν,
        y ∉ {y : Y | (P.rnDeriv ν y).toReal < Real.exp (-ε) * (Q.rnDeriv ν y).toReal} \ B ∪
          {y : Y | Real.exp ε * (Q.rnDeriv ν y).toReal < (P.rnDeriv ν y).toReal} \ B := by
      rw [ae_iff]
      convert measure_union_null (measure_rnDeriv_lt_sdiff_eq_zero hP hQ hBad)
        (measure_rnDeriv_gt_sdiff_eq_zero hP hQ hBad) using 2
      ext y; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
    filter_upwards [hEF] with y hy hyB
    exact ⟨not_lt.mp fun hlt ↦ hy (Or.inl ⟨hlt, hyB⟩),
      not_lt.mp fun hlt ↦ hy (Or.inr ⟨hlt, hyB⟩)⟩
  · exact ⟨hB, fun _ hS ↦
      ⟨mul_measureReal_le_measureReal_of_ae hP hQ (hS.diff hB)
        (hae.mono fun _ hy hySB ↦ (hy hySB.2).1),
       measureReal_le_mul_measureReal_of_ae hP hQ (hS.diff hB)
        (hae.mono fun _ hy hySB ↦ (hy hySB.2).2)⟩⟩

private lemma rnDeriv_withDensity_toReal_ae {P ν : Measure Y} [SigmaFinite ν] {p : Y → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ y, 0 ≤ p y)
    (hP : P = ν.withDensity fun y ↦ ENNReal.ofReal (p y)) :
    (fun y ↦ (P.rnDeriv ν y).toReal) =ᵐ[ν] p := by
  have hrn := Measure.rnDeriv_withDensity ν hp_meas.ennreal_ofReal
  rw [← hP] at hrn
  filter_upwards [hrn] with y hy
  rw [hy, ENNReal.toReal_ofReal (hp_nonneg y)]

/-- Ergonomic `withDensity` characterization of `IsProbabilisticBadRegion` for finite measures
$P = p\nu$ and $Q = q\nu$ with measurable nonnegative densities $p, q$ wrt $\sigma$-finite $\nu$. -/
theorem isProbabilisticBadRegion_withDensity_iff {ε : ℝ} {P Q ν : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite ν] {p q : Y → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nonneg : ∀ y, 0 ≤ p y) (hq_nonneg : ∀ y, 0 ≤ q y)
    (hP : P = ν.withDensity fun y ↦ ENNReal.ofReal (p y))
    (hQ : Q = ν.withDensity fun y ↦ ENNReal.ofReal (q y))
    {B : Set Y} (hB : MeasurableSet B) :
    IsProbabilisticBadRegion ε P Q B ↔
      ∀ᵐ y ∂ν, y ∉ B → Real.exp (-ε) * q y ≤ p y ∧ p y ≤ Real.exp ε * q y := by
  have hP_ac : P ≪ ν := hP ▸ withDensity_absolutelyContinuous ν _
  have hQ_ac : Q ≪ ν := hQ ▸ withDensity_absolutelyContinuous ν _
  have hP_rn := rnDeriv_withDensity_toReal_ae hp_meas hp_nonneg hP
  have hQ_rn := rnDeriv_withDensity_toReal_ae hq_meas hq_nonneg hQ
  rw [isProbabilisticBadRegion_iff_ae_rnDeriv ν hP_ac hQ_ac hB]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> filter_upwards [h, hP_rn, hQ_rn] with y hy hyP hyQ hyB <;>
    simpa [hyP, hyQ] using hy hyB

end MinimalBadRegion

/-! ### Approximate-to-probabilistic conversion -/

section AdpToPdp

variable {Y : Type*} [MeasurableSpace Y]

/-- Additive slack in the approximate-to-probabilistic conversion for $\varepsilon' > \varepsilon$:
$\delta' := \frac{\delta(1 + e^{-\varepsilon'})}{1 - e^{\varepsilon - \varepsilon'}}$. -/
noncomputable def adpToPdpDelta (ε δ ε' : ℝ) : ℝ :=
  δ * (1 + Real.exp (-ε')) / (1 - Real.exp (ε - ε'))

/-- Unfolding formula for `InformationTheory.adpToPdpDelta`. -/
lemma adpToPdpDelta_def (ε δ ε' : ℝ) :
    adpToPdpDelta ε δ ε' = δ * (1 + Real.exp (-ε')) / (1 - Real.exp (ε - ε')) := rfl

/-- Target privacy-loss parameter $\varepsilon' := \ln\bigl(\frac{\delta' e^\varepsilon + \delta}
{\delta' - \delta}\bigr)$ solving $\mathrm{adpToPdpDelta}(\varepsilon, \delta, \varepsilon') =
\delta'$. -/
noncomputable def adpToPdpEpsilon (ε δ δ' : ℝ) : ℝ :=
  Real.log ((δ' * Real.exp ε + δ) / (δ' - δ))

/-- Unfolding formula for `InformationTheory.adpToPdpEpsilon`. -/
lemma adpToPdpEpsilon_def (ε δ δ' : ℝ) :
    adpToPdpEpsilon ε δ δ' = Real.log ((δ' * Real.exp ε + δ) / (δ' - δ)) := rfl

/-- Upper bad-region measure bound from $P \approx_{\varepsilon, \delta} Q$ and
$\varepsilon < \varepsilon'$. -/
theorem measureReal_upperBadRegion_le {ε δ ε' : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable ε δ P Q) (hε' : ε < ε') :
    P.real (upperBadRegion ε' P Q) ≤ δ / (1 - Real.exp (ε - ε')) := by
  have _ := h.isFiniteMeasure_left; have _ := h.isFiniteMeasure_right
  have hUm := measurableSet_upperBadRegion ε' P Q (Y := Y)
  have hQ_le_P : Real.exp ε' * Q.real (upperBadRegion ε' P Q) ≤ P.real (upperBadRegion ε' P Q) :=
    mul_measureReal_le_measureReal_of_ae (Measure.AbsolutelyContinuous.rfl.add_right Q)
      (Measure.AbsolutelyContinuous.rfl.add_right' P) hUm (ae_of_all _ fun _ hy ↦ le_of_lt hy)
  have hP_le := (h.approxIndistinguishableReal hUm).le_exp_mul_add_left
  have hmul : Real.exp ε * Q.real (upperBadRegion ε' P Q) ≤
      Real.exp (ε - ε') * P.real (upperBadRegion ε' P Q) := by
    simpa [← mul_assoc, ← Real.exp_add] using
      mul_le_mul_of_nonneg_left hQ_le_P (Real.exp_nonneg (ε - ε'))
  rw [le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hε')))]
  linarith

/-- Lower bad-region measure bound from $P \approx_{\varepsilon, \delta} Q$ and
$\varepsilon < \varepsilon'$. -/
theorem measureReal_lowerBadRegion_le {ε δ ε' : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable ε δ P Q) (hε' : ε < ε') :
    P.real (lowerBadRegion ε' P Q) ≤ δ * Real.exp (-ε') / (1 - Real.exp (ε - ε')) := by
  have _ := h.isFiniteMeasure_left; have _ := h.isFiniteMeasure_right
  have hLm := measurableSet_lowerBadRegion ε' P Q (Y := Y)
  have hP_le_Q : P.real (lowerBadRegion ε' P Q) ≤
      Real.exp (-ε') * Q.real (lowerBadRegion ε' P Q) :=
    measureReal_le_mul_measureReal_of_ae (Measure.AbsolutelyContinuous.rfl.add_right Q)
      (Measure.AbsolutelyContinuous.rfl.add_right' P) hLm (ae_of_all _ fun _ hy ↦ le_of_lt hy)
  have hQ_le := (h.approxIndistinguishableReal hLm).le_exp_mul_add_right
  have hmul : Real.exp (-ε') * Q.real (lowerBadRegion ε' P Q) ≤
      Real.exp (ε - ε') * P.real (lowerBadRegion ε' P Q) + δ * Real.exp (-ε') := by
    have h1 := mul_le_mul_of_nonneg_left hQ_le (Real.exp_nonneg (-ε'))
    rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_eq_sub, mul_comm (Real.exp (-ε')) δ] at h1
    exact h1
  rw [le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hε')))]
  linarith

/-- Minimal bad-region measure bound from $P \approx_{\varepsilon, \delta} Q$ and
$\varepsilon < \varepsilon'$. -/
theorem measureReal_minimalBadRegion_le_adpToPdpDelta {ε δ ε' : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable ε δ P Q) (hε' : ε < ε') :
    P.real (minimalBadRegion ε' P Q) ≤ adpToPdpDelta ε δ ε' := by
  calc
    P.real (minimalBadRegion ε' P Q)
        ≤ P.real (lowerBadRegion ε' P Q) + P.real (upperBadRegion ε' P Q) :=
      measureReal_union_le _ _
    _ ≤ δ * Real.exp (-ε') / (1 - Real.exp (ε - ε')) + δ / (1 - Real.exp (ε - ε')) :=
      add_le_add (measureReal_lowerBadRegion_le h hε') (measureReal_upperBadRegion_le h hε')
    _ = adpToPdpDelta ε δ ε' := by rw [adpToPdpDelta_def]; ring

/-- Approximate-to-probabilistic conversion: $P \approx_{\varepsilon, \delta} Q$ with
$\varepsilon < \varepsilon'$ implies `IsProbIndistinguishable ε' (adpToPdpDelta ε δ ε') P Q`. -/
theorem IsApproxIndistinguishable.isProbIndistinguishable {ε δ ε' : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable ε δ P Q) (hε' : ε < ε') :
    IsProbIndistinguishable ε' (adpToPdpDelta ε δ ε') P Q := by
  have _ : IsFiniteMeasure P := h.isFiniteMeasure_left
  have _ : IsFiniteMeasure Q := h.isFiniteMeasure_right
  refine ⟨?_, ?_⟩ <;> rw [isOneSidedProbIndistinguishable_iff_minimalBadRegion]
  · exact measureReal_minimalBadRegion_le_adpToPdpDelta h hε'
  · exact measureReal_minimalBadRegion_le_adpToPdpDelta h.symm hε'

/-- Strict privacy-loss increase for `adpToPdpEpsilon` when $0 < \delta < \delta'$. -/
theorem lt_adpToPdpEpsilon {ε δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < δ') :
    ε < adpToPdpEpsilon ε δ δ' := by
  rw [adpToPdpEpsilon_def]
  have hsub : 0 < δ' - δ := sub_pos.mpr hδ'
  have hexp : Real.exp ε < (δ' * Real.exp ε + δ) / (δ' - δ) := by
    rw [lt_div_iff₀ hsub]; nlinarith [Real.exp_pos ε]
  conv_lhs => rw [← Real.log_exp ε]
  exact Real.log_lt_log (Real.exp_pos ε) hexp

/-- Exact slack inversion: `adpToPdpDelta ε δ (adpToPdpEpsilon ε δ δ') = δ'` for
$0 < \delta < \delta'$. -/
theorem adpToPdpDelta_adpToPdpEpsilon {ε δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < δ') :
    adpToPdpDelta ε δ (adpToPdpEpsilon ε δ δ') = δ' := by
  have hsub : 0 < δ' - δ := sub_pos.mpr hδ'
  have hnum : 0 < δ' * Real.exp ε + δ := by have : 0 < δ' := hδ.trans hδ'; positivity
  have hnum' : Real.exp ε * δ' + δ ≠ 0 := by linarith
  have hexp : Real.exp (adpToPdpEpsilon ε δ δ') = (δ' * Real.exp ε + δ) / (δ' - δ) := by
    rw [adpToPdpEpsilon_def, Real.exp_log (div_pos hnum hsub)]
  have h1 : 1 + Real.exp (-adpToPdpEpsilon ε δ δ') =
      δ' * (Real.exp ε + 1) / (δ' * Real.exp ε + δ) := by
    rw [Real.exp_neg, hexp, inv_div]; field_simp [hnum.ne']; ring
  have h2 : 1 - Real.exp (ε - adpToPdpEpsilon ε δ δ') =
      δ * (Real.exp ε + 1) / (δ' * Real.exp ε + δ) := by
    rw [Real.exp_sub, hexp]; field_simp [hnum.ne', hnum']; ring
  have hden : δ * (Real.exp ε + 1) ≠ 0 := by positivity
  rw [adpToPdpDelta_def, h1, h2]; field_simp [hnum.ne', hden]

/-- Target-slack conversion: $P \approx_{\varepsilon, \delta} Q$ with $0 \le \delta < \delta'$
implies `IsProbIndistinguishable (adpToPdpEpsilon ε δ δ') δ' P Q`. -/
theorem IsApproxIndistinguishable.isProbIndistinguishable_of_lt {ε δ δ' : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable ε δ P Q) (hδ : 0 ≤ δ) (hδ' : δ < δ') :
    IsProbIndistinguishable (adpToPdpEpsilon ε δ δ') δ' P Q := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · have hδ'_pos : 0 < δ' := hδ'
    have heps : adpToPdpEpsilon ε 0 δ' = ε := by
      rw [adpToPdpEpsilon_def, add_zero, sub_zero, mul_div_cancel_left₀ _ hδ'_pos.ne', Real.log_exp]
    have _ : IsFiniteMeasure P := h.isFiniteMeasure_left
    have _ : IsFiniteMeasure Q := h.isFiniteMeasure_right
    have hbad := (isProbabilisticBadRegion_empty_iff (ε := ε) (P := P) (Q := Q)).mpr h
    rw [heps]
    refine ⟨?_, ?_⟩ <;> rw [isOneSidedProbIndistinguishable_iff_exists]
    · exact ⟨∅, hbad, by simpa using hδ'_pos.le⟩
    · exact ⟨∅, hbad.symm, by simpa using hδ'_pos.le⟩
  · have hconv := h.isProbIndistinguishable (lt_adpToPdpEpsilon hδ_pos hδ')
    rwa [adpToPdpDelta_adpToPdpEpsilon hδ_pos hδ'] at hconv

end AdpToPdp

/-! ### Positive and sharpness witnesses on `Bool` -/

section BoolWitnesses

private lemma isProbabilityMeasure_bool_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • Measure.dirac true +
      ENNReal.ofReal b • Measure.dirac false) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma measureReal_bool_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (E : Set Bool) :
    (ENNReal.ofReal a • Measure.dirac true + ENNReal.ofReal b • Measure.dirac false).real E =
      E.indicator (fun _ ↦ a) true + E.indicator (fun _ ↦ b) false := by
  classical
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  rw [measureReal_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' true hE,
    Measure.dirac_apply' false hE, smul_eq_mul, smul_eq_mul]
  by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;> simp [ht, hf, ENNReal.toReal_add, ha, hb]

/-- Positive witness on `Bool`: probability measures $P = \frac{1}{4}\delta_{\mathrm{true}} +
\frac{3}{4}\delta_{\mathrm{false}}$ and $Q = \delta_{\mathrm{false}}$ satisfy symmetric
$(\ln(4/3), 1/4)$-probabilistic indistinguishability witnessed by $B = \{\mathrm{true}\}$. -/
lemma exists_isProbIndistinguishable_bool :
    ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsProbIndistinguishable (Real.log (4 / 3)) (1 / 4) P Q := by
  classical
  let P : Measure Bool :=
    ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false
  let Q : Measure Bool := Measure.dirac false
  have hP := isProbabilityMeasure_bool_mix (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  have hbad : IsProbabilisticBadRegion (Real.log (4 / 3)) P Q {true} := by
    refine ⟨MeasurableSet.singleton true, fun S _ ↦ ?_⟩
    have hP_val : P.real (S \ {true}) = if false ∈ S then 3 / 4 else 0 := by
      rw [measureReal_bool_mix (by norm_num) (by norm_num)]; by_cases hf : false ∈ S <;> simp [hf]
    have hQ_val : Q.real (S \ {true}) = if false ∈ S then 1 else 0 := by
      rw [measureReal_def, Measure.dirac_apply' false MeasurableSet.of_discrete]
      by_cases hf : false ∈ S <;> simp [hf]
    rw [Real.exp_neg, Real.exp_log (by norm_num), hP_val, hQ_val]
    by_cases hf : false ∈ S <;> simp only [hf, ↓reduceIte] <;> norm_num
  refine ⟨P, Q, hP, inferInstance, ?_, ?_⟩ <;> rw [isOneSidedProbIndistinguishable_iff_exists]
  · refine ⟨{true}, hbad, ?_⟩; rw [measureReal_bool_mix (by norm_num) (by norm_num)]; simp
  · refine ⟨{true}, hbad.symm, ?_⟩
    rw [measureReal_def, Measure.dirac_apply' false (MeasurableSet.singleton true)]; simp

/-- Sharpness counterexample family on `Bool`: for every $\varepsilon \ge 0$ and
$\delta \in (0, 1)$, there exist probability measures $P, Q$ on `Bool` satisfying
`IsApproxIndistinguishable ε δ P Q` while failing both one-sided and symmetric
$(\varepsilon, \delta)$-probabilistic indistinguishability. -/
theorem exists_isApproxIndistinguishable_not_isProbIndistinguishable {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsApproxIndistinguishable ε δ P Q ∧
      ¬ IsOneSidedProbIndistinguishable ε δ P Q ∧
      ¬ IsProbIndistinguishable ε δ P Q := by
  classical
  let t : ℝ := (Real.exp ε + δ) / (Real.exp ε + 1)
  have hden : 0 < Real.exp ε + 1 := by positivity
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hden.le
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ((div_lt_one hden).mpr (by linarith))
  let P : Measure Bool := ENNReal.ofReal t • Measure.dirac true +
    ENNReal.ofReal (1 - t) • Measure.dirac false
  let Q : Measure Bool := ENNReal.ofReal (1 - t) • Measure.dirac true +
    ENNReal.ofReal t • Measure.dirac false
  have hP := isProbabilityMeasure_bool_mix ht0 h1mt_pos.le (by ring : t + (1 - t) = 1)
  have hQ := isProbabilityMeasure_bool_mix h1mt_pos.le ht0 (by ring : (1 - t) + t = 1)
  have ht_eq : Real.exp ε * (1 - t) + δ = t := by dsimp [t]; field_simp [hden.ne']; ring
  have h1mt_le : 1 - t ≤ Real.exp ε * t + δ := by
    have h1 : 1 - t ≤ t := by
      have h2t : 1 ≤ 2 * ((Real.exp ε + δ) / (Real.exp ε + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hden]; linarith [Real.one_le_exp hε]
      dsimp [t]; linarith
    exact h1.trans (by linarith [le_mul_of_one_le_left ht0 (Real.one_le_exp hε)])
  have hADP : IsApproxIndistinguishable ε δ P Q := by
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    rw [approxIndistinguishableReal_iff, measureReal_bool_mix ht0 h1mt_pos.le,
      measureReal_bool_mix h1mt_pos.le ht0]
    by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;>
      simp only [ht, hf, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem,
        add_zero, zero_add]
    · constructor <;> linarith [Real.one_le_exp hε]
    · exact ⟨by linarith [ht_eq], by linarith [h1mt_le]⟩
    · exact ⟨by linarith [h1mt_le], by linarith [ht_eq]⟩
    · constructor <;> linarith
  have hnot_one : ¬ IsOneSidedProbIndistinguishable ε δ P Q := by
    rw [isOneSidedProbIndistinguishable_iff_exists]
    rintro ⟨B, hB, hPB⟩
    have ht_mem : true ∈ B := by
      by_contra hnt
      have hle := hB.le_exp_mul (MeasurableSet.singleton true)
      rw [Disjoint.sdiff_eq_left (Set.disjoint_singleton_left.mpr hnt),
        measureReal_bool_mix ht0 h1mt_pos.le, measureReal_bool_mix h1mt_pos.le ht0] at hle
      simp only [Set.indicator_of_mem, Set.mem_singleton_iff, Set.indicator_of_notMem,
        Bool.false_eq_true, not_false_eq_true, add_zero] at hle
      linarith
    have hf_mem : false ∈ B := by
      by_contra hnf
      have hle := exp_neg_mul_le_iff.mp (hB.exp_neg_mul_le (MeasurableSet.singleton false))
      rw [Disjoint.sdiff_eq_left (Set.disjoint_singleton_left.mpr hnf),
        measureReal_bool_mix ht0 h1mt_pos.le, measureReal_bool_mix h1mt_pos.le ht0] at hle
      simp only [Set.indicator_of_notMem, Set.mem_singleton_iff, Bool.true_eq_false,
        not_false_eq_true, Set.indicator_of_mem, zero_add] at hle
      linarith
    have hBuniv : B = Set.univ := by ext b; cases b <;> simp [ht_mem, hf_mem]
    rw [hBuniv, probReal_univ] at hPB; linarith
  exact ⟨P, Q, hP, hQ, hADP, hnot_one, fun hProb ↦ hnot_one hProb.oneSided_left⟩

/-- Concrete sharpness witness on `Bool`: probability measures satisfying
`IsApproxIndistinguishable 0 (1 / 2) P Q` while failing `IsProbIndistinguishable 0 (1 / 2) P Q`.
-/
lemma exists_isApproxIndistinguishable_zero_half_not_isProbIndistinguishable :
    ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsApproxIndistinguishable 0 (1 / 2) P Q ∧ ¬ IsProbIndistinguishable 0 (1 / 2) P Q := by
  obtain ⟨P, Q, hP, hQ, hADP, _, hnot⟩ :=
    exists_isApproxIndistinguishable_not_isProbIndistinguishable (ε := 0) (δ := 1 / 2)
      le_rfl (by norm_num) (by norm_num)
  exact ⟨P, Q, hP, hQ, hADP, hnot⟩

end BoolWitnesses

end InformationTheory
