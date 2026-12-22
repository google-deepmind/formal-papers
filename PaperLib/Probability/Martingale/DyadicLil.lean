module

public import PaperLib.Probability.Martingale.Concentration
public import Mathlib.Data.EReal.Basic

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.HittingTime

/-!
# Law of the Iterated Logarithm Upper Bound for Predictably Step-Bounded Martingales

This module develops predictable step-boundedness for discrete-time real-valued martingales,
establishes step-boundedness for uniform-branching filtrations, and proves the
Lévy–Stout–Freedman Law of the Iterated Logarithm (LIL) upper bound and finite-variation
convergence dichotomy:

1. **Predictable step-boundedness** (`MeasureTheory.IsPredictablyStepBounded`): a process `X`
   adapted to `(ℱ, μ)` is predictably step-bounded with constant `K ≥ 0` when at every step `k`,
   `|X (k + 1) - X k| ≤ K * √(𝔼_μ[(X (k + 1) - X k)^2 | ℱ k])` holds `μ`-almost everywhere.
2. **Uniform-branching step-boundedness** (`MeasureTheory.abs_le_sqrt_card_mul_sqrt_mean_sq`,
   `MeasureTheory.IsPredictablyStepBounded.of_uniformBranching`): whenever every `ℱ k`-atom
   splits into `N` equal-measure `ℱ (k + 1)`-subatoms on which the increment is constant, `X` is
   predictably step-bounded with constant `√N`.
3. **Finite-variation boundedness and convergence**
   (`MeasureTheory.Martingale.ae_tendsto_and_bdd_of_bddAbove_predictableQuadVariation`,
   `MeasureTheory.Martingale.ae_exists_abs_le_of_bddAbove_predictableQuadVariation`): via previsible
   stopping times at integer thresholds of `MeasureTheory.predictableQuadVariation` and Doob's
   `L^2` martingale convergence theorem, `X_n(ω)` converges to a finite limit and remains bounded
   almost surely on `{ω | ∃ B, ∀ n, ⟨X⟩_n(ω) ≤ B}`.
4. **Upper Law of the Iterated Logarithm and dichotomy**
   (`MeasureTheory.lilUpperBoundConst`,
   `MeasureTheory.Martingale.ae_eventually_abs_le_and_limsup_div_sqrt_predictableQuadVariation_le`,
   `MeasureTheory.Martingale.ae_limsup_div_sqrt_predictableQuadVariation_le`,
   `MeasureTheory.Martingale.ae_dichotomy_predictableQuadVariation`): decomposing increments into
   small and large conditional-variance regimes at geometric scales `v_m = 2^m`, applying
   Freedman's concentration inequality
   (`MeasureTheory.Martingale.measureReal_exists_abs_ge_and_predictableQuadVariation_le`)
   to the small-variance martingale transform, Cauchy–Schwarz to the large-variance increments,
   and the first Borel–Cantelli lemma (`MeasureTheory.ae_eventually_notMem`), proves that on the
   divergence set `{ω | ∀ B, ∃ n, B < ⟨X⟩_n(ω)}`,
   `limsup_{n → ∞} |X_n(ω)| / √(⟨X⟩_n(ω) log log ⟨X⟩_n(ω)) ≤ 5 + 14 K / 3` almost surely.

## Main declarations

* `MeasureTheory.IsPredictablyStepBounded`: predictable increment-to-conditional-std-dev bound.
* `MeasureTheory.abs_le_sqrt_card_mul_sqrt_mean_sq`,
  `MeasureTheory.IsPredictablyStepBounded.of_uniformBranching`: uniform-branching step-boundedness.
* `MeasureTheory.Martingale.ae_tendsto_and_bdd_of_bddAbove_predictableQuadVariation`,
  `MeasureTheory.Martingale.ae_exists_abs_le_of_bddAbove_predictableQuadVariation`: convergence and
  pathwise boundedness on the finite predictable quadratic variation event.
* `MeasureTheory.lilUpperBoundConst`,
  `MeasureTheory.Martingale.ae_eventually_abs_le_and_limsup_div_sqrt_predictableQuadVariation_le`,
  `MeasureTheory.Martingale.ae_limsup_div_sqrt_predictableQuadVariation_le`,
  `MeasureTheory.Martingale.ae_dichotomy_predictableQuadVariation`: upper LIL on the divergence
  event and almost-sure convergence/LIL dichotomy.

## References

* José G. Llorente, Artur Nicolau, *The Law of the iterated logaritm for smooth functions*,
  arXiv:2605.20018 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Predictable step-boundedness -/

section PredictablyStepBounded

/-- A discrete-time real-valued process `X` is *predictably step-bounded* with constant `K ≥ 0`
with respect to `(ℱ, μ)` if at every step `k : ℕ`,
`|X (k + 1) ω - X k ω| ≤ K * Real.sqrt (μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω)`
holds `μ`-almost everywhere. -/
def IsPredictablyStepBounded {Ω : Type*} {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ k : ℕ, ∀ᵐ ω ∂μ,
    |X (k + 1) ω - X k ω| ≤
      K * Real.sqrt (μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω)

/-- Definitional equation for `MeasureTheory.IsPredictablyStepBounded`. -/
theorem isPredictablyStepBounded_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (K : ℝ) :
    IsPredictablyStepBounded X ℱ μ K =
      (0 ≤ K ∧ ∀ k : ℕ, ∀ᵐ ω ∂μ,
        |X (k + 1) ω - X k ω| ≤
          K * Real.sqrt (μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω)) :=
  (rfl)

/-- Equivalence characterization for `MeasureTheory.IsPredictablyStepBounded`. -/
@[simp, grind =]
theorem isPredictablyStepBounded_iff {Ω : Type*} {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (K : ℝ) :
    IsPredictablyStepBounded X ℱ μ K ↔
      0 ≤ K ∧ ∀ k : ℕ, ∀ᵐ ω ∂μ,
        |X (k + 1) ω - X k ω| ≤
          K * Real.sqrt (μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω) :=
  Iff.rfl

/-- Nonnegativity of the step-boundedness constant `K`. -/
theorem IsPredictablyStepBounded.nonneg {Ω : Type*} {m0 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {K : ℝ}
    (h : IsPredictablyStepBounded X ℱ μ K) : 0 ≤ K :=
  h.1

/-- Almost-everywhere one-step increment bound extracted from
`MeasureTheory.IsPredictablyStepBounded`. -/
theorem IsPredictablyStepBounded.ae_abs_sub_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {K : ℝ}
    (h : IsPredictablyStepBounded X ℱ μ K) (k : ℕ) :
    ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤
      K * Real.sqrt (μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω) :=
  h.2 k

/-- Monotonicity of `MeasureTheory.IsPredictablyStepBounded` in the constant `K`. -/
theorem IsPredictablyStepBounded.mono {Ω : Type*} {m0 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {K K' : ℝ}
    (hKK' : K ≤ K') (h : IsPredictablyStepBounded X ℱ μ K) :
    IsPredictablyStepBounded X ℱ μ K' := by
  refine ⟨h.1.trans hKK', fun k ↦ ?_⟩
  filter_upwards [h.2 k] with ω hω
  exact hω.trans (mul_le_mul_of_nonneg_right hKK' (Real.sqrt_nonneg _))

/-- Negating a predictably step-bounded process preserves step-boundedness with the same
constant `K`. -/
theorem IsPredictablyStepBounded.neg {Ω : Type*} {m0 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {K : ℝ}
    (h : IsPredictablyStepBounded X ℱ μ K) :
    IsPredictablyStepBounded (-X) ℱ μ K := by
  refine ⟨h.1, fun k ↦ ?_⟩
  have hsq : (fun ω' ↦ ((-X) (k + 1) ω' - (-X) k ω') ^ 2) =
      fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 := by
    ext ω'
    simp only [Pi.neg_apply]
    ring
  rw [hsq]
  filter_upwards [h.2 k] with ω hω
  have habs : |(-X) (k + 1) ω - (-X) k ω| = |X (k + 1) ω - X k ω| := by
    simp only [Pi.neg_apply]
    rw [show -X (k + 1) ω - -X k ω = -(X (k + 1) ω - X k ω) by ring, abs_neg]
  rwa [habs]

/-- Subtracting the initial value `X 0` preserves predictable step-boundedness with the same
constant `K`. -/
theorem IsPredictablyStepBounded.sub_const_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {K : ℝ}
    (h : IsPredictablyStepBounded X ℱ μ K) :
    IsPredictablyStepBounded (fun n ω ↦ X n ω - X 0 ω) ℱ μ K := by
  refine ⟨h.1, fun k ↦ ?_⟩
  have hdiff : ∀ ω', (X (k + 1) ω' - X 0 ω') - (X k ω' - X 0 ω') = X (k + 1) ω' - X k ω' :=
    fun ω' ↦ sub_sub_sub_cancel_right _ _ _
  simp only [hdiff]
  exact h.2 k

end PredictablyStepBounded

/-! ### 2. Uniform-branching and dyadic-cube step-boundedness -/

section UniformBranching

/-- On any finite index type `ι`, each coordinate `|d i|` is bounded by
`√(Fintype.card ι) * √((1 / Fintype.card ι) * ∑ j, d j ^ 2)`. -/
theorem abs_le_sqrt_card_mul_sqrt_mean_sq {ι : Type*} [Fintype ι] (d : ι → ℝ) (i : ι) :
    |d i| ≤ Real.sqrt (Fintype.card ι) *
      Real.sqrt ((1 / (Fintype.card ι : ℝ)) * ∑ j : ι, d j ^ 2) := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hterm_le : d i ^ 2 ≤ ∑ j : ι, d j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j)) (Finset.mem_univ i)
  have hsq_le : d i ^ 2 ≤
      (Fintype.card ι : ℝ) * ((1 / (Fintype.card ι : ℝ)) * ∑ j : ι, d j ^ 2) := by
    have hcancel : (Fintype.card ι : ℝ) * ((1 / (Fintype.card ι : ℝ)) * ∑ j : ι, d j ^ 2) =
        ∑ j : ι, d j ^ 2 := by
      field_simp [hN_pos.ne']
    rwa [hcancel]
  have hmean_nonneg : 0 ≤ (1 / (Fintype.card ι : ℝ)) * ∑ j : ι, d j ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (d j))
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hN_pos.le]
  exact Real.sqrt_le_sqrt hsq_le

private lemma ae_eq_const_on_atom {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {A : Set Ω} (hA_meas : MeasurableSet[m] A)
    (hA_pos : 0 < μ A)
    (hatom : ∀ S : Set Ω, MeasurableSet[m] S → S ⊆ A → μ S = 0 ∨ μ S = μ A)
    {g : Ω → ℝ} (hg : StronglyMeasurable[m] g) :
    ∃ c : ℝ, ∀ᵐ ω ∂(μ.restrict A), g ω = c := by
  let E : Set ℝ := {r : ℝ | μ (A ∩ {ω | g ω ≤ r}) = μ A}
  have hA_ne_top : μ A ≠ ⊤ := measure_ne_top μ A
  have h_trich : ∀ r : ℝ, μ (A ∩ {ω | g ω ≤ r}) = 0 ∨ r ∈ E := by
    intro r
    have hsub : A ∩ {ω | g ω ≤ r} ⊆ A := Set.inter_subset_left
    have hmeas : MeasurableSet[m] (A ∩ {ω | g ω ≤ r}) :=
      hA_meas.inter (measurableSet_le hg.measurable measurable_const)
    exact hatom _ hmeas hsub
  have hE_nonempty : E.Nonempty := by
    have hlim : Tendsto (fun n : ℕ ↦ μ (A ∩ {ω | g ω ≤ (n : ℝ)})) atTop (𝓝 (μ A)) := by
      have hunion : (⋃ n : ℕ, A ∩ {ω | g ω ≤ (n : ℝ)}) = A := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨_, h, _⟩ ↦ h, fun hA ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_ge (g ω)
        exact ⟨n, hA, hn⟩
      conv_rhs => rw [← hunion]
      have hs_mono : Monotone (fun n : ℕ ↦ A ∩ {ω | g ω ≤ (n : ℝ)}) := fun i j hij ↦
        Set.inter_subset_inter_right A fun ω (hω : g ω ≤ _) ↦ hω.trans (Nat.cast_le.mpr hij)
      exact tendsto_measure_iUnion_atTop hs_mono
    have hgt : ∀ᶠ n : ℕ in atTop, 0 < μ (A ∩ {ω | g ω ≤ (n : ℝ)}) :=
      (tendsto_order.mp hlim).1 0 hA_pos
    obtain ⟨n, hn⟩ := hgt.exists
    rcases h_trich (n : ℝ) with h0 | hmem
    · exfalso; exact hn.ne' h0
    · exact ⟨(n : ℝ), hmem⟩
  have hE_bdd : BddBelow E := by
    have hlim : Tendsto (fun n : ℕ ↦ μ (A ∩ {ω | g ω ≤ -(n : ℝ)})) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, A ∩ {ω | g ω ≤ -(n : ℝ)}) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_forall]
        by_cases hA : ω ∈ A
        · obtain ⟨n, hn⟩ := exists_nat_gt (-g ω)
          refine ⟨n, fun ⟨_, hle⟩ ↦ ?_⟩
          linarith
        · exact ⟨0, fun ⟨h, _⟩ ↦ hA h⟩
      rw [← measure_empty (μ := μ), ← hinter]
      refine tendsto_measure_iInter_atTop
        (fun n ↦ ((hm A hA_meas).inter
          (hm _ (measurableSet_le hg.measurable measurable_const))).nullMeasurableSet)
        ?_ ⟨0, measure_ne_top μ _⟩
      intro i j hij
      refine Set.inter_subset_inter_right A fun ω (hω : g ω ≤ -(j : ℝ)) ↦ ?_
      have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      have hneg : -(j : ℝ) ≤ -(i : ℝ) := neg_le_neg hcast
      exact hω.trans hneg
    have hlt : ∀ᶠ n : ℕ in atTop, μ (A ∩ {ω | g ω ≤ -(n : ℝ)}) < μ A :=
      (tendsto_order.mp hlim).2 (μ A) hA_pos
    obtain ⟨n, hn⟩ := hlt.exists
    refine ⟨-(n : ℝ), fun r hr ↦ ?_⟩
    by_contra hlt_r
    push Not at hlt_r
    have hsub : A ∩ {ω | g ω ≤ r} ⊆ A ∩ {ω | g ω ≤ -(n : ℝ)} :=
      Set.inter_subset_inter_right A fun ω (hω : g ω ≤ r) ↦ hω.trans hlt_r.le
    have hle := measure_mono (μ := μ) hsub
    rw [hr] at hle
    exact not_lt_of_ge hle hn
  let c : ℝ := sInf E
  refine ⟨c, ?_⟩
  have h_upper : μ (A ∩ {ω | c < g ω}) = 0 := by
    have hunion : A ∩ {ω | c < g ω} =
        ⋃ n : ℕ, A ∩ {ω | c + 1 / ((n : ℝ) + 1) < g ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun ⟨hA, hlt⟩ ↦ ?_, fun ⟨n, hA, hlt⟩ ↦ ⟨hA, ?_⟩⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (g ω - c))
        refine ⟨n, hA, ?_⟩
        have hdiff : 0 < g ω - c := sub_pos.mpr hlt
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hdiff] at hn
        rw [← sub_pos]
        have h1 : 1 / ((n : ℝ) + 1) < g ω - c := by
          rw [div_lt_iff₀ hpos]
          linarith
        linarith
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, hrE, hrc⟩ := exists_lt_of_csInf_lt hE_nonempty
      (by linarith : c < c + 1 / ((n : ℝ) + 1))
    have hsub : A ∩ {ω | c + 1 / ((n : ℝ) + 1) < g ω} ⊆ A \ (A ∩ {ω | g ω ≤ r}) := by
      rintro ω ⟨hA, hgt⟩
      refine ⟨hA, fun ⟨_, hle⟩ ↦ ?_⟩
      simp only [Set.mem_ofPred_eq] at hgt hle
      linarith
    refine measure_mono_null hsub ?_
    have hmeas_r : MeasurableSet (A ∩ {ω | g ω ≤ r}) :=
      (hm A hA_meas).inter (hm _ (measurableSet_le hg.measurable measurable_const))
    rw [measure_sdiff Set.inter_subset_left hmeas_r.nullMeasurableSet
      (measure_ne_top μ _), hrE, tsub_self]
  have h_lower : μ (A ∩ {ω | g ω < c}) = 0 := by
    have hunion : A ∩ {ω | g ω < c} =
        ⋃ n : ℕ, A ∩ {ω | g ω ≤ c - 1 / ((n : ℝ) + 1)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun ⟨hA, hlt⟩ ↦ ?_, fun ⟨n, hA, hle⟩ ↦ ⟨hA, ?_⟩⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (c - g ω))
        refine ⟨n, hA, ?_⟩
        have hdiff : 0 < c - g ω := sub_pos.mpr hlt
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hdiff] at hn
        have h1 : 1 / ((n : ℝ) + 1) ≤ c - g ω := by
          rw [div_le_iff₀ hpos]
          linarith
        linarith
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hnotmem : c - 1 / ((n : ℝ) + 1) ∉ E := fun hmem ↦ by
      have hle := csInf_le hE_bdd hmem
      linarith
    rcases h_trich (c - 1 / ((n : ℝ) + 1)) with h0 | hmem
    · exact h0
    · exact absurd hmem hnotmem
  have h_neq : μ (A ∩ {ω | g ω ≠ c}) = 0 := by
    have hsub : A ∩ {ω | g ω ≠ c} ⊆ (A ∩ {ω | g ω < c}) ∪ (A ∩ {ω | c < g ω}) := by
      rintro ω ⟨hA, hne⟩
      rcases lt_trichotomy (g ω) c with hlt | heq | hgt
      · exact Or.inl ⟨hA, hlt⟩
      · exact absurd heq hne
      · exact Or.inr ⟨hA, hgt⟩
    exact measure_mono_null hsub (measure_union_null h_lower h_upper)
  rw [ae_iff, Measure.restrict_apply' (hm A hA_meas)]
  have heq : {ω | ¬g ω = c} ∩ A = A ∩ {ω | g ω ≠ c} := by
    ext ω; simp [and_comm]
  rw [heq]
  exact h_neq

/-- Every square-integrable process adapted to a filtration whose atoms split uniformly into `N`
equal-measure subatoms on which the one-step increment is almost everywhere constant is predictably
step-bounded with constant `Real.sqrt N`. -/
theorem IsPredictablyStepBounded.of_uniformBranching {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hL2 : ∀ n, MemLp (X n) 2 μ) {N : ℕ}
    (hbranch : ∀ k : ℕ, ∃ A : ℕ → Set Ω,
      (∀ᵐ ω ∂μ, ∃ m : ℕ, ω ∈ A m) ∧
      (∀ m : ℕ, 0 < μ (A m) →
        MeasurableSet[ℱ k] (A m) ∧
        (∀ S : Set Ω, MeasurableSet[ℱ k] S → S ⊆ A m → μ S = 0 ∨ μ S = μ (A m)) ∧
        ∃ (B : Fin N → Set Ω) (d : Fin N → ℝ),
          (∀ j : Fin N, MeasurableSet[ℱ (k + 1)] (B j)) ∧
          Pairwise (Function.onFun Disjoint B) ∧
          (⋃ j : Fin N, B j) = A m ∧
          (∀ j : Fin N, μ (B j) = μ (A m) / (N : ℝ≥0∞)) ∧
          (∀ j : Fin N, ∀ᵐ ω ∂(μ.restrict (B j)), X (k + 1) ω - X k ω = d j))) :
    IsPredictablyStepBounded X ℱ μ (Real.sqrt N) := by
  refine ⟨Real.sqrt_nonneg _, fun k ↦ ?_⟩
  obtain ⟨A, hcover, hspec⟩ := hbranch k
  let g : Ω → ℝ := μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k]
  have hg_meas : StronglyMeasurable[ℱ k] g := stronglyMeasurable_condExp
  have hsq_int : Integrable (fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2) μ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      ((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num)
  have hatom_bound : ∀ m : ℕ, ∀ᵐ ω ∂μ, ω ∈ A m →
      |X (k + 1) ω - X k ω| ≤ Real.sqrt N * Real.sqrt (g ω) := by
    intro m
    by_cases hAm_pos : 0 < μ (A m)
    · obtain ⟨hAm_meas, hatom, B, d, hB_meas, hB_disj, hB_union, hB_vol, hB_eq⟩ := hspec m hAm_pos
      obtain ⟨c, hc_ae⟩ := ae_eq_const_on_atom (ℱ.le k) hAm_meas hAm_pos hatom hg_meas
      have hAm_m0 : MeasurableSet (A m) := ℱ.le k (A m) hAm_meas
      have hAm_ne_top : μ (A m) ≠ ⊤ := measure_ne_top μ (A m)
      have hAm_real_pos : 0 < μ.real (A m) :=
        ENNReal.toReal_pos hAm_pos.ne' hAm_ne_top
      have h_int_g : ∫ ω in A m, g ω ∂μ = μ.real (A m) * c := by
        rw [setIntegral_congr_ae hAm_m0 ((ae_restrict_iff' hAm_m0).mp hc_ae),
          setIntegral_const, smul_eq_mul]
      have h_int_cond : ∫ ω in A m, g ω ∂μ = ∫ ω in A m, (X (k + 1) ω - X k ω) ^ 2 ∂μ :=
        setIntegral_condExp (ℱ.le k) hsq_int hAm_meas
      have h_int_sum : ∫ ω in A m, (X (k + 1) ω - X k ω) ^ 2 ∂μ =
          ∑ j : Fin N, ∫ ω in B j, (X (k + 1) ω - X k ω) ^ 2 ∂μ := by
        rw [← hB_union]
        exact integral_iUnion_fintype (fun j ↦ ℱ.le (k + 1) (B j) (hB_meas j)) hB_disj
          (fun _ ↦ hsq_int.integrableOn)
      have h_int_j : ∀ j : Fin N,
          ∫ ω in B j, (X (k + 1) ω - X k ω) ^ 2 ∂μ = (μ.real (A m) / (N : ℝ)) * d j ^ 2 := by
        intro j
        have hBj_m0 : MeasurableSet (B j) := ℱ.le (k + 1) (B j) (hB_meas j)
        have hsq_ae : ∀ᵐ ω ∂(μ.restrict (B j)),
            (X (k + 1) ω - X k ω) ^ 2 = d j ^ 2 :=
          (hB_eq j).mono fun ω hω ↦ by rw [hω]
        rw [setIntegral_congr_ae hBj_m0 ((ae_restrict_iff' hBj_m0).mp hsq_ae),
          setIntegral_const, smul_eq_mul, Measure.real, hB_vol j, ENNReal.toReal_div,
          ENNReal.toReal_natCast]
        rfl
      have hc_eq : c = (1 / (N : ℝ)) * ∑ j : Fin N, d j ^ 2 := by
        have htot : μ.real (A m) * c =
            μ.real (A m) * ((1 / (N : ℝ)) * ∑ j : Fin N, d j ^ 2) := by
          calc μ.real (A m) * c
              = ∫ ω in A m, g ω ∂μ := h_int_g.symm
            _ = ∫ ω in A m, (X (k + 1) ω - X k ω) ^ 2 ∂μ := h_int_cond
            _ = ∑ j : Fin N, (μ.real (A m) / (N : ℝ)) * d j ^ 2 := by
                rw [h_int_sum]
                exact Finset.sum_congr rfl fun j _ ↦ h_int_j j
            _ = μ.real (A m) * ((1 / (N : ℝ)) * ∑ j : Fin N, d j ^ 2) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                ring
        exact mul_left_cancel₀ hAm_real_pos.ne' htot
      have h_all_B : ∀ᵐ ω ∂μ, ∀ j : Fin N, ω ∈ B j → X (k + 1) ω - X k ω = d j := by
        rw [ae_all_iff]
        intro j
        have hBj_m0 : MeasurableSet (B j) := ℱ.le (k + 1) (B j) (hB_meas j)
        exact (ae_restrict_iff' hBj_m0).mp (hB_eq j)
      have hc_all : ∀ᵐ ω ∂μ, ω ∈ A m → g ω = c :=
        (ae_restrict_iff' hAm_m0).mp hc_ae
      filter_upwards [hc_all, h_all_B] with ω hgc hBd hωA
      have hωU : ω ∈ ⋃ j : Fin N, B j := hB_union.symm ▸ hωA
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hωU
      rw [hBd j hj, hgc hωA, hc_eq]
      simpa only [Fintype.card_fin] using abs_le_sqrt_card_mul_sqrt_mean_sq d j
    · have hAm_zero : μ (A m) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hAm_pos)
      have hnot : ∀ᵐ ω ∂μ, ω ∉ A m := by
        rw [ae_iff]
        simpa using hAm_zero
      filter_upwards [hnot] with ω hnotA hωA
      exact absurd hωA hnotA
  filter_upwards [hcover, ae_all_iff.mpr hatom_bound] with ω ⟨m, hm⟩ hall
  exact hall m hm

end UniformBranching

/-! ### 3. Pathwise boundedness and convergence on the finite-variation set -/

section FiniteVariationConvergence

private lemma norm_sq_eq_sq (x : ℝ) : ‖x‖ ^ 2 = x ^ 2 := by
  rw [Real.norm_eq_abs, sq_abs]

private lemma predictableQuadVariation_eq_sum_sq {Ω : Type*} {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    predictableQuadVariation X ℱ μ n ω =
      ∑ k ∈ Finset.range n, μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω := by
  rw [predictableQuadVariation_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [norm_sq_eq_sq]

private lemma martingale_const_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) :
    Martingale (fun _ ω ↦ X 0 ω) ℱ μ := by
  refine martingale_nat (fun n ↦ (hX.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)))
    (fun _ ↦ hX.integrable 0) fun n ↦ ?_
  exact (condExp_of_stronglyMeasurable (ℱ.le n)
    ((hX.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n))) (hX.integrable 0)).symm.eventuallyEq

private lemma martingale_stoppedProcess_of_memLp_two {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (hL2 : ∀ n, MemLp (X n) 2 μ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess X τ) ℱ μ ∧
      (∀ n, MemLp (stoppedProcess X τ n) 2 μ) ∧
      (∀ n, predictableQuadVariation (stoppedProcess X τ) ℱ μ n =ᵐ[μ]
        fun ω ↦ ∑ k ∈ Finset.range n,
          (stoppingIndicator τ (k + 1) ω) ^ 2 *
            μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω) := by
  have hH_meas : ∀ k, StronglyMeasurable[ℱ k] (stoppingIndicator τ (k + 1)) :=
    hτ.stronglyMeasurable_stoppingIndicator_succ
  have hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |stoppingIndicator τ (k + 1) ω| ≤ 1 := fun k ↦
    ae_of_all _ fun ω ↦ by
      rw [abs_of_nonneg (stoppingIndicator_nonneg τ (k + 1) ω)]
      exact stoppingIndicator_le_one τ (k + 1) ω
  have hHL2 : ∀ k, MemLp (fun ω ↦ stoppingIndicator τ (k + 1) ω • (X (k + 1) ω - X k ω)) 2 μ := by
    intro k
    refine MemLp.mono' ((hL2 (k + 1)).sub (hL2 k)).norm
      ((((hH_meas k).mono (ℱ.le k)).aestronglyMeasurable).smul
        ((((hX.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
          ((hX.stronglyMeasurable k).mono (ℱ.le k))).aestronglyMeasurable)) ?_
    filter_upwards [hH_bdd k] with ω hω
    rw [norm_smul, Real.norm_eq_abs, Pi.sub_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) hω
  have htf_mg : Martingale (MeasureTheory.martingaleTransform (stoppingIndicator τ) X) ℱ μ :=
    hX.martingaleTransform_of_bdd hH_meas hH_bdd
  have htf_L2 : ∀ n, MemLp (MeasureTheory.martingaleTransform (stoppingIndicator τ) X n) 2 μ :=
    Martingale.memLp_two_martingaleTransform hHL2
  have hdecomp : stoppedProcess X τ =
      (fun _ ω ↦ X 0 ω) + MeasureTheory.martingaleTransform (stoppingIndicator τ) X := by
    ext n ω
    exact stoppedProcess_eq_add_martingaleTransform X τ n ω
  refine ⟨?_, ?_, ?_⟩
  · rw [hdecomp]
    exact (martingale_const_zero hX).add htf_mg
  · intro n
    rw [hdecomp, Pi.add_apply]
    exact (hL2 0).add (htf_L2 n)
  · intro n
    have hqv_eq : predictableQuadVariation (stoppedProcess X τ) ℱ μ n =
        predictableQuadVariation
          (MeasureTheory.martingaleTransform (stoppingIndicator τ) X) ℱ μ n := by
      ext ω
      simp only [predictableQuadVariation_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinc : ∀ ω', stoppedProcess X τ (k + 1) ω' - stoppedProcess X τ k ω' =
          MeasureTheory.martingaleTransform (stoppingIndicator τ) X (k + 1) ω' -
            MeasureTheory.martingaleTransform (stoppingIndicator τ) X k ω' := by
        intro ω'
        simp only [stoppedProcess_eq_add_martingaleTransform]
        ring
      simp_rw [hinc]
    rw [hqv_eq]
    filter_upwards [Martingale.predictableQuadVariation_martingaleTransform_ae_eq
      hL2 hH_meas hHL2 n] with ω hω
    simpa only [norm_sq_eq_sq] using hω

private def qvExitTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (v : ℝ) : Ω → WithTop ℕ :=
  fun ω ↦ Function.hittingAfter (fun k ↦ predictableQuadVariation X ℱ μ (k + 1) ω) (Set.Ioi v) 0

private lemma isStoppingTime_qvExitTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (v : ℝ) :
    IsStoppingTime ℱ (qvExitTime X ℱ μ v) := fun n ↦
  (stronglyAdapted_predictableQuadVariation_add_one X ℱ μ).adapted.isStoppingTime_hittingAfter
    measurableSet_Ioi n

private lemma predictableQuadVariation_le_of_lt_qvExitTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {v : ℝ} {k : ℕ} {ω : Ω}
    (hk : (k : WithTop ℕ) < qvExitTime X ℱ μ v ω) :
    predictableQuadVariation X ℱ μ (k + 1) ω ≤ v := by
  by_contra hgt
  push Not at hgt
  have hle : qvExitTime X ℱ μ v ω ≤ (k : WithTop ℕ) :=
    Function.hittingAfter_le_iff.mpr ⟨k, ⟨Nat.zero_le k, le_rfl⟩, hgt⟩
  exact not_lt_of_ge hle hk

private lemma qvExitTime_eq_top_of_forall_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {v : ℝ} {ω : Ω}
    (hall : ∀ n : ℕ, predictableQuadVariation X ℱ μ n ω ≤ v) :
    qvExitTime X ℱ μ v ω = ⊤ := by
  by_contra hne
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
  have hle : qvExitTime X ℱ μ v ω ≤ (r : WithTop ℕ) := hr.symm.le
  obtain ⟨j, _, hj⟩ := Function.hittingAfter_le_iff.mp hle
  exact not_lt_of_ge (hall (j + 1)) hj

private lemma le_qvExitTime_of_predictableQuadVariation_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {v : ℝ} {n : ℕ} {ω : Ω}
    (hmono : Monotone (fun m ↦ predictableQuadVariation X ℱ μ m ω))
    (hVn : predictableQuadVariation X ℱ μ n ω ≤ v) :
    (n : WithTop ℕ) ≤ qvExitTime X ℱ μ v ω := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  have hrn : r < n := WithTop.coe_lt_coe.mp (hr.trans_lt hlt)
  have hle : qvExitTime X ℱ μ v ω ≤ (r : WithTop ℕ) := hr.symm.le
  obtain ⟨j, ⟨_, hjr⟩, hj⟩ := Function.hittingAfter_le_iff.mp hle
  have hjr' : j ≤ r := by simpa using hjr
  have hV_le : predictableQuadVariation X ℱ μ (j + 1) ω ≤ v :=
    (hmono (by omega : j + 1 ≤ n)).trans hVn
  exact not_lt_of_ge hV_le hj

private lemma sum_stoppingIndicator_sq_mul_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {v : ℝ} (hv : 0 ≤ v)
    (ω : Ω) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      (stoppingIndicator (qvExitTime X ℱ μ v) (k + 1) ω) ^ 2 *
        μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω) ≤ v := by
  induction n with
  | zero => simpa using hv
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hm : (m : WithTop ℕ) < qvExitTime X ℱ μ v ω
    · have h_ind : ∀ k ∈ Finset.range (m + 1),
          (stoppingIndicator (qvExitTime X ℱ μ v) (k + 1) ω) ^ 2 = 1 := by
        intro k hk
        have hkm : (k : WithTop ℕ) < qvExitTime X ℱ μ v ω :=
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) hm
        rw [stoppingIndicator_succ, Set.indicator_of_mem hkm, Pi.one_apply, one_pow]
      have hsum : (∑ k ∈ Finset.range (m + 1),
          (stoppingIndicator (qvExitTime X ℱ μ v) (k + 1) ω) ^ 2 *
            μ[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω) =
          predictableQuadVariation X ℱ μ (m + 1) ω := by
        rw [predictableQuadVariation_eq_sum_sq]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [h_ind k hk, one_mul]
      rw [← Finset.sum_range_succ, hsum]
      exact predictableQuadVariation_le_of_lt_qvExitTime hm
    · rw [stoppingIndicator_succ, Set.indicator_of_notMem hm, zero_pow two_ne_zero, zero_mul,
        add_zero]
      exact ih

/-- **Finite-variation convergence and pathwise boundedness**: for any square-integrable
real-valued martingale `X` on a probability space, for `μ`-almost every `ω` whose predictable
quadratic variation `predictableQuadVariation X ℱ μ n ω` is bounded above in `n`, the trajectory
`n ↦ X n ω` converges to a finite limit and is bounded in absolute value. -/
theorem Martingale.ae_tendsto_and_bdd_of_bddAbove_predictableQuadVariation
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hL2 : ∀ n, MemLp (X n) 2 μ) :
    ∀ᵐ ω ∂μ, (∃ B : ℝ, ∀ n : ℕ, predictableQuadVariation X ℱ μ n ω ≤ B) →
      (∃ L : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 L)) ∧
      (∃ M : ℝ, ∀ n : ℕ, |X n ω| ≤ M) := by
  have hconv_m : ∀ m : ℕ, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ stoppedProcess X (qvExitTime X ℱ μ (m : ℝ)) n ω) atTop
        (𝓝 (ℱ.limitProcess (stoppedProcess X (qvExitTime X ℱ μ (m : ℝ))) μ ω)) := by
    intro m
    let τ := qvExitTime X ℱ μ (m : ℝ)
    obtain ⟨hY_mg, hY_L2, hY_qv⟩ :=
      martingale_stoppedProcess_of_memLp_two hX hL2 (isStoppingTime_qvExitTime X ℱ μ (m : ℝ))
    let C : ℝ≥0 := ⟨Real.sqrt (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ + (m : ℝ)), Real.sqrt_nonneg _⟩
    have hL1_bdd : ∀ n : ℕ, eLpNorm (stoppedProcess X τ n) 1 μ ≤ C := by
      intro n
      have h_int_sq : ∫ ω, ‖stoppedProcess X τ n ω‖ ^ 2 ∂μ ≤
          ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ + (m : ℝ) := by
        rw [hY_mg.integral_norm_sq_eq_add_predictableQuadVariation hY_L2 n]
        have h0 : stoppedProcess X τ 0 = X 0 := by
          ext ω; exact stoppedProcess_eq_of_le (u := X) (i := 0) bot_le
        rw [h0]
        refine add_le_add_right ?_ _
        have hqv_le :
            predictableQuadVariation (stoppedProcess X τ) ℱ μ n ≤ᵐ[μ] fun _ ↦ (m : ℝ) := by
          filter_upwards [hY_qv n] with ω h1
          rw [h1]
          exact sum_stoppingIndicator_sq_mul_le (Nat.cast_nonneg m) ω n
        calc ∫ ω, predictableQuadVariation (stoppedProcess X τ) ℱ μ n ω ∂μ
            ≤ ∫ _ : Ω, (m : ℝ) ∂μ :=
              integral_mono_ae (integrable_predictableQuadVariation _ _ _ _)
                (integrable_const _) hqv_le
          _ = (m : ℝ) := by simp
      have h_eLp2 : eLpNorm (stoppedProcess X τ n) 2 μ ≤ C := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          ((hY_mg.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        have h_lint : ∫⁻ ω, ‖stoppedProcess X τ n ω‖ₑ ^ (2 : ℝ) ∂μ ≤
            ENNReal.ofReal (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ + (m : ℝ)) := by
          have h_eq : (fun ω ↦ ‖stoppedProcess X τ n ω‖ₑ ^ (2 : ℝ)) =
              fun ω ↦ ENNReal.ofReal (‖stoppedProcess X τ n ω‖ ^ 2) := by
            ext ω
            rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ENNReal.rpow_two,
              ← ENNReal.ofReal_pow (norm_nonneg _)]
          rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal
            ((hY_L2 n).integrable_norm_pow (by norm_num))
            (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal h_int_sq
        calc (∫⁻ ω, ‖stoppedProcess X τ n ω‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
            ≤ (ENNReal.ofReal (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ + (m : ℝ))) ^ ((1 : ℝ) / 2) :=
              ENNReal.rpow_le_rpow h_lint (by norm_num)
          _ = ENNReal.ofReal (Real.sqrt (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ + (m : ℝ))) := by
              rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
                (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg m))
                (by norm_num)]
          _ = C := ENNReal.ofReal_coe_nnreal (p := C)
      exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans h_eLp2
    exact hY_mg.submartingale.ae_tendsto_limitProcess
      ((iSup_le hL1_bdd).trans_lt ENNReal.coe_lt_top)
  filter_upwards [ae_all_iff.mpr hconv_m] with ω hω ⟨B, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_ge B
  have hτ_top : qvExitTime X ℱ μ (m : ℝ) ω = ⊤ :=
    qvExitTime_eq_top_of_forall_le fun n ↦ (hB n).trans hm
  have h_eq : (fun n ↦ X n ω) = fun n ↦ stoppedProcess X (qvExitTime X ℱ μ (m : ℝ)) n ω := by
    ext n
    symm
    exact stoppedProcess_eq_of_le (u := X) (i := n) (hτ_top ▸ le_top)
  have htend : Tendsto (fun n ↦ X n ω) atTop
      (𝓝 (ℱ.limitProcess (stoppedProcess X (qvExitTime X ℱ μ (m : ℝ))) μ ω)) := by
    rw [h_eq]
    exact hω m
  refine ⟨⟨_, htend⟩, ?_⟩
  obtain ⟨M, hM⟩ := htend.norm.bddAbove_range
  refine ⟨M, fun n ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hM ⟨n, rfl⟩

/-- Pathwise boundedness on the finite predictable quadratic variation set: for any
square-integrable real-valued martingale `X` on a probability space, for `μ`-almost every `ω` in
`{ω | ∃ B : ℝ, ∀ n : ℕ, predictableQuadVariation X ℱ μ n ω ≤ B}`, there exists `M : ℝ` such that
`∀ n : ℕ, |X n ω| ≤ M`. -/
theorem Martingale.ae_exists_abs_le_of_bddAbove_predictableQuadVariation
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hL2 : ∀ n, MemLp (X n) 2 μ) :
    ∀ᵐ ω ∂μ, (∃ B : ℝ, ∀ n : ℕ, predictableQuadVariation X ℱ μ n ω ≤ B) →
      ∃ M : ℝ, ∀ n : ℕ, |X n ω| ≤ M := by
  filter_upwards [hX.ae_tendsto_and_bdd_of_bddAbove_predictableQuadVariation hL2] with ω hω hB
  exact (hω hB).2

end FiniteVariationConvergence

/-! ### 4. Upper Law of the Iterated Logarithm on the divergence set -/

section LilUpperBound

/-- Explicit universal upper-LIL constant `C(K) = 5 + 14 * K / 3` for a predictably
step-bounded martingale with step-bound constant `K ≥ 0`. -/
def lilUpperBoundConst (K : ℝ) : ℝ :=
  5 + 14 / 3 * K

/-- Definitional equation for `MeasureTheory.lilUpperBoundConst`. -/
theorem lilUpperBoundConst_def (K : ℝ) :
    lilUpperBoundConst K = 5 + 14 / 3 * K :=
  (rfl)

/-- Positivity of `MeasureTheory.lilUpperBoundConst K` whenever `0 ≤ K`. -/
theorem lilUpperBoundConst_pos {K : ℝ} (hK : 0 ≤ K) :
    0 < lilUpperBoundConst K := by
  rw [lilUpperBoundConst_def]
  linarith

private lemma three_lt_exp_two : (3 : ℝ) < Real.exp 2 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : (3 : ℝ) < (2.7182818283 : ℝ) ^ 2 := by norm_num
  calc (3 : ℝ) < (2.7182818283 : ℝ) ^ 2 := h2
    _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num

private lemma exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < (16 : ℝ) := by
  have hexp_lt : Real.exp 1 < (49 / 18 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (Real.exp 1)) ^ 18 < (16 : ℝ) ^ 18 := by
    calc (Real.exp (Real.exp 1)) ^ 18 < (Real.exp (49 / 18 : ℝ)) ^ 18 :=
          pow_lt_pow_left₀ (Real.exp_lt_exp.mpr hexp_lt) (Real.exp_pos _).le (by norm_num)
      _ = Real.exp 49 := by rw [← Real.exp_natCast_mul]; norm_num
      _ = (Real.exp 1) ^ 49 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < (27183 / 10000 : ℝ) ^ 49 :=
          pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos _).le
            (by norm_num)
      _ < (16 : ℝ) ^ 18 := by norm_num
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hpow

private lemma one_lt_log_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    1 < Real.log (Real.log x) := by
  have hexp : Real.exp 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (exp_exp_one_lt_sixteen.trans_le hx)
  exact (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (1 : ℝ)])).mpr hexp

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
    exact h1
  have hexp : Real.exp (1 / 2 : ℝ) < 2 :=
    (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp h2
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (by norm_num) Real.exp_one_gt_d9)

private lemma log_log_two_pow_ge {m : ℕ} (hm : 4 ≤ m) :
    Real.log (m : ℝ) + Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log ((2 : ℝ) ^ m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log 2 := by linarith [log_two_gt_half]
  have hlog_eq : Real.log ((2 : ℝ) ^ m) = (m : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  rw [hlog_eq, Real.log_mul hm_pos.ne' hlog_pos.ne']
  exact add_le_add_right (Real.log_le_log (by norm_num) log_two_gt_half.le) _

private lemma exp_neg_two_log_log_two_pow_le {m : ℕ} (hm : 4 ≤ m) :
    Real.exp (-2 * Real.log (Real.log ((2 : ℝ) ^ m))) ≤ 4 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m16 : (16 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hll_pos : 0 < Real.log (Real.log ((2 : ℝ) ^ m)) :=
    zero_lt_one.trans (one_lt_log_log_of_sixteen_le h2m16)
  have hlog_pos : 0 < Real.log ((2 : ℝ) ^ m) := by
    rw [Real.log_pow]
    exact mul_pos hm_pos (by linarith [log_two_gt_half])
  have h1 : Real.exp (-2 * Real.log (Real.log ((2 : ℝ) ^ m))) =
      (Real.log ((2 : ℝ) ^ m)) ^ (-2 : ℝ) := by
    rw [Real.rpow_def_of_pos hlog_pos]
    congr 1
    ring
  rw [h1, Real.rpow_neg hlog_pos.le, Real.rpow_two, Real.log_pow]
  have hden : (1 / 4 : ℝ) * (m : ℝ) ^ 2 ≤ ((m : ℝ) * Real.log 2) ^ 2 := by
    have hlt : (1 / 2 : ℝ) * (m : ℝ) ≤ (m : ℝ) * Real.log 2 := by
      nlinarith [log_two_gt_half]
    calc (1 / 4 : ℝ) * (m : ℝ) ^ 2 = ((1 / 2 : ℝ) * (m : ℝ)) ^ 2 := by ring
      _ ≤ ((m : ℝ) * Real.log 2) ^ 2 := pow_le_pow_left₀ (by positivity) hlt 2
  rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos (mul_pos hm_pos (by linarith [log_two_gt_half])))]
  calc (1 : ℝ) = (4 / (m : ℝ) ^ 2) * ((1 / 4 : ℝ) * (m : ℝ) ^ 2) := by
        field_simp [hm_pos.ne']
    _ ≤ (4 / (m : ℝ) ^ 2) * ((m : ℝ) * Real.log 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hden (by positivity)

private lemma cauchy_schwarz_large_increments {n : ℕ} {d v : ℕ → ℝ} {K V L : ℝ}
    (hK : 0 ≤ K) (hv_nonneg : ∀ k, 0 ≤ v k)
    (hstep : ∀ k, |d k| ≤ K * Real.sqrt (v k))
    (hV_pos : 0 < V) (hL_pos : 0 < L)
    (hsum_le : (∑ k ∈ Finset.range n, v k) ≤ V) :
    |∑ k ∈ Finset.range n, (if V / L < v k then d k else 0)| ≤ K * Real.sqrt (V * L) := by
  let S : Finset ℕ := (Finset.range n).filter (fun k ↦ V / L < v k)
  have hsum_filter : (∑ k ∈ Finset.range n, (if V / L < v k then d k else 0)) =
      ∑ k ∈ S, d k := by
    rw [Finset.sum_filter]
  rw [hsum_filter]
  have hS_sum_le : (∑ k ∈ S, v k) ≤ V :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ ↦ hv_nonneg k)).trans hsum_le
  have hcard_bound : (S.card : ℝ) * (V / L) ≤ V := by
    calc (S.card : ℝ) * (V / L) = ∑ _k ∈ S, (V / L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, v k := Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2.le
      _ ≤ V := hS_sum_le
  have hcard_le_L : (S.card : ℝ) ≤ L := by
    calc (S.card : ℝ) = (S.card : ℝ) * (V / L) * (L / V) := by
          field_simp [hV_pos.ne', hL_pos.ne']
      _ ≤ V * (L / V) := mul_le_mul_of_nonneg_right hcard_bound (by positivity)
      _ = L := by field_simp [hV_pos.ne']
  have hcs : (∑ k ∈ S, Real.sqrt (v k)) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, v k := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun k ↦ Real.sqrt (v k))
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (hv_nonneg _)] using h
  have hsqrt_sum_le : (∑ k ∈ S, Real.sqrt (v k)) ≤ Real.sqrt (V * L) := by
    have hsq_le : (∑ k ∈ S, Real.sqrt (v k)) ^ 2 ≤ V * L := by
      calc (∑ k ∈ S, Real.sqrt (v k)) ^ 2
          ≤ (S.card : ℝ) * ∑ k ∈ S, v k := hcs
        _ ≤ L * V := mul_le_mul hcard_le_L hS_sum_le
            (Finset.sum_nonneg fun k _ ↦ hv_nonneg k) hL_pos.le
        _ = V * L := mul_comm L V
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg (v k))]
    exact Real.sqrt_le_sqrt hsq_le
  calc |∑ k ∈ S, d k|
      ≤ ∑ k ∈ S, |d k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S, K * Real.sqrt (v k) := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = K * ∑ k ∈ S, Real.sqrt (v k) := (Finset.mul_sum _ _ _).symm
    _ ≤ K * Real.sqrt (V * L) := mul_le_mul_of_nonneg_left hsqrt_sum_le hK

private lemma dyadic_bracket_sqrt_mul_log_log_le {V v_prev v_curr : ℝ}
    (hv_prev_ge : 16 ≤ v_prev) (hv_curr_eq : v_curr = 2 * v_prev)
    (hV_gt : v_prev < V) (_hV_le : V ≤ v_curr) :
    Real.sqrt (v_curr * Real.log (Real.log v_curr)) ≤
      2 * Real.sqrt (V * Real.log (Real.log V)) := by
  have hV_ge16 : 16 ≤ V := hv_prev_ge.trans hV_gt.le
  have hll_prev_gt1 : 1 < Real.log (Real.log v_prev) := one_lt_log_log_of_sixteen_le hv_prev_ge
  have hlog_prev_gt1 : 1 < Real.log v_prev := by
    have hexp := (Real.lt_log_iff_exp_lt (Real.log_pos (by linarith))).mp hll_prev_gt1
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hlog_curr_le : Real.log v_curr ≤ 2 * Real.log v_prev := by
    rw [hv_curr_eq, Real.log_mul (by norm_num) (by linarith)]
    linarith [log_two_lt_one]
  have hll_curr_le : Real.log (Real.log v_curr) ≤ 2 * Real.log (Real.log v_prev) := by
    have h1 : Real.log (Real.log v_curr) ≤ Real.log (2 * Real.log v_prev) :=
      Real.log_le_log (Real.log_pos (by linarith)) hlog_curr_le
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith [log_two_lt_one]
  have hll_prev_le_V : Real.log (Real.log v_prev) ≤ Real.log (Real.log V) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hV_gt.le)
  have hll_V_nonneg : 0 ≤ Real.log (Real.log V) := by linarith
  have hprod : v_curr * Real.log (Real.log v_curr) ≤
      4 * (V * Real.log (Real.log V)) := by
    calc v_curr * Real.log (Real.log v_curr)
        ≤ (2 * V) * (2 * Real.log (Real.log V)) := by
          refine mul_le_mul ?_ ?_ (Real.log_nonneg ?_) (by linarith)
          · linarith
          · linarith
          · rw [hv_curr_eq]
            have h1 : (1 : ℝ) ≤ Real.log (2 * v_prev) := by
              have : Real.log v_prev ≤ Real.log (2 * v_prev) :=
                Real.log_le_log (by linarith) (by linarith)
              linarith
            exact h1
      _ = 4 * (V * Real.log (Real.log V)) := by ring
  calc Real.sqrt (v_curr * Real.log (Real.log v_curr))
      ≤ Real.sqrt (4 * (V * Real.log (Real.log V))) := Real.sqrt_le_sqrt hprod
    _ = 2 * Real.sqrt (V * Real.log (Real.log V)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

/-- **Law of the Iterated Logarithm upper bound on the divergence set** (eventual and `limsup`
form): for any square-integrable real-valued martingale `X` on a probability space satisfying
`IsPredictablyStepBounded X ℱ μ K`, for `μ`-almost every `ω` in the divergence set
`{ω | ∀ B : ℝ, ∃ n : ℕ, B < predictableQuadVariation X ℱ μ n ω}`,
`|X n ω| ≤ lilUpperBoundConst K * Real.sqrt (V n ω * Real.log (Real.log (V n ω)))` holds
eventually as `n → ∞`, and `Filter.limsup` of the normalized ratio is at most
`lilUpperBoundConst K`. -/
theorem Martingale.ae_eventually_abs_le_and_limsup_div_sqrt_predictableQuadVariation_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hL2 : ∀ n, MemLp (X n) 2 μ)
    {K : ℝ} (hstep : IsPredictablyStepBounded X ℱ μ K) :
    ∀ᵐ ω ∂μ, (∀ B : ℝ, ∃ n : ℕ, B < predictableQuadVariation X ℱ μ n ω) →
      (∀ᶠ n in atTop, |X n ω| ≤ lilUpperBoundConst K *
        Real.sqrt (predictableQuadVariation X ℱ μ n ω *
          Real.log (Real.log (predictableQuadVariation X ℱ μ n ω)))) ∧
      Filter.limsup (fun n ↦ ((|X n ω| /
        Real.sqrt (predictableQuadVariation X ℱ μ n ω *
          Real.log (Real.log (predictableQuadVariation X ℱ μ n ω))) : ℝ) : EReal)) atTop ≤
        (lilUpperBoundConst K : EReal) := by
  have hK : 0 ≤ K := hstep.1
  let M : ℕ → Ω → ℝ := fun n ω ↦ X n ω - X 0 ω
  have hM : Martingale M ℱ μ := hX.sub (martingale_const_zero hX)
  have hM0 : M 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ sub_self (X 0 ω)
  have hM_L2 : ∀ n, MemLp (M n) 2 μ := fun n ↦ (hL2 n).sub (hL2 0)
  have hM_step : IsPredictablyStepBounded M ℱ μ K := hstep.sub_const_zero
  have hqv_eq : ∀ n ω, predictableQuadVariation M ℱ μ n ω = predictableQuadVariation X ℱ μ n ω := by
    intro n ω
    simp only [predictableQuadVariation_def, M, sub_sub_sub_cancel_right]
  let v : ℕ → Ω → ℝ := fun k ω ↦ μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω
  have hv_meas : ∀ k, StronglyMeasurable[ℱ k] (v k) := fun _ ↦ stronglyMeasurable_condExp
  have hv_nonneg : ∀ k, 0 ≤ᵐ[μ] v k := fun _ ↦ condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  let c : ℝ := 2 + 4 / 3 * K
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_bern : 2 ≤ c ^ 2 / (2 * (1 + K * c / 3)) := by
    have hden : 0 < 2 * (1 + K * c / 3) := by positivity
    rw [le_div_iff₀ hden]
    dsimp only [c]
    nlinarith
  let scaleV : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ m
  let scaleL : ℕ → ℝ := fun m ↦ Real.log (Real.log (scaleV m))
  have hscaleV_ge16 : ∀ {m : ℕ}, 4 ≤ m → (16 : ℝ) ≤ scaleV m := fun {m} hm ↦ by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hscaleL_gt1 : ∀ {m : ℕ}, 4 ≤ m → 1 < scaleL m := fun hm ↦
    one_lt_log_log_of_sixteen_le (hscaleV_ge16 hm)
  let Hsmall : ℕ → ℕ → Ω → ℝ := fun m ↦ fun
    | 0, _ => 0
    | k + 1, ω => {ω' | v k ω' ≤ scaleV m / scaleL m}.indicator 1 ω
  have hH_meas : ∀ m k, StronglyMeasurable[ℱ k] (Hsmall m (k + 1)) := fun m k ↦
    stronglyMeasurable_const.indicator
      (measurableSet_le (hv_meas k).measurable measurable_const)
  have hH_bdd : ∀ m k, ∀ᵐ ω ∂μ, |Hsmall m (k + 1) ω| ≤ 1 := fun m k ↦
    ae_of_all _ fun ω ↦ by
      dsimp only [Hsmall]
      by_cases hω : v k ω ≤ scaleV m / scaleL m <;> simp [hω]
  let Msmall : ℕ → ℕ → Ω → ℝ := fun m ↦ MeasureTheory.martingaleTransform (Hsmall m) M
  let E : ℕ → Set Ω := fun m ↦
    if 4 ≤ m then
      {ω | ∃ n : ℕ, c * Real.sqrt (scaleV m * scaleL m) ≤ |Msmall m n ω| ∧
        predictableQuadVariation (Msmall m) ℱ μ n ω ≤ scaleV m}
    else ∅
  have hE_sum : (∑' m : ℕ, μ (E m)) ≠ ∞ := by
    have hbound : ∀ m : ℕ, μ (E m) ≤ ENNReal.ofReal (16 / ((m : ℝ) + 1) ^ 2) := by
      intro m
      by_cases hm : 4 ≤ m
      · simp only [E, hm, ↓reduceIte]
        have hVm_pos : 0 < scaleV m := by positivity
        have hLm_gt1 : 1 < scaleL m := hscaleL_gt1 hm
        have hLm_pos : 0 < scaleL m := zero_lt_one.trans hLm_gt1
        let b : ℝ := K * Real.sqrt (scaleV m / scaleL m)
        have hb0 : 0 ≤ b := mul_nonneg hK (Real.sqrt_nonneg _)
        have hMsmall_mg : Martingale (Msmall m) ℱ μ :=
          hM.martingaleTransform_of_bdd (hH_meas m) (hH_bdd m)
        have hMsmall_0 : Msmall m 0 =ᵐ[μ] 0 :=
          ae_of_all _ fun ω ↦ martingaleTransform_zero (Hsmall m) M ω
        have hb_inc : ∀ k, ∀ᵐ ω ∂μ, |Msmall m (k + 1) ω - Msmall m k ω| ≤ b := by
          intro k
          filter_upwards [hM_step.2 k] with ω hω
          rw [martingaleTransform_sub_prev, smul_eq_mul, abs_mul]
          dsimp only [Hsmall, b]
          by_cases hvk : v k ω ≤ scaleV m / scaleL m
          · rw [Set.indicator_of_mem hvk, Pi.one_apply, abs_one, one_mul]
            exact hω.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvk) hK)
          · rw [Set.indicator_of_notMem hvk, abs_zero, zero_mul]
            exact hb0
        let ε : ℝ := c * Real.sqrt (scaleV m * scaleL m)
        have hε_nonneg : 0 ≤ ε := mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
        have hfreed := hMsmall_mg.measureReal_exists_abs_ge_and_predictableQuadVariation_le
          hMsmall_0 hb0 hb_inc hε_nonneg hVm_pos
        have hbe : b * ε = K * c * scaleV m := by
          dsimp only [b, ε]
          calc K * Real.sqrt (scaleV m / scaleL m) * (c * Real.sqrt (scaleV m * scaleL m))
              = K * c * (Real.sqrt (scaleV m / scaleL m) * Real.sqrt (scaleV m * scaleL m)) := by
                ring
            _ = K * c * Real.sqrt ((scaleV m / scaleL m) * (scaleV m * scaleL m)) := by
                rw [← Real.sqrt_mul (div_nonneg hVm_pos.le hLm_pos.le)]
            _ = K * c * Real.sqrt (scaleV m ^ 2) := by
                congr 2
                field_simp [hLm_pos.ne']
            _ = K * c * scaleV m := by
                rw [Real.sqrt_sq hVm_pos.le]
        have hexp_bound : -ε ^ 2 / (2 * (scaleV m + b * ε / 3)) ≤ -2 * scaleL m := by
          have hε_sq : ε ^ 2 = c ^ 2 * (scaleV m * scaleL m) := by
            dsimp only [ε]
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hVm_pos.le hLm_pos.le)]
          rw [hε_sq, hbe]
          have hden : 0 < 2 * (scaleV m + K * c * scaleV m / 3) := by positivity
          rw [div_le_iff₀ hden]
          have hmul : -2 * scaleL m * (2 * (scaleV m + K * c * scaleV m / 3)) =
              -(2 * (2 * (1 + K * c / 3))) * (scaleV m * scaleL m) := by ring
          rw [hmul]
          have h1 : 2 * (2 * (1 + K * c / 3)) ≤ c ^ 2 := by
            have hden2 : 0 < 2 * (1 + K * c / 3) := by positivity
            rw [le_div_iff₀ hden2] at hc_bern
            linarith
          nlinarith [mul_nonneg hVm_pos.le hLm_pos.le]
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep1 : 2 * Real.exp (-ε ^ 2 / (2 * (scaleV m + b * ε / 3))) ≤
            8 / (m : ℝ) ^ 2 := by
          calc 2 * Real.exp (-ε ^ 2 / (2 * (scaleV m + b * ε / 3)))
              ≤ 2 * Real.exp (-2 * scaleL m) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)
            _ ≤ 2 * (4 / (m : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left (exp_neg_two_log_log_two_pow_le hm) (by norm_num)
            _ = 8 / (m : ℝ) ^ 2 := by ring
        have hstep2 : (8 : ℝ) / (m : ℝ) ^ 2 ≤ 16 / ((m : ℝ) + 1) ^ 2 := by
          have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by positivity)]
          nlinarith
        have hreal : μ.real {ω | ∃ n : ℕ, c * Real.sqrt (scaleV m * scaleL m) ≤ |Msmall m n ω| ∧
            predictableQuadVariation (Msmall m) ℱ μ n ω ≤ scaleV m} ≤
            16 / ((m : ℝ) + 1) ^ 2 :=
          (hfreed.trans hstep1).trans hstep2
        calc μ {ω | ∃ n : ℕ, c * Real.sqrt (scaleV m * scaleL m) ≤ |Msmall m n ω| ∧
              predictableQuadVariation (Msmall m) ℱ μ n ω ≤ scaleV m}
            = ENNReal.ofReal (μ.real {ω | ∃ n : ℕ,
                c * Real.sqrt (scaleV m * scaleL m) ≤ |Msmall m n ω| ∧
                predictableQuadVariation (Msmall m) ℱ μ n ω ≤ scaleV m}) :=
              (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
          _ ≤ ENNReal.ofReal (16 / ((m : ℝ) + 1) ^ 2) := ENNReal.ofReal_le_ofReal hreal
      · simp only [E, hm, ↓reduceIte, measure_empty]
        exact bot_le
    have hs0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hs1 : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hs0
    have hs : Summable (fun m : ℕ ↦ 16 / ((m : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using hs1.mul_left 16
    have htsum_le : ∑' m : ℕ, μ (E m) ≤
        ENNReal.ofReal (∑' m : ℕ, 16 / ((m : ℝ) + 1) ^ 2) := by
      calc ∑' m : ℕ, μ (E m)
          ≤ ∑' m : ℕ, ENNReal.ofReal (16 / ((m : ℝ) + 1) ^ 2) := tsum_le_tsum hbound
        _ = ENNReal.ofReal (∑' m : ℕ, 16 / ((m : ℝ) + 1) ^ 2) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hs).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
  have hMsmall_qv : ∀ p : ℕ × ℕ,
      predictableQuadVariation (Msmall p.1) ℱ μ p.2 =ᵐ[μ]
        fun ω ↦ ∑ k ∈ Finset.range p.2, Hsmall p.1 (k + 1) ω ^ 2 * v k ω := by
    rintro ⟨m, n⟩
    have hHL2 : ∀ k, MemLp (fun ω ↦ Hsmall m (k + 1) ω • (M (k + 1) ω - M k ω)) 2 μ := by
      intro k
      refine MemLp.mono' ((hM_L2 (k + 1)).sub (hM_L2 k)).norm
        ((((hH_meas m k).mono (ℱ.le k)).aestronglyMeasurable).smul
          ((((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
            ((hM.stronglyMeasurable k).mono (ℱ.le k))).aestronglyMeasurable)) ?_
      filter_upwards [hH_bdd m k] with ω hω
      rw [norm_smul, Real.norm_eq_abs, Pi.sub_apply]
      exact mul_le_of_le_one_left (norm_nonneg _) hω
    filter_upwards [Martingale.predictableQuadVariation_martingaleTransform_ae_eq
      hM_L2 (hH_meas m) hHL2 n] with ω hω
    simpa only [norm_sq_eq_sq, v] using hω
  filter_upwards [ae_eventually_notMem hE_sum, ae_all_iff.mpr hM_step.2,
    ae_all_iff.mpr hv_nonneg, ae_all_iff.mpr hMsmall_qv] with
    ω hω_bc hω_step hω_vnonneg hω_msmall_qv hdiv
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hω_bc
  let V : ℕ → ℝ := fun n ↦ predictableQuadVariation X ℱ μ n ω
  have hV_eq : ∀ n, V n = ∑ k ∈ Finset.range n, v k ω := fun n ↦ by
    dsimp only [V]
    rw [← hqv_eq n ω, predictableQuadVariation_eq_sum_sq]
  have hV_mono : Monotone V := by
    intro a b hab
    rw [hV_eq a, hV_eq b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (fun k _ _ ↦ hω_vnonneg k)
  let B₀ : ℝ := max (scaleV (max M₀ 4)) ((X 0 ω) ^ 2)
  obtain ⟨N₁, hN₁⟩ := hdiv B₀
  have hev : ∀ᶠ n in atTop, |X n ω| ≤ lilUpperBoundConst K *
      Real.sqrt (V n * Real.log (Real.log (V n))) := by
    refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
    have hVn_gt_B₀ : B₀ < V n := hN₁.trans_le (hV_mono hn)
    have hVn_gt_scale : scaleV (max M₀ 4) < V n :=
      (le_max_left _ _).trans_lt hVn_gt_B₀
    have hVn_ge16 : (16 : ℝ) ≤ V n :=
      (hscaleV_ge16 (le_max_right M₀ 4)).trans hVn_gt_scale.le
    have hX0_sq_le : (X 0 ω) ^ 2 ≤ V n :=
      (le_max_right _ _).trans hVn_gt_B₀.le
    have hex_pow : ∃ r : ℕ, V n ≤ (2 : ℝ) ^ r :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (V n)).exists
    let r : ℕ := Nat.find hex_pow
    have hr_ge : V n ≤ scaleV r := Nat.find_spec hex_pow
    have hr_gt : max M₀ 4 < r := by
      by_contra hle
      push Not at hle
      have hle_scale : scaleV r ≤ scaleV (max M₀ 4) :=
        pow_le_pow_right₀ (by norm_num) hle
      linarith
    let m : ℕ := r - 1
    have hm_ge : max M₀ 4 ≤ m := by omega
    have hr_eq : r = m + 1 := by omega
    have hm4 : 4 ≤ m := (le_max_right M₀ 4).trans hm_ge
    have hm1_4 : 4 ≤ m + 1 := by omega
    have hm1_M₀ : M₀ ≤ m + 1 := ((le_max_left M₀ 4).trans hm_ge).trans (Nat.le_succ m)
    have hVn_gt_m : scaleV m < V n := by
      have hnot := Nat.find_min hex_pow (show m < r by omega)
      push Not at hnot
      exact hnot
    have hVn_le_m1 : V n ≤ scaleV (m + 1) := hr_eq ▸ hr_ge
    have hVm1_pos : 0 < scaleV (m + 1) := by positivity
    have hLm1_gt1 : 1 < scaleL (m + 1) := hscaleL_gt1 hm1_4
    have hLm1_pos : 0 < scaleL (m + 1) := zero_lt_one.trans hLm1_gt1
    let T : ℝ := scaleV (m + 1) / scaleL (m + 1)
    let Rlarge : ℝ := ∑ k ∈ Finset.range n,
      if T < v k ω then M (k + 1) ω - M k ω else 0
    have hM_split : M n ω = Msmall (m + 1) n ω + Rlarge := by
      have htel : M n ω = ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) := by
        have h := Finset.sum_range_sub (fun k ↦ M k ω) n
        have h0 : M 0 ω = 0 := sub_self (X 0 ω)
        linarith
      dsimp only [Msmall]
      rw [htel, martingaleTransform_def]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Hsmall, T]
      by_cases hvk : v k ω ≤ scaleV (m + 1) / scaleL (m + 1)
      · have hnot : ¬ scaleV (m + 1) / scaleL (m + 1) < v k ω := not_lt.mpr hvk
        simp [hvk, hnot]
      · have hlt : scaleV (m + 1) / scaleL (m + 1) < v k ω := not_le.mp hvk
        simp [hvk, hlt]
    have hMsmall_qv_le : predictableQuadVariation (Msmall (m + 1)) ℱ μ n ω ≤
        scaleV (m + 1) := by
      rw [hω_msmall_qv (m + 1, n)]
      calc ∑ k ∈ Finset.range n, Hsmall (m + 1) (k + 1) ω ^ 2 * v k ω
          ≤ ∑ k ∈ Finset.range n, 1 * v k ω := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (hω_vnonneg k)
            dsimp only [Hsmall]
            by_cases hvk : v k ω ≤ scaleV (m + 1) / scaleL (m + 1) <;> simp [hvk]
        _ = V n := by simp [hV_eq n]
        _ ≤ scaleV (m + 1) := hVn_le_m1
    have hMsmall_abs : |Msmall (m + 1) n ω| ≤
        c * Real.sqrt (scaleV (m + 1) * scaleL (m + 1)) := by
      have hnotE : ω ∉ E (m + 1) := hM₀ (m + 1) hm1_M₀
      simp only [E, hm1_4, ↓reduceIte, Set.mem_ofPred_eq, not_exists, not_and] at hnotE
      by_contra hgt
      push Not at hgt
      exact hnotE n hgt.le hMsmall_qv_le
    have hRlarge_abs : |Rlarge| ≤
        K * Real.sqrt (scaleV (m + 1) * scaleL (m + 1)) :=
      cauchy_schwarz_large_increments hK hω_vnonneg hω_step hVm1_pos hLm1_pos
        ((hV_eq n).symm.trans_le hVn_le_m1)
    have hbrack : Real.sqrt (scaleV (m + 1) * scaleL (m + 1)) ≤
        2 * Real.sqrt (V n * Real.log (Real.log (V n))) :=
      dyadic_bracket_sqrt_mul_log_log_le (hscaleV_ge16 hm4)
        (by dsimp only [scaleV]; ring) hVn_gt_m hVn_le_m1
    have hM_abs : |M n ω| ≤
        2 * (c + K) * Real.sqrt (V n * Real.log (Real.log (V n))) := by
      calc |M n ω| = |Msmall (m + 1) n ω + Rlarge| := by rw [hM_split]
        _ ≤ |Msmall (m + 1) n ω| + |Rlarge| := abs_add_le _ _
        _ ≤ c * Real.sqrt (scaleV (m + 1) * scaleL (m + 1)) +
              K * Real.sqrt (scaleV (m + 1) * scaleL (m + 1)) :=
            add_le_add hMsmall_abs hRlarge_abs
        _ = (c + K) * Real.sqrt (scaleV (m + 1) * scaleL (m + 1)) := by ring
        _ ≤ (c + K) * (2 * Real.sqrt (V n * Real.log (Real.log (V n)))) :=
            mul_le_mul_of_nonneg_left hbrack (by positivity)
        _ = 2 * (c + K) * Real.sqrt (V n * Real.log (Real.log (V n))) := by ring
    have hX0_abs : |X 0 ω| ≤ Real.sqrt (V n * Real.log (Real.log (V n))) := by
      have hll_gt1 : 1 < Real.log (Real.log (V n)) := one_lt_log_log_of_sixteen_le hVn_ge16
      have hprod_ge : (X 0 ω) ^ 2 ≤ V n * Real.log (Real.log (V n)) :=
        hX0_sq_le.trans (le_mul_of_one_le_right (by linarith) hll_gt1.le)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hprod_ge
    have hX_eq : X n ω = X 0 ω + M n ω := by
      dsimp only [M]
      ring
    calc |X n ω| = |X 0 ω + M n ω| := by rw [hX_eq]
      _ ≤ |X 0 ω| + |M n ω| := abs_add_le _ _
      _ ≤ Real.sqrt (V n * Real.log (Real.log (V n))) +
            2 * (c + K) * Real.sqrt (V n * Real.log (Real.log (V n))) :=
          add_le_add hX0_abs hM_abs
      _ = lilUpperBoundConst K * Real.sqrt (V n * Real.log (Real.log (V n))) := by
          rw [lilUpperBoundConst_def]
          dsimp only [c]
          ring
  refine ⟨hev, ?_⟩
  have hev_div : ∀ᶠ n in atTop, |X n ω| /
      Real.sqrt (V n * Real.log (Real.log (V n))) ≤ lilUpperBoundConst K := by
    filter_upwards [hev, eventually_ge_atTop N₁] with n hn_le hn_ge
    have hVn_gt_B₀ : B₀ < V n := hN₁.trans_le (hV_mono hn_ge)
    have hVn_ge16 : (16 : ℝ) ≤ V n :=
      ((hscaleV_ge16 (le_max_right M₀ 4)).trans (le_max_left _ _)).trans hVn_gt_B₀.le
    have hden_pos : 0 < Real.sqrt (V n * Real.log (Real.log (V n))) :=
      Real.sqrt_pos.mpr (mul_pos (by linarith)
        (zero_lt_one.trans (one_lt_log_log_of_sixteen_le hVn_ge16)))
    exact (div_le_iff₀ hden_pos).mpr hn_le
  exact Filter.limsup_le_of_le (by isBoundedDefault)
    (hev_div.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)

/-- **Upper Law of the Iterated Logarithm (`limsup` form)**: for any square-integrable
real-valued martingale `X` on a probability space satisfying `IsPredictablyStepBounded X ℱ μ K`,
for `μ`-almost every `ω` in the divergence set
`{ω | ∀ B : ℝ, ∃ n : ℕ, B < predictableQuadVariation X ℱ μ n ω}`,
`Filter.limsup` in `EReal` of the normalized ratio is at most `(lilUpperBoundConst K : EReal)`. -/
theorem Martingale.ae_limsup_div_sqrt_predictableQuadVariation_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hL2 : ∀ n, MemLp (X n) 2 μ)
    {K : ℝ} (hstep : IsPredictablyStepBounded X ℱ μ K) :
    ∀ᵐ ω ∂μ, (∀ B : ℝ, ∃ n : ℕ, B < predictableQuadVariation X ℱ μ n ω) →
      Filter.limsup (fun n ↦ ((|X n ω| /
        Real.sqrt (predictableQuadVariation X ℱ μ n ω *
          Real.log (Real.log (predictableQuadVariation X ℱ μ n ω))) : ℝ) : EReal)) atTop ≤
        (lilUpperBoundConst K : EReal) := by
  filter_upwards [hX.ae_eventually_abs_le_and_limsup_div_sqrt_predictableQuadVariation_le
    hL2 hstep] with ω hω hdiv
  exact (hω hdiv).2

/-- **Almost-sure convergence / upper-LIL dichotomy**: for any square-integrable real-valued
martingale `X` on a probability space satisfying `IsPredictablyStepBounded X ℱ μ K`, for
`μ`-almost every `ω`, either `X n ω` converges to a finite limit with bounded trajectory, or
`predictableQuadVariation X ℱ μ n ω` is unbounded above and
`Filter.limsup` in `EReal` of the normalized ratio is at most `(lilUpperBoundConst K : EReal)`. -/
theorem Martingale.ae_dichotomy_predictableQuadVariation
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hL2 : ∀ n, MemLp (X n) 2 μ)
    {K : ℝ} (hstep : IsPredictablyStepBounded X ℱ μ K) :
    ∀ᵐ ω ∂μ,
      ((∃ L : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 L)) ∧
        (∃ M : ℝ, ∀ n : ℕ, |X n ω| ≤ M)) ∨
      ((∀ B : ℝ, ∃ n : ℕ, B < predictableQuadVariation X ℱ μ n ω) ∧
        Filter.limsup (fun n ↦ ((|X n ω| /
          Real.sqrt (predictableQuadVariation X ℱ μ n ω *
            Real.log (Real.log (predictableQuadVariation X ℱ μ n ω))) : ℝ) : EReal)) atTop ≤
          (lilUpperBoundConst K : EReal)) := by
  filter_upwards [hX.ae_tendsto_and_bdd_of_bddAbove_predictableQuadVariation hL2,
    hX.ae_limsup_div_sqrt_predictableQuadVariation_le hL2 hstep] with ω hconv hlil
  by_cases hbdd : ∃ B : ℝ, ∀ n : ℕ, predictableQuadVariation X ℱ μ n ω ≤ B
  · exact Or.inl (hconv hbdd)
  · push Not at hbdd
    exact Or.inr ⟨hbdd, hlil hbdd⟩

end LilUpperBound

end MeasureTheory

end
