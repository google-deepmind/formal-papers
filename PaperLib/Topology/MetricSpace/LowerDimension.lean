module

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower Scaling and Lower Dimension

This module formalizes lower scaling (`Metric.HasLowerDimScaling`) and the lower dimension
(`Metric.lowerDim`) of subsets of arbitrary pseudometric spaces, together with its equivalences
across external, internal, and diameter-based coverings, scale-cutoff invariance, closure and
bi-Lipschitz invariance, separated packing extraction, comparison with Assouad dimension, bridge to
Ahlfors--David regularity, and exact Euclidean evaluations.

Following Larman and Fraser, formulating lower dimension via uniform multi-scale lower power-law
covering bounds in $[0, \infty]$ eliminates logarithmic division singularities while matching the
classical diameter-covering definition $\dim_{\mathrm{L}}(A)$ on all subsets.

## Main declarations

- `Metric.HasLowerDimScaling`, `Metric.lowerDim`: $(c, s)$-lower scaling and lower dimension
  $\dim_{\mathrm{L}}(A) \in [0, \infty]$ defined via `Metric.externalCoveringNumber`.
- `Metric.hasLowerDimScaling_def`, `Metric.hasLowerDimScaling_iff`, `Metric.lowerDim_def`,
  `Metric.le_lowerDim_of_hasLowerDimScaling`, `Metric.exists_hasLowerDimScaling_of_lt_lowerDim`,
  `Metric.HasLowerDimScaling.anti_const`, `Metric.HasLowerDimScaling.anti_dim`: foundational API
  and supremum characterizations.
- `Metric.lowerDim_eq_iSup_coveringNumber`, `Metric.lowerDim_eq_iSup_ediamCover`,
  `Metric.lowerDim_eq_iSup_scaleCutoff`: equivalences with internal covering numbers, covers by
  sets of extended diameter at most $\varepsilon \rho$, and arbitrary positive scale cutoffs
  $\rho < \rho_0$.
- `Metric.lowerDim_empty`, `Set.Finite.lowerDim_eq_zero`, `Metric.lowerDim_singleton`,
  `Metric.HasLowerDimScaling.closure`, `Metric.lowerDim_closure`,
  `BiLipschitzOnWith.lowerDim_image`, `BiLipschitzWith.lowerDim_range`: vanishing on finite sets,
  closure invariance, and unconditional bi-Lipschitz invariance.
- `Metric.lowerDim_le_assouadDim`, `Metric.HasLowerDimScaling.exists_separated_subset`: comparison
  $\dim_{\mathrm{L}}(A) \le \dim_{\mathrm{A}}(A)$ and extraction of large finite
  $(\varepsilon \rho)$-separated subsets inside local balls.
- `MeasureTheory.IsAhlforsRegularUpTo.le_lowerDim`,
  `MeasureTheory.IsAhlforsRegularUpTo.lowerDim_eq`,
  `MeasureTheory.IsUnifLocAhlforsRegularOn.le_lowerDim`,
  `MeasureTheory.IsAhlforsDavidRegularSet.lowerDim_eq`: lower dimension bounds and exact evaluation
  for Ahlfors-regular sets.
- `Metric.hasLowerDimScaling_Icc_zero_one`, `Metric.not_hasLowerDimScaling_singleton_of_pos`,
  `Metric.lowerDim_Icc_zero_one`, `Metric.lowerDim_univ_euclideanSpace`,
  `Metric.lowerDim_euclideanUnitCube`: positive and negative scaling witnesses and exact Euclidean
  evaluations.
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Definitions and Supremum Characterizations -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $A \subseteq X$ of a pseudometric space satisfies $(c, s)$-lower scaling
($c, s \in \mathbb{R}_{\ge 0}$) if $A$ is nonempty, $c > 0$, and for every $x \in A$ and all scales
$\varepsilon, \rho \in (0, 1)$, the external $(\varepsilon \rho)$-covering number of
$A \cap B(x, \rho)$ satisfies
$c \cdot \varepsilon^{-s} \le N^{\mathrm{ext}}_{\varepsilon \rho}(A \cap B(x, \rho))$ in
$[0, \infty]$. -/
def HasLowerDimScaling (c s : ℝ≥0) (A : Set X) : Prop :=
  A.Nonempty ∧ 0 < c ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 → 0 < ρ → ρ < 1 →
    ↑(c * ε⁻¹ ^ (s : ℝ)) ≤ (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞)

/-- The lower dimension $\dim_{\mathrm{L}}(A) \in [0, \infty]$ of a subset $A \subseteq X$ is the
supremum of exponents $s \in \mathbb{R}_{\ge 0}$ for which $A$ satisfies $(c, s)$-lower scaling for
some $c \in \mathbb{R}_{\ge 0}$. -/
noncomputable def lowerDim (A : Set X) : ℝ≥0∞ :=
  ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, HasLowerDimScaling c s A), (s : ℝ≥0∞)

section BasicAPI

variable {c c' s s' : ℝ≥0} {A : Set X}

/-- Definitional unfolding of `Metric.HasLowerDimScaling`. -/
theorem hasLowerDimScaling_def :
    HasLowerDimScaling c s A =
      (A.Nonempty ∧ 0 < c ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 → 0 < ρ → ρ < 1 →
        ↑(c * ε⁻¹ ^ (s : ℝ)) ≤ (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞)) :=
  rfl

/-- Logical characterization of `Metric.HasLowerDimScaling`. -/
@[simp, grind =]
theorem hasLowerDimScaling_iff :
    HasLowerDimScaling c s A ↔
      A.Nonempty ∧ 0 < c ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 → 0 < ρ → ρ < 1 →
        ↑(c * ε⁻¹ ^ (s : ℝ)) ≤ (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.lowerDim`. -/
theorem lowerDim_def (A : Set X) :
    lowerDim A = ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, HasLowerDimScaling c s A), (s : ℝ≥0∞) :=
  rfl

/-- If $A$ satisfies $(c, s)$-lower scaling, then $s \le \dim_{\mathrm{L}}(A)$. -/
theorem le_lowerDim_of_hasLowerDimScaling (h : HasLowerDimScaling c s A) :
    (s : ℝ≥0∞) ≤ lowerDim A :=
  le_iSup₂ (f := fun (s : ℝ≥0) (_ : ∃ c : ℝ≥0, HasLowerDimScaling c s A) ↦ (s : ℝ≥0∞)) s ⟨c, h⟩

/-- If $t < \dim_{\mathrm{L}}(A)$, there exist $s, c \in \mathbb{R}_{\ge 0}$ with
$t < (s : \mathbb{R}_{\ge 0\infty})$ such that $A$ satisfies $(c, s)$-lower scaling. -/
theorem exists_hasLowerDimScaling_of_lt_lowerDim {t : ℝ≥0∞} (ht : t < lowerDim A) :
    ∃ s : ℝ≥0, t < (s : ℝ≥0∞) ∧ ∃ c : ℝ≥0, HasLowerDimScaling c s A := by
  simp only [lowerDim, lt_iSup_iff, exists_prop] at ht
  rcases ht with ⟨s, hcs, hts⟩
  exact ⟨s, hts, hcs⟩

/-- Decreasing the positive prefactor $c$ preserves `Metric.HasLowerDimScaling`. -/
theorem HasLowerDimScaling.anti_const (h : HasLowerDimScaling c s A) (hc' : 0 < c')
    (hle : c' ≤ c) : HasLowerDimScaling c' s A :=
  ⟨h.1, hc', fun _ hx _ _ hε0 hε1 hρ0 hρ1 ↦
    (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hle zero_le)).trans
      (h.2.2 hx hε0 hε1 hρ0 hρ1)⟩

/-- Decreasing the exponent $s$ preserves `Metric.HasLowerDimScaling`. -/
theorem HasLowerDimScaling.anti_dim (h : HasLowerDimScaling c s A) (hs : s' ≤ s) :
    HasLowerDimScaling c s' A := by
  refine ⟨h.1, h.2.1, fun x hx ε ρ hε0 hε1 hρ0 hρ1 ↦ ?_⟩
  have h1_le : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
  have hpow : ε⁻¹ ^ (s' : ℝ) ≤ ε⁻¹ ^ (s : ℝ) :=
    NNReal.rpow_le_rpow_of_exponent_le h1_le (NNReal.coe_le_coe.mpr hs)
  exact (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hpow zero_le)).trans
    (h.2.2 hx hε0 hε1 hρ0 hρ1)

end BasicAPI

end Definitions

/-! ### Covering Number Equivalences and Scale-Cutoff Invariance -/

section Equivalences

variable {X : Type*} [PseudoMetricSpace X]

/-- Any cover of $S$ by subsets of extended diameter at most $r$ has extended cardinality at least
the internal covering number `Metric.coveringNumber r S`, and conversely every external
$(r / 2)$-cover yields a cover by closed balls of extended diameter at most $r$. -/
private lemma coveringNumber_le_ediamCover_le_externalCoveringNumber {r : ℝ≥0} {S : Set X} :
    coveringNumber r S ≤
      (⨅ (U : Set (Set X)) (_ : S ⊆ ⋃ u ∈ U, u) (_ : ∀ u ∈ U, ediam u ≤ r), U.encard) ∧
    (⨅ (U : Set (Set X)) (_ : S ⊆ ⋃ u ∈ U, u) (_ : ∀ u ∈ U, ediam u ≤ r), U.encard) ≤
      externalCoveringNumber (r / 2) S := by
  constructor
  · refine le_iInf₂ fun U hU_cov ↦ le_iInf fun hU_diam ↦ ?_
    classical
    let U' : Set (Set X) := {u ∈ U | (S ∩ u).Nonempty}
    have hchoose : ∀ u : U', ∃ x : X, x ∈ S ∩ u.val := fun u ↦ u.property.2
    choose f hf using hchoose
    let C : Set X := range f
    have hCS : C ⊆ S := range_subset_iff.mpr fun u ↦ (hf u).1
    have hC_cov : IsCover r S C := by
      rw [isCover_iff_subset_iUnion_closedBall]
      intro x hxS
      rcases mem_iUnion₂.mp (hU_cov hxS) with ⟨u, huU, hxu⟩
      let u' : U' := ⟨u, huU, ⟨x, hxS, hxu⟩⟩
      refine mem_iUnion₂.mpr ⟨f u', mem_range_self u', ?_⟩
      rw [mem_closedBall, ← coe_nnDist, NNReal.coe_le_coe, ← edist_le_coe]
      exact (edist_le_ediam_of_mem hxu (hf u').2).trans (hU_diam u huU)
    have hcard : C.encard ≤ U.encard := by
      have himg : C = f '' (univ : Set U') := image_univ.symm
      have huniv : (univ : Set U').encard = U'.encard := by
        have heq : (Subtype.val : U' → Set X) '' (univ : Set U') = U' := by simp
        exact (Subtype.val_injective.injOn.encard_image).symm.trans (congrArg Set.encard heq)
      rw [himg]
      exact ((encard_image_le f univ).trans_eq huniv).trans (encard_le_encard fun _ hu ↦ hu.1)
    exact (hC_cov.coveringNumber_le_encard hCS).trans hcard
  · refine le_iInf₂ fun C hC ↦ ?_
    let U : Set (Set X) := (fun y : X ↦ closedBall y ((r / 2 : ℝ≥0) : ℝ)) '' C
    have hU_cov : S ⊆ ⋃ u ∈ U, u := by
      rw [isCover_iff_subset_iUnion_closedBall] at hC
      intro x hxS
      rcases mem_iUnion₂.mp (hC hxS) with ⟨y, hyC, hxy⟩
      exact mem_iUnion₂.mpr ⟨closedBall y ((r / 2 : ℝ≥0) : ℝ), mem_image_of_mem _ hyC, hxy⟩
    have hU_diam : ∀ u ∈ U, ediam u ≤ r := by
      rintro _ ⟨y, _, rfl⟩
      refine ediam_le fun a ha b hb ↦ ?_
      rw [mem_closedBall, ← coe_nnDist, NNReal.coe_le_coe, ← edist_le_coe] at ha hb
      calc
        edist a b ≤ edist a y + edist y b := edist_triangle a y b
        _ = edist a y + edist b y := by rw [edist_comm y b]
        _ ≤ ↑(r / 2) + ↑(r / 2) := add_le_add ha hb
        _ = ↑(r / 2 + r / 2) := (ENNReal.coe_add _ _).symm
        _ = (r : ℝ≥0∞) := by congr 1; exact add_halves r
    exact (iInf₂_le_of_le U hU_cov (iInf_le_of_le hU_diam le_rfl)).trans (encard_image_le _ C)

/-- Helper: upgrading a lower scaling bound from a threshold $\varepsilon < \eta$ with
$\eta \le 1$ to the full range $\varepsilon \in (0, 1)$. -/
private lemma hasLowerDimScaling_of_small_eps {A : Set X} {c s η : ℝ≥0}
    (hA : A.Nonempty) (hc : 0 < c) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (h : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < η → 0 < ρ → ρ < 1 →
      ↑(c * ε⁻¹ ^ (s : ℝ)) ≤ (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞)) :
    HasLowerDimScaling (min c 1 * (η / 2) ^ (s : ℝ)) s A := by
  have hη2_pos : 0 < η / 2 := half_pos hη0
  have hc'_pos : 0 < min c 1 * (η / 2) ^ (s : ℝ) := by positivity
  refine ⟨hA, hc'_pos, fun x hx ε ρ hε0 hε1 hρ0 hρ1 ↦ ?_⟩
  by_cases hεη : ε < η
  · have hη2_le1 : η / 2 ≤ 1 := (NNReal.half_le_self η).trans hη1
    have hpow_le1 : (η / 2) ^ (s : ℝ) ≤ 1 := NNReal.rpow_le_one hη2_le1 s.coe_nonneg
    have hconst : min c 1 * (η / 2) ^ (s : ℝ) ≤ c :=
      ((mul_le_mul_of_nonneg_left hpow_le1 zero_le).trans_eq (mul_one _)).trans (min_le_left c 1)
    exact (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hconst zero_le)).trans
      (h hx hε0 hεη hρ0 hρ1)
  · push Not at hεη
    have hne : (A ∩ ball x ρ).Nonempty := ⟨x, hx, mem_ball_self (NNReal.coe_pos.mpr hρ0)⟩
    have h1_le : (1 : ℝ≥0∞) ≤ (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) := by
      have h1 : (1 : ℕ∞) ≤ externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) :=
        Order.one_le_iff_pos.mpr (externalCoveringNumber_pos_iff.mpr hne)
      simpa using ENat.toENNReal_mono h1
    have hprod_le1 : (η / 2) * ε⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hε0]
      exact (NNReal.half_le_self η).trans hεη
    have hpow_le1 : (η / 2) ^ (s : ℝ) * ε⁻¹ ^ (s : ℝ) ≤ 1 := by
      rw [← NNReal.mul_rpow]
      exact NNReal.rpow_le_one hprod_le1 s.coe_nonneg
    have hle1 : min c 1 * (η / 2) ^ (s : ℝ) * ε⁻¹ ^ (s : ℝ) ≤ 1 := calc
      min c 1 * (η / 2) ^ (s : ℝ) * ε⁻¹ ^ (s : ℝ)
        = min c 1 * ((η / 2) ^ (s : ℝ) * ε⁻¹ ^ (s : ℝ)) := mul_assoc _ _ _
      _ ≤ 1 * 1 := mul_le_mul' (min_le_right c 1) hpow_le1
      _ = 1 := mul_one 1
    exact (ENNReal.coe_le_coe.mpr hle1).trans (by simpa using h1_le)

/-- Helper: transferring a lower scaling bound across scale cutoffs $\rho < \rho_1$ to
$\rho < \rho_2$ for positive $\rho_1, \rho_2$. -/
private lemma hasLowerDimScaling_scaleCutoff_transfer {A : Set X} {c s ρ₁ ρ₂ : ℝ≥0}
    (hc : 0 < c) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (h : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 → 0 < ρ → ρ < ρ₁ →
      ↑(c * ε⁻¹ ^ (s : ℝ)) ≤ (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞)) :
    ∃ c' : ℝ≥0, 0 < c' ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 → 0 < ρ → ρ < ρ₂ →
      ↑(c' * ε⁻¹ ^ (s : ℝ)) ≤ (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) := by
  let m : ℝ≥0 := min ρ₁ ρ₂
  have hm_pos : 0 < m := lt_min hρ₁ hρ₂
  let q : ℝ≥0 := m / (2 * ρ₂)
  have hq_pos : 0 < q := div_pos hm_pos (mul_pos zero_lt_two hρ₂)
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one (mul_pos zero_lt_two hρ₂)]
    calc
      m ≤ ρ₂ := min_le_right ρ₁ ρ₂
      _ = 1 * ρ₂ := (one_mul ρ₂).symm
      _ ≤ 2 * ρ₂ := mul_le_mul_of_nonneg_right one_le_two zero_le
  let c' : ℝ≥0 := min c 1 * q ^ (s : ℝ)
  refine ⟨c', by positivity, fun x hx ε ρ hε0 hε1 hρ0 hρ2 ↦ ?_⟩
  by_cases hρ1 : ρ < ρ₁
  · have hc'_le : c' ≤ c :=
      ((mul_le_mul_of_nonneg_left (NNReal.rpow_le_one hq_le1 s.coe_nonneg) zero_le).trans_eq
        (mul_one _)).trans (min_le_left c 1)
    exact (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hc'_le zero_le)).trans
      (h hx hε0 hε1 hρ0 hρ1)
  · push Not at hρ1
    let ρ' : ℝ≥0 := m / 2
    have hρ'_pos : 0 < ρ' := half_pos hm_pos
    have hρ'_lt1 : ρ' < ρ₁ := (NNReal.half_lt_self hm_pos.ne').trans_le (min_le_left ρ₁ ρ₂)
    have hρ'_le : ρ' ≤ ρ := hρ'_lt1.le.trans hρ1
    let ε' : ℝ≥0 := ε * (ρ / ρ')
    have hε'_pos : 0 < ε' := mul_pos hε0 (div_pos hρ0 hρ'_pos)
    have hprod_eq : ε' * ρ' = ε * ρ := by
      dsimp [ε']
      ext
      have hρ'_ne : (ρ' : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hρ'_pos).ne'
      push_cast
      field_simp [hρ'_ne]
    have hratio : q ≤ ρ' / ρ := by
      dsimp [q, ρ']
      rw [← NNReal.coe_le_coe]
      push_cast
      have hρ_pos_r : (0 : ℝ) < ρ := hρ0
      have hρ2_pos_r : (0 : ℝ) < ρ₂ := hρ₂
      have hρ_le_r : (ρ : ℝ) ≤ ρ₂ := hρ2.le
      rw [div_le_div_iff₀ (by positivity) hρ_pos_r]
      nlinarith [m.coe_nonneg]
    have hε'_inv : ε'⁻¹ = (ρ' / ρ) * ε⁻¹ := by
      dsimp [ε']
      rw [mul_inv, inv_div, mul_comm]
    have hbase : q * ε⁻¹ ≤ ε'⁻¹ := by
      rw [hε'_inv]
      exact mul_le_mul_of_nonneg_right hratio zero_le
    by_cases hε'1 : ε' < 1
    · have hsub : A ∩ ball x ρ' ⊆ A ∩ ball x ρ :=
        inter_subset_inter_right A (ball_subset_ball (NNReal.coe_le_coe.mpr hρ'_le))
      have hcov : externalCoveringNumber (ε' * ρ') (A ∩ ball x ρ') ≤
          externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) := by
        rw [hprod_eq]
        exact externalCoveringNumber_mono_set hsub
      have hpow : c' * ε⁻¹ ^ (s : ℝ) ≤ c * ε'⁻¹ ^ (s : ℝ) := calc
        c' * ε⁻¹ ^ (s : ℝ) = min c 1 * (q * ε⁻¹) ^ (s : ℝ) := by
          dsimp [c']; rw [mul_assoc, ← NNReal.mul_rpow]
        _ ≤ c * ε'⁻¹ ^ (s : ℝ) :=
          mul_le_mul' (min_le_left c 1) (NNReal.rpow_le_rpow hbase s.coe_nonneg)
      exact (ENNReal.coe_le_coe.mpr hpow).trans
        ((h hx hε'_pos hε'1 hρ'_pos hρ'_lt1).trans (ENat.toENNReal_mono hcov))
    · push Not at hε'1
      have hne : (A ∩ ball x ρ).Nonempty := ⟨x, hx, mem_ball_self (NNReal.coe_pos.mpr hρ0)⟩
      have h1_le : (1 : ℝ≥0∞) ≤ (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) := by
        have h1 : (1 : ℕ∞) ≤ externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) :=
          Order.one_le_iff_pos.mpr (externalCoveringNumber_pos_iff.mpr hne)
        simpa using ENat.toENNReal_mono h1
      have hbase_le1 : q * ε⁻¹ ≤ 1 := hbase.trans (inv_le_one_of_one_le₀ hε'1)
      have hle1 : c' * ε⁻¹ ^ (s : ℝ) ≤ 1 := calc
        c' * ε⁻¹ ^ (s : ℝ) = min c 1 * (q * ε⁻¹) ^ (s : ℝ) := by
          dsimp [c']; rw [mul_assoc, ← NNReal.mul_rpow]
        _ ≤ 1 * 1 := mul_le_mul' (min_le_right c 1) (NNReal.rpow_le_one hbase_le1 s.coe_nonneg)
        _ = 1 := mul_one 1
      exact (ENNReal.coe_le_coe.mpr hle1).trans (by simpa using h1_le)

/-- Equivalence with internal covering numbers: replacing `Metric.externalCoveringNumber` by
`Metric.coveringNumber` yields the exact same lower dimension $\dim_{\mathrm{L}}(A)$. -/
theorem lowerDim_eq_iSup_coveringNumber (A : Set X) :
    lowerDim A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 → 0 < ρ → ρ < 1 →
          ↑(c * ε⁻¹ ^ (s : ℝ)) ≤ (coveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞)), (s : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ le_iSup₂_of_le s ⟨c, hA, hc,
      fun x hx ε ρ hε0 hε1 hρ0 hρ1 ↦ (h hx hε0 hε1 hρ0 hρ1).trans
        (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber _ _))⟩ le_rfl
  · refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ ?_
    have hhalf : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 / 2 → 0 < ρ → ρ < 1 →
        ↑((c * (2 : ℝ≥0)⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ)) ≤
          (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) := by
      intro x hx ε ρ hε0 hεhalf hρ0 hρ1
      have h2ε0 : 0 < 2 * ε := mul_pos zero_lt_two hε0
      have h2ε1 : 2 * ε < 1 := by
        rw [← NNReal.coe_lt_coe] at hεhalf ⊢
        push_cast at hεhalf ⊢
        linarith
      have hcov : coveringNumber ((2 * ε) * ρ) (A ∩ ball x ρ) ≤
          externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) := by
        rw [mul_assoc]
        exact coveringNumber_two_mul_le_externalCoveringNumber (ε * ρ) (A ∩ ball x ρ)
      have hscale : c * (2 * ε)⁻¹ ^ (s : ℝ) = (c * (2 : ℝ≥0)⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
        rw [mul_inv, NNReal.mul_rpow, mul_assoc]
      exact (congrArg ENNReal.ofNNReal hscale.symm).trans_le
        ((h hx h2ε0 h2ε1 hρ0 hρ1).trans (ENat.toENNReal_mono hcov))
    exact le_lowerDim_of_hasLowerDimScaling
      (hasLowerDimScaling_of_small_eps hA (by positivity) (by norm_num) (by norm_num) hhalf)

/-- Equivalence with diameter-based covers: replacing `Metric.externalCoveringNumber` by the least
cardinality of a cover by sets of extended diameter at most $\varepsilon \rho$ yields the exact
same lower dimension $\dim_{\mathrm{L}}(A)$. -/
theorem lowerDim_eq_iSup_ediamCover (A : Set X) :
    lowerDim A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 → 0 < ρ → ρ < 1 →
          ↑(c * ε⁻¹ ^ (s : ℝ)) ≤
            ((⨅ (U : Set (Set X)) (_ : A ∩ ball x ρ ⊆ ⋃ u ∈ U, u)
              (_ : ∀ u ∈ U, ediam u ≤ (ε * ρ : ℝ≥0)), U.encard : ℕ∞) : ℝ≥0∞)), (s : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ le_iSup₂_of_le s ⟨c, hA, hc,
      fun x hx ε ρ hε0 hε1 hρ0 hρ1 ↦ (h hx hε0 hε1 hρ0 hρ1).trans
        (ENat.toENNReal_mono <|
          (externalCoveringNumber_le_coveringNumber _ _).trans
            coveringNumber_le_ediamCover_le_externalCoveringNumber.1)⟩ le_rfl
  · refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ ?_
    have hhalf : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 / 2 → 0 < ρ → ρ < 1 →
        ↑((c * (2 : ℝ≥0)⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ)) ≤
          (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) := by
      intro x hx ε ρ hε0 hεhalf hρ0 hρ1
      have h2ε0 : 0 < 2 * ε := mul_pos zero_lt_two hε0
      have h2ε1 : 2 * ε < 1 := by
        rw [← NNReal.coe_lt_coe] at hεhalf ⊢
        push_cast at hεhalf ⊢
        linarith
      have hdiv : ((2 * ε) * ρ) / 2 = ε * ρ := by ext; push_cast; ring
      have hcov := hdiv ▸
        (coveringNumber_le_ediamCover_le_externalCoveringNumber
          (r := (2 * ε) * ρ) (S := A ∩ ball x ρ)).2
      have hscale : c * (2 * ε)⁻¹ ^ (s : ℝ) = (c * (2 : ℝ≥0)⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
        rw [mul_inv, NNReal.mul_rpow, mul_assoc]
      exact (congrArg ENNReal.ofNNReal hscale.symm).trans_le
        ((h hx h2ε0 h2ε1 hρ0 hρ1).trans (ENat.toENNReal_mono hcov))
    exact le_lowerDim_of_hasLowerDimScaling
      (hasLowerDimScaling_of_small_eps hA (by positivity) (by norm_num) (by norm_num) hhalf)

/-- Scale-cutoff invariance: replacing the upper radius threshold $\rho < 1$ by $\rho < \rho_0$
for any fixed $\rho_0 > 0$ yields the exact same lower dimension $\dim_{\mathrm{L}}(A)$. -/
theorem lowerDim_eq_iSup_scaleCutoff {ρ₀ : ℝ≥0} (hρ₀ : 0 < ρ₀) (A : Set X) :
    lowerDim A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄, 0 < ε → ε < 1 → 0 < ρ → ρ < ρ₀ →
          ↑(c * ε⁻¹ ^ (s : ℝ)) ≤ (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞)),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ ?_
    obtain ⟨c', hc', h'⟩ := hasLowerDimScaling_scaleCutoff_transfer hc zero_lt_one hρ₀ h
    exact le_iSup₂_of_le s ⟨c', hA, hc', h'⟩ le_rfl
  · refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ ?_
    obtain ⟨c', hc', h'⟩ := hasLowerDimScaling_scaleCutoff_transfer hc hρ₀ zero_lt_one h
    exact le_lowerDim_of_hasLowerDimScaling ⟨hA, hc', h'⟩

end Equivalences

/-! ### Finite Sets, Closure Invariance, and Bi-Lipschitz Invariance -/

section FiniteAndClosure

variable {X : Type*} [PseudoMetricSpace X] {A : Set X} {c s : ℝ≥0}

/-- The empty set has lower dimension $0$. -/
@[simp]
theorem lowerDim_empty : lowerDim (∅ : Set X) = 0 := by
  simp only [lowerDim, ENNReal.iSup_eq_zero]
  rintro s ⟨c, hne, -⟩
  exact False.elim (not_nonempty_empty hne)

/-- If $A$ satisfies $(c, s)$-lower scaling with $s > 0$, then $A$ cannot be finite. -/
private lemma not_hasLowerDimScaling_of_finite_of_pos (hA : A.Finite) (hs : 0 < s) :
    ¬ HasLowerDimScaling c s A := by
  rintro ⟨⟨x₀, hx₀⟩, hc, h⟩
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (NNReal.coe_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually_gt_atTop ((hA.toFinset.card : ℝ) / (c : ℝ)))
  let n : ℕ := max N 2
  have hn_ge_N : N ≤ n := le_max_left N 2
  have hn_ge_2 : 2 ≤ n := le_max_right N 2
  have hn_pos : 0 < n := by omega
  let ε : ℝ≥0 := (n : ℝ≥0)⁻¹
  have hε0 : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hε1 : ε < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  have hbound := h hx₀ hε0 hε1 (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hcov_le : (externalCoveringNumber (ε * (1 / 2)) (A ∩ ball x₀ ((1 / 2 : ℝ≥0) : ℝ)) : ℝ≥0∞) ≤
      (hA.toFinset.card : ℝ≥0∞) := by
    have henc : (A ∩ ball x₀ ((1 / 2 : ℝ≥0) : ℝ)).encard ≤ hA.toFinset.card :=
      (encard_le_encard inter_subset_left).trans_eq hA.encard_eq_coe_toFinset_card
    have hle : externalCoveringNumber (ε * (1 / 2)) (A ∩ ball x₀ ((1 / 2 : ℝ≥0) : ℝ)) ≤
        hA.toFinset.card :=
      (externalCoveringNumber_le_encard_self _).trans henc
    simpa only [ENat.toENNReal_le_natCast] using hle
  have hcomb := hbound.trans hcov_le
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  have hε_inv : (ε⁻¹ : ℝ≥0) = (n : ℝ≥0) := inv_inv (n : ℝ≥0)
  rw [hε_inv] at hcomb
  push_cast at hcomb
  have hgt : (hA.toFinset.card : ℝ) < (c : ℝ) * (n : ℝ) ^ (s : ℝ) :=
    (div_lt_iff₀' (NNReal.coe_pos.mpr hc)).mp (hN n hn_ge_N)
  linarith

/-- Every finite subset $A \subseteq X$ has lower dimension $0$. -/
theorem _root_.Set.Finite.lowerDim_eq_zero (hA : A.Finite) : lowerDim A = 0 := by
  refine le_antisymm ?_ zero_le
  refine iSup₂_le fun s ⟨c, hc⟩ ↦ ?_
  by_contra! hs_pos
  have hs : 0 < s := by exact_mod_cast hs_pos
  exact not_hasLowerDimScaling_of_finite_of_pos hA hs hc

/-- Every singleton has lower dimension $0$. -/
@[simp]
theorem lowerDim_singleton (x : X) : lowerDim ({x} : Set X) = 0 :=
  (finite_singleton x).lowerDim_eq_zero

/-- For $s > 0$, no singleton satisfies $(c, s)$-lower scaling. -/
theorem not_hasLowerDimScaling_singleton_of_pos (x : X) (hs : 0 < s) :
    ¬ HasLowerDimScaling c s ({x} : Set X) :=
  not_hasLowerDimScaling_of_finite_of_pos (finite_singleton x) hs

/-- Closure transfer of lower scaling: if $A$ satisfies $(c, s)$-lower scaling, then $\overline{A}$
satisfies $(c', s)$-lower scaling with $c' = \min(c \cdot 3^{-s}, 1) \cdot 6^{-s}$. -/
theorem HasLowerDimScaling.closure (h : HasLowerDimScaling c s A) :
    HasLowerDimScaling (min (c * (3 : ℝ≥0)⁻¹ ^ (s : ℝ)) 1 * ((1 / 3 : ℝ≥0) / 2) ^ (s : ℝ)) s
      (_root_.closure A) := by
  have hstep : ∀ ⦃x : X⦄, x ∈ _root_.closure A → ∀ ⦃ε ρ : ℝ≥0⦄,
      0 < ε → ε < 1 / 3 → 0 < ρ → ρ < 1 →
      ↑((c * (3 : ℝ≥0)⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ)) ≤
        (externalCoveringNumber (ε * ρ) (_root_.closure A ∩ ball x ρ) : ℝ≥0∞) := by
    intro x hx ε ρ hε0 hε3 hρ0 hρ1
    have hρ_real : (0 : ℝ) < ρ := hρ0
    obtain ⟨x₀, hx₀A, hdist_x₀⟩ := Metric.mem_closure_iff.mp hx ((ρ : ℝ) / 3) (by positivity)
    have hρ23_pos : 0 < (2 / 3 : ℝ≥0) * ρ := by positivity
    have hρ23_lt1 : (2 / 3 : ℝ≥0) * ρ < 1 := by
      rw [← NNReal.coe_lt_coe]
      push_cast
      have hρ1_r : (ρ : ℝ) < 1 := hρ1
      linarith
    have h3ε_pos : 0 < 3 * ε := mul_pos (by norm_num) hε0
    have h3ε_lt1 : 3 * ε < 1 := by
      rw [← NNReal.coe_lt_coe] at hε3 ⊢
      push_cast at hε3 ⊢
      linarith
    have hsub : A ∩ ball x₀ ((2 / 3 : ℝ≥0) * ρ : ℝ) ⊆ _root_.closure A ∩ ball x ρ := by
      rintro z ⟨hzA, hzball⟩
      refine ⟨subset_closure hzA, ?_⟩
      rw [mem_ball] at hzball ⊢
      have h23 : ((2 / 3 : ℝ≥0) : ℝ) = 2 / 3 := by push_cast; ring
      rw [h23] at hzball
      have htri := dist_triangle z x₀ x
      rw [dist_comm x₀ x] at htri
      linarith
    have hrad : ε * ρ ≤ (3 * ε) * ((2 / 3 : ℝ≥0) * ρ) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [ε.coe_nonneg, ρ.coe_nonneg]
    have hcov :
        externalCoveringNumber ((3 * ε) * ((2 / 3 : ℝ≥0) * ρ))
            (A ∩ ball x₀ ((2 / 3 : ℝ≥0) * ρ)) ≤
          externalCoveringNumber (ε * ρ) (_root_.closure A ∩ ball x ρ) :=
      (externalCoveringNumber_anti hrad).trans (externalCoveringNumber_mono_set hsub)
    have hscale : c * (3 * ε)⁻¹ ^ (s : ℝ) = (c * (3 : ℝ≥0)⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
      rw [mul_inv, NNReal.mul_rpow, mul_assoc]
    exact (congrArg ENNReal.ofNNReal hscale.symm).trans_le
      ((h.2.2 hx₀A h3ε_pos h3ε_lt1 hρ23_pos hρ23_lt1).trans (ENat.toENNReal_mono hcov))
  exact hasLowerDimScaling_of_small_eps (h.1.mono subset_closure)
    (mul_pos h.2.1 (by positivity)) (by norm_num : (0 : ℝ≥0) < 1 / 3)
    (by rw [← NNReal.coe_le_coe]; norm_num : (1 / 3 : ℝ≥0) ≤ 1) hstep

/-- Reverse closure transfer of lower scaling: if $\overline{A}$ satisfies $(c, s)$-lower scaling,
then $A$ satisfies $(c', s)$-lower scaling for some positive constant $c'$. -/
private lemma hasLowerDimScaling_of_closure (h : HasLowerDimScaling c s (_root_.closure A)) :
    ∃ c' : ℝ≥0, HasLowerDimScaling c' s A := by
  have hA : A.Nonempty := by
    rcases h.1 with ⟨x, hx⟩
    obtain ⟨a, haA, -⟩ := Metric.mem_closure_iff.mp hx 1 zero_lt_one
    exact ⟨a, haA⟩
  have hstep : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄,
      0 < ε → ε < 1 / 4 → 0 < ρ → ρ < 1 →
      ↑((c * (4 : ℝ≥0)⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ)) ≤
        (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) := by
    intro x hx ε ρ hε0 hε4 hρ0 hρ1
    have hρ2_pos : 0 < ρ / 2 := half_pos hρ0
    have hρ2_lt1 : ρ / 2 < 1 := (NNReal.half_le_self ρ).trans_lt hρ1
    have h4ε_pos : 0 < 4 * ε := mul_pos (by norm_num) hε0
    have h4ε_lt1 : 4 * ε < 1 := by
      rw [← NNReal.coe_lt_coe] at hε4 ⊢
      push_cast at hε4 ⊢
      linarith
    have hcov :
        externalCoveringNumber ((4 * ε) * (ρ / 2)) (_root_.closure A ∩ ball x (ρ / 2 : ℝ≥0)) ≤
          externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) := by
      refine le_iInf₂ fun C hC ↦ ?_
      have hC_cl : IsCover ((4 * ε) * (ρ / 2)) (_root_.closure A ∩ ball x (ρ / 2 : ℝ≥0)) C := by
        rw [isCover_iff_subset_iUnion_closedBall] at hC ⊢
        rintro z ⟨hz_cl, hz_ball⟩
        have hδ_pos : 0 < min (((ε * ρ : ℝ≥0) : ℝ)) ((ρ : ℝ) / 2) :=
          lt_min (NNReal.coe_pos.mpr (mul_pos hε0 hρ0)) (half_pos (NNReal.coe_pos.mpr hρ0))
        obtain ⟨a, haA, hza⟩ := Metric.mem_closure_iff.mp hz_cl _ hδ_pos
        have ha_ball : a ∈ ball x (ρ : ℝ) := by
          rw [mem_ball] at hz_ball ⊢
          rw [NNReal.coe_div, NNReal.coe_ofNat] at hz_ball
          have hza_le : dist z a < (ρ : ℝ) / 2 := lt_of_lt_of_le hza (min_le_right _ _)
          have htri := dist_triangle a z x
          rw [dist_comm a z] at htri
          linarith
        rcases mem_iUnion₂.mp (hC ⟨haA, ha_ball⟩) with ⟨y, hyC, hay⟩
        refine mem_iUnion₂.mpr ⟨y, hyC, ?_⟩
        rw [mem_closedBall] at hay ⊢
        have hza_le : dist z a < ((ε * ρ : ℝ≥0) : ℝ) := lt_of_lt_of_le hza (min_le_left _ _)
        have htri := dist_triangle z a y
        have hrad_eq : (((4 * ε) * (ρ / 2) : ℝ≥0) : ℝ) = 2 * ((ε * ρ : ℝ≥0) : ℝ) := by
          push_cast; ring
        rw [hrad_eq]
        linarith
      exact hC_cl.externalCoveringNumber_le_encard
    have hscale : c * (4 * ε)⁻¹ ^ (s : ℝ) = (c * (4 : ℝ≥0)⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
      rw [mul_inv, NNReal.mul_rpow, mul_assoc]
    exact (congrArg ENNReal.ofNNReal hscale.symm).trans_le
      ((h.2.2 (subset_closure hx) h4ε_pos h4ε_lt1 hρ2_pos hρ2_lt1).trans (ENat.toENNReal_mono hcov))
  exact ⟨_, hasLowerDimScaling_of_small_eps hA (mul_pos h.2.1 (by positivity))
    (by norm_num : (0 : ℝ≥0) < 1 / 4)
    (by rw [← NNReal.coe_le_coe]; norm_num : (1 / 4 : ℝ≥0) ≤ 1) hstep⟩

/-- Closure invariance of lower dimension:
$\dim_{\mathrm{L}}(\overline{A}) = \dim_{\mathrm{L}}(A)$. -/
@[simp]
theorem lowerDim_closure (A : Set X) : lowerDim (closure A) = lowerDim A := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s ⟨c, hcl⟩ ↦ ?_
    obtain ⟨c', hc'⟩ := hasLowerDimScaling_of_closure hcl
    exact le_lowerDim_of_hasLowerDimScaling hc'
  · exact iSup₂_le fun _ ⟨_, hc⟩ ↦ le_lowerDim_of_hasLowerDimScaling hc.closure

end FiniteAndClosure

/-! ### Bi-Lipschitz Invariance -/

section BiLipschitzInvariance

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Zero-pseudodiameter collapse: if $\mathrm{dist}(x, x') = 0$ for all $x, x' \in S$, then
$\dim_{\mathrm{L}}(S) = 0$. -/
private lemma lowerDim_eq_zero_of_forall_dist_eq_zero {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} (h0 : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0) :
    lowerDim S = 0 := by
  refine le_antisymm ?_ zero_le
  refine iSup₂_le fun s ⟨c, ⟨x₀, hx₀⟩, hc, h⟩ ↦ ?_
  by_contra! hs_pos
  have hs : 0 < s := by exact_mod_cast hs_pos
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (NNReal.coe_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (1 / (c : ℝ)))
  let n : ℕ := max N 2
  have hn_ge_N : N ≤ n := le_max_left N 2
  have hn_ge_2 : 2 ≤ n := le_max_right N 2
  have hn_pos : 0 < n := by omega
  let ε : ℝ≥0 := (n : ℝ≥0)⁻¹
  have hε0 : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hε1 : ε < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  have hbound := h hx₀ hε0 hε1 (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hed : ediam (S ∩ ball x₀ ((1 / 2 : ℝ≥0) : ℝ)) ≤ (ε * (1 / 2) : ℝ≥0) := by
    refine ediam_le fun a ha b hb ↦ ?_
    rw [edist_dist, h0 a ha.1 b hb.1, ENNReal.ofReal_zero]
    exact bot_le
  have hcov1 : (externalCoveringNumber (ε * (1 / 2)) (S ∩ ball x₀ ((1 / 2 : ℝ≥0) : ℝ)) : ℝ≥0∞) ≤
      1 := by
    simpa using ENat.toENNReal_mono (externalCoveringNumber_le_one_of_ediam_le hed)
  have hcomb := hbound.trans hcov1
  rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  have hε_inv : (ε⁻¹ : ℝ≥0) = (n : ℝ≥0) := inv_inv (n : ℝ≥0)
  rw [hε_inv] at hcomb
  push_cast at hcomb
  have hgt : (1 : ℝ) < (c : ℝ) * (n : ℝ) ^ (s : ℝ) :=
    (div_lt_iff₀' (NNReal.coe_pos.mpr hc)).mp (hN n hn_ge_N)
  linarith

/-- Forward lower-dimension bound under a $(L_1, L_2)$-bi-Lipschitz map with $1 \le L_1, L_2$. -/
private lemma lowerDim_le_image_of_biLipschitzOnWith_one_le {L₁ L₂ : ℝ≥0} {f : X → Y}
    {A : Set X} (hf : BiLipschitzOnWith L₁ L₂ f A) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) :
    lowerDim A ≤ lowerDim (f '' A) := by
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans_le hL₁
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans_le hL₂
  let M : ℝ≥0 := 2 * L₁ * L₂
  have hM_ge2 : 2 ≤ M := by
    dsimp [M]
    calc
      (2 : ℝ≥0) = 2 * 1 * 1 := by ring
      _ ≤ 2 * L₁ * L₂ := mul_le_mul' (mul_le_mul_of_nonneg_left hL₁ zero_le) hL₂
  have hM_pos : 0 < M := zero_lt_two.trans_le hM_ge2
  refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ ?_
  have hsmall : ∀ ⦃y : Y⦄, y ∈ f '' A → ∀ ⦃ε ρ : ℝ≥0⦄,
      0 < ε → ε < M⁻¹ → 0 < ρ → ρ < 1 →
      ↑((c * M⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ)) ≤
        (externalCoveringNumber (ε * ρ) (f '' A ∩ ball y ρ) : ℝ≥0∞) := by
    rintro _ ⟨x, hxA, rfl⟩ ε ρ hε0 hεM hρ0 hρ1
    let ρ' : ℝ≥0 := ρ / L₂
    have hρ'_pos : 0 < ρ' := div_pos hρ0 hL₂_pos
    have hρ'_lt1 : ρ' < 1 := (div_le_self zero_le hL₂).trans_lt hρ1
    let ε' : ℝ≥0 := M * ε
    have hε'_pos : 0 < ε' := mul_pos hM_pos hε0
    have hε'_lt1 : ε' < 1 := by
      dsimp [ε']
      exact (mul_lt_mul_of_pos_left hεM hM_pos).trans_eq (mul_inv_cancel₀ hM_pos.ne')
    have himg_sub : f '' (A ∩ ball x ρ') ⊆ f '' A ∩ ball (f x) ρ := by
      rintro _ ⟨a, ⟨haA, ha_ball⟩, rfl⟩
      refine ⟨mem_image_of_mem f haA, ?_⟩
      rw [mem_ball] at ha_ball ⊢
      have hdist := hf.lipschitzOnWith.dist_le_mul a haA x hxA
      have hmul : (L₂ : ℝ) * dist a x < (L₂ : ℝ) * (ρ' : ℝ) :=
        mul_lt_mul_of_pos_left ha_ball (NNReal.coe_pos.mpr hL₂_pos)
      have hL₂ρ' : (L₂ : ℝ) * (ρ' : ℝ) = ρ :=
        mul_div_cancel₀ (ρ : ℝ) (NNReal.coe_pos.mpr hL₂_pos).ne'
      exact hdist.trans_lt (hmul.trans_eq hL₂ρ')
    have hrad_eq : ε' * ρ' = L₁ * (2 * (ε * ρ)) := by
      dsimp [ε', ρ', M]
      ext
      have hL₂_ne : (L₂ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL₂_pos).ne'
      push_cast
      field_simp [hL₂_ne]
    have hcov_chain :
        externalCoveringNumber (ε' * ρ') (A ∩ ball x ρ') ≤
          externalCoveringNumber (ε * ρ) (f '' A ∩ ball (f x) ρ) := calc
      externalCoveringNumber (ε' * ρ') (A ∩ ball x ρ')
        ≤ coveringNumber (ε' * ρ') (A ∩ ball x ρ') := externalCoveringNumber_le_coveringNumber _ _
      _ = coveringNumber (L₁ * (2 * (ε * ρ))) (A ∩ ball x ρ') := by rw [hrad_eq]
      _ ≤ coveringNumber (2 * (ε * ρ)) (f '' (A ∩ ball x ρ')) :=
          coveringNumber_le_image_of_antilipschitzOnWith
            (hf.antilipschitzOnWith.mono inter_subset_left)
      _ ≤ externalCoveringNumber (ε * ρ) (f '' (A ∩ ball x ρ')) :=
          coveringNumber_two_mul_le_externalCoveringNumber (ε * ρ) _
      _ ≤ externalCoveringNumber (ε * ρ) (f '' A ∩ ball (f x) ρ) :=
          externalCoveringNumber_mono_set himg_sub
    have hscale : c * ε'⁻¹ ^ (s : ℝ) = (c * M⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
      dsimp [ε']
      rw [mul_inv, NNReal.mul_rpow, mul_assoc]
    exact (congrArg ENNReal.ofNNReal hscale.symm).trans_le
      ((h hxA hε'_pos hε'_lt1 hρ'_pos hρ'_lt1).trans (ENat.toENNReal_mono hcov_chain))
  have hM_inv_le1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_two.trans hM_ge2)
  exact le_lowerDim_of_hasLowerDimScaling
    (hasLowerDimScaling_of_small_eps (hA.image f) (by positivity) (inv_pos.mpr hM_pos) hM_inv_le1
      hsmall)

/-- Pullback lower-dimension bound under a $(L_1, L_2)$-bi-Lipschitz map with $1 \le L_1, L_2$. -/
private lemma image_lowerDim_le_of_biLipschitzOnWith_one_le {L₁ L₂ : ℝ≥0} {f : X → Y}
    {A : Set X} (hf : BiLipschitzOnWith L₁ L₂ f A) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) :
    lowerDim (f '' A) ≤ lowerDim A := by
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans_le hL₁
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans_le hL₂
  let M : ℝ≥0 := 2 * L₁ * L₂
  have hM_ge2 : 2 ≤ M := by
    dsimp [M]
    calc
      (2 : ℝ≥0) = 2 * 1 * 1 := by ring
      _ ≤ 2 * L₁ * L₂ := mul_le_mul' (mul_le_mul_of_nonneg_left hL₁ zero_le) hL₂
  have hM_pos : 0 < M := zero_lt_two.trans_le hM_ge2
  refine iSup₂_le fun s ⟨c, hfA, hc, h⟩ ↦ ?_
  have hA : A.Nonempty := hfA.of_image
  have hsmall : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃ε ρ : ℝ≥0⦄,
      0 < ε → ε < M⁻¹ → 0 < ρ → ρ < 1 →
      ↑((c * M⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ)) ≤
        (externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) := by
    intro x hxA ε ρ hε0 hεM hρ0 hρ1
    let ρ' : ℝ≥0 := ρ / L₁
    have hρ'_pos : 0 < ρ' := div_pos hρ0 hL₁_pos
    have hρ'_lt1 : ρ' < 1 := (div_le_self zero_le hL₁).trans_lt hρ1
    let ε' : ℝ≥0 := M * ε
    have hε'_pos : 0 < ε' := mul_pos hM_pos hε0
    have hε'_lt1 : ε' < 1 := by
      dsimp [ε']
      exact (mul_lt_mul_of_pos_left hεM hM_pos).trans_eq (mul_inv_cancel₀ hM_pos.ne')
    have hpre_sub : f '' A ∩ ball (f x) ρ' ⊆ f '' (A ∩ ball x ρ) := by
      rintro _ ⟨⟨a, haA, rfl⟩, hfa_ball⟩
      refine ⟨a, ⟨haA, ?_⟩, rfl⟩
      rw [mem_ball] at hfa_ball ⊢
      have hdist := hf.antilipschitzOnWith.le_mul_dist haA hxA
      have hmul : (L₁ : ℝ) * dist (f a) (f x) < (L₁ : ℝ) * (ρ' : ℝ) :=
        mul_lt_mul_of_pos_left hfa_ball (NNReal.coe_pos.mpr hL₁_pos)
      have hL₁ρ' : (L₁ : ℝ) * (ρ' : ℝ) = ρ :=
        mul_div_cancel₀ (ρ : ℝ) (NNReal.coe_pos.mpr hL₁_pos).ne'
      exact hdist.trans_lt (hmul.trans_eq hL₁ρ')
    have hrad_eq : ε' * ρ' = L₂ * (2 * (ε * ρ)) := by
      dsimp [ε', ρ', M]
      ext
      have hL₁_ne : (L₁ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL₁_pos).ne'
      push_cast
      field_simp [hL₁_ne]
    have hcov_chain :
        externalCoveringNumber (ε' * ρ') (f '' A ∩ ball (f x) ρ') ≤
          externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) := calc
      externalCoveringNumber (ε' * ρ') (f '' A ∩ ball (f x) ρ')
        ≤ externalCoveringNumber (ε' * ρ') (f '' (A ∩ ball x ρ)) :=
          externalCoveringNumber_mono_set hpre_sub
      _ ≤ coveringNumber (ε' * ρ') (f '' (A ∩ ball x ρ)) :=
          externalCoveringNumber_le_coveringNumber _ _
      _ = coveringNumber (L₂ * (2 * (ε * ρ))) (f '' (A ∩ ball x ρ)) := by rw [hrad_eq]
      _ ≤ coveringNumber (2 * (ε * ρ)) (A ∩ ball x ρ) :=
          coveringNumber_image_le_of_lipschitzOnWith (hf.lipschitzOnWith.mono inter_subset_left)
      _ ≤ externalCoveringNumber (ε * ρ) (A ∩ ball x ρ) :=
          coveringNumber_two_mul_le_externalCoveringNumber (ε * ρ) _
    have hscale : c * ε'⁻¹ ^ (s : ℝ) = (c * M⁻¹ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
      dsimp [ε']
      rw [mul_inv, NNReal.mul_rpow, mul_assoc]
    exact (congrArg ENNReal.ofNNReal hscale.symm).trans_le
      ((h (mem_image_of_mem f hxA) hε'_pos hε'_lt1 hρ'_pos hρ'_lt1).trans
        (ENat.toENNReal_mono hcov_chain))
  have hM_inv_le1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_two.trans hM_ge2)
  exact le_lowerDim_of_hasLowerDimScaling
    (hasLowerDimScaling_of_small_eps hA (by positivity) (inv_pos.mpr hM_pos) hM_inv_le1 hsmall)

/-- Bi-Lipschitz invariance of lower dimension on subsets: for any $K_1, K_2 \in \mathbb{R}_{\ge 0}$
and any map $f : X \to Y$ that is $(K_1, K_2)$-bi-Lipschitz on $A$,
$\dim_{\mathrm{L}}(f(A)) = \dim_{\mathrm{L}}(A)$. -/
theorem _root_.BiLipschitzOnWith.lowerDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) :
    lowerDim (f '' A) = lowerDim A := by
  by_cases hK0 : K₁ = 0 ∨ K₂ = 0
  · obtain ⟨hfA0, hA0⟩ := forall_dist_eq_zero_of_biLipschitzOnWith_zero hf hK0
    rw [lowerDim_eq_zero_of_forall_dist_eq_zero hfA0,
      lowerDim_eq_zero_of_forall_dist_eq_zero hA0]
  · have hfL : BiLipschitzOnWith (max K₁ 1) (max K₂ 1) f A :=
      hf.mono_consts (le_max_left K₁ 1) (le_max_left K₂ 1)
    exact le_antisymm
      (image_lowerDim_le_of_biLipschitzOnWith_one_le hfL (le_max_right K₁ 1) (le_max_right K₂ 1))
      (lowerDim_le_image_of_biLipschitzOnWith_one_le hfL (le_max_right K₁ 1) (le_max_right K₂ 1))

/-- For a globally $(K_1, K_2)$-bi-Lipschitz map $f : X \to Y$,
$\dim_{\mathrm{L}}(\mathrm{range}(f)) = \dim_{\mathrm{L}}(X)$. -/
theorem _root_.BiLipschitzWith.lowerDim_range {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hf : BiLipschitzWith K₁ K₂ f) :
    lowerDim (range f) = lowerDim (univ : Set X) := by
  rw [← image_univ]
  exact hf.biLipschitzOnWith.lowerDim_image

end BiLipschitzInvariance

/-! ### Comparison with Assouad Dimension and Separated Packing Extraction -/

section AssouadAndPacking

variable {X : Type*} [PseudoMetricSpace X]

/-- Lower dimension is always bounded above by Assouad dimension:
$\dim_{\mathrm{L}}(A) \le \dim_{\mathrm{A}}(A)$. -/
theorem lowerDim_le_assouadDim (A : Set X) : lowerDim A ≤ assouadDim A := by
  refine iSup₂_le fun s ⟨c, ⟨x₀, hx₀⟩, hc, hlow⟩ ↦ le_iInf₂ fun t ⟨C, hup⟩ ↦ ?_
  by_contra! hts
  have hts_real : (t : ℝ) < (s : ℝ) := by exact_mod_cast hts
  have hdiff_pos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr hts_real
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((s : ℝ) - (t : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop ((C : ℝ) / (c : ℝ)))
  let n : ℕ := max N 2
  have hn_ge_N : N ≤ n := le_max_left N 2
  have hn_ge_2 : 2 ≤ n := le_max_right N 2
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := by positivity
  let ε : ℝ≥0 := (n : ℝ≥0)⁻¹
  have hε0 : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hε1 : ε < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  let ρ : ℝ≥0 := 1 / 2
  have hρ0 : 0 < ρ := by norm_num
  have hρ1 : ρ < 1 := by norm_num
  have hlow_b := hlow hx₀ hε0 hε1 hρ0 hρ1
  have hsub : A ∩ ball x₀ (ρ : ℝ) ⊆ A ∩ closedBall x₀ (ρ : ℝ) :=
    inter_subset_inter_right A ball_subset_closedBall
  have hερ_le : ε * ρ ≤ ρ := mul_le_of_le_one_left zero_le hε1.le
  have hup_b := hup hx₀ (mul_pos hε0 hρ0) hερ_le
  have hcomb : (↑(c * ε⁻¹ ^ (s : ℝ)) : ℝ≥0∞) ≤ ↑(C * (ρ / (ε * ρ)) ^ (t : ℝ)) :=
    hlow_b.trans ((ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub)).trans hup_b)
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  have hratio : ρ / (ε * ρ) = (n : ℝ≥0) := by
    ext
    dsimp [ε, ρ]
    push_cast
    have hn_ne : (n : ℝ) ≠ 0 := hn_real_pos.ne'
    field_simp [hn_ne]
  have hε_inv : (ε⁻¹ : ℝ≥0) = (n : ℝ≥0) := inv_inv (n : ℝ≥0)
  rw [hε_inv, hratio] at hcomb
  push_cast at hcomb
  have hgt : (C : ℝ) / (c : ℝ) < (n : ℝ) ^ ((s : ℝ) - (t : ℝ)) := hN n hn_ge_N
  have hgt_mul : (C : ℝ) < (c : ℝ) * (n : ℝ) ^ ((s : ℝ) - (t : ℝ)) :=
    (div_lt_iff₀' (NNReal.coe_pos.mpr hc)).mp hgt
  have hmul := mul_lt_mul_of_pos_right hgt_mul (Real.rpow_pos_of_pos hn_real_pos (t : ℝ))
  rw [mul_assoc, ← Real.rpow_add hn_real_pos, sub_add_cancel] at hmul
  linarith

/-- Separated packing extraction from lower scaling: if $A$ satisfies $(c, s)$-lower scaling, then
for every $x \in A$ and all scales $\varepsilon, \rho \in (0, 1)$, there exists a finite
$(\varepsilon \rho)$-separated subset $P \subseteq A \cap B(x, \rho)$ whose cardinality satisfies
$c \cdot \varepsilon^{-s} \le |P|$. -/
theorem HasLowerDimScaling.exists_separated_subset {c s : ℝ≥0} {A : Set X}
    (h : HasLowerDimScaling c s A) {x : X} (hx : x ∈ A) {ε ρ : ℝ≥0}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ P : Finset X, (P : Set X) ⊆ A ∩ ball x ρ ∧ IsSeparated (ε * ρ) (P : Set X) ∧
      ↑(c * ε⁻¹ ^ (s : ℝ)) ≤ (P.card : ℝ≥0∞) := by
  have hbound : ↑(c * ε⁻¹ ^ (s : ℝ)) ≤ (packingNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) :=
    (h.2.2 hx hε0 hε1 hρ0 hρ1).trans
      (ENat.toENNReal_mono <|
        (externalCoveringNumber_le_coveringNumber _ _).trans (coveringNumber_le_packingNumber _ _))
  by_cases htop : packingNumber (ε * ρ) (A ∩ ball x ρ) = ⊤
  · let m : ℕ := ⌈((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊
    have hlt : (m : ℕ∞) < packingNumber (ε * ρ) (A ∩ ball x ρ) := by
      rw [htop]
      exact ENat.natCast_lt_top m
    simp only [packingNumber, lt_iSup_iff] at hlt
    rcases hlt with ⟨C, hC_sub, hC_sep, hm_lt⟩
    have hm_le : (m : ℕ∞) ≤ C.encard := hm_lt.le
    obtain ⟨P, hPC, hP_card⟩ : ∃ P : Finset X, (P : Set X) ⊆ C ∧ P.card = m := by
      by_cases hfin : C.Finite
      · rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at hm_le
        obtain ⟨P, hPC, hPcard⟩ := Finset.exists_subset_card_eq hm_le
        exact ⟨P, fun z hz ↦ hfin.mem_toFinset.mp (hPC hz), hPcard⟩
      · exact Set.Infinite.exists_subset_card_eq hfin m
    refine ⟨P, hPC.trans hC_sub, hC_sep.mono hPC, ?_⟩
    rw [hP_card, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      NNReal.coe_natCast]
    exact Nat.le_ceil _
  · obtain ⟨C, hC_sub, hC_fin, hC_sep, hC_card⟩ := exists_set_encard_eq_packingNumber htop
    refine ⟨hC_fin.toFinset, by simpa using hC_sub, by simpa using hC_sep, ?_⟩
    have hcard_eq : (hC_fin.toFinset.card : ℝ≥0∞) =
        (packingNumber (ε * ρ) (A ∩ ball x ρ) : ℝ≥0∞) := by
      rw [← hC_card, hC_fin.encard_eq_coe_toFinset_card]
      simp
    exact hcard_eq ▸ hbound

end AssouadAndPacking

/-! ### Bridge to Ahlfors--David Regularity -/

section AhlforsRegularBridge

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}

/-- Any nonempty set carrying a measure Ahlfors $(s, c_1, c_2)$-regular on $E$ up to scale $R_0 > 0$
satisfies $\mathrm{ofReal}(s) \le \dim_{\mathrm{L}}(E)$. -/
theorem _root_.MeasureTheory.IsAhlforsRegularUpTo.le_lowerDim
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hE : E.Nonempty) :
    ENNReal.ofReal s ≤ lowerDim E := by
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp h.R₀_pos
  have hr₀_real : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀_lt.1
  let ρ₀ : ℝ≥0 := Real.toNNReal (r₀ / 2)
  have hρ₀_coe : (ρ₀ : ℝ) = r₀ / 2 := Real.coe_toNNReal _ (by positivity)
  have hρ₀_pos : 0 < ρ₀ := NNReal.coe_pos.mp (hρ₀_coe ▸ half_pos hr₀_real)
  rw [lowerDim_eq_iSup_scaleCutoff hρ₀_pos E]
  let s₀ : ℝ≥0 := Real.toNNReal s
  have hs₀_coe : (s₀ : ℝ) = s := Real.coe_toNNReal s h.nonneg_dim
  have hs₀_enn : ENNReal.ofReal s = (s₀ : ℝ≥0∞) := rfl
  rw [hs₀_enn]
  let c : ℝ≥0 := Real.toNNReal (c₁ / (4 ^ s * c₂))
  have hc_real_pos : 0 < c₁ / (4 ^ s * c₂) :=
    div_pos h.c₁_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) s) h.c₂_pos)
  have hc_coe : (c : ℝ) = c₁ / (4 ^ s * c₂) := Real.coe_toNNReal _ hc_real_pos.le
  have hc_pos : 0 < c := NNReal.coe_pos.mp (hc_coe ▸ hc_real_pos)
  refine le_iSup₂_of_le s₀ ⟨c, hE, hc_pos, fun x hx ε ρ hε0 hε1 hρ0 hρρ₀ ↦ ?_⟩ le_rfl
  by_cases htop : externalCoveringNumber (ε * ρ) (E ∩ ball x ρ) = ⊤
  · rw [htop, ENat.toENNReal_top]
    exact le_top
  · have hρ2_real : (0 : ℝ) < (ρ : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hρ0)
    have hρ2_ltR₀ : ENNReal.ofReal ((ρ : ℝ) / 2) < R₀ :=
      (ENNReal.ofReal_le_ofReal (by
        have hρ_lt : (ρ : ℝ) < r₀ / 2 := hρ₀_coe ▸ (NNReal.coe_lt_coe.mpr hρρ₀)
        linarith)).trans_lt hr₀_lt.2
    have hlow_mass : ENNReal.ofReal (c₁ * ((ρ : ℝ) / 2) ^ s) ≤ μ (E ∩ ball x ρ) :=
      (h.le_measure_inter_closedBall hx hρ2_real hρ2_ltR₀).trans
        (measure_mono (inter_subset_inter_right E (closedBall_subset_ball (by linarith))))
    have hcov_ne : coveringNumber (2 * (ε * ρ)) (E ∩ ball x ρ) ≠ ⊤ := by
      have hle := coveringNumber_two_mul_le_externalCoveringNumber (ε * ρ) (E ∩ ball x ρ)
      exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr htop)).ne
    obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_card⟩ := exists_set_encard_eq_coveringNumber hcov_ne
    have h2ερ_pos : (0 : ℝ) < ((2 * (ε * ρ) : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (mul_pos zero_lt_two (mul_pos hε0 hρ0))
    have h2ερ_ltR₀ : ENNReal.ofReal (((2 * (ε * ρ) : ℝ≥0) : ℝ)) < R₀ := by
      have hρ_lt : (ρ : ℝ) < r₀ / 2 := hρ₀_coe ▸ (NNReal.coe_lt_coe.mpr hρρ₀)
      have hε_lt : (ε : ℝ) < 1 := hε1
      have hle : ((2 * (ε * ρ) : ℝ≥0) : ℝ) ≤ r₀ := by
        push_cast
        nlinarith [NNReal.coe_nonneg ρ, NNReal.coe_nonneg ε]
      exact (ENNReal.ofReal_le_ofReal hle).trans_lt hr₀_lt.2
    have hcov_union : E ∩ ball x ρ ⊆
        ⋃ y ∈ hC_fin.toFinset, E ∩ closedBall y (((2 * (ε * ρ) : ℝ≥0) : ℝ)) := by
      rw [isCover_iff_subset_iUnion_closedBall] at hC_cov
      intro z hz
      rcases mem_iUnion₂.mp (hC_cov hz) with ⟨y, hyC, hzy⟩
      exact mem_iUnion₂.mpr ⟨y, hC_fin.mem_toFinset.mpr hyC, hz.1, hzy⟩
    have hmass_upper :
        μ (E ∩ ball x ρ) ≤
          (hC_fin.toFinset.card : ℝ≥0∞) *
            ENNReal.ofReal (c₂ * (((2 * (ε * ρ) : ℝ≥0) : ℝ)) ^ s) := calc
      μ (E ∩ ball x ρ)
        ≤ μ (⋃ y ∈ hC_fin.toFinset, E ∩ closedBall y (((2 * (ε * ρ) : ℝ≥0) : ℝ))) :=
          measure_mono hcov_union
      _ ≤ ∑ y ∈ hC_fin.toFinset, μ (E ∩ closedBall y (((2 * (ε * ρ) : ℝ≥0) : ℝ))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _y ∈ hC_fin.toFinset, ENNReal.ofReal (c₂ * (((2 * (ε * ρ) : ℝ≥0) : ℝ)) ^ s) :=
          Finset.sum_le_sum fun y hy ↦
            h.measure_inter_closedBall_le (hC_sub (hC_fin.mem_toFinset.mp hy)).1
              h2ερ_pos h2ερ_ltR₀
      _ = (hC_fin.toFinset.card : ℝ≥0∞) *
            ENNReal.ofReal (c₂ * (((2 * (ε * ρ) : ℝ≥0) : ℝ)) ^ s) := by
          simp
    have hcard_le_ext : (hC_fin.toFinset.card : ℝ≥0∞) ≤
        (externalCoveringNumber (ε * ρ) (E ∩ ball x ρ) : ℝ≥0∞) := by
      have h1 : (hC_fin.toFinset.card : ℕ∞) = coveringNumber (2 * (ε * ρ)) (E ∩ ball x ρ) := by
        rw [← hC_card, hC_fin.encard_eq_coe_toFinset_card]
      have h2 := h1 ▸ coveringNumber_two_mul_le_externalCoveringNumber (ε * ρ) (E ∩ ball x ρ)
      simpa using ENat.toENNReal_mono h2
    have hchain := hlow_mass.trans hmass_upper
    have hden_pos : 0 < c₂ * (((2 * (ε * ρ) : ℝ≥0) : ℝ)) ^ s :=
      mul_pos h.c₂_pos (Real.rpow_pos_of_pos h2ερ_pos s)
    have hdiv_le : ENNReal.ofReal (c₁ * ((ρ : ℝ) / 2) ^ s /
        (c₂ * (((2 * (ε * ρ) : ℝ≥0) : ℝ)) ^ s)) ≤ (hC_fin.toFinset.card : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hden_pos]
      exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hden_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr hchain
    have halg : c₁ * ((ρ : ℝ) / 2) ^ s / (c₂ * (((2 * (ε * ρ) : ℝ≥0) : ℝ)) ^ s) =
        ((c * ε⁻¹ ^ (s₀ : ℝ) : ℝ≥0) : ℝ) := by
      have hrhs : ((c * ε⁻¹ ^ (s₀ : ℝ) : ℝ≥0) : ℝ) =
          (c₁ / (4 ^ s * c₂)) * ((ε : ℝ)⁻¹ ^ s) := by
        rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, hc_coe, hs₀_coe]
      rw [hrhs]
      have hρ_r : (0 : ℝ) < ρ := hρ0
      have hε_r : (0 : ℝ) < ε := hε0
      have h4 : (2 : ℝ) ^ s * (2 : ℝ) ^ s = (4 : ℝ) ^ s := by
        rw [← Real.mul_rpow zero_le_two zero_le_two]
        norm_num
      have h2ερ_eq : (((2 * (ε * ρ) : ℝ≥0) : ℝ)) ^ s =
          (2 : ℝ) ^ s * (ε : ℝ) ^ s * (ρ : ℝ) ^ s := by
        have hcoe : (((2 * (ε * ρ) : ℝ≥0) : ℝ)) = 2 * ((ε : ℝ) * (ρ : ℝ)) := by
          simp
        rw [hcoe, Real.mul_rpow zero_le_two (mul_nonneg hε_r.le hρ_r.le),
          Real.mul_rpow hε_r.le hρ_r.le, mul_assoc]
      rw [Real.div_rpow hρ_r.le zero_le_two, h2ερ_eq, Real.inv_rpow hε_r.le]
      have h2s_ne : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two s).ne'
      have h4s_ne : (4 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) s).ne'
      have hρs_ne : (ρ : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hρ_r s).ne'
      have hεs_ne : (ε : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hε_r s).ne'
      have hc₂_ne : c₂ ≠ 0 := h.c₂_pos.ne'
      field_simp [h2s_ne, h4s_ne, hρs_ne, hεs_ne, hc₂_ne]
      rw [sq, h4]
    rw [halg, ENNReal.ofReal_coe_nnreal] at hdiv_le
    exact hdiv_le.trans hcard_le_ext

/-- Any nonempty set carrying a uniformly locally Ahlfors $s$-regular measure satisfies
$\mathrm{ofReal}(s) \le \dim_{\mathrm{L}}(E)$. -/
theorem _root_.MeasureTheory.IsUnifLocAhlforsRegularOn.le_lowerDim
    (h : IsUnifLocAhlforsRegularOn μ s E) (hE : E.Nonempty) :
    ENNReal.ofReal s ≤ lowerDim E := by
  rcases h with ⟨_, _, _, hμ⟩
  exact hμ.le_lowerDim hE

/-- Exact lower dimension $\dim_{\mathrm{L}}(E) = \mathrm{ofReal}(s)$ for nonempty bounded
finite-mass Ahlfors $(s, c_1, c_2)$-regular sets in a Borel pseudometric space. -/
theorem _root_.MeasureTheory.IsAhlforsRegularUpTo.lowerDim_eq [BorelSpace X]
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hE : E.Nonempty) (hbdd : Bornology.IsBounded E)
    (hfin : μ E ≠ ⊤) : lowerDim E = ENNReal.ofReal s :=
  le_antisymm ((lowerDim_le_assouadDim E).trans (h.assouadDim_le hbdd hfin)) (h.le_lowerDim hE)

/-- Exact lower dimension $\dim_{\mathrm{L}}(E) = \mathrm{ofReal}(s)$ for nonempty totally bounded
Ahlfors--David $s$-regular sets in a Borel pseudometric space. -/
theorem _root_.MeasureTheory.IsAhlforsDavidRegularSet.lowerDim_eq [BorelSpace X]
    (h : IsAhlforsDavidRegularSet s E) (hE : E.Nonempty) (htb : TotallyBounded E) :
    lowerDim E = ENNReal.ofReal s := by
  rcases h with ⟨μ, c₁, c₂, R₀, hμ⟩
  exact hμ.lowerDim_eq hE htb.isBounded (hμ.measure_lt_top_of_totallyBounded htb).ne

end AhlforsRegularBridge

/-! ### Exact Euclidean Evaluations and Witnesses -/

section ExactEvaluations

/-- Positive lower-scaling witness on $[0, 1] \subseteq \mathbb{R}$: $[0, 1]$ satisfies
$(1 / 4, 1)$-lower scaling. -/
theorem hasLowerDimScaling_Icc_zero_one :
    HasLowerDimScaling (1 / 4) 1 (Icc (0 : ℝ) 1) := by
  refine ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, by norm_num, fun x hx ε ρ hε0 hε1 hρ0 hρ1 ↦ ?_⟩
  have hρ_r : (0 : ℝ) < ρ := hρ0
  have hρ1_r : (ρ : ℝ) < 1 := hρ1
  have hsub_Icc : ∃ a : ℝ, Icc a (a + (ρ : ℝ) / 2) ⊆ Icc (0 : ℝ) 1 ∩ ball x ρ := by
    rcases le_total x (1 / 2 : ℝ) with hx_lo | hx_hi
    · refine ⟨x, fun y hy ↦ ⟨⟨hx.1.trans hy.1, by linarith [hy.2]⟩, ?_⟩⟩
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
    · refine ⟨x - (ρ : ℝ) / 2, fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩, ?_⟩⟩
      rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hy.2])]
      linarith [hy.1]
  obtain ⟨a, ha_sub⟩ := hsub_Icc
  by_cases htop : externalCoveringNumber (ε * ρ) (Icc (0 : ℝ) 1 ∩ ball x ρ) = ⊤
  · rw [htop, ENat.toENNReal_top]
    exact le_top
  · let m : ℕ := (externalCoveringNumber (ε * ρ) (Icc (0 : ℝ) 1 ∩ ball x ρ)).toNat
    have hm_eq : (m : ℕ∞) = externalCoveringNumber (ε * ρ) (Icc (0 : ℝ) 1 ∩ ball x ρ) :=
      ENat.natCast_toNat htop
    have hlt : externalCoveringNumber (ε * ρ) (Icc (0 : ℝ) 1 ∩ ball x ρ) < ((m + 1 : ℕ) : ℕ∞) := by
      rw [← hm_eq]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self m)
    simp only [externalCoveringNumber, iInf_lt_iff] at hlt
    rcases hlt with ⟨C, hC_cov, hC_lt⟩
    have hC_fin : C.Finite := by
      rw [← encard_lt_top_iff]
      exact hC_lt.trans (ENat.natCast_lt_top _)
    have hC_card_le : hC_fin.toFinset.card ≤ m := by
      have hle : (hC_fin.toFinset.card : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by
        simpa only [hC_fin.encard_eq_coe_toFinset_card] using hC_lt
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hle)
    have hcov_union : Icc a (a + (ρ : ℝ) / 2) ⊆
        ⋃ y ∈ hC_fin.toFinset, closedBall y ((ε * ρ : ℝ≥0) : ℝ) := by
      rw [isCover_iff_subset_iUnion_closedBall] at hC_cov
      intro z hz
      rcases mem_iUnion₂.mp (hC_cov (ha_sub hz)) with ⟨y, hyC, hzy⟩
      exact mem_iUnion₂.mpr ⟨y, hC_fin.mem_toFinset.mpr hyC, hzy⟩
    have hvol_low : ENNReal.ofReal ((ρ : ℝ) / 2) ≤ volume (Icc a (a + (ρ : ℝ) / 2)) := by
      rw [Real.volume_Icc, add_sub_cancel_left]
    have hvol_up :
        volume (Icc a (a + (ρ : ℝ) / 2)) ≤
          (hC_fin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * ((ε * ρ : ℝ≥0) : ℝ)) := calc
      volume (Icc a (a + (ρ : ℝ) / 2))
        ≤ volume (⋃ y ∈ hC_fin.toFinset, closedBall y ((ε * ρ : ℝ≥0) : ℝ)) :=
          measure_mono hcov_union
      _ ≤ ∑ y ∈ hC_fin.toFinset, volume (closedBall y ((ε * ρ : ℝ≥0) : ℝ)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _y ∈ hC_fin.toFinset, ENNReal.ofReal (2 * ((ε * ρ : ℝ≥0) : ℝ)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Real.volume_closedBall]
      _ = (hC_fin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * ((ε * ρ : ℝ≥0) : ℝ)) := by simp
    have hden_pos : 0 < 2 * ((ε * ρ : ℝ≥0) : ℝ) := by positivity
    have hdiv_le : ENNReal.ofReal (((ρ : ℝ) / 2) / (2 * ((ε * ρ : ℝ≥0) : ℝ))) ≤
        (hC_fin.toFinset.card : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hden_pos]
      exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hden_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (hvol_low.trans hvol_up)
    have halg : ((ρ : ℝ) / 2) / (2 * ((ε * ρ : ℝ≥0) : ℝ)) =
        (((1 / 4 : ℝ≥0) * ε⁻¹ ^ (1 : ℝ) : ℝ≥0) : ℝ) := by
      rw [NNReal.rpow_one]
      push_cast
      have hρ_ne : (ρ : ℝ) ≠ 0 := hρ_r.ne'
      have hε_ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hε0).ne'
      field_simp [hρ_ne, hε_ne]
      ring
    rw [halg, ENNReal.ofReal_coe_nnreal] at hdiv_le
    refine hdiv_le.trans ?_
    rw [← hm_eq]
    simpa using (Nat.cast_le (α := ℝ≥0∞)).mpr hC_card_le

/-- The lower dimension of $[0, 1] \subseteq \mathbb{R}$ is $1$. -/
theorem lowerDim_Icc_zero_one : lowerDim (Icc (0 : ℝ) 1) = 1 := by
  have hge : 1 ≤ lowerDim (Icc (0 : ℝ) 1) := by
    simpa only [ENNReal.coe_one] using
      le_lowerDim_of_hasLowerDimScaling hasLowerDimScaling_Icc_zero_one
  exact le_antisymm ((lowerDim_le_assouadDim _).trans_eq assouadDim_Icc_zero_one) hge

/-- Exact lower dimension $\dim_{\mathrm{L}}([0, 1]^d) = d$ of the Euclidean unit cube
$[0, 1]^d \subseteq \mathbb{R}^d$. -/
theorem lowerDim_euclideanUnitCube (d : ℕ) :
    lowerDim {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} = d := by
  let Q_d : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  have hne : Q_d.Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hge : (d : ℝ≥0∞) ≤ lowerDim Q_d := by
    simpa only [ENNReal.ofReal_natCast] using
      (isAhlforsRegularUpTo_volume_euclideanUnitCube d).le_lowerDim hne
  exact le_antisymm
    ((lowerDim_le_assouadDim Q_d).trans_eq (assouadDim_euclideanUnitCube d)) hge

/-- Exact lower dimension $\dim_{\mathrm{L}}(\mathbb{R}^d) = d$ of Euclidean space
$\mathbb{R}^d$. -/
theorem lowerDim_univ_euclideanSpace (d : ℕ) :
    lowerDim (univ : Set (EuclideanSpace ℝ (Fin d))) = d := by
  have hge : (d : ℝ≥0∞) ≤ lowerDim (univ : Set (EuclideanSpace ℝ (Fin d))) := by
    simpa only [ENNReal.ofReal_natCast] using
      (isAhlforsRegularUpTo_volume_euclideanSpace d).le_lowerDim univ_nonempty
  refine le_antisymm ?_ hge
  refine (lowerDim_le_assouadDim _).trans ?_
  have hAhl := isAhlforsRegularUpTo_volume_euclideanSpace d
  let C : ℝ≥0 := Real.toNNReal (4 ^ (d : ℝ))
  have hAss : IsAssouadHomogeneous (max C 1) d (univ : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x _ r R hr hrR
    have hb := (hAhl.externalCoveringNumber_inter_closedBall_le (mem_univ x)
      (NNReal.coe_pos.mpr (hr.trans_le hrR)) ENNReal.ofReal_lt_top (half_pos hr)
      (by exact_mod_cast (NNReal.half_le_self r).trans hrR)).2
    rw [(by ext; push_cast; ring : (2 : ℝ≥0) * (r / 2) = r)] at hb
    have hω_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := hAhl.c₁_pos
    have h4 : (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (d : ℝ) = (4 : ℝ) ^ (d : ℝ) := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]
      norm_num
    have heq : 2 ^ (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ((R : ℝ) / ((r / 2 : ℝ≥0) : ℝ)) ^ (d : ℝ) =
        (4 : ℝ) ^ (d : ℝ) * ((R : ℝ) / (r : ℝ)) ^ (d : ℝ) := by
      rw [mul_div_cancel_right₀ _ hω_pos.ne',
        (by rw [NNReal.coe_div, NNReal.coe_ofNat]; ring :
          (R : ℝ) / ((r / 2 : ℝ≥0) : ℝ) = 2 * ((R : ℝ) / (r : ℝ))),
        Real.mul_rpow zero_le_two (by positivity), ← mul_assoc, h4]
    have hC_le : (4 : ℝ) ^ (d : ℝ) ≤ ((max C 1 : ℝ≥0) : ℝ) :=
      (Real.coe_toNNReal _ (by positivity)).symm.trans_le (NNReal.coe_le_coe.mpr (le_max_left C 1))
    rw [heq] at hb
    refine hb.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    push_cast
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_le (by positivity))
  simpa only [ENNReal.coe_natCast] using assouadDim_le_of_isAssouadHomogeneous hAss

end ExactEvaluations

end Metric
