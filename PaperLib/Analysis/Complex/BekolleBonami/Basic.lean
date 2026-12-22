module

public import PaperLib.Analysis.Complex.BekolleBonami.Geometry
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Békollé–Bonami Weights, Hyperbolic Oscillation, and Logarithmic Minkowski Inequality

This module defines continuous and restricted/dyadic Békollé–Bonami weight classes
$B_{p,\Omega}$ and $B_{p,\mathcal{D}(\alpha),\Omega}$ ($1 \le p$), their associated maximal
operators and characteristics, bounded hyperbolic oscillation and almost-constancy on dyadic
$3/4$-top halves, non-vacuity and non-tautology witnesses, and the logarithmic Minkowski inequality
for probability measures.

## Main declarations

* `Complex.bekolleBonamiMaximal`, `Complex.bekolleBonamiChar`, `Complex.bekolleBonamiB1Char`,
  `Complex.IsBekolleBonamiBp`, `Complex.IsBekolleBonamiB1`, `Complex.IsBekolleBonami`:
  continuous/restricted Békollé–Bonami maximal operator, characteristics, and weight predicates.
* `Complex.dyadicBekolleBonamiMaximal`, `Complex.dyadicBekolleBonamiChar`,
  `Complex.dyadicBekolleBonamiB1Char`, `Complex.IsDyadicBekolleBonamiBp`,
  `Complex.IsDyadicBekolleBonamiB1`, `Complex.IsDyadicBekolleBonami`: dyadic Békollé–Bonami maximal
  operator, characteristics, dual weight identity, and weight predicates.
* `Complex.HasBddHypOscOnWith`, `Complex.HasBddHypOscOn`, `Complex.HasAEBddHypOscOnWith`,
  `Complex.HasAEBddHypOscOn`, `Complex.HasDyadicBddHypOscOnWith`, `Complex.HasDyadicBddHypOscOn`,
  `Complex.HasAEDyadicBddHypOscOnWith`, `Complex.HasAEDyadicBddHypOscOn`,
  `Complex.IsAlmostConstOnTopHalvesWith`, `Complex.IsAlmostConstOnTopHalves`,
  `Complex.IsPointwiseAlmostConstOnTopHalvesWith`: bounded hyperbolic oscillation and dyadic
  $3/4$-top-half almost-constancy predicates.
* `MeasureTheory.integral_exp_integral_log_le`: logarithmic Minkowski inequality for probability
  measures.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Continuous and dyadic Békollé–Bonami weights and maximal operators -/

/-- The restricted continuous Békollé–Bonami maximal operator $M_\Omega f(z)$. -/
noncomputable def bekolleBonamiMaximal (Ω : Set ℂ) (f : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (len : ℝ) (_ : 0 < len) (_ : len ≤ 1) (_ : z ∈ carlesonSquare a len),
    (diskArea (carlesonSquare a len))⁻¹ * ∫⁻ u in carlesonSquare a len ∩ Ω, f u ∂diskArea

lemma bekolleBonamiMaximal_def (Ω : Set ℂ) (f : ℂ → ℝ≥0∞) (z : ℂ) :
    bekolleBonamiMaximal Ω f z =
      ⨆ (a : ℝ) (len : ℝ) (_ : 0 < len) (_ : len ≤ 1) (_ : z ∈ carlesonSquare a len),
        (diskArea (carlesonSquare a len))⁻¹ *
          ∫⁻ u in carlesonSquare a len ∩ Ω, f u ∂diskArea := rfl

/-- The continuous/restricted Békollé–Bonami $B_{p,\Omega}$ characteristic $[w]_{B_{p,\Omega}}$
for $1 < p$. -/
noncomputable def bekolleBonamiChar (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (len : ℝ) (_ : 0 < len) (_ : len ≤ 1),
    ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ z in carlesonSquare a len ∩ Ω, w z ∂diskArea) *
      ((diskArea (carlesonSquare a len))⁻¹ *
        ∫⁻ ζ in carlesonSquare a len ∩ Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)

lemma bekolleBonamiChar_def (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) :
    bekolleBonamiChar Ω p w =
      ⨆ (a : ℝ) (len : ℝ) (_ : 0 < len) (_ : len ≤ 1),
        ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ z in carlesonSquare a len ∩ Ω, w z ∂diskArea) *
          ((diskArea (carlesonSquare a len))⁻¹ *
            ∫⁻ ζ in carlesonSquare a len ∩ Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) := rfl

/-- The continuous/restricted Békollé–Bonami $B_{1,\Omega}$ characteristic $[w]_{B_{1,\Omega}}$. -/
noncomputable def bekolleBonamiB1Char (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ᵐ z ∂diskArea.restrict Ω, bekolleBonamiMaximal Ω w z ≤ C * w z}

lemma bekolleBonamiB1Char_def (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    bekolleBonamiB1Char Ω w =
      sInf {C : ℝ≥0∞ | ∀ᵐ z ∂diskArea.restrict Ω, bekolleBonamiMaximal Ω w z ≤ C * w z} := rfl

/-- Restricted Békollé–Bonami class $B_{p,\Omega}$ (`1 < p`). -/
def IsBekolleBonamiBp (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) : Prop :=
  1 < p ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
    ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧ bekolleBonamiChar Ω p w < ∞

lemma isBekolleBonamiBp_def (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) :
    IsBekolleBonamiBp Ω p w = (1 < p ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
      ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧ bekolleBonamiChar Ω p w < ∞) := rfl

@[simp, grind =] lemma isBekolleBonamiBp_iff {Ω : Set ℂ} {p : ℝ} {w : ℂ → ℝ≥0∞} :
    IsBekolleBonamiBp Ω p w ↔ 1 < p ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
      ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧ bekolleBonamiChar Ω p w < ∞ := Iff.rfl

/-- Restricted Békollé–Bonami class $B_{1,\Omega}$. -/
def IsBekolleBonamiB1 (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) : Prop :=
  (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧ ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧
    ∃ C : ℝ≥0, ∀ᵐ z ∂diskArea.restrict Ω, bekolleBonamiMaximal Ω w z ≤ C * w z

lemma isBekolleBonamiB1_def (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    IsBekolleBonamiB1 Ω w =
      ((∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧ ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧
        ∃ C : ℝ≥0, ∀ᵐ z ∂diskArea.restrict Ω, bekolleBonamiMaximal Ω w z ≤ C * w z) := rfl

@[simp, grind =] lemma isBekolleBonamiB1_iff {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    IsBekolleBonamiB1 Ω w ↔
      (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧ ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧
        ∃ C : ℝ≥0, ∀ᵐ z ∂diskArea.restrict Ω, bekolleBonamiMaximal Ω w z ≤ C * w z := Iff.rfl

/-- Unified continuous/restricted Békollé–Bonami predicate $w \in B_{p,\Omega}$ (`1 ≤ p`). -/
def IsBekolleBonami (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) : Prop :=
  1 ≤ p ∧ (if p = 1 then IsBekolleBonamiB1 Ω w else IsBekolleBonamiBp Ω p w)

lemma isBekolleBonami_def (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) :
    IsBekolleBonami Ω p w =
      (1 ≤ p ∧ (if p = 1 then IsBekolleBonamiB1 Ω w else IsBekolleBonamiBp Ω p w)) := rfl

@[simp, grind =] lemma isBekolleBonami_one_iff {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    IsBekolleBonami Ω 1 w ↔ IsBekolleBonamiB1 Ω w := by simp [isBekolleBonami_def]

lemma isBekolleBonami_of_one_lt_iff {Ω : Set ℂ} {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞} :
    IsBekolleBonami Ω p w ↔ IsBekolleBonamiBp Ω p w := by simp [isBekolleBonami_def, hp.le, hp.ne']

/-- The restricted dyadic Békollé–Bonami maximal operator $M_{\mathcal{D}(\alpha), \Omega} f(z)$. -/
noncomputable def dyadicBekolleBonamiMaximal (α : ℝ) (Ω : Set ℂ) (f : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n) (_ : z ∈ dyadicSquare α n k ∩ Ω),
    (diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ u in dyadicSquare α n k ∩ Ω, f u ∂diskArea

lemma dyadicBekolleBonamiMaximal_def (α : ℝ) (Ω : Set ℂ) (f : ℂ → ℝ≥0∞) (z : ℂ) :
    dyadicBekolleBonamiMaximal α Ω f z =
      ⨆ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n) (_ : z ∈ dyadicSquare α n k ∩ Ω),
        (diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ u in dyadicSquare α n k ∩ Ω, f u ∂diskArea := rfl

/-- The restricted dyadic Békollé–Bonami characteristic $[w]_{B_{p,\mathcal{D}(\alpha),\Omega}}$
for $1 < p$. -/
noncomputable def dyadicBekolleBonamiChar (α : ℝ) (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n),
    ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k ∩ Ω, w z ∂diskArea) *
      ((diskArea (dyadicSquare α n k))⁻¹ *
        ∫⁻ ζ in dyadicSquare α n k ∩ Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)

lemma dyadicBekolleBonamiChar_def (α : ℝ) (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) :
    dyadicBekolleBonamiChar α Ω p w =
      ⨆ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n),
        ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k ∩ Ω, w z ∂diskArea) *
          ((diskArea (dyadicSquare α n k))⁻¹ *
            ∫⁻ ζ in dyadicSquare α n k ∩ Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) := rfl

/-- Every dyadic Békollé–Bonami characteristic is bounded above by the continuous characteristic. -/
lemma dyadicBekolleBonamiChar_le_bekolleBonamiChar (α : ℝ) (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) :
    dyadicBekolleBonamiChar α Ω p w ≤ bekolleBonamiChar Ω p w := by
  rw [dyadicBekolleBonamiChar_def]
  refine iSup₂_le fun n k ↦ iSup_le fun _ ↦ ?_
  rw [dyadicSquare_def, bekolleBonamiChar_def]
  exact le_iSup₂_of_le (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) <|
    le_iSup₂_of_le (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) le_rfl

/-- Dual-weight characteristic identity for dyadic Békollé–Bonami weights (`1 < p`):
`[w ^ (-1 / (p - 1))]_{B_{p/(p-1), 𝒟(α), Ω}} = [w]_{B_{p, 𝒟(α), Ω}} ^ (1 / (p - 1))`. -/
theorem dyadicBekolleBonamiChar_dual (α : ℝ) (Ω : Set ℂ) {p : ℝ} (hp : 1 < p)
    (w : ℂ → ℝ≥0∞) :
    dyadicBekolleBonamiChar α Ω (p / (p - 1)) (fun z ↦ w z ^ (-1 / (p - 1))) =
      (dyadicBekolleBonamiChar α Ω p w) ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hinv_pos : 0 < 1 / (p - 1) := div_pos one_pos hp1
  have hq_sub : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
  have hexp : ∀ z : ℂ, (w z ^ (-1 / (p - 1))) ^ (-1 / (p / (p - 1) - 1)) = w z := fun z ↦ by
    rw [hq_sub, ← ENNReal.rpow_mul,
      show (-1 / (p - 1)) * (-1 / (1 / (p - 1))) = 1 by field_simp, ENNReal.rpow_one]
  let F : ℕ → ℕ → ℝ≥0∞ := fun n k ↦
    ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k ∩ Ω, w z ∂diskArea) *
      ((diskArea (dyadicSquare α n k))⁻¹ *
        ∫⁻ ζ in dyadicSquare α n k ∩ Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)
  have hterm : ∀ n k, (((diskArea (dyadicSquare α n k))⁻¹ *
        ∫⁻ z in dyadicSquare α n k ∩ Ω, w z ^ (-1 / (p - 1)) ∂diskArea) *
      ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ ζ in dyadicSquare α n k ∩ Ω,
        (w ζ ^ (-1 / (p - 1))) ^ (-1 / (p / (p - 1) - 1)) ∂diskArea) ^ (p / (p - 1) - 1)) =
      (F n k) ^ (1 / (p - 1)) := fun n k ↦ by
    simp_rw [hexp, hq_sub]; symm
    rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_pos.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp1.ne', ENNReal.rpow_one, mul_comm]
  rw [dyadicBekolleBonamiChar_def, dyadicBekolleBonamiChar_def]
  change (⨆ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n), _) = (⨆ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n), F n k) ^ _
  simp_rw [hterm]
  refine le_antisymm (iSup₂_le fun n k ↦ iSup_le fun hk ↦
      ENNReal.rpow_le_rpow (le_iSup₂_of_le n k (le_iSup_of_le hk le_rfl)) hinv_pos.le) ?_
  rw [← ENNReal.rpow_le_rpow_iff hp1, ← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne',
    ENNReal.rpow_one]
  refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ ?_
  have hbound : (F n k) ^ (1 / (p - 1)) ≤
      ⨆ (n' : ℕ) (k' : ℕ) (_ : k' < 2 ^ n'), (F n' k') ^ (1 / (p - 1)) :=
    le_iSup₂_of_le n k (le_iSup_of_le hk le_rfl)
  have hle := ENNReal.rpow_le_rpow hbound hp1.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one] at hle

/-- The restricted dyadic Békollé–Bonami $B_{1,\mathcal{D}(\alpha),\Omega}$ characteristic. -/
noncomputable def dyadicBekolleBonamiB1Char (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ᵐ z ∂diskArea.restrict Ω, dyadicBekolleBonamiMaximal α Ω w z ≤ C * w z}

lemma dyadicBekolleBonamiB1Char_def (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    dyadicBekolleBonamiB1Char α Ω w =
      sInf {C : ℝ≥0∞ | ∀ᵐ z ∂diskArea.restrict Ω,
        dyadicBekolleBonamiMaximal α Ω w z ≤ C * w z} := rfl

/-- Restricted dyadic Békollé–Bonami class $B_{p,\mathcal{D}(\alpha),\Omega}$ (`1 < p`). -/
def IsDyadicBekolleBonamiBp (α : ℝ) (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) : Prop :=
  1 < p ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
    ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧ dyadicBekolleBonamiChar α Ω p w < ∞

lemma isDyadicBekolleBonamiBp_def (α : ℝ) (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) :
    IsDyadicBekolleBonamiBp α Ω p w =
      (1 < p ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
        ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧ dyadicBekolleBonamiChar α Ω p w < ∞) := rfl

@[simp, grind =] lemma isDyadicBekolleBonamiBp_iff {α : ℝ} {Ω : Set ℂ} {p : ℝ} {w : ℂ → ℝ≥0∞} :
    IsDyadicBekolleBonamiBp α Ω p w ↔
      1 < p ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
        ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧ dyadicBekolleBonamiChar α Ω p w < ∞ := Iff.rfl

/-- Restricted dyadic Békollé–Bonami class $B_{1,\mathcal{D}(\alpha),\Omega}$. -/
def IsDyadicBekolleBonamiB1 (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) : Prop :=
  (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧ ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧
    ∃ C : ℝ≥0, ∀ᵐ z ∂diskArea.restrict Ω, dyadicBekolleBonamiMaximal α Ω w z ≤ C * w z

lemma isDyadicBekolleBonamiB1_def (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    IsDyadicBekolleBonamiB1 α Ω w =
      ((∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧ ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧
        ∃ C : ℝ≥0, ∀ᵐ z ∂diskArea.restrict Ω, dyadicBekolleBonamiMaximal α Ω w z ≤ C * w z) := rfl

@[simp, grind =] lemma isDyadicBekolleBonamiB1_iff {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    IsDyadicBekolleBonamiB1 α Ω w ↔
      (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧ ∫⁻ z in Ω, w z ∂diskArea < ∞ ∧
        ∃ C : ℝ≥0, ∀ᵐ z ∂diskArea.restrict Ω,
          dyadicBekolleBonamiMaximal α Ω w z ≤ C * w z := Iff.rfl

/-- Every `IsDyadicBekolleBonamiB1 α Ω w` weight has finite `B₁` characteristic. -/
theorem IsDyadicBekolleBonamiB1.dyadicBekolleBonamiB1Char_lt_top {α : ℝ} {Ω : Set ℂ}
    {w : ℂ → ℝ≥0∞} (hw : IsDyadicBekolleBonamiB1 α Ω w) :
    dyadicBekolleBonamiB1Char α Ω w < ∞ := by
  obtain ⟨_, _, C, hC⟩ := isDyadicBekolleBonamiB1_iff.mp hw
  rw [dyadicBekolleBonamiB1Char_def]; exact lt_of_le_of_lt (sInf_le hC) ENNReal.coe_lt_top

/-- Unified restricted dyadic Békollé–Bonami predicate $w \in B_{p,\mathcal{D}(\alpha),\Omega}$
(`1 ≤ p`). -/
def IsDyadicBekolleBonami (α : ℝ) (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) : Prop :=
  1 ≤ p ∧ (if p = 1 then IsDyadicBekolleBonamiB1 α Ω w else IsDyadicBekolleBonamiBp α Ω p w)

lemma isDyadicBekolleBonami_def (α : ℝ) (Ω : Set ℂ) (p : ℝ) (w : ℂ → ℝ≥0∞) :
    IsDyadicBekolleBonami α Ω p w = (1 ≤ p ∧ (if p = 1 then IsDyadicBekolleBonamiB1 α Ω w
      else IsDyadicBekolleBonamiBp α Ω p w)) := rfl

@[simp, grind =] lemma isDyadicBekolleBonami_one_iff {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    IsDyadicBekolleBonami α Ω 1 w ↔ IsDyadicBekolleBonamiB1 α Ω w := by
  simp [isDyadicBekolleBonami_def]

lemma isDyadicBekolleBonami_of_one_lt_iff {α : ℝ} {Ω : Set ℂ} {p : ℝ} (hp : 1 < p)
    {w : ℂ → ℝ≥0∞} : IsDyadicBekolleBonami α Ω p w ↔ IsDyadicBekolleBonamiBp α Ω p w := by
  simp [isDyadicBekolleBonami_def, hp.le, hp.ne']

/-- Every continuous Békollé–Bonami weight on `Ω` is also a dyadic Békollé–Bonami weight for
every rotation `α : ℝ`. -/
theorem IsBekolleBonami.isDyadicBekolleBonami {Ω : Set ℂ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : IsBekolleBonami Ω p w) (α : ℝ) : IsDyadicBekolleBonami α Ω p w := by
  rcases hw with ⟨hp1, hcases⟩
  refine ⟨hp1, ?_⟩
  split_ifs at hcases ⊢ with hp_eq
  · rcases hcases with ⟨hae, hint, C, hC⟩
    refine ⟨hae, hint, C, ?_⟩
    filter_upwards [hC] with z hz
    refine le_trans ?_ hz
    rw [dyadicBekolleBonamiMaximal_def]
    refine iSup₂_le fun n k ↦ iSup₂_le fun _ hzk ↦ ?_
    rw [dyadicSquare_def, bekolleBonamiMaximal_def]
    exact le_iSup₂_of_le (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) <|
      le_iSup₂_of_le (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) <|
        le_iSup_of_le hzk.1 le_rfl
  · rcases hcases with ⟨hp_lt, hae, hint, hchar⟩
    exact ⟨hp_lt, hae, hint,
      (dyadicBekolleBonamiChar_le_bekolleBonamiChar α Ω p w).trans_lt hchar⟩

/-! ### Bounded hyperbolic oscillation and almost-constancy on `3 / 4`-top halves -/

/-- Pointwise bounded hyperbolic oscillation on `Ω` with constant `L : ℝ`. -/
def HasBddHypOscOnWith (Ω : Set ℂ) (L : ℝ) (w : ℂ → ℝ≥0∞) : Prop :=
  0 ≤ L ∧ (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
    ∀ z ∈ Ω ∩ ball (0 : ℂ) 1, ∀ ζ ∈ Ω ∩ ball (0 : ℂ) 1,
      |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤ L * (1 + TauCeti.hyperbolicDist z ζ)

lemma hasBddHypOscOnWith_def (Ω : Set ℂ) (L : ℝ) (w : ℂ → ℝ≥0∞) :
    HasBddHypOscOnWith Ω L w = (0 ≤ L ∧ (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
      ∀ z ∈ Ω ∩ ball (0 : ℂ) 1, ∀ ζ ∈ Ω ∩ ball (0 : ℂ) 1,
        |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
          L * (1 + TauCeti.hyperbolicDist z ζ)) := rfl

@[simp, grind =] lemma hasBddHypOscOnWith_iff {Ω : Set ℂ} {L : ℝ} {w : ℂ → ℝ≥0∞} :
    HasBddHypOscOnWith Ω L w ↔ 0 ≤ L ∧ (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
      ∀ z ∈ Ω ∩ ball (0 : ℂ) 1, ∀ ζ ∈ Ω ∩ ball (0 : ℂ) 1,
        |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
          L * (1 + TauCeti.hyperbolicDist z ζ) := Iff.rfl

/-- Qualitative pointwise bounded hyperbolic oscillation on `Ω`. -/
def HasBddHypOscOn (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) : Prop := ∃ L : ℝ, HasBddHypOscOnWith Ω L w

lemma hasBddHypOscOn_def (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    HasBddHypOscOn Ω w = ∃ L : ℝ, HasBddHypOscOnWith Ω L w := rfl

@[simp, grind =] lemma hasBddHypOscOn_iff {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    HasBddHypOscOn Ω w ↔ ∃ L : ℝ, HasBddHypOscOnWith Ω L w := Iff.rfl

/-- Almost-everywhere bounded hyperbolic oscillation on `Ω` with constant `L : ℝ`. -/
def HasAEBddHypOscOnWith (Ω : Set ℂ) (L : ℝ) (w : ℂ → ℝ≥0∞) : Prop :=
  0 ≤ L ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
    ∀ᵐ z ∂diskArea.restrict Ω, ∀ᵐ ζ ∂diskArea.restrict Ω,
      |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤ L * (1 + TauCeti.hyperbolicDist z ζ)

lemma hasAEBddHypOscOnWith_def (Ω : Set ℂ) (L : ℝ) (w : ℂ → ℝ≥0∞) :
    HasAEBddHypOscOnWith Ω L w = (0 ≤ L ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
      ∀ᵐ z ∂diskArea.restrict Ω, ∀ᵐ ζ ∂diskArea.restrict Ω,
        |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
          L * (1 + TauCeti.hyperbolicDist z ζ)) := rfl

@[simp, grind =] lemma hasAEBddHypOscOnWith_iff {Ω : Set ℂ} {L : ℝ} {w : ℂ → ℝ≥0∞} :
    HasAEBddHypOscOnWith Ω L w ↔ 0 ≤ L ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
      ∀ᵐ z ∂diskArea.restrict Ω, ∀ᵐ ζ ∂diskArea.restrict Ω,
        |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
          L * (1 + TauCeti.hyperbolicDist z ζ) := Iff.rfl

/-- Qualitative almost-everywhere bounded hyperbolic oscillation on `Ω`. -/
def HasAEBddHypOscOn (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) : Prop := ∃ L : ℝ, HasAEBddHypOscOnWith Ω L w

lemma hasAEBddHypOscOn_def (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    HasAEBddHypOscOn Ω w = ∃ L : ℝ, HasAEBddHypOscOnWith Ω L w := rfl

@[simp, grind =] lemma hasAEBddHypOscOn_iff {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    HasAEBddHypOscOn Ω w ↔ ∃ L : ℝ, HasAEBddHypOscOnWith Ω L w := Iff.rfl

/-- Pointwise dyadic bounded hyperbolic oscillation on `Ω` with constant `L : ℝ`. -/
def HasDyadicBddHypOscOnWith (α : ℝ) (Ω : Set ℂ) (L : ℝ) (w : ℂ → ℝ≥0∞) : Prop :=
  0 ≤ L ∧ (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
    ∀ z ∈ Ω ∩ ball (0 : ℂ) 1, ∀ ζ ∈ Ω ∩ ball (0 : ℂ) 1,
      |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤ L * (1 + dyadicHyperbolicDist α z ζ)

lemma hasDyadicBddHypOscOnWith_def (α : ℝ) (Ω : Set ℂ) (L : ℝ) (w : ℂ → ℝ≥0∞) :
    HasDyadicBddHypOscOnWith α Ω L w =
      (0 ≤ L ∧ (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
        ∀ z ∈ Ω ∩ ball (0 : ℂ) 1, ∀ ζ ∈ Ω ∩ ball (0 : ℂ) 1,
          |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
            L * (1 + dyadicHyperbolicDist α z ζ)) := rfl

@[simp, grind =] lemma hasDyadicBddHypOscOnWith_iff {α : ℝ} {Ω : Set ℂ} {L : ℝ} {w : ℂ → ℝ≥0∞} :
    HasDyadicBddHypOscOnWith α Ω L w ↔
      0 ≤ L ∧ (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
        ∀ z ∈ Ω ∩ ball (0 : ℂ) 1, ∀ ζ ∈ Ω ∩ ball (0 : ℂ) 1,
          |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
            L * (1 + dyadicHyperbolicDist α z ζ) := Iff.rfl

/-- Qualitative pointwise dyadic bounded hyperbolic oscillation on `Ω`. -/
def HasDyadicBddHypOscOn (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) : Prop :=
  ∃ L : ℝ, HasDyadicBddHypOscOnWith α Ω L w

lemma hasDyadicBddHypOscOn_def (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    HasDyadicBddHypOscOn α Ω w = ∃ L : ℝ, HasDyadicBddHypOscOnWith α Ω L w := rfl

@[simp, grind =] lemma hasDyadicBddHypOscOn_iff {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    HasDyadicBddHypOscOn α Ω w ↔ ∃ L : ℝ, HasDyadicBddHypOscOnWith α Ω L w := Iff.rfl

/-- Almost-everywhere dyadic bounded hyperbolic oscillation on `Ω` with constant `L : ℝ`. -/
def HasAEDyadicBddHypOscOnWith (α : ℝ) (Ω : Set ℂ) (L : ℝ) (w : ℂ → ℝ≥0∞) : Prop :=
  0 ≤ L ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
    ∀ᵐ z ∂diskArea.restrict Ω, ∀ᵐ ζ ∂diskArea.restrict Ω,
      |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤ L * (1 + dyadicHyperbolicDist α z ζ)

lemma hasAEDyadicBddHypOscOnWith_def (α : ℝ) (Ω : Set ℂ) (L : ℝ) (w : ℂ → ℝ≥0∞) :
    HasAEDyadicBddHypOscOnWith α Ω L w =
      (0 ≤ L ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
        ∀ᵐ z ∂diskArea.restrict Ω, ∀ᵐ ζ ∂diskArea.restrict Ω,
          |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
            L * (1 + dyadicHyperbolicDist α z ζ)) := rfl

@[simp, grind =] lemma hasAEDyadicBddHypOscOnWith_iff {α : ℝ} {Ω : Set ℂ} {L : ℝ} {w : ℂ → ℝ≥0∞} :
    HasAEDyadicBddHypOscOnWith α Ω L w ↔
      0 ≤ L ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
        ∀ᵐ z ∂diskArea.restrict Ω, ∀ᵐ ζ ∂diskArea.restrict Ω,
          |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
            L * (1 + dyadicHyperbolicDist α z ζ) := Iff.rfl

/-- Qualitative almost-everywhere dyadic bounded hyperbolic oscillation on `Ω`. -/
def HasAEDyadicBddHypOscOn (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) : Prop :=
  ∃ L : ℝ, HasAEDyadicBddHypOscOnWith α Ω L w

lemma hasAEDyadicBddHypOscOn_def (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    HasAEDyadicBddHypOscOn α Ω w = ∃ L : ℝ, HasAEDyadicBddHypOscOnWith α Ω L w := rfl

@[simp, grind =] lemma hasAEDyadicBddHypOscOn_iff {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    HasAEDyadicBddHypOscOn α Ω w ↔ ∃ L : ℝ, HasAEDyadicBddHypOscOnWith α Ω L w := Iff.rfl

/-- Almost-everywhere almost-constancy of `w` on dyadic `3 / 4`-top halves intersected with `Ω`,
with multiplicative constant `C : ℝ≥0` (`1 ≤ C`). -/
def IsAlmostConstOnTopHalvesWith (α : ℝ) (Ω : Set ℂ) (C : ℝ≥0) (w : ℂ → ℝ≥0∞) : Prop :=
  1 ≤ C ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
    ∀ (n k : ℕ), k < 2 ^ n →
      ∀ᵐ z ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω),
        ∀ᵐ ζ ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω), w z ≤ C * w ζ

lemma isAlmostConstOnTopHalvesWith_def (α : ℝ) (Ω : Set ℂ) (C : ℝ≥0) (w : ℂ → ℝ≥0∞) :
    IsAlmostConstOnTopHalvesWith α Ω C w =
      (1 ≤ C ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
        ∀ (n k : ℕ), k < 2 ^ n →
          ∀ᵐ z ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω),
            ∀ᵐ ζ ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω), w z ≤ C * w ζ) := rfl

@[simp, grind =] lemma isAlmostConstOnTopHalvesWith_iff {α : ℝ} {Ω : Set ℂ} {C : ℝ≥0}
    {w : ℂ → ℝ≥0∞} : IsAlmostConstOnTopHalvesWith α Ω C w ↔
      1 ≤ C ∧ (∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) ∧
        ∀ (n k : ℕ), k < 2 ^ n →
          ∀ᵐ z ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω),
            ∀ᵐ ζ ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω), w z ≤ C * w ζ := Iff.rfl

/-- Qualitative almost-everywhere almost-constancy of `w` on dyadic `3 / 4`-top halves on `Ω`. -/
def IsAlmostConstOnTopHalves (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, IsAlmostConstOnTopHalvesWith α Ω C w

lemma isAlmostConstOnTopHalves_def (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    IsAlmostConstOnTopHalves α Ω w = ∃ C : ℝ≥0, IsAlmostConstOnTopHalvesWith α Ω C w := rfl

@[simp, grind =] lemma isAlmostConstOnTopHalves_iff {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    IsAlmostConstOnTopHalves α Ω w ↔ ∃ C : ℝ≥0, IsAlmostConstOnTopHalvesWith α Ω C w := Iff.rfl

/-- Pointwise almost-constancy of `w` on dyadic `3 / 4`-top halves intersected with `Ω`, with
constant `C : ℝ≥0` (`1 ≤ C`). -/
def IsPointwiseAlmostConstOnTopHalvesWith (α : ℝ) (Ω : Set ℂ) (C : ℝ≥0) (w : ℂ → ℝ≥0∞) : Prop :=
  1 ≤ C ∧ (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
    ∀ (n k : ℕ), k < 2 ^ n →
      ∀ z ∈ dyadicTopHalf α (3 / 4) n k ∩ Ω,
        ∀ ζ ∈ dyadicTopHalf α (3 / 4) n k ∩ Ω, w z ≤ C * w ζ

lemma isPointwiseAlmostConstOnTopHalvesWith_def (α : ℝ) (Ω : Set ℂ) (C : ℝ≥0) (w : ℂ → ℝ≥0∞) :
    IsPointwiseAlmostConstOnTopHalvesWith α Ω C w =
      (1 ≤ C ∧ (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
        ∀ (n k : ℕ), k < 2 ^ n →
          ∀ z ∈ dyadicTopHalf α (3 / 4) n k ∩ Ω,
            ∀ ζ ∈ dyadicTopHalf α (3 / 4) n k ∩ Ω, w z ≤ C * w ζ) := rfl

@[simp, grind =] lemma isPointwiseAlmostConstOnTopHalvesWith_iff {α : ℝ} {Ω : Set ℂ} {C : ℝ≥0}
    {w : ℂ → ℝ≥0∞} : IsPointwiseAlmostConstOnTopHalvesWith α Ω C w ↔
      1 ≤ C ∧ (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
        ∀ (n k : ℕ), k < 2 ^ n →
          ∀ z ∈ dyadicTopHalf α (3 / 4) n k ∩ Ω,
            ∀ ζ ∈ dyadicTopHalf α (3 / 4) n k ∩ Ω, w z ≤ C * w ζ := Iff.rfl

/-- Pointwise dyadic bounded hyperbolic oscillation with constant `L` implies pointwise
almost-constancy on dyadic `3 / 4`-top halves with constant `Real.exp (3 * L)`. -/
theorem HasDyadicBddHypOscOnWith.isPointwiseAlmostConstOnTopHalvesWith {α : ℝ} {Ω : Set ℂ}
    {L : ℝ} {w : ℂ → ℝ≥0∞} (hw : HasDyadicBddHypOscOnWith α Ω L w) :
    IsPointwiseAlmostConstOnTopHalvesWith α Ω (Real.exp (3 * L)).toNNReal w := by
  rcases hw with ⟨hL0, hfin, hosc⟩
  refine ⟨Real.one_le_toNNReal.mpr (Real.one_le_exp (by positivity)), hfin,
    fun n k hk z hz ζ hζ ↦ ?_⟩
  obtain ⟨hz0, hztop⟩ := hfin z ⟨hz.2, hz.1.1⟩
  obtain ⟨hζ0, hζtop⟩ := hfin ζ ⟨hζ.2, hζ.1.1⟩
  have hd : dyadicHyperbolicDist α z ζ ≤ 2 :=
    dyadicHyperbolicDist_le_two_of_mem_dyadicTopHalf_three_quarters hk hz.1 hζ.1
  have hlog : Real.log (w z).toReal - Real.log (w ζ).toReal ≤ 3 * L :=
    (le_abs_self _).trans <| (hosc z ⟨hz.2, hz.1.1⟩ ζ ⟨hζ.2, hζ.1.1⟩).trans (by nlinarith)
  have hexp_le : (w z).toReal ≤ Real.exp (3 * L) * (w ζ).toReal := by
    rw [← Real.exp_log (ENNReal.toReal_pos hz0.ne' hztop.ne),
      ← Real.exp_log (ENNReal.toReal_pos hζ0.ne' hζtop.ne), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [← ENNReal.ofReal_toReal hztop.ne, ← ENNReal.ofReal_toReal hζtop.ne,
    show (↑(Real.exp (3 * L)).toNNReal : ℝ≥0∞) = ENNReal.ofReal (Real.exp (3 * L)) from rfl,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hexp_le

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive non-vacuity witness: the constant weight `1` belongs to `IsBekolleBonami Ω p` for
every `Ω : Set ℂ` and every `1 ≤ p`. -/
theorem isBekolleBonami_const_one (Ω : Set ℂ) {p : ℝ} (hp : 1 ≤ p) :
    IsBekolleBonami Ω p (fun _ ↦ 1) := by
  have hae : ∀ᵐ z ∂diskArea.restrict Ω, (0 : ℝ≥0∞) < 1 ∧ (1 : ℝ≥0∞) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩
  have hint : ∫⁻ _ in Ω, (1 : ℝ≥0∞) ∂diskArea < ∞ := by simp [(measure_ne_top diskArea Ω).lt_top]
  have hsq_le : ∀ {a len : ℝ}, 0 < len → len ≤ 1 →
      (diskArea (carlesonSquare a len))⁻¹ *
        ∫⁻ _ in carlesonSquare a len ∩ Ω, (1 : ℝ≥0∞) ∂diskArea ≤ 1 := fun {a len} hlen0 hlen1 ↦ by
    rw [setLIntegral_one]
    exact (mul_le_mul_right (measure_mono Set.inter_subset_left) _).trans_eq
      (ENNReal.inv_mul_cancel (diskArea_carlesonSquare_pos hlen0 hlen1).ne' (measure_ne_top _ _))
  refine ⟨hp, ?_⟩; split_ifs with hp1
  · refine ⟨hae, hint, 1, Filter.Eventually.of_forall fun z ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul, bekolleBonamiMaximal_def]
    exact iSup₂_le fun _ _ ↦ iSup₂_le fun hlen0 hlen1 ↦ iSup_le fun _ ↦ hsq_le hlen0 hlen1
  · have hp_lt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    refine ⟨hp_lt, hae, hint, lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    rw [bekolleBonamiChar_def]
    refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ ?_
    have hle1 := hsq_le (a := a) hlen0 hlen1
    have hle2 : ((diskArea (carlesonSquare a len))⁻¹ *
        ∫⁻ _ in carlesonSquare a len ∩ Ω, (1 : ℝ≥0∞) ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤ 1 := by
      simp only [ENNReal.one_rpow]
      exact (ENNReal.rpow_le_rpow hle1 (sub_pos.mpr hp_lt).le).trans_eq (ENNReal.one_rpow _)
    exact (mul_le_mul' hle1 hle2).trans_eq (mul_one 1)

/-- Positive non-vacuity witness: the constant weight `1` belongs to `IsDyadicBekolleBonami α Ω p`
for every `α : ℝ`, `Ω : Set ℂ`, and `1 ≤ p`. -/
theorem isDyadicBekolleBonami_const_one (α : ℝ) (Ω : Set ℂ) {p : ℝ} (hp : 1 ≤ p) :
    IsDyadicBekolleBonami α Ω p (fun _ ↦ 1) :=
  (isBekolleBonami_const_one Ω hp).isDyadicBekolleBonami α

/-- Positive non-vacuity witness: the constant weight `1` satisfies `HasBddHypOscOn Ω`. -/
theorem hasBddHypOscOn_const_one (Ω : Set ℂ) : HasBddHypOscOn Ω (fun _ ↦ 1) :=
  ⟨0, le_rfl, fun _ _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩, fun _ _ _ _ ↦ by simp⟩

/-- Negative non-tautology witness: the radial super-exponential weight
`z ↦ ENNReal.ofReal (Real.exp ((1 - ‖z‖) ^ (-2 : ℤ)))` fails `HasBddHypOscOn (ball 0 1)`. -/
theorem not_hasBddHypOscOn_exp_inv_sq :
    ¬ HasBddHypOscOn (ball (0 : ℂ) 1)
        (fun z ↦ ENNReal.ofReal (Real.exp ((1 - ‖z‖) ^ (-2 : ℤ)))) := by
  rintro ⟨L, hL0, _, hosc⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (L * (1 + Real.log 2) + 2)
  let r : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hr0 : 0 < r := by dsimp [r]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hmr : (r : ℂ) ∈ ball (0 : ℂ) 1 ∩ ball (0 : ℂ) 1 := by
    simp [Complex.norm_real, Real.norm_of_nonneg hr0.le, hr1]
  have hbd := hosc (r : ℂ) hmr 0 (by simp)
  have hsub_r : 1 - ‖(r : ℂ)‖ = ((N : ℝ) + 2)⁻¹ := by rw [hnorm_r]; dsimp [r]; ring
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_exp, Real.log_exp, hsub_r, norm_zero, sub_zero, one_zpow,
    show (((N : ℝ) + 2)⁻¹) ^ (-2 : ℤ) = ((N : ℝ) + 2) ^ 2 by rw [zpow_neg, zpow_two]; field_simp,
    abs_of_nonneg (by nlinarith)] at hbd
  have hhyp : TauCeti.hyperbolicDist (r : ℂ) 0 ≤ Real.log ((N : ℝ) + 2) + Real.log 2 := by
    rw [TauCeti.hyperbolicDist_zero_right, hnorm_r, Real.artanh_eq_half_log ⟨by linarith, hr1.le⟩]
    have hfrac : (1 + r) / (1 - r) ≤ 2 * ((N : ℝ) + 2) := by
      rw [show 1 - r = ((N : ℝ) + 2)⁻¹ by dsimp [r]; ring, div_inv_eq_mul]; nlinarith
    have hlog_le := Real.log_le_log (div_pos (by linarith) (by linarith)) hfrac
    rw [Real.log_mul two_ne_zero (by positivity)] at hlog_le
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 2),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hlog_lt : Real.log ((N : ℝ) + 2) ≤ (N : ℝ) + 1 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
  have hNL : L + 2 < (N : ℝ) := by
    linarith [mul_nonneg hL0 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  nlinarith

end Complex

namespace MeasureTheory

open scoped ENNReal

/-- **Logarithmic Minkowski inequality**:
for probability measures `μ₁` on `X₁` and `μ₂` on `X₂` and any product-measurable strictly positive
function `f: X₁ × X₂ → ℝ` such that `x₁ ↦ f (x₁, x₂)` is `μ₁`-integrable for every `x₂`,
`x₂ ↦ Real.log (f (x₁, x₂))` is `μ₂`-integrable for `μ₁`-almost every `x₁`, and
`x₂ ↦ Real.log (∫ x₁, f (x₁, x₂) ∂μ₁)` is `μ₂`-integrable, one has
`∫ x₁, exp (∫ x₂, log (f (x₁, x₂)) ∂μ₂) ∂μ₁ ≤ exp (∫ x₂, log (∫ x₁, f (x₁, x₂) ∂μ₁) ∂μ₂)`. -/
theorem integral_exp_integral_log_le {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : X₁ × X₂ → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ p, 0 < f p)
    (hf_int₁ : ∀ x₂, Integrable (fun x₁ ↦ f (x₁, x₂)) μ₁)
    (hlog_int₂ : ∀ᵐ x₁ ∂μ₁, Integrable (fun x₂ ↦ Real.log (f (x₁, x₂))) μ₂)
    (hlog_g_int : Integrable (fun x₂ ↦ Real.log (∫ x₁, f (x₁, x₂) ∂μ₁)) μ₂) :
    ∫ x₁, Real.exp (∫ x₂, Real.log (f (x₁, x₂)) ∂μ₂) ∂μ₁ ≤
      Real.exp (∫ x₂, Real.log (∫ x₁, f (x₁, x₂) ∂μ₁) ∂μ₂) := by
  let g : X₂ → ℝ := fun x₂ ↦ ∫ x₁, f (x₁, x₂) ∂μ₁
  have hg_meas : Measurable g := hf_meas.stronglyMeasurable.integral_prod_left'.measurable
  have hg_pos : ∀ x₂, 0 < g x₂ := fun x₂ ↦ by
    rw [integral_pos_iff_support_of_nonneg (fun x₁ ↦ (hf_pos (x₁, x₂)).le) (hf_int₁ x₂)]
    have hsupp : Function.support (fun x₁ ↦ f (x₁, x₂)) = Set.univ :=
      Set.eq_univ_of_forall fun x₁ ↦ (hf_pos (x₁, x₂)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  let h : X₁ × X₂ → ℝ := fun p ↦ f p / g p.2
  have hh_meas : Measurable h := hf_meas.div (hg_meas.comp measurable_snd)
  have hh_ofReal_meas : Measurable (fun p : X₁ × X₂ ↦ ENNReal.ofReal (h p)) :=
    ENNReal.measurable_ofReal.comp hh_meas
  have hh_pos : ∀ p, 0 < h p := fun p ↦ div_pos (hf_pos p) (hg_pos p.2)
  have hlint_x₁ : ∀ x₂, ∫⁻ x₁, ENNReal.ofReal (h (x₁, x₂)) ∂μ₁ = 1 := fun x₂ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hf_int₁ x₂).div_const (g x₂))
      (Filter.Eventually.of_forall fun x₁ ↦ (hh_pos (x₁, x₂)).le)]
    change ENNReal.ofReal (∫ x₁, f (x₁, x₂) / g x₂ ∂μ₁) = 1
    rw [integral_div, show ∫ x₁, f (x₁, x₂) ∂μ₁ = g x₂ from rfl, div_self (hg_pos x₂).ne',
      ENNReal.ofReal_one]
  have htonelli : ∫⁻ x₁, ∫⁻ x₂, ENNReal.ofReal (h (x₁, x₂)) ∂μ₂ ∂μ₁ = 1 := by
    rw [lintegral_lintegral_swap hh_ofReal_meas.aemeasurable]; simp [hlint_x₁]
  have hae_fin : ∀ᵐ x₁ ∂μ₁, ∫⁻ x₂, ENNReal.ofReal (h (x₁, x₂)) ∂μ₂ < ∞ :=
    ae_lt_top (Measurable.lintegral_prod_right' hh_ofReal_meas) (htonelli ▸ ENNReal.one_ne_top)
  let E : X₁ → ℝ := fun x₁ ↦ Real.exp (∫ x₂, Real.log (h (x₁, x₂)) ∂μ₂)
  have hE_meas : Measurable E := Real.measurable_exp.comp
    ((Real.measurable_log.comp hh_meas).stronglyMeasurable.integral_prod_right'.measurable)
  have hh_int₂_of_fin : ∀ {x₁}, ∫⁻ x₂, ENNReal.ofReal (h (x₁, x₂)) ∂μ₂ < ∞ →
      Integrable (fun x₂ ↦ h (x₁, x₂)) μ₂ := fun {x₁} hfin ↦
    ⟨(hh_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun x₂ ↦ (hh_pos (x₁, x₂)).le)).mpr hfin⟩
  have hlog_split : ∀ x₁, (fun x₂ ↦ Real.log (h (x₁, x₂))) =
      fun x₂ ↦ Real.log (f (x₁, x₂)) - Real.log (g x₂) :=
    fun x₁ ↦ funext fun x₂ ↦ Real.log_div (hf_pos (x₁, x₂)).ne' (hg_pos x₂).ne'
  have hE_lint_le : ∫⁻ x₁, ENNReal.ofReal (E x₁) ∂μ₁ ≤ 1 := by
    refine (lintegral_mono_ae ?_).trans_eq htonelli
    filter_upwards [hae_fin, hlog_int₂] with x₁ hx₁_fin hx₁_log
    have hh_int₂ := hh_int₂_of_fin hx₁_fin
    have hlog_h_int₂ : Integrable (fun x₂ ↦ Real.log (h (x₁, x₂))) μ₂ := by
      rw [hlog_split x₁]; exact hx₁_log.sub hlog_g_int
    have hjensen := convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hlog_h_int₂
      (by simpa [Function.comp_def, Real.exp_log (hh_pos (x₁, _))] using hh_int₂)
    rw [← ofReal_integral_eq_lintegral_ofReal hh_int₂
      (Filter.Eventually.of_forall fun x₂ ↦ (hh_pos (x₁, x₂)).le)]
    exact ENNReal.ofReal_le_ofReal
      (by simpa only [E, Function.comp_def, Real.exp_log (hh_pos (x₁, _))] using hjensen)
  have hE_int : Integrable E μ₁ := ⟨hE_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
      (hE_lint_le.trans_lt ENNReal.one_lt_top)⟩
  have hE_int_le_one : ∫ x₁, E x₁ ∂μ₁ ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top
      (ofReal_integral_eq_lintegral_ofReal hE_int
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ▸ hE_lint_le)
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_one] at h
  have hrel : ∀ᵐ x₁ ∂μ₁, Real.exp (∫ x₂, Real.log (f (x₁, x₂)) ∂μ₂) =
      E x₁ * Real.exp (∫ x₂, Real.log (g x₂) ∂μ₂) := by
    filter_upwards [hlog_int₂] with x₁ hx₁_log
    dsimp [E]
    rw [hlog_split x₁, integral_sub hx₁_log hlog_g_int, ← Real.exp_add, sub_add_cancel]
  rw [integral_congr_ae hrel, integral_mul_const]
  nlinarith [Real.exp_pos (∫ x₂, Real.log (g x₂) ∂μ₂)]

end MeasureTheory
