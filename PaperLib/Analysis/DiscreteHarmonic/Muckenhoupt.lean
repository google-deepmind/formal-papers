module

public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import PaperLib.Analysis.Harmonic.Muckenhoupt.Defs

/-!
# Discrete Muckenhoupt `A₁`, `Aₚ`, and `A_∞` Weight Classes

Foundational theory of discrete Muckenhoupt weights on `ℤ` and `ℕ`: local pairing functionals,
`ℝ≥0∞`-valued characteristics and real norms, classes `IsDiscreteA1`, `IsDiscreteAp`,
`IsDiscreteAInfty` (and `ℕ` counterparts), `ℓ^∞` inverse characterization of `A₁`, weighted `ℓ^p`
averaging characterization of `Aₚ`, monotonicity in `p`, conjugate duality, constant/exponential
witnesses, and the step-weight bridge to continuous Muckenhoupt classes on `(0, ∞)`.

## Main declarations

* `MeasureTheory.discreteA1Term`, `MeasureTheory.discreteApTerm`, `MeasureTheory.discreteA1Char`,
  `MeasureTheory.discreteApChar`, `MeasureTheory.discreteA1Norm`, `MeasureTheory.discreteApNorm`,
  `MeasureTheory.IsDiscreteA1`, `MeasureTheory.IsDiscreteAp`, `MeasureTheory.IsDiscreteAInfty`,
  and `ℕ` counterparts (`natDiscrete*`, `IsNatDiscrete*`).
* `MeasureTheory.isDiscreteA1_iff_max_inv`, `MeasureTheory.isDiscreteA1_iff_sup'_inv`,
  `MeasureTheory.avg_abs_le_apNorm_rpow_mul_weighted_avg`,
  `MeasureTheory.isDiscreteAp_iff_avg_le_weighted_lp`, `MeasureTheory.discreteApChar_le_of_le`,
  `MeasureTheory.IsDiscreteAp.mono`, `MeasureTheory.discreteApChar_dual`,
  `MeasureTheory.isDiscreteAp_dual_iff`, `MeasureTheory.discreteStepWeight`,
  `MeasureTheory.isMuckenhouptA1_discreteStepWeight_iff`,
  `MeasureTheory.isMuckenhouptAp_discreteStepWeight_iff`.

## References

* Xuebing Hao, Shuai Yang, Baode Li, *The Hardy-Littlewood Maximal Operator on Discrete Weighted
  Morrey Spaces*, arXiv:2309.00804 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Metric Set
open scoped BigOperators ENNReal NNReal

namespace MeasureTheory

private lemma rpow_eq_mul_rpow_sub_one {x : ℝ} (hx : 0 < x) (p : ℝ) : x ^ p = x * x ^ (p - 1) := by
  conv_lhs => rw [show p = 1 + (p - 1) by ring]
  rw [Real.rpow_add hx, Real.rpow_one]

/-! ### 1. Discrete Muckenhoupt Characteristics and Classes on `ℤ` -/

/-- Local discrete `A₁` ratio `sup_{k ∈ J} ((|J|⁻¹ ∑_{j ∈ J} ω(j)) / ω(k))` in `ℝ≥0∞`. -/
noncomputable def discreteA1Term (ω : ℤ → ℝ) (J : Finset ℤ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (_ : k ∈ J), ENNReal.ofReal ((discreteWeightSum ω J / (J.card : ℝ)) / ω k)

/-- Local discrete `Aₚ` pairing functional on `J : Finset ℤ` in `ℝ≥0∞`. -/
noncomputable def discreteApTerm (p : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((discreteWeightSum ω J / (J.card : ℝ)) *
    ((∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ)) ^ (p - 1))

/-- The `ℝ≥0∞`-valued discrete Muckenhoupt `A₁(ℤ)` characteristic. -/
noncomputable def discreteA1Char (ω : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteA1Term ω J

/-- The unified `ℝ≥0∞`-valued discrete Muckenhoupt `Aₚ(ℤ)` characteristic for `1 ≤ p < ∞`. -/
noncomputable def discreteApChar (p : ℝ) (ω : ℤ → ℝ) : ℝ≥0∞ :=
  if p = 1 then discreteA1Char ω
  else ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteApTerm p ω J

/-- The real-valued discrete Muckenhoupt `A₁(ℤ)` norm `(discreteA1Char ω).toReal`. -/
noncomputable def discreteA1Norm (ω : ℤ → ℝ) : ℝ := (discreteA1Char ω).toReal

/-- The real-valued discrete Muckenhoupt `Aₚ(ℤ)` norm `(discreteApChar p ω).toReal`. -/
noncomputable def discreteApNorm (p : ℝ) (ω : ℤ → ℝ) : ℝ := (discreteApChar p ω).toReal

/-- Discrete Muckenhoupt class `A₁(ℤ)`: strictly positive weight with `discreteA1Char ω < ⊤`. -/
def IsDiscreteA1 (ω : ℤ → ℝ) : Prop := IsDiscreteWeight ω ∧ discreteA1Char ω < ⊤

/-- Discrete Muckenhoupt class `Aₚ(ℤ)` (`1 ≤ p < ∞`). -/
def IsDiscreteAp (p : ℝ) (ω : ℤ → ℝ) : Prop :=
  IsDiscreteWeight ω ∧ 1 ≤ p ∧ discreteApChar p ω < ⊤

/-- Discrete Muckenhoupt class `A_∞(ℤ) = ⋃_{1 ≤ p < ∞} Aₚ(ℤ)`. -/
def IsDiscreteAInfty (ω : ℤ → ℝ) : Prop := ∃ p : ℝ, 1 ≤ p ∧ IsDiscreteAp p ω

section DiscreteIntAPI
variable {p : ℝ} {ω : ℤ → ℝ}

theorem discreteA1Term_def (ω : ℤ → ℝ) (J : Finset ℤ) :
    discreteA1Term ω J =
      ⨆ (k : ℤ) (_ : k ∈ J), ENNReal.ofReal ((discreteWeightSum ω J / (J.card : ℝ)) / ω k) := rfl

theorem discreteApTerm_def (p : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) :
    discreteApTerm p ω J = ENNReal.ofReal ((discreteWeightSum ω J / (J.card : ℝ)) *
      ((∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ)) ^ (p - 1)) := rfl

theorem discreteA1Char_def (ω : ℤ → ℝ) :
    discreteA1Char ω = ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteA1Term ω J := rfl

theorem discreteApChar_def (p : ℝ) (ω : ℤ → ℝ) :
    discreteApChar p ω = if p = 1 then discreteA1Char ω
      else ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteApTerm p ω J := rfl

@[simp] theorem discreteApChar_one (ω : ℤ → ℝ) : discreteApChar 1 ω = discreteA1Char ω := by
  simp [discreteApChar_def]

@[simp] theorem discreteApChar_of_one_lt (hp : 1 < p) (ω : ℤ → ℝ) :
    discreteApChar p ω = ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteApTerm p ω J := by
  simp [discreteApChar_def, hp.ne']

theorem discreteA1Norm_def (ω : ℤ → ℝ) : discreteA1Norm ω = (discreteA1Char ω).toReal := rfl

theorem discreteApNorm_def (p : ℝ) (ω : ℤ → ℝ) :
    discreteApNorm p ω = (discreteApChar p ω).toReal := rfl

@[simp] theorem discreteApNorm_one (ω : ℤ → ℝ) : discreteApNorm 1 ω = discreteA1Norm ω := by
  rw [discreteApNorm_def, discreteApChar_one, discreteA1Norm_def]

@[simp, grind =] theorem isDiscreteA1_iff :
    IsDiscreteA1 ω ↔ IsDiscreteWeight ω ∧ discreteA1Char ω < ⊤ := Iff.rfl

@[simp, grind =] theorem isDiscreteAp_iff :
    IsDiscreteAp p ω ↔ IsDiscreteWeight ω ∧ 1 ≤ p ∧ discreteApChar p ω < ⊤ := Iff.rfl

@[simp, grind =] theorem isDiscreteAInfty_iff :
    IsDiscreteAInfty ω ↔ ∃ p : ℝ, 1 ≤ p ∧ IsDiscreteAp p ω := Iff.rfl

theorem IsDiscreteA1.isDiscreteWeight (hω : IsDiscreteA1 ω) : IsDiscreteWeight ω := hω.1

theorem IsDiscreteA1.char_lt_top (hω : IsDiscreteA1 ω) : discreteA1Char ω < ⊤ := hω.2

theorem IsDiscreteAp.isDiscreteWeight (hω : IsDiscreteAp p ω) : IsDiscreteWeight ω := hω.1

theorem IsDiscreteAp.one_le (hω : IsDiscreteAp p ω) : 1 ≤ p := hω.2.1

theorem IsDiscreteAp.char_lt_top (hω : IsDiscreteAp p ω) : discreteApChar p ω < ⊤ := hω.2.2

theorem isDiscreteAp_one_iff : IsDiscreteAp 1 ω ↔ IsDiscreteA1 ω := by simp

theorem IsDiscreteAp.isDiscreteAInfty (hω : IsDiscreteAp p ω) : IsDiscreteAInfty ω :=
  ⟨p, hω.one_le, hω⟩

theorem IsDiscreteA1.isDiscreteAInfty (hω : IsDiscreteA1 ω) : IsDiscreteAInfty ω :=
  (isDiscreteAp_one_iff.mpr hω).isDiscreteAInfty

theorem discreteA1Term_le_iff {J : Finset ℤ} {C : ℝ≥0∞} :
    discreteA1Term ω J ≤ C ↔
      ∀ k ∈ J, ENNReal.ofReal ((discreteWeightSum ω J / (J.card : ℝ)) / ω k) ≤ C := by
  rw [discreteA1Term_def]; simp only [iSup_le_iff]

theorem discreteA1Char_le_iff {C : ℝ≥0∞} :
    discreteA1Char ω ≤ C ↔ ∀ J : Finset ℤ, IsDiscreteInterval J →
      ∀ k ∈ J, ENNReal.ofReal ((discreteWeightSum ω J / (J.card : ℝ)) / ω k) ≤ C := by
  rw [discreteA1Char_def]; simp only [iSup_le_iff, discreteA1Term_le_iff]

theorem discreteApChar_le_iff (hp : 1 < p) {C : ℝ≥0∞} :
    discreteApChar p ω ≤ C ↔ ∀ J : Finset ℤ, IsDiscreteInterval J → discreteApTerm p ω J ≤ C := by
  rw [discreteApChar_of_one_lt hp]; simp only [iSup_le_iff]

/-- For any positive discrete weight and nonempty `J`, `1 ≤ discreteA1Term ω J`. -/
theorem one_le_discreteA1Term (hω : IsDiscreteWeight ω) {J : Finset ℤ} (hJ : J.Nonempty) :
    1 ≤ discreteA1Term ω J := by
  obtain ⟨k₀, hk₀, hmin⟩ := J.exists_min_image ω hJ
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hr : 1 ≤ (discreteWeightSum ω J / (J.card : ℝ)) / ω k₀ := by
    rw [one_le_div (hω.pos k₀), le_div_iff₀ hcard, mul_comm, discreteWeightSum_def, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum hmin
  exact (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal hr)).trans
    (discreteA1Term_le_iff.mp (le_refl (discreteA1Term ω J)) k₀ hk₀)

/-- For `1 < p`, any positive discrete weight, and nonempty `J`, `1 ≤ discreteApTerm p ω J`. -/
theorem one_le_discreteApTerm (hp : 1 < p) (hω : IsDiscreteWeight ω) {J : Finset ℤ}
    (hJ : J.Nonempty) : 1 ≤ discreteApTerm p ω J := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hW := hω.discreteWeightSum_nonneg J
  have hS : 0 ≤ ∑ k ∈ J, (ω k) ^ (-(1 / (p - 1))) :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
  have hhol := sum_abs_le_rpow_mul_inv_weight hp (J := J) (fun k _ ↦ hω.pos k) (fun _ ↦ (1 : ℝ))
  simp only [abs_one, Real.one_rpow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← discreteWeightSum_def ω J] at hhol
  have hpow := Real.rpow_le_rpow hcard.le hhol hp0.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hW, ← Real.rpow_mul hS,
    one_div_mul_cancel hp0.ne', Real.rpow_one, show (1 - 1 / p) * p = p - 1 by field_simp] at hpow
  rw [discreteApTerm_def, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal <| by
    rwa [Real.div_rpow hS hcard.le, div_mul_div_comm, ← rpow_eq_mul_rpow_sub_one hcard p,
      one_le_div (Real.rpow_pos_of_pos hcard p)]

/-- Every positive discrete weight satisfies `1 ≤ discreteA1Char ω`. -/
theorem one_le_discreteA1Char (hω : IsDiscreteWeight ω) : 1 ≤ discreteA1Char ω :=
  (one_le_discreteA1Term hω (Finset.singleton_nonempty 0)).trans
    (le_iSup₂ (f := fun J (_ : IsDiscreteInterval J) ↦ discreteA1Term ω J)
      {0} (isDiscreteInterval_singleton 0))

/-- Every positive discrete weight satisfies `1 ≤ discreteApChar p ω` for all `1 ≤ p`. -/
theorem one_le_discreteApChar (hp : 1 ≤ p) (hω : IsDiscreteWeight ω) : 1 ≤ discreteApChar p ω := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · rw [discreteApChar_one]; exact one_le_discreteA1Char hω
  · exact (one_le_discreteApTerm hp' hω (Finset.singleton_nonempty 0)).trans
      ((discreteApChar_le_iff hp').mp (le_refl (discreteApChar p ω)) {0}
        (isDiscreteInterval_singleton 0))

theorem one_le_discreteA1Norm (hω : IsDiscreteA1 ω) : 1 ≤ discreteA1Norm ω := by
  simpa [discreteA1Norm_def] using
    ENNReal.toReal_mono hω.char_lt_top.ne (one_le_discreteA1Char hω.isDiscreteWeight)

theorem one_le_discreteApNorm (hω : IsDiscreteAp p ω) : 1 ≤ discreteApNorm p ω := by
  simpa [discreteApNorm_def] using
    ENNReal.toReal_mono hω.char_lt_top.ne (one_le_discreteApChar hω.one_le hω.isDiscreteWeight)

/-- Pointwise `A₁` averaging inequality on any discrete interval `J ⊂ ℤ`. -/
theorem IsDiscreteA1.avg_le_norm_mul (hω : IsDiscreteA1 ω) {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) {k : ℤ} (hk : k ∈ J) :
    discreteWeightSum ω J / (J.card : ℝ) ≤ discreteA1Norm ω * ω k := by
  have hW := hω.isDiscreteWeight.discreteWeightSum_nonneg J; have hk0 := hω.isDiscreteWeight.pos k
  have h := ENNReal.toReal_mono hω.char_lt_top.ne
    (discreteA1Char_le_iff.mp (le_refl (discreteA1Char ω)) J hJ k hk)
  rw [ENNReal.toReal_ofReal (by positivity), ← discreteA1Norm_def] at h
  exact (div_le_iff₀ hk0).mp h

/-- Pairing inequality on any discrete interval `J ⊂ ℤ` for `ω ∈ Aₚ(ℤ)` with `1 < p`. -/
theorem IsDiscreteAp.pairing_le_norm (hω : IsDiscreteAp p ω) (hp : 1 < p)
    {J : Finset ℤ} (hJ : IsDiscreteInterval J) :
    (discreteWeightSum ω J / (J.card : ℝ)) *
      ((∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ)) ^ (p - 1) ≤ discreteApNorm p ω := by
  have hW := hω.isDiscreteWeight.discreteWeightSum_nonneg J
  have hS : 0 ≤ ∑ k ∈ J, (ω k) ^ (-(1 / (p - 1))) :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.isDiscreteWeight.nonneg k) _
  have h := ENNReal.toReal_mono hω.char_lt_top.ne
    ((discreteApChar_le_iff hp).mp (le_refl (discreteApChar p ω)) J hJ)
  rwa [discreteApTerm_def, ENNReal.toReal_ofReal (by positivity), ← discreteApNorm_def] at h

theorem discreteA1Char_const {c : ℝ} (hc : 0 < c) : discreteA1Char (fun _ ↦ c) = 1 :=
  le_antisymm (discreteA1Char_le_iff.mpr fun J hJ _ _ ↦ by
    have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    rw [discreteWeightSum_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hcard.ne',
      div_self hc.ne', ENNReal.ofReal_one]) (one_le_discreteA1Char fun _ ↦ hc)

theorem discreteApChar_const (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) :
    discreteApChar p (fun _ ↦ c) = 1 := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · rw [discreteApChar_one]; exact discreteA1Char_const hc
  · refine le_antisymm ((discreteApChar_le_iff hp').mpr fun J hJ ↦ ?_)
      (one_le_discreteApChar hp fun _ ↦ hc)
    have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    rw [discreteApTerm_def, discreteWeightSum_def]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']
    rw [← Real.rpow_mul hc.le, neg_mul, one_div_mul_cancel (sub_ne_zero.mpr hp'.ne'),
      Real.rpow_neg_one, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]

/-- Every positive constant sequence belongs to `A₁(ℤ)`. -/
theorem isDiscreteA1_const {c : ℝ} (hc : 0 < c) : IsDiscreteA1 (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, by rw [discreteA1Char_const hc]; exact ENNReal.one_lt_top⟩

/-- Every positive constant sequence belongs to `Aₚ(ℤ)` for every `1 ≤ p`. -/
theorem isDiscreteAp_const (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) : IsDiscreteAp p (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, hp, by rw [discreteApChar_const hp hc]; exact ENNReal.one_lt_top⟩

theorem isDiscreteA1_const_one : IsDiscreteA1 (fun _ : ℤ ↦ (1 : ℝ)) :=
  isDiscreteA1_const zero_lt_one

theorem isDiscreteAp_const_one (hp : 1 ≤ p) : IsDiscreteAp p (fun _ : ℤ ↦ (1 : ℝ)) :=
  isDiscreteAp_const hp zero_lt_one

theorem isDiscreteAInfty_const_one : IsDiscreteAInfty (fun _ : ℤ ↦ (1 : ℝ)) :=
  isDiscreteA1_const_one.isDiscreteAInfty

end DiscreteIntAPI

/-! ### 2. Discrete Muckenhoupt Characteristics and Classes on `ℕ` -/

/-- Local discrete `A₁` ratio on `J : Finset ℕ` in `ℝ≥0∞`. -/
noncomputable def natDiscreteA1Term (ω : ℕ → ℝ) (J : Finset ℕ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (_ : k ∈ J), ENNReal.ofReal ((natDiscreteWeightSum ω J / (J.card : ℝ)) / ω k)

/-- Local discrete `Aₚ` pairing functional on `J : Finset ℕ` in `ℝ≥0∞`. -/
noncomputable def natDiscreteApTerm (p : ℝ) (ω : ℕ → ℝ) (J : Finset ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((natDiscreteWeightSum ω J / (J.card : ℝ)) *
    ((∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ)) ^ (p - 1))

/-- The `ℝ≥0∞`-valued discrete Muckenhoupt `A₁(ℕ)` characteristic. -/
noncomputable def natDiscreteA1Char (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ (J : Finset ℕ) (_ : IsNatDiscreteInterval J), natDiscreteA1Term ω J

/-- The unified `ℝ≥0∞`-valued discrete Muckenhoupt `Aₚ(ℕ)` characteristic for `1 ≤ p < ∞`. -/
noncomputable def natDiscreteApChar (p : ℝ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  if p = 1 then natDiscreteA1Char ω
  else ⨆ (J : Finset ℕ) (_ : IsNatDiscreteInterval J), natDiscreteApTerm p ω J

/-- The real-valued discrete Muckenhoupt `A₁(ℕ)` norm. -/
noncomputable def natDiscreteA1Norm (ω : ℕ → ℝ) : ℝ := (natDiscreteA1Char ω).toReal

/-- The real-valued discrete Muckenhoupt `Aₚ(ℕ)` norm. -/
noncomputable def natDiscreteApNorm (p : ℝ) (ω : ℕ → ℝ) : ℝ := (natDiscreteApChar p ω).toReal

/-- Discrete Muckenhoupt class `A₁(ℕ)`. -/
def IsNatDiscreteA1 (ω : ℕ → ℝ) : Prop := IsNatDiscreteWeight ω ∧ natDiscreteA1Char ω < ⊤

/-- Discrete Muckenhoupt class `Aₚ(ℕ)` for `1 ≤ p < ∞`. -/
def IsNatDiscreteAp (p : ℝ) (ω : ℕ → ℝ) : Prop :=
  IsNatDiscreteWeight ω ∧ 1 ≤ p ∧ natDiscreteApChar p ω < ⊤

/-- Discrete Muckenhoupt class `A_∞(ℕ) = ⋃_{1 ≤ p < ∞} Aₚ(ℕ)`. -/
def IsNatDiscreteAInfty (ω : ℕ → ℝ) : Prop := ∃ p : ℝ, 1 ≤ p ∧ IsNatDiscreteAp p ω

section DiscreteNatAPI
variable {p : ℝ} {ω : ℕ → ℝ}

theorem natDiscreteA1Term_def (ω : ℕ → ℝ) (J : Finset ℕ) :
    natDiscreteA1Term ω J = ⨆ (k : ℕ) (_ : k ∈ J),
      ENNReal.ofReal ((natDiscreteWeightSum ω J / (J.card : ℝ)) / ω k) := rfl

theorem natDiscreteApTerm_def (p : ℝ) (ω : ℕ → ℝ) (J : Finset ℕ) :
    natDiscreteApTerm p ω J = ENNReal.ofReal ((natDiscreteWeightSum ω J / (J.card : ℝ)) *
      ((∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ)) ^ (p - 1)) := rfl

theorem natDiscreteA1Char_def (ω : ℕ → ℝ) :
    natDiscreteA1Char ω =
      ⨆ (J : Finset ℕ) (_ : IsNatDiscreteInterval J), natDiscreteA1Term ω J := rfl

theorem natDiscreteApChar_def (p : ℝ) (ω : ℕ → ℝ) :
    natDiscreteApChar p ω = if p = 1 then natDiscreteA1Char ω
      else ⨆ (J : Finset ℕ) (_ : IsNatDiscreteInterval J), natDiscreteApTerm p ω J := rfl

@[simp] theorem natDiscreteApChar_one (ω : ℕ → ℝ) :
    natDiscreteApChar 1 ω = natDiscreteA1Char ω := by simp [natDiscreteApChar_def]

@[simp] theorem natDiscreteApChar_of_one_lt (hp : 1 < p) (ω : ℕ → ℝ) :
    natDiscreteApChar p ω =
      ⨆ (J : Finset ℕ) (_ : IsNatDiscreteInterval J), natDiscreteApTerm p ω J := by
  simp [natDiscreteApChar_def, hp.ne']

theorem natDiscreteA1Norm_def (ω : ℕ → ℝ) : natDiscreteA1Norm ω = (natDiscreteA1Char ω).toReal :=
  rfl

theorem natDiscreteApNorm_def (p : ℝ) (ω : ℕ → ℝ) :
    natDiscreteApNorm p ω = (natDiscreteApChar p ω).toReal := rfl

@[simp, grind =] theorem isNatDiscreteA1_iff :
    IsNatDiscreteA1 ω ↔ IsNatDiscreteWeight ω ∧ natDiscreteA1Char ω < ⊤ := Iff.rfl

@[simp, grind =] theorem isNatDiscreteAp_iff :
    IsNatDiscreteAp p ω ↔ IsNatDiscreteWeight ω ∧ 1 ≤ p ∧ natDiscreteApChar p ω < ⊤ := Iff.rfl

@[simp, grind =] theorem isNatDiscreteAInfty_iff :
    IsNatDiscreteAInfty ω ↔ ∃ p : ℝ, 1 ≤ p ∧ IsNatDiscreteAp p ω := Iff.rfl

theorem IsNatDiscreteA1.isNatDiscreteWeight (hω : IsNatDiscreteA1 ω) : IsNatDiscreteWeight ω :=
  hω.1

theorem IsNatDiscreteAp.isNatDiscreteWeight (hω : IsNatDiscreteAp p ω) : IsNatDiscreteWeight ω :=
  hω.1

theorem IsNatDiscreteAp.one_le (hω : IsNatDiscreteAp p ω) : 1 ≤ p := hω.2.1

theorem isNatDiscreteAp_one_iff : IsNatDiscreteAp 1 ω ↔ IsNatDiscreteA1 ω := by simp

theorem IsNatDiscreteAp.isNatDiscreteAInfty (hω : IsNatDiscreteAp p ω) : IsNatDiscreteAInfty ω :=
  ⟨p, hω.one_le, hω⟩

theorem natDiscreteA1Char_le_iff {C : ℝ≥0∞} :
    natDiscreteA1Char ω ≤ C ↔ ∀ J : Finset ℕ, IsNatDiscreteInterval J →
      ∀ k ∈ J, ENNReal.ofReal ((natDiscreteWeightSum ω J / (J.card : ℝ)) / ω k) ≤ C := by
  rw [natDiscreteA1Char_def]; simp only [iSup_le_iff, natDiscreteA1Term_def]

theorem natDiscreteApChar_le_iff (hp : 1 < p) {C : ℝ≥0∞} :
    natDiscreteApChar p ω ≤ C ↔
      ∀ J : Finset ℕ, IsNatDiscreteInterval J → natDiscreteApTerm p ω J ≤ C := by
  rw [natDiscreteApChar_of_one_lt hp]; simp only [iSup_le_iff]

/-- Restriction of a `ℤ`-weight to `ℕ` cannot increase the discrete Muckenhoupt characteristic. -/
theorem natDiscreteApChar_comp_natCast_le (hp : 1 ≤ p) (w : ℤ → ℝ) :
    natDiscreteApChar p (fun k : ℕ ↦ w k) ≤ discreteApChar p w := by
  have hmap : ∀ {J : Finset ℕ}, IsNatDiscreteInterval J →
      IsDiscreteInterval (J.map (Nat.castEmbedding : ℕ ↪ ℤ)) := by
    rintro J ⟨a, b, hab, rfl⟩
    refine ⟨a, b, Int.ofNat_le.mpr hab, Finset.ext fun k ↦ ?_⟩
    simp only [Finset.mem_map, Finset.mem_Icc, Nat.castEmbedding_apply]
    exact ⟨fun ⟨m, hm, hmk⟩ ↦ hmk ▸ ⟨Int.ofNat_le.mpr hm.1, Int.ofNat_le.mpr hm.2⟩,
      fun ⟨ha, hb⟩ ↦ ⟨k.toNat, ⟨by omega, by omega⟩, by omega⟩⟩
  have hsum : ∀ J : Finset ℕ, discreteWeightSum w (J.map (Nat.castEmbedding : ℕ ↪ ℤ)) =
      natDiscreteWeightSum (fun k : ℕ ↦ w k) J := fun J ↦ by
    rw [discreteWeightSum_def, natDiscreteWeightSum_def, Finset.sum_map]; rfl
  rcases eq_or_lt_of_le hp with rfl | hp'
  · rw [natDiscreteApChar_one, discreteApChar_one, natDiscreteA1Char_le_iff]
    exact fun J hJ k hk ↦ by
      simpa [hsum, Finset.card_map] using discreteA1Char_le_iff.mp
        (le_refl (discreteA1Char w)) _ (hmap hJ) (k : ℤ) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
  · rw [natDiscreteApChar_le_iff hp']
    exact fun J hJ ↦ by
      simpa [discreteApTerm_def, natDiscreteApTerm_def, hsum, Finset.card_map, Finset.sum_map]
        using (discreteApChar_le_iff hp').mp (le_refl (discreteApChar p w)) _ (hmap hJ)

theorem one_le_natDiscreteApChar (hp : 1 ≤ p) (hω : IsNatDiscreteWeight ω) :
    1 ≤ natDiscreteApChar p ω := by
  have h0 := hω.pos 0
  rcases eq_or_lt_of_le hp with rfl | hp'
  · rw [natDiscreteApChar_one]
    simpa [natDiscreteWeightSum_singleton, div_self h0.ne'] using
      natDiscreteA1Char_le_iff.mp (le_refl (natDiscreteA1Char ω)) {0}
        (isNatDiscreteInterval_singleton 0) 0 (Finset.mem_singleton_self 0)
  · have h := (natDiscreteApChar_le_iff hp').mp (le_refl (natDiscreteApChar p ω)) {0}
      (isNatDiscreteInterval_singleton 0)
    rwa [natDiscreteApTerm_def, natDiscreteWeightSum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one, Finset.sum_singleton, div_one, ← Real.rpow_mul h0.le, neg_mul,
      one_div_mul_cancel (sub_ne_zero.mpr hp'.ne'), Real.rpow_neg_one,
      mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one] at h

theorem isNatDiscreteAp_const (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) : IsNatDiscreteAp p (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, hp, ((natDiscreteApChar_comp_natCast_le hp (fun _ ↦ c)).trans_eq
    (discreteApChar_const hp hc)).trans_lt ENNReal.one_lt_top⟩

theorem IsNatDiscreteA1.avg_le_norm_mul (hω : IsNatDiscreteA1 ω) {J : Finset ℕ}
    (hJ : IsNatDiscreteInterval J) {k : ℕ} (hk : k ∈ J) :
    natDiscreteWeightSum ω J / (J.card : ℝ) ≤ natDiscreteA1Norm ω * ω k := by
  have hW := hω.isNatDiscreteWeight.natDiscreteWeightSum_nonneg J
  have hk0 := hω.isNatDiscreteWeight.pos k
  have h := ENNReal.toReal_mono hω.2.ne
    (natDiscreteA1Char_le_iff.mp (le_refl (natDiscreteA1Char ω)) J hJ k hk)
  rw [ENNReal.toReal_ofReal (by positivity), ← natDiscreteA1Norm_def] at h
  exact (div_le_iff₀ hk0).mp h

theorem IsNatDiscreteAp.pairing_le_norm (hω : IsNatDiscreteAp p ω) (hp : 1 < p)
    {J : Finset ℕ} (hJ : IsNatDiscreteInterval J) :
    (natDiscreteWeightSum ω J / (J.card : ℝ)) *
      ((∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ)) ^ (p - 1) ≤
      natDiscreteApNorm p ω := by
  have hW := hω.isNatDiscreteWeight.natDiscreteWeightSum_nonneg J
  have hS : 0 ≤ ∑ k ∈ J, (ω k) ^ (-(1 / (p - 1))) :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.isNatDiscreteWeight.nonneg k) _
  have h := ENNReal.toReal_mono hω.2.2.ne
    ((natDiscreteApChar_le_iff hp).mp (le_refl (natDiscreteApChar p ω)) J hJ)
  rwa [natDiscreteApTerm_def, ENNReal.toReal_ofReal (by positivity), ← natDiscreteApNorm_def] at h

end DiscreteNatAPI

private lemma exists_two_pow_div_rpow_gt (p C : ℝ) :
    ∃ n : ℕ, C < (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ p := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_const_div_const_pow_of_one_lt ⌈p⌉₊ one_lt_two)) (1 / (2 * max C 1)) (by positivity)
  have hlt := hN (N + 1) (Nat.le_succ N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one, pow_succ,
    mul_comm ((2 : ℝ) ^ N) 2, div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  have hrpow : ((N : ℝ) + 1) ^ p ≤ ((N : ℝ) + 1) ^ ⌈p⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (Nat.le_ceil p)
  have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
  exact ⟨N, (lt_div_iff₀ hpos).mpr (((mul_le_mul_of_nonneg_right (le_max_left C 1) hpos.le).trans
    (mul_le_mul_of_nonneg_left hrpow (zero_le_one.trans (le_max_right C 1)))).trans_lt
    (by linarith))⟩

/-- Non-tautology witness on `ℕ`: `k ↦ 2^k` does not belong to `Aₚ(ℕ)` for any `1 ≤ p`. -/
theorem not_isNatDiscreteAp_two_pow {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsNatDiscreteAp p (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  intro hAp
  obtain ⟨n, hn⟩ := exists_two_pow_div_rpow_gt p (natDiscreteApNorm p (fun k : ℕ ↦ (2 : ℝ) ^ k))
  let J : Finset ℕ := Finset.Icc 0 n
  have hJ := isNatDiscreteInterval_Icc (Nat.zero_le n)
  have hcard : (J.card : ℝ) = (n : ℝ) + 1 := by rw [Nat.card_Icc]; push_cast; ring
  have h0J : (0 : ℕ) ∈ J := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩
  have hsum_ge : (2 : ℝ) ^ n ≤ natDiscreteWeightSum (fun k : ℕ ↦ (2 : ℝ) ^ k) J :=
    (natDiscreteWeightSum_def _ J).symm ▸ Finset.single_le_sum (f := fun k : ℕ ↦ (2 : ℝ) ^ k)
      (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨Nat.zero_le n, le_rfl⟩)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases eq_or_lt_of_le hp with rfl | hp'
  · have hbd := (isNatDiscreteAp_one_iff.mp hAp).avg_le_norm_mul hJ h0J
    rw [hcard, pow_zero, mul_one, natDiscreteA1Norm_def, ← natDiscreteApChar_one,
      ← natDiscreteApNorm_def] at hbd
    rw [Real.rpow_one] at hn; linarith [div_le_div_of_nonneg_right hsum_ge hpos.le]
  · have hbd := hAp.pairing_le_norm hp' hJ; rw [hcard] at hbd
    have hS_ge : (1 : ℝ) ≤ ∑ k ∈ J, ((2 : ℝ) ^ k) ^ (-(1 / (p - 1))) := by
      simpa [pow_zero] using Finset.single_le_sum
        (f := fun k : ℕ ↦ ((2 : ℝ) ^ k) ^ (-(1 / (p - 1))))
        (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) h0J
    have hprod : (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ p =
        ((2 : ℝ) ^ n / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) ^ (p - 1) := by
      rw [Real.div_rpow zero_le_one hpos.le, Real.one_rpow, div_mul_div_comm, mul_one,
        rpow_eq_mul_rpow_sub_one hpos p]
    linarith [mul_le_mul (div_le_div_of_nonneg_right hsum_ge hpos.le)
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hS_ge hpos.le)
        (sub_nonneg.mpr hp'.le)) (by positivity)
      (div_nonneg (hAp.isNatDiscreteWeight.natDiscreteWeightSum_nonneg J) hpos.le)]

/-- Non-tautology witness on `ℤ`: `k ↦ 2^k` does not belong to `Aₚ(ℤ)` for any `1 ≤ p`. -/
theorem not_isDiscreteAp_two_zpow {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsDiscreteAp p (fun k : ℤ ↦ (2 : ℝ) ^ k) := fun hAp ↦
  not_isNatDiscreteAp_two_pow hp ⟨fun k ↦ pow_pos two_pos k, hp, by
    have h := natDiscreteApChar_comp_natCast_le hp (fun k : ℤ ↦ (2 : ℝ) ^ k)
    simp only [zpow_natCast] at h; exact h.trans_lt hAp.char_lt_top⟩

theorem not_isDiscreteA1_two_zpow : ¬ IsDiscreteA1 (fun k : ℤ ↦ (2 : ℝ) ^ k) := by
  rw [← isDiscreteAp_one_iff]; exact not_isDiscreteAp_two_zpow le_rfl

theorem not_isDiscreteAInfty_two_zpow : ¬ IsDiscreteAInfty (fun k : ℤ ↦ (2 : ℝ) ^ k) :=
  fun ⟨_, hp, hAp⟩ ↦ not_isDiscreteAp_two_zpow hp hAp

/-! ### 3. Core Characterizations, Monotonicity, and Conjugate Duality -/

/-- Characterization of `IsDiscreteA1` via pointwise bounds on `(|J|⁻¹ ∑_{j ∈ J} ω(j)) · ω(k)⁻¹`. -/
theorem isDiscreteA1_iff_max_inv {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteA1 ω ↔ ∃ C : ℝ, 0 < C ∧ ∀ J : Finset ℤ, IsDiscreteInterval J →
      ∀ k ∈ J, (discreteWeightSum ω J / (J.card : ℝ)) * (ω k)⁻¹ ≤ C :=
  ⟨fun hA1 ↦ ⟨discreteA1Norm ω, zero_lt_one.trans_le (one_le_discreteA1Norm hA1),
      fun J hJ k hk ↦ by
        rw [← div_eq_mul_inv, div_le_iff₀ (hω.pos k)]; exact hA1.avg_le_norm_mul hJ hk⟩,
    fun ⟨C, _, hC⟩ ↦ ⟨hω, lt_of_le_of_lt (b := ENNReal.ofReal C)
      (discreteA1Char_le_iff.mpr fun J hJ k hk ↦
        ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv]; exact hC J hJ k hk))
      ENNReal.ofReal_lt_top⟩⟩

/-- Characterization of `IsDiscreteA1` via the `ℓ^∞(J)` norm `max_{k ∈ J} |ω(k)⁻¹|`. -/
theorem isDiscreteA1_iff_sup'_inv {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteA1 ω ↔ ∃ C : ℝ, 0 < C ∧ ∀ (J : Finset ℤ) (hJ : IsDiscreteInterval J),
      (discreteWeightSum ω J / (J.card : ℝ)) * J.sup' hJ.nonempty (fun k ↦ |(ω k)⁻¹|) ≤ C := by
  rw [isDiscreteA1_iff_max_inv hω]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ⟨fun h J hJ ↦ ?_, fun h J hJ k hk ↦ ?_⟩
  · have havg : 0 < discreteWeightSum ω J / (J.card : ℝ) :=
      div_pos (hω.discreteWeightSum_pos hJ.nonempty) (Nat.cast_pos.mpr hJ.card_pos)
    rw [← le_div_iff₀' havg, Finset.sup'_le_iff]
    exact fun k hk ↦ by
      rw [abs_of_pos (inv_pos.mpr (hω.pos k)), le_div_iff₀' havg]; exact h J hJ k hk
  · refine (mul_le_mul_of_nonneg_left ?_ (div_nonneg (hω.discreteWeightSum_nonneg J)
      (Nat.cast_nonneg _))).trans (h J hJ)
    rw [← abs_of_pos (inv_pos.mpr (hω.pos k))]; exact Finset.le_sup' (fun j ↦ |(ω j)⁻¹|) hk

/-- Quantitative weighted `ℓ^p` averaging inequality for `ω ∈ Aₚ(ℤ)` (`1 < p`). -/
theorem avg_abs_le_apNorm_rpow_mul_weighted_avg {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ}
    (hω : IsDiscreteAp p ω) {J : Finset ℤ} (hJ : IsDiscreteInterval J) (x : ℤ → ℝ) :
    (∑ k ∈ J, |x k|) / (J.card : ℝ) ≤ discreteApNorm p ω ^ (1 / p) *
      ((∑ k ∈ J, |x k| ^ p * ω k) / discreteWeightSum ω J) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hW : 0 < discreteWeightSum ω J := hω.isDiscreteWeight.discreteWeightSum_pos hJ.nonempty
  have hX : 0 ≤ ∑ k ∈ J, |x k| ^ p * ω k := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hω.isDiscreteWeight.nonneg k)
  have hS : 0 ≤ ∑ k ∈ J, (ω k) ^ (-(1 / (p - 1))) :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.isDiscreteWeight.nonneg k) _
  have hpair := Real.rpow_le_rpow (by positivity) (hω.pairing_le_norm hp hJ)
    (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    show (p - 1) * (1 / p) = 1 - 1 / p by field_simp] at hpair
  refine ((div_le_div_of_nonneg_right
      (sum_abs_le_rpow_mul_inv_weight hp (J := J) (fun k _ ↦ hω.isDiscreteWeight.pos k) x)
      hcard.le).trans_eq ?_).trans (mul_le_mul_of_nonneg_right hpair (by positivity))
  rw [Real.div_rpow hW.le hcard.le, Real.div_rpow hS hcard.le, Real.div_rpow hX hW.le]
  have hWne : discreteWeightSum ω J ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hW _).ne'
  have hcs : (J.card : ℝ) ^ (1 / p) * (J.card : ℝ) ^ ((p - 1) / p) = (J.card : ℝ) := by
    rw [← Real.rpow_add hcard, show 1 / p + (p - 1) / p = 1 by field_simp; ring, Real.rpow_one]
  field_simp; rw [mul_assoc _ ((J.card : ℝ) ^ (1 / p)), hcs]

/-- Weighted `ℓ^p` averaging characterization of `IsDiscreteAp` for `1 < p`. -/
theorem isDiscreteAp_iff_avg_le_weighted_lp {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ}
    (hω : IsDiscreteWeight ω) :
    IsDiscreteAp p ω ↔ ∃ C : ℝ, 0 < C ∧ ∀ (J : Finset ℤ) (x : ℤ → ℝ),
      IsDiscreteInterval J → MemDiscreteWeightedLp p ω x →
        (∑ k ∈ J, |x k|) / (J.card : ℝ) ≤
          C * ((∑ k ∈ J, |x k| ^ p * ω k) / discreteWeightSum ω J) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨fun hAp ↦ ⟨discreteApNorm p ω ^ (1 / p),
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_discreteApNorm hAp)) _,
    fun J x hJ _ ↦ avg_abs_le_apNorm_rpow_mul_weighted_avg hp hAp hJ x⟩, fun ⟨C, hCpos, hC⟩ ↦
      ⟨hω, hp.le, lt_of_le_of_lt (b := ENNReal.ofReal (C ^ p))
        ((discreteApChar_le_iff hp).mpr fun J hJ ↦ ?_) ENNReal.ofReal_lt_top⟩⟩
  let x : ℤ → ℝ := fun k ↦ if k ∈ J then (ω k) ^ (-(1 / (p - 1))) else 0
  have hxmem : MemDiscreteWeightedLp p ω x := by
    rw [memDiscreteWeightedLp_def, discreteWeightedLpENorm_def, tsum_eq_sum (s := J) fun k hk ↦ by
      simp [x, hk, Real.zero_rpow hp0.ne']]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  set S : ℝ := ∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))
  have hS : 0 < S := Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hω.pos k) _) hJ.nonempty
  have hW : 0 < discreteWeightSum ω J := hω.discreteWeightSum_pos hJ.nonempty
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hsum1 : ∑ k ∈ J, |x k| = S := Finset.sum_congr rfl fun k hk ↦ by
    simp [x, hk, abs_of_pos (Real.rpow_pos_of_pos (hω.pos k) _)]
  have hsum2 : ∑ k ∈ J, |x k| ^ p * ω k = S := Finset.sum_congr rfl fun k hk ↦ by
    simp only [x, hk, ↓reduceIte, abs_of_pos (Real.rpow_pos_of_pos (hω.pos k) _)]
    rw [← Real.rpow_mul (hω.nonneg k), show -(1 / (p - 1)) * p = -(1 / (p - 1)) - 1 by
      have : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'; field_simp; ring,
      Real.rpow_sub (hω.pos k), Real.rpow_one, div_mul_cancel₀ _ (hω.pos k).ne']
  have htest := hC J x hJ hxmem; rw [hsum1, hsum2] at htest
  have hpow := Real.rpow_le_rpow (by positivity) htest hp0.le
  rw [Real.div_rpow hS.le hcard.le, Real.mul_rpow hCpos.le (by positivity),
    ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one,
    div_le_iff₀ (Real.rpow_pos_of_pos hcard p)] at hpow
  have h1 := mul_le_mul_of_nonneg_left hpow hW.le
  rw [rpow_eq_mul_rpow_sub_one hS p,
    show discreteWeightSum ω J * (C ^ p * (S / discreteWeightSum ω J) * (J.card : ℝ) ^ p) =
      C ^ p * (J.card : ℝ) ^ p * S by field_simp] at h1
  rw [discreteApTerm_def]
  exact ENNReal.ofReal_le_ofReal <| by
    rw [Real.div_rpow hS.le hcard.le, div_mul_div_comm, ← rpow_eq_mul_rpow_sub_one hcard p,
      div_le_iff₀ (Real.rpow_pos_of_pos hcard p)]
    exact le_of_mul_le_mul_right (by linarith) hS

/-- Monotonicity of the discrete Muckenhoupt characteristic in `p`: `[ω]_{A_{p₂}} ≤ [ω]_{A_{p₁}}`
for `1 ≤ p₁ ≤ p₂`. -/
theorem discreteApChar_le_of_le {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) {p₁ p₂ : ℝ}
    (hp₁ : 1 ≤ p₁) (hle : p₁ ≤ p₂) : discreteApChar p₂ ω ≤ discreteApChar p₁ ω := by
  rcases eq_or_lt_of_le hle with rfl | hlt; · exact le_rfl
  have hp₂ : 1 < p₂ := hp₁.trans_lt hlt
  rw [discreteApChar_le_iff hp₂]; intro J hJ
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hW : 0 ≤ discreteWeightSum ω J := hω.discreteWeightSum_nonneg J
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁'
  · rw [discreteApChar_one]
    obtain ⟨k₀, hk₀, hmin⟩ := J.exists_min_image ω hJ.nonempty
    have hsum_le : ∑ k ∈ J, (ω k) ^ (-(1 / (p₂ - 1))) ≤
        (J.card : ℝ) * (ω k₀) ^ (-(1 / (p₂ - 1))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow_of_nonpos (hω.pos k₀) (hmin k hk)
        (neg_nonpos.mpr (one_div_nonneg.mpr (sub_nonneg.mpr hp₂.le)))
    have havg := Real.rpow_le_rpow
      (div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _) hcard.le)
      ((div_le_iff₀ hcard).mpr (by linarith)) (sub_nonneg.mpr hp₂.le)
    rw [← Real.rpow_mul (hω.nonneg k₀), neg_mul, one_div_mul_cancel (sub_ne_zero.mpr hp₂.ne'),
      Real.rpow_neg_one] at havg
    exact (ENNReal.ofReal_le_ofReal <| by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left havg (div_nonneg hW hcard.le)).trans
      (discreteA1Char_le_iff.mp (le_refl (discreteA1Char ω)) J hJ k₀ hk₀)
  · set r : ℝ := (p₂ - 1) / (p₁ - 1)
    have hr1 : 1 < r := by rw [one_lt_div (sub_pos.mpr hp₁')]; linarith
    have h1ne : p₁ - 1 ≠ 0 := sub_ne_zero.mpr hp₁'.ne'
    have h2ne : p₂ - 1 ≠ 0 := sub_ne_zero.mpr hp₂.ne'
    let a : ℤ → ℝ := fun k ↦ (ω k) ^ (-(1 / (p₂ - 1)))
    have ha_pos : ∀ k, 0 < a k := fun k ↦ Real.rpow_pos_of_pos (hω.pos k) _
    have hhol := sum_abs_mul_weight_le_rpow_mul_weightSum hr1 (ω := fun _ ↦ (1 : ℝ)) (J := J)
      (fun _ _ ↦ zero_le_one) a
    simp only [mul_one, discreteWeightSum_const_one] at hhol
    have hsum_ar : ∑ k ∈ J, |a k| ^ r = ∑ k ∈ J, (ω k) ^ (-(1 / (p₁ - 1))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_of_pos (ha_pos k), ← Real.rpow_mul (hω.nonneg k),
          show -(1 / (p₂ - 1)) * r = -(1 / (p₁ - 1)) by dsimp only [r]; field_simp]
    rw [Finset.sum_congr rfl (fun k _ ↦ abs_of_pos (ha_pos k)), hsum_ar] at hhol
    have hS1 : 0 ≤ ∑ k ∈ J, (ω k) ^ (-(1 / (p₁ - 1))) :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
    have hS2 : 0 ≤ ∑ k ∈ J, a k := Finset.sum_nonneg fun k _ ↦ (ha_pos k).le
    have hdiv : (∑ k ∈ J, a k) / (J.card : ℝ) ≤
        ((∑ k ∈ J, (ω k) ^ (-(1 / (p₁ - 1)))) / (J.card : ℝ)) ^ (1 / r) := by
      rw [Real.div_rpow hS1 hcard.le, div_le_iff₀ hcard]
      have hne : (J.card : ℝ) ^ (1 / r) ≠ 0 := (Real.rpow_pos_of_pos hcard _).ne'
      have hcs : (J.card : ℝ) ^ ((r - 1) / r) * (J.card : ℝ) ^ (1 / r) = (J.card : ℝ) := by
        rw [← Real.rpow_add hcard, show (r - 1) / r + 1 / r = 1 by
          have : r ≠ 0 := (zero_lt_one.trans hr1).ne'; field_simp; ring, Real.rpow_one]
      refine hhol.trans_eq ?_; field_simp; rw [mul_assoc, hcs]
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (sub_nonneg.mpr hp₂.le)
    rw [← Real.rpow_mul (by positivity),
      show 1 / r * (p₂ - 1) = p₁ - 1 by dsimp only [r]; field_simp] at hpow
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (by positivity))).trans
      ((discreteApChar_le_iff hp₁').mp (le_refl (discreteApChar p₁ ω)) J hJ)

/-- Monotonicity of `IsDiscreteAp` in the exponent: `A_{p₁}(ℤ) ⊆ A_{p₂}(ℤ)` for `1 ≤ p₁ ≤ p₂`. -/
theorem IsDiscreteAp.mono {p₁ p₂ : ℝ} {ω : ℤ → ℝ} (hω : IsDiscreteAp p₁ ω) (hle : p₁ ≤ p₂) :
    IsDiscreteAp p₂ ω :=
  ⟨hω.isDiscreteWeight, hω.one_le.trans hle,
    (discreteApChar_le_of_le hω.isDiscreteWeight hω.one_le hle).trans_lt hω.char_lt_top⟩

theorem discreteApNorm_le_of_le {p₁ p₂ : ℝ} {ω : ℤ → ℝ} (hω : IsDiscreteAp p₁ ω) (hle : p₁ ≤ p₂) :
    discreteApNorm p₂ ω ≤ discreteApNorm p₁ ω :=
  ENNReal.toReal_mono hω.char_lt_top.ne (discreteApChar_le_of_le hω.isDiscreteWeight hω.one_le hle)

theorem IsDiscreteA1.isDiscreteAp {p : ℝ} {ω : ℤ → ℝ} (hω : IsDiscreteA1 ω) (hp : 1 ≤ p) :
    IsDiscreteAp p ω := (isDiscreteAp_one_iff.mpr hω).mono hp

/-- Conjugate duality on each local `Aₚ` pairing term for `1 < p` and `q = p / (p - 1)`. -/
theorem discreteApTerm_dual {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω)
    (J : Finset ℤ) :
    discreteApTerm (p / (p - 1)) (fun k ↦ (ω k) ^ (-(1 / (p - 1)))) J =
      discreteApTerm p ω J ^ (p / (p - 1) - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
  have hq1_pos : 0 < p / (p - 1) - 1 := by rw [hq1]; positivity
  have hdual_w : ∀ k : ℤ, ((ω k) ^ (-(1 / (p - 1)))) ^ (-(1 / (p / (p - 1) - 1))) = ω k :=
    fun k ↦ by
      rw [← Real.rpow_mul (hω.nonneg k), hq1,
        show -(1 / (p - 1)) * -(1 / (1 / (p - 1))) = 1 by field_simp, Real.rpow_one]
  have hW : 0 ≤ (∑ k ∈ J, ω k) / (J.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ hω.nonneg k) (Nat.cast_nonneg _)
  have hS : 0 ≤ (∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _) (Nat.cast_nonneg _)
  rw [discreteApTerm_def, discreteApTerm_def, discreteWeightSum_def, discreteWeightSum_def,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq1_pos.le]
  congr 1; simp only [hdual_w]
  rw [Real.mul_rpow hW (by positivity), ← Real.rpow_mul hS, hq1,
    mul_one_div_cancel hp1.ne', Real.rpow_one, mul_comm]

/-- Conjugate duality of the discrete Muckenhoupt characteristic:
`[ω^{-1/(p-1)}]_{A_{p/(p-1)}} = [ω]_{A_p}^{p/(p-1) - 1}`. -/
theorem discreteApChar_dual {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    discreteApChar (p / (p - 1)) (fun k ↦ (ω k) ^ (-(1 / (p - 1)))) =
      discreteApChar p ω ^ (p / (p - 1) - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
  have hq1_pos : 0 < p / (p - 1) - 1 := sub_pos.mpr hq
  have hmul : (p / (p - 1) - 1) * (p - 1) = 1 := by field_simp; ring
  refine le_antisymm ((discreteApChar_le_iff hq).mpr fun J hJ ↦ by
      rw [discreteApTerm_dual hp hω J]
      exact ENNReal.rpow_le_rpow ((discreteApChar_le_iff hp).mp (le_refl _) J hJ) hq1_pos.le) ?_
  have h3 := ENNReal.rpow_le_rpow ((discreteApChar_le_iff hp).mpr fun J hJ ↦ by
      have h2 := ENNReal.rpow_le_rpow
        ((discreteApTerm_dual hp hω J) ▸ (discreteApChar_le_iff hq).mp (le_refl _) J hJ) hp1.le
      rwa [← ENNReal.rpow_mul, hmul, ENNReal.rpow_one] at h2) hq1_pos.le
  rwa [← ENNReal.rpow_mul, mul_comm (p - 1), hmul, ENNReal.rpow_one] at h3

/-- Conjugate duality of discrete Muckenhoupt classes (`1 < p`). -/
theorem isDiscreteAp_dual_iff {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteAp p ω ↔ IsDiscreteAp (p / (p - 1)) (fun k ↦ (ω k) ^ (-(1 / (p - 1)))) := by
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hq1_pos : 0 < p / (p - 1) - 1 := sub_pos.mpr hq
  have hσ : IsDiscreteWeight (fun k ↦ (ω k) ^ (-(1 / (p - 1)))) :=
    fun k ↦ Real.rpow_pos_of_pos (hω.pos k) _
  simp only [isDiscreteAp_iff, hω, hσ, hp.le, hq.le, true_and, discreteApChar_dual hp hω]
  refine ⟨fun hlt ↦ ENNReal.rpow_lt_top_of_nonneg hq1_pos.le hlt.ne, fun hlt ↦ by_contra fun h ↦ ?_⟩
  rw [eq_top_iff.mpr (not_lt.mp h), ENNReal.top_rpow_of_pos hq1_pos] at hlt
  exact lt_irrefl ⊤ hlt

/-! ### 4. Step-Weight Bridge to Continuous Muckenhoupt Classes on `(0, ∞)` -/

/-- Step weight on `ℝ` taking `ENNReal.ofReal (ω ⌊t⌋₊)` on `[0, ∞)` and `0` on `(-∞, 0)`. -/
noncomputable def discreteStepWeight (ω : ℕ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  if 0 ≤ t then ENNReal.ofReal (ω ⌊t⌋₊) else 0

theorem discreteStepWeight_def (ω : ℕ → ℝ) (t : ℝ) :
    discreteStepWeight ω t = if 0 ≤ t then ENNReal.ofReal (ω ⌊t⌋₊) else 0 := rfl

@[simp] theorem discreteStepWeight_of_nonneg (ω : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    discreteStepWeight ω t = ENNReal.ofReal (ω ⌊t⌋₊) := by simp [discreteStepWeight_def, ht]

@[simp] theorem discreteStepWeight_of_neg (ω : ℕ → ℝ) {t : ℝ} (ht : t < 0) :
    discreteStepWeight ω t = 0 := by simp [discreteStepWeight_def, not_le.mpr ht]

theorem discreteStepWeight_rpow {ω : ℕ → ℝ} (hω : IsNatDiscreteWeight ω) {t : ℝ} (ht : 0 ≤ t)
    (r : ℝ) : discreteStepWeight ω t ^ r = discreteStepWeight (fun k ↦ (ω k) ^ r) t := by
  rw [discreteStepWeight_of_nonneg _ ht, discreteStepWeight_of_nonneg _ ht,
    ENNReal.ofReal_rpow_of_pos (hω.pos ⌊t⌋₊)]

private lemma discreteStepWeight_ae_pos_lt_top {ω : ℕ → ℝ} (hω : IsNatDiscreteWeight ω) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))),
      0 < discreteStepWeight ω t ∧ discreteStepWeight ω t < ∞ :=
  ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
    rw [discreteStepWeight_of_nonneg ω (le_of_lt ht)]
    exact ⟨ENNReal.ofReal_pos.mpr (hω.pos ⌊t⌋₊), ENNReal.ofReal_lt_top⟩

private lemma floor_le_ceil_sub_one {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ⌊u⌋₊ ≤ ⌈v⌉₊ - 1 ∧ ((⌈v⌉₊ - 1 + 1 : ℕ) : ℝ) = (⌈v⌉₊ : ℝ) := by
  have hb1 : ((⌈v⌉₊ - 1 + 1 : ℕ) : ℝ) = (⌈v⌉₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (hu.trans_lt huv)).ne')
  exact ⟨Nat.lt_succ_iff.mp (Nat.cast_lt.mp <|
    (Nat.floor_le hu).trans_lt (huv.trans_le (hb1.symm ▸ Nat.le_ceil v))), hb1⟩

private lemma card_Icc_real {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
  rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast; ring

private lemma natDiscreteApTerm_eq_mul {p : ℝ} (hp : 1 < p) {ω : ℕ → ℝ}
    (hω : IsNatDiscreteWeight ω) (J : Finset ℕ) :
    ENNReal.ofReal (natDiscreteWeightSum ω J / (J.card : ℝ)) *
      ENNReal.ofReal (natDiscreteWeightSum (fun k ↦ (ω k) ^ (-(1 / (p - 1)))) J /
        (J.card : ℝ)) ^ (p - 1) = natDiscreteApTerm p ω J := by
  have hW := hω.natDiscreteWeightSum_nonneg J
  have hS : 0 ≤ natDiscreteWeightSum (fun k ↦ (ω k) ^ (-(1 / (p - 1)))) J :=
    natDiscreteWeightSum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hp.le),
    ← ENNReal.ofReal_mul (by positivity), natDiscreteApTerm_def, natDiscreteWeightSum_def,
    natDiscreteWeightSum_def]

private lemma setLIntegral_Ioo_discreteStepWeight (f : ℕ → ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) :
    ∫⁻ t in Set.Ioo u v, discreteStepWeight f t ∂volume = ∑ k ∈ Finset.Icc ⌊u⌋₊ (⌈v⌉₊ - 1),
      ENNReal.ofReal (f k) * volume (Set.Ioo u v ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  have ⟨_, hb1⟩ := floor_le_ceil_sub_one hu huv
  let S : ℕ → Set ℝ := fun k ↦ Set.Ioo u v ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)
  have hcover : Set.Ioo u v = ⋃ k ∈ Finset.Icc ⌊u⌋₊ (⌈v⌉₊ - 1), S k := by
    ext t; simp only [Set.mem_iUnion, Finset.mem_Icc, S, Set.mem_inter_iff, Set.mem_Ico]
    exact ⟨fun ht ↦ ⟨⌊t⌋₊, ⟨Nat.floor_mono ht.1.le, Nat.lt_succ_iff.mp
      ((Nat.floor_lt (hu.trans ht.1.le)).mpr (ht.2.trans_le (hb1.symm ▸ Nat.le_ceil v)))⟩,
      ht, Nat.floor_le (hu.trans ht.1.le), Nat.lt_floor_add_one t⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc ⌊u⌋₊ (⌈v⌉₊ - 1)) : Set ℕ) S :=
    fun j _ k _ hjk ↦ Set.disjoint_left.mpr fun t htj htk ↦ by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · linarith [show (j : ℝ) + 1 ≤ k by exact_mod_cast hlt, htj.2.2, htk.2.1]
      · linarith [show (k : ℝ) + 1 ≤ j by exact_mod_cast hgt, htk.2.2, htj.2.1]
  conv_lhs => rw [hcover]
  rw [lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo.inter measurableSet_Ico)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Ico) fun t ht ↦ by
      have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.2.1
      rw [discreteStepWeight_of_nonneg f ht0, (Nat.floor_eq_iff ht0).mpr ⟨ht.2.1, ht.2.2⟩],
      setLIntegral_const]

private lemma setLAverage_Ioo_natCast_discreteStepWeight {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    {a b : ℕ} (hab : a ≤ b) :
    ⨍⁻ t in Set.Ioo (a : ℝ) ((b : ℝ) + 1), discreteStepWeight f t ∂volume =
      ENNReal.ofReal (natDiscreteWeightSum f (Finset.Icc a b) / ((Finset.Icc a b).card : ℝ)) := by
  have huv : (a : ℝ) < (b : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hab
  have hcb : ⌈(b : ℝ) + 1⌉₊ - 1 = b := by
    have : ⌈(b : ℝ) + 1⌉₊ = b + 1 := by exact_mod_cast Nat.ceil_natCast (b + 1)
    omega
  have hint := setLIntegral_Ioo_discreteStepWeight f (Nat.cast_nonneg a) huv
  rw [Nat.floor_natCast, hcb] at hint
  have hsum : ∫⁻ t in Set.Ioo (a : ℝ) ((b : ℝ) + 1), discreteStepWeight f t ∂volume =
      ENNReal.ofReal (natDiscreteWeightSum f (Finset.Icc a b)) := by
    rw [hint, natDiscreteWeightSum_def, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hf k)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hv : volume (Set.Ioo (a : ℝ) ((b : ℝ) + 1) ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) = 1 :=
      le_antisymm ((measure_mono Set.inter_subset_right).trans (by rw [Real.volume_Ico]; simp))
        ((by rw [Real.volume_Ioo]; simp : (1 : ℝ≥0∞) = volume (Set.Ioo (k : ℝ) (k + 1))).trans_le <|
          measure_mono fun t ht ↦ ⟨⟨(Nat.cast_le.mpr hk.1).trans_lt ht.1,
            ht.2.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hk.2])⟩, ht.1.le, ht.2⟩)
    rw [hv, mul_one]
  rw [setLAverage_eq, hsum, Real.volume_Ioo, ← card_Icc_real hab,
    ENNReal.ofReal_div_of_pos (by rw [card_Icc_real hab]; linarith)]

private lemma setLAverage_Ioo_discreteStepWeight_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ⨍⁻ t in Set.Ioo u v, discreteStepWeight f t ∂volume ≤
      3 * ENNReal.ofReal (natDiscreteWeightSum f (Finset.Icc ⌊u⌋₊ (⌈v⌉₊ - 1)) /
        ((Finset.Icc ⌊u⌋₊ (⌈v⌉₊ - 1)).card : ℝ)) := by
  have ⟨hab, _⟩ := floor_le_ceil_sub_one hu huv
  set a : ℕ := ⌊u⌋₊; set b : ℕ := ⌈v⌉₊ - 1
  have hcard_pos : (0 : ℝ) < ((Finset.Icc a b).card : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast Nat.sub_pos_of_lt (Nat.lt_succ_of_le hab)
  have hsum_eq : ENNReal.ofReal (natDiscreteWeightSum f (Finset.Icc a b)) =
      ∑ k ∈ Finset.Icc a b, ENNReal.ofReal (f k) := by
    rw [natDiscreteWeightSum_def, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hf k]
  have hint := setLIntegral_Ioo_discreteStepWeight f hu huv
  rw [setLAverage_eq]
  by_cases h1 : b ≤ a + 1
  · have hbound : ∫⁻ t in Set.Ioo u v, discreteStepWeight f t ∂volume ≤
        ENNReal.ofReal (natDiscreteWeightSum f (Finset.Icc a b)) * volume (Set.Ioo u v) := by
      rw [hint, hsum_eq, Finset.sum_mul]
      exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_right (measure_mono Set.inter_subset_left) _
    have hcard_le : ((Finset.Icc a b).card : ℝ) ≤ 3 := by
      have : (Finset.Icc a b).card ≤ 2 := by rw [Nat.card_Icc]; omega
      linarith [show ((Finset.Icc a b).card : ℝ) ≤ 2 by exact_mod_cast this]
    refine (ENNReal.div_le_of_le_mul (mul_comm (volume (Set.Ioo u v)) _ ▸ hbound)).trans <|
      (ENNReal.ofReal_le_ofReal (show natDiscreteWeightSum f (Finset.Icc a b) ≤
        3 * (natDiscreteWeightSum f (Finset.Icc a b) / ((Finset.Icc a b).card : ℝ)) by
          rw [mul_div_assoc', le_div_iff₀ hcard_pos]
          nlinarith [natDiscreteWeightSum_nonneg (J := Finset.Icc a b) (fun k _ ↦ hf k)])).trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num)
  · have hsum_le : ∫⁻ t in Set.Ioo u v, discreteStepWeight f t ∂volume ≤
        ENNReal.ofReal (natDiscreteWeightSum f (Finset.Icc a b)) := by
      rw [hint, hsum_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hle1 : volume (Set.Ioo u v ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) ≤ 1 :=
        (measure_mono Set.inter_subset_right).trans (by rw [Real.volume_Ico]; simp)
      exact (mul_le_mul_right hle1 _).trans (by rw [mul_one])
    have hlen : ((Finset.Icc a b).card : ℝ) / 3 ≤ v - u := by
      rw [card_Icc_real hab]
      linarith [Nat.lt_floor_add_one u, Nat.lt_ceil.mp (show b < ⌈v⌉₊ by omega),
        show (a : ℝ) + 2 ≤ (b : ℝ) by exact_mod_cast (show a + 2 ≤ b by omega)]
    refine (ENNReal.div_le_div hsum_le (Real.volume_Ioo ▸ ENNReal.ofReal_le_ofReal hlen)).trans_eq
      ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity),
      show natDiscreteWeightSum f (Finset.Icc a b) / (((Finset.Icc a b).card : ℝ) / 3) =
        3 * (natDiscreteWeightSum f (Finset.Icc a b) / ((Finset.Icc a b).card : ℝ)) by ring,
      ENNReal.ofReal_mul (by norm_num)]
    norm_num

private lemma ball_inter_Ioi_eq_Ioo (x r : ℝ) :
    ball x r ∩ Set.Ioi (0 : ℝ) = Set.Ioo (max 0 (x - r)) (x + r) := by
  rw [Real.ball_eq_Ioo]; ext t
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi, max_lt_iff]; tauto

private lemma restrict_Ioi_ball_eq_Ioo (x r : ℝ) :
    ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).restrict (ball x r) =
      (volume : Measure ℝ).restrict (Set.Ioo (max 0 (x - r)) (x + r)) := by
  rw [Measure.restrict_restrict measurableSet_ball, ball_inter_Ioi_eq_Ioo]

private lemma measure_Ioi_ball_eq_Ioo (x r : ℝ) :
    ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) (ball x r) =
      volume (Set.Ioo (max 0 (x - r)) (x + r)) := by
  rw [Measure.restrict_apply measurableSet_ball, ball_inter_Ioi_eq_Ioo]

private lemma max_zero_lt_add_of_ball_ne_zero {x r : ℝ}
    (hμ0 : ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) (ball x r) ≠ 0) :
    max 0 (x - r) < x + r := by
  by_contra h; exact hμ0 (by rw [measure_Ioi_ball_eq_Ioo, Set.Ioo_eq_empty h, measure_empty])

private lemma natCast_ball_params {a b : ℕ} (hab : a ≤ b) :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let x : ℝ := ((a : ℝ) + ((b : ℝ) + 1)) / 2; let r : ℝ := ((b : ℝ) + 1 - (a : ℝ)) / 2
    0 < r ∧ max 0 (x - r) = (a : ℝ) ∧ x + r = (b : ℝ) + 1 ∧
      μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞ := by
  have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hmax : max 0 (((a : ℝ) + ((b : ℝ) + 1)) / 2 - ((b : ℝ) + 1 - (a : ℝ)) / 2) = (a : ℝ) := by
    rw [show ((a : ℝ) + ((b : ℝ) + 1)) / 2 - ((b : ℝ) + 1 - (a : ℝ)) / 2 = (a : ℝ) by ring,
      max_eq_right (Nat.cast_nonneg a)]
  have hadd : ((a : ℝ) + ((b : ℝ) + 1)) / 2 + ((b : ℝ) + 1 - (a : ℝ)) / 2 = (b : ℝ) + 1 := by ring
  refine ⟨by linarith, hmax, hadd, ?_,
    by rw [measure_Ioi_ball_eq_Ioo, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top⟩
  rw [measure_Ioi_ball_eq_Ioo, hmax, hadd, Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'

private lemma setLAverage_Ioo_discreteStepWeight_rpow_congr {p : ℝ} {ω : ℕ → ℝ}
    (hω : IsNatDiscreteWeight ω) {u v : ℝ} (hu : 0 ≤ u) :
    ⨍⁻ y in Set.Ioo u v, discreteStepWeight ω y ^ (-1 / (p - 1)) ∂volume =
      ⨍⁻ y in Set.Ioo u v, discreteStepWeight (fun k ↦ (ω k) ^ (-(1 / (p - 1)))) y ∂volume :=
  laverage_congr (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
    dsimp only; rw [neg_div, discreteStepWeight_rpow hω (hu.trans ht.1.le)])

/-- Lower bound of the step-weight bridge for `A₁`: `[ω]_{A_1(ℕ)} ≤ [W]_{A_1}`. -/
theorem natDiscreteA1Char_le_muckenhouptA1Char {ω : ℕ → ℝ} (hω : IsNatDiscreteWeight ω) :
    natDiscreteA1Char ω ≤
      muckenhouptA1Char ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
        (discreteStepWeight ω) := by
  have hK := (muckenhouptA1Char_le_iff (discreteStepWeight_ae_pos_lt_top hω)).mp (le_refl _)
  rw [natDiscreteA1Char_le_iff]; rintro J ⟨a, b, hab, rfl⟩ k hk
  obtain ⟨hr, hmax, hadd, hμ0, hμtop⟩ := natCast_ball_params hab
  have hae := hK _ _ hr hμ0 hμtop
  rw [restrict_Ioi_ball_eq_Ioo, hmax, hadd,
    setLAverage_Ioo_natCast_discreteStepWeight hω.nonneg hab] at hae
  have hsub : Set.Ioo (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ioo (a : ℝ) ((b : ℝ) + 1) := by
    rw [Finset.mem_Icc] at hk
    exact fun t ht ↦ ⟨(Nat.cast_le.mpr hk.1).trans_lt ht.1,
      ht.2.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hk.2])⟩
  have hne : NeZero (volume.restrict (Set.Ioo (k : ℝ) ((k : ℝ) + 1))) :=
    ⟨Measure.measure_univ_ne_zero.mp (by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp)⟩
  obtain ⟨y, hy_mem, hy_le⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_mono (Measure.restrict_mono hsub le_rfl) hae)).exists
  have hy0 : 0 ≤ y := (Nat.cast_nonneg k).trans hy_mem.1.le
  rw [discreteStepWeight_of_nonneg ω hy0,
    (Nat.floor_eq_iff hy0).mpr ⟨hy_mem.1.le, hy_mem.2⟩] at hy_le
  rw [ENNReal.ofReal_div_of_pos (hω.pos k)]; exact ENNReal.div_le_of_le_mul hy_le

/-- Upper bound of the step-weight bridge for `A₁`: `[W]_{A_1} ≤ 3 · [ω]_{A_1(ℕ)}`. -/
theorem muckenhouptA1Char_discreteStepWeight_le {ω : ℕ → ℝ} (hω : IsNatDiscreteWeight ω) :
    muckenhouptA1Char ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) (discreteStepWeight ω) ≤
      3 * natDiscreteA1Char ω := by
  rw [muckenhouptA1Char_le_iff (discreteStepWeight_ae_pos_lt_top hω)]; intro x r _ hμ0 _
  have hu : 0 ≤ max 0 (x - r) := le_max_left 0 _
  have huv := max_zero_lt_add_of_ball_ne_zero hμ0
  have ⟨hab, hb1⟩ := floor_le_ceil_sub_one hu huv
  rw [restrict_Ioi_ball_eq_Ioo]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
  have hy0 : 0 ≤ y := hu.trans hy.1.le
  have hy_mem : ⌊y⌋₊ ∈ Finset.Icc ⌊max 0 (x - r)⌋₊ (⌈x + r⌉₊ - 1) := Finset.mem_Icc.mpr
    ⟨Nat.floor_mono hy.1.le, Nat.lt_succ_iff.mp
      ((Nat.floor_lt hy0).mpr (hy.2.trans_le (hb1.symm ▸ Nat.le_ceil _)))⟩
  have hW := hω.natDiscreteWeightSum_nonneg (Finset.Icc ⌊max 0 (x - r)⌋₊ (⌈x + r⌉₊ - 1))
  have hyw := hω.pos ⌊y⌋₊
  have hmul := mul_le_mul_left (natDiscreteA1Char_le_iff.mp (le_refl (natDiscreteA1Char ω)) _
    (isNatDiscreteInterval_Icc hab) ⌊y⌋₊ hy_mem) (ENNReal.ofReal (ω ⌊y⌋₊))
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hyw.ne',
    ← discreteStepWeight_of_nonneg ω hy0] at hmul
  exact (setLAverage_Ioo_discreteStepWeight_le hω.nonneg hu huv).trans
    ((mul_le_mul_right hmul 3).trans_eq (mul_assoc _ _ _).symm)

/-- Step-weight bridge for `A₁`: `discreteStepWeight ω ∈ A₁((0, ∞)) ↔ ω ∈ A₁(ℕ)`. -/
theorem isMuckenhouptA1_discreteStepWeight_iff {ω : ℕ → ℝ} (hω : IsNatDiscreteWeight ω) :
    IsMuckenhouptA1 ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) (discreteStepWeight ω) ↔
      IsNatDiscreteA1 ω := by
  rw [isMuckenhouptA1_iff_muckenhouptA1Char_lt_top, isNatDiscreteA1_iff]
  exact ⟨fun ⟨_, hlt⟩ ↦ ⟨hω, (natDiscreteA1Char_le_muckenhouptA1Char hω).trans_lt hlt⟩,
    fun ⟨_, hlt⟩ ↦ ⟨discreteStepWeight_ae_pos_lt_top hω,
      (muckenhouptA1Char_discreteStepWeight_le hω).trans_lt (ENNReal.mul_lt_top (by norm_num) hlt)⟩⟩

/-- Lower bound of the step-weight bridge for `Aₚ` (`1 < p`). -/
theorem natDiscreteApChar_le_muckenhouptApChar {p : ℝ} (hp : 1 < p) {ω : ℕ → ℝ}
    (hω : IsNatDiscreteWeight ω) :
    natDiscreteApChar p ω ≤
      muckenhouptApChar ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) p
        (discreteStepWeight ω) := by
  rw [natDiscreteApChar_le_iff hp]; rintro J ⟨a, b, hab, rfl⟩
  obtain ⟨hr, hmax, hadd, hμ0, hμtop⟩ := natCast_ball_params hab
  have hle := mul_setLAverage_rpow_le_muckenhouptApChar p (discreteStepWeight ω) hr hμ0 hμtop
  rwa [restrict_Ioi_ball_eq_Ioo, hmax, hadd,
    setLAverage_Ioo_discreteStepWeight_rpow_congr hω (Nat.cast_nonneg a),
    setLAverage_Ioo_natCast_discreteStepWeight hω.nonneg hab,
    setLAverage_Ioo_natCast_discreteStepWeight (fun k ↦ Real.rpow_nonneg (hω.nonneg k) _) hab,
    natDiscreteApTerm_eq_mul hp hω] at hle

/-- Upper bound of the step-weight bridge for `Aₚ` (`1 < p`): `[W]_{A_p} ≤ 3^p · [ω]_{A_p(ℕ)}`. -/
theorem muckenhouptApChar_discreteStepWeight_le {p : ℝ} (hp : 1 < p) {ω : ℕ → ℝ}
    (hω : IsNatDiscreteWeight ω) :
    muckenhouptApChar ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) p (discreteStepWeight ω) ≤
      (3 : ℝ≥0∞) ^ p * natDiscreteApChar p ω := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [muckenhouptApChar_le_iff]; intro x r _ hμ0 _
  have hu : 0 ≤ max 0 (x - r) := le_max_left 0 _
  have huv := max_zero_lt_add_of_ball_ne_zero hμ0
  have ⟨hab, _⟩ := floor_le_ceil_sub_one hu huv
  rw [restrict_Ioi_ball_eq_Ioo, setLAverage_Ioo_discreteStepWeight_rpow_congr hω hu]
  have h2' := ENNReal.rpow_le_rpow
    (setLAverage_Ioo_discreteStepWeight_le (f := fun k ↦ (ω k) ^ (-(1 / (p - 1))))
      (fun k ↦ Real.rpow_nonneg (hω.nonneg k) _) hu huv) hp1.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le] at h2'
  have h3p : (3 : ℝ≥0∞) * (3 : ℝ≥0∞) ^ (p - 1) = (3 : ℝ≥0∞) ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring]
    rw [ENNReal.rpow_add 1 (p - 1) (by norm_num) (by norm_num), ENNReal.rpow_one]
  refine (mul_le_mul (setLAverage_Ioo_discreteStepWeight_le hω.nonneg hu huv)
    h2' zero_le zero_le).trans ?_
  rw [mul_mul_mul_comm, h3p, natDiscreteApTerm_eq_mul hp hω]
  exact mul_le_mul_right ((natDiscreteApChar_le_iff hp).mp
    (le_refl (natDiscreteApChar p ω)) _ (isNatDiscreteInterval_Icc hab)) _

/-- Step-weight bridge for `Aₚ` (`1 < p`): `discreteStepWeight ω ∈ Aₚ((0, ∞)) ↔ ω ∈ Aₚ(ℕ)`. -/
theorem isMuckenhouptAp_discreteStepWeight_iff {p : ℝ} (hp : 1 < p) {ω : ℕ → ℝ}
    (hω : IsNatDiscreteWeight ω) :
    IsMuckenhouptAp ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) p (discreteStepWeight ω) ↔
      IsNatDiscreteAp p ω := by
  rw [isMuckenhouptAp_iff, isNatDiscreteAp_iff]
  exact ⟨fun ⟨_, hlt⟩ ↦ ⟨hω, hp.le, (natDiscreteApChar_le_muckenhouptApChar hp hω).trans_lt hlt⟩,
    fun ⟨_, _, hlt⟩ ↦ ⟨discreteStepWeight_ae_pos_lt_top hω,
      (muckenhouptApChar_discreteStepWeight_le hp hω).trans_lt
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hp.le) (by norm_num))
          hlt)⟩⟩

end MeasureTheory
