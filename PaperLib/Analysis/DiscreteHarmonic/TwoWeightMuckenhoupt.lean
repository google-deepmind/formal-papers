module

public import PaperLib.Analysis.DiscreteHarmonic.ReverseHolder

/-!
# Two-Weight Fractional Muckenhoupt Classes, Discrete Weak `ℓ^p`, and Discrete BMO on `ℤ`

Foundational theory of discrete fractional Muckenhoupt weight classes
$\mathcal{A}(p, q)(\mathbb{Z})$ ($1 < p, q < \infty$) together with the endpoint classes
$\mathcal{A}(1, q)(\mathbb{Z})$ ($1 < q < \infty$) and $\mathcal{A}(p, \infty)(\mathbb{Z})$
($1 < p < \infty$), discrete weighted weak Lebesgue spaces
$\ell^{p, \mathrm{weak}}_\omega(\mathbb{Z})$, and discrete bounded mean oscillation
$\mathrm{BMO}(\mathbb{Z})$.

## Main declarations

* `MeasureTheory.discreteApqTerm`, `MeasureTheory.discreteApqChar`,
  `MeasureTheory.discreteApqNorm`, `MeasureTheory.IsDiscreteApq`: two-weight discrete Muckenhoupt
  class $\mathcal{A}(p, q)(\mathbb{Z})$ for $1 < p, q < \infty$.
* `MeasureTheory.discreteA1qTerm`, `MeasureTheory.discreteA1qChar`,
  `MeasureTheory.discreteA1qNorm`, `MeasureTheory.IsDiscreteA1q`: lower endpoint class
  $\mathcal{A}(1, q)(\mathbb{Z})$ for $1 < q < \infty$.
* `MeasureTheory.discreteApInftyTerm`, `MeasureTheory.discreteApInftyChar`,
  `MeasureTheory.discreteApInftyNorm`, `MeasureTheory.IsDiscreteApInfty`: upper endpoint class
  $\mathcal{A}(p, \infty)(\mathbb{Z})$ for $1 < p < \infty$.
* `MeasureTheory.isDiscreteA1_iff_symmInterval`, `MeasureTheory.isDiscreteAp_iff_symmInterval`,
  `MeasureTheory.isDiscreteApq_iff_symmInterval`, `MeasureTheory.isDiscreteA1q_iff_symmInterval`,
  `MeasureTheory.isDiscreteApInfty_iff_symmInterval`: equivalence between arbitrary finite discrete
  intervals and symmetric discrete intervals $S_{m, N}$.
* `MeasureTheory.isDiscreteApq_iff_rpow_right`, `MeasureTheory.isDiscreteApq_iff_rpow_left`,
  `MeasureTheory.isDiscreteA1q_iff_rpow`, `MeasureTheory.isDiscreteApInfty_iff_rpow`: power-weight
  identifications with single-weight discrete Muckenhoupt classes $\mathcal{A}_r(\mathbb{Z})$ and
  $\mathcal{A}_1(\mathbb{Z})$.
* `MeasureTheory.IsDiscreteApq.exists_open_neighbors`,
  `MeasureTheory.IsDiscreteA1q.exists_interp_apq`,
  `MeasureTheory.IsDiscreteApInfty.exists_interp_apq`: reverse-Hölder open-endedness and
  interpolation stability along $1/q = 1/p - \alpha$.
* `MeasureTheory.discreteWeakLpENorm`, `MeasureTheory.discreteWeakLpNorm`,
  `MeasureTheory.MemDiscreteWeakLp`, `MeasureTheory.discreteSymmBMOENorm`,
  `MeasureTheory.discreteSymmBMONorm`, `MeasureTheory.MemDiscreteSymmBMO`: discrete weighted weak
  Lebesgue and discrete BMO seminorms and spaces.

## References

* Xiong Hu, Xuebing Hao, Baode Li, *Endpoint estimates of discrete fractional operators on
  discrete weighted Lebesgue spaces*, arXiv:2412.19402 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Set
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Fractional Discrete Muckenhoupt Classes `A(p, q)`, `A(1, q)`, and `A(p, ∞)` -/

/-- Local $\mathcal{A}(p, q)$ functional on a finite discrete interval $J \subset \mathbb{Z}$. -/
@[expose] noncomputable def discreteApqTerm (p q : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (((∑ k ∈ J, (ω k) ^ q) / (J.card : ℝ)) ^ (1 / q) *
      ((∑ k ∈ J, (ω k) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1))))

/-- The $\mathbb{R}_{\ge 0\infty}$-valued $\mathcal{A}(p, q)(\mathbb{Z})$ characteristic. -/
@[expose] noncomputable def discreteApqChar (p q : ℝ) (ω : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteApqTerm p q ω J

/-- The real-valued $\mathcal{A}(p, q)(\mathbb{Z})$ norm `(discreteApqChar p q ω).toReal`. -/
@[expose] noncomputable def discreteApqNorm (p q : ℝ) (ω : ℤ → ℝ) : ℝ :=
  (discreteApqChar p q ω).toReal

/-- Fractional discrete Muckenhoupt class $\mathcal{A}(p, q)(\mathbb{Z})$ ($1 < p, q < \infty$). -/
@[expose] def IsDiscreteApq (p q : ℝ) (ω : ℤ → ℝ) : Prop :=
  IsDiscreteWeight ω ∧ 1 < p ∧ 1 < q ∧ discreteApqChar p q ω < ⊤

/-- Local $\mathcal{A}(1, q)$ functional on $J \subset \mathbb{Z}$ in $\mathbb{R}_{\ge 0\infty}$. -/
@[expose] noncomputable def discreteA1qTerm (q : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (_ : k ∈ J),
    ENNReal.ofReal (((∑ j ∈ J, (ω j) ^ q) / (J.card : ℝ)) ^ (1 / q) * (ω k)⁻¹)

/-- The $\mathbb{R}_{\ge 0\infty}$-valued $\mathcal{A}(1, q)(\mathbb{Z})$ characteristic. -/
@[expose] noncomputable def discreteA1qChar (q : ℝ) (ω : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteA1qTerm q ω J

/-- The real-valued $\mathcal{A}(1, q)(\mathbb{Z})$ norm `(discreteA1qChar q ω).toReal`. -/
@[expose] noncomputable def discreteA1qNorm (q : ℝ) (ω : ℤ → ℝ) : ℝ :=
  (discreteA1qChar q ω).toReal

/-- Lower-endpoint discrete Muckenhoupt class $\mathcal{A}(1, q)(\mathbb{Z})$ ($1 < q < \infty$). -/
@[expose] def IsDiscreteA1q (q : ℝ) (ω : ℤ → ℝ) : Prop :=
  IsDiscreteWeight ω ∧ 1 < q ∧ discreteA1qChar q ω < ⊤

/-- Local $\mathcal{A}(p, \infty)$ functional on $J \subset \mathbb{Z}$. -/
@[expose] noncomputable def discreteApInftyTerm (p : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (_ : k ∈ J),
    ENNReal.ofReal
      (ω k * ((∑ j ∈ J, (ω j) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1))))

/-- The $\mathbb{R}_{\ge 0\infty}$-valued $\mathcal{A}(p, \infty)(\mathbb{Z})$ characteristic. -/
@[expose] noncomputable def discreteApInftyChar (p : ℝ) (ω : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteApInftyTerm p ω J

/-- The real-valued $\mathcal{A}(p, \infty)(\mathbb{Z})$ norm. -/
@[expose] noncomputable def discreteApInftyNorm (p : ℝ) (ω : ℤ → ℝ) : ℝ :=
  (discreteApInftyChar p ω).toReal

/-- Upper-endpoint discrete Muckenhoupt class $\mathcal{A}(p, \infty)(\mathbb{Z})$ ($1 < p$). -/
@[expose] def IsDiscreteApInfty (p : ℝ) (ω : ℤ → ℝ) : Prop :=
  IsDiscreteWeight ω ∧ 1 < p ∧ discreteApInftyChar p ω < ⊤

section BasicAPI
variable {p q : ℝ} {ω : ℤ → ℝ}

theorem discreteApqTerm_def (p q : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) :
    discreteApqTerm p q ω J = ENNReal.ofReal
      (((∑ k ∈ J, (ω k) ^ q) / (J.card : ℝ)) ^ (1 / q) *
        ((∑ k ∈ J, (ω k) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1)))) := rfl

theorem discreteApqChar_def (p q : ℝ) (ω : ℤ → ℝ) :
    discreteApqChar p q ω = ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteApqTerm p q ω J :=
  rfl

theorem discreteApqNorm_def (p q : ℝ) (ω : ℤ → ℝ) :
    discreteApqNorm p q ω = (discreteApqChar p q ω).toReal := rfl

@[simp, grind =] theorem isDiscreteApq_iff :
    IsDiscreteApq p q ω ↔ IsDiscreteWeight ω ∧ 1 < p ∧ 1 < q ∧ discreteApqChar p q ω < ⊤ := Iff.rfl

theorem discreteA1qTerm_def (q : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) :
    discreteA1qTerm q ω J = ⨆ (k : ℤ) (_ : k ∈ J),
      ENNReal.ofReal (((∑ j ∈ J, (ω j) ^ q) / (J.card : ℝ)) ^ (1 / q) * (ω k)⁻¹) := rfl

theorem discreteA1qChar_def (q : ℝ) (ω : ℤ → ℝ) :
    discreteA1qChar q ω = ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteA1qTerm q ω J := rfl

theorem discreteA1qNorm_def (q : ℝ) (ω : ℤ → ℝ) :
    discreteA1qNorm q ω = (discreteA1qChar q ω).toReal := rfl

@[simp, grind =] theorem isDiscreteA1q_iff :
    IsDiscreteA1q q ω ↔ IsDiscreteWeight ω ∧ 1 < q ∧ discreteA1qChar q ω < ⊤ := Iff.rfl

theorem discreteApInftyTerm_def (p : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) :
    discreteApInftyTerm p ω J = ⨆ (k : ℤ) (_ : k ∈ J),
      ENNReal.ofReal
        (ω k * ((∑ j ∈ J, (ω j) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1)))) := rfl

theorem discreteApInftyChar_def (p : ℝ) (ω : ℤ → ℝ) :
    discreteApInftyChar p ω =
      ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteApInftyTerm p ω J := rfl

theorem discreteApInftyNorm_def (p : ℝ) (ω : ℤ → ℝ) :
    discreteApInftyNorm p ω = (discreteApInftyChar p ω).toReal := rfl

@[simp, grind =] theorem isDiscreteApInfty_iff :
    IsDiscreteApInfty p ω ↔ IsDiscreteWeight ω ∧ 1 < p ∧ discreteApInftyChar p ω < ⊤ := Iff.rfl

theorem discreteApqChar_le_iff {C : ℝ≥0∞} :
    discreteApqChar p q ω ≤ C ↔
      ∀ J : Finset ℤ, IsDiscreteInterval J → discreteApqTerm p q ω J ≤ C := by
  rw [discreteApqChar_def]; simp only [iSup_le_iff]

theorem discreteA1qTerm_le_iff {J : Finset ℤ} {C : ℝ≥0∞} :
    discreteA1qTerm q ω J ≤ C ↔
      ∀ k ∈ J, ENNReal.ofReal (((∑ j ∈ J, (ω j) ^ q) / (J.card : ℝ)) ^ (1 / q) * (ω k)⁻¹) ≤ C := by
  rw [discreteA1qTerm_def]; simp only [iSup_le_iff]

theorem discreteA1qChar_le_iff {C : ℝ≥0∞} :
    discreteA1qChar q ω ≤ C ↔ ∀ J : Finset ℤ, IsDiscreteInterval J →
      ∀ k ∈ J, ENNReal.ofReal (((∑ j ∈ J, (ω j) ^ q) / (J.card : ℝ)) ^ (1 / q) * (ω k)⁻¹) ≤ C := by
  rw [discreteA1qChar_def]; simp only [iSup_le_iff, discreteA1qTerm_le_iff]

theorem discreteApInftyTerm_le_iff {J : Finset ℤ} {C : ℝ≥0∞} :
    discreteApInftyTerm p ω J ≤ C ↔ ∀ k ∈ J, ENNReal.ofReal
      (ω k * ((∑ j ∈ J, (ω j) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1)))) ≤ C := by
  rw [discreteApInftyTerm_def]; simp only [iSup_le_iff]

theorem discreteApInftyChar_le_iff {C : ℝ≥0∞} :
    discreteApInftyChar p ω ≤ C ↔ ∀ J : Finset ℤ, IsDiscreteInterval J → ∀ k ∈ J, ENNReal.ofReal
      (ω k * ((∑ j ∈ J, (ω j) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1)))) ≤ C := by
  rw [discreteApInftyChar_def]; simp only [iSup_le_iff, discreteApInftyTerm_le_iff]

theorem IsDiscreteApq.isDiscreteWeight (h : IsDiscreteApq p q ω) : IsDiscreteWeight ω := h.1

theorem IsDiscreteApq.one_lt_left (h : IsDiscreteApq p q ω) : 1 < p := h.2.1

theorem IsDiscreteApq.one_lt_right (h : IsDiscreteApq p q ω) : 1 < q := h.2.2.1

theorem IsDiscreteApq.char_lt_top (h : IsDiscreteApq p q ω) : discreteApqChar p q ω < ⊤ := h.2.2.2

theorem IsDiscreteA1q.isDiscreteWeight (h : IsDiscreteA1q q ω) : IsDiscreteWeight ω := h.1

theorem IsDiscreteA1q.one_lt (h : IsDiscreteA1q q ω) : 1 < q := h.2.1

theorem IsDiscreteA1q.char_lt_top (h : IsDiscreteA1q q ω) : discreteA1qChar q ω < ⊤ := h.2.2

theorem IsDiscreteApInfty.isDiscreteWeight (h : IsDiscreteApInfty p ω) : IsDiscreteWeight ω := h.1

theorem IsDiscreteApInfty.one_lt (h : IsDiscreteApInfty p ω) : 1 < p := h.2.1

theorem IsDiscreteApInfty.char_lt_top (h : IsDiscreteApInfty p ω) : discreteApInftyChar p ω < ⊤ :=
  h.2.2

/-- Local $\mathcal{A}(p, q)$ bound on any discrete interval $J \subset \mathbb{Z}$. -/
theorem IsDiscreteApq.term_le_norm (h : IsDiscreteApq p q ω) {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) :
    ((∑ k ∈ J, (ω k) ^ q) / (J.card : ℝ)) ^ (1 / q) *
      ((∑ k ∈ J, (ω k) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1))) ≤
        discreteApqNorm p q ω := by
  have h1 : 0 ≤ ((∑ k ∈ J, (ω k) ^ q) / (J.card : ℝ)) ^ (1 / q) :=
    Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (h.1.nonneg k) _)
      (Nat.cast_nonneg _)) _
  have h2 : 0 ≤ ((∑ k ∈ J, (ω k) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1))) :=
    Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (h.1.nonneg k) _)
      (Nat.cast_nonneg _)) _
  have hle := ENNReal.toReal_mono h.char_lt_top.ne
    (discreteApqChar_le_iff.mp (le_refl (discreteApqChar p q ω)) J hJ)
  rwa [discreteApqTerm_def, ENNReal.toReal_ofReal (mul_nonneg h1 h2), ← discreteApqNorm_def] at hle

/-- Pointwise $\mathcal{A}(1, q)$ bound on any discrete interval $J \subset \mathbb{Z}$. -/
theorem IsDiscreteA1q.term_le_norm (h : IsDiscreteA1q q ω) {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) {k : ℤ} (hk : k ∈ J) :
    ((∑ j ∈ J, (ω j) ^ q) / (J.card : ℝ)) ^ (1 / q) * (ω k)⁻¹ ≤ discreteA1qNorm q ω := by
  have h1 : 0 ≤ ((∑ j ∈ J, (ω j) ^ q) / (J.card : ℝ)) ^ (1 / q) :=
    Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (h.1.nonneg j) _)
      (Nat.cast_nonneg _)) _
  have hle := ENNReal.toReal_mono h.char_lt_top.ne
    (discreteA1qChar_le_iff.mp (le_refl (discreteA1qChar q ω)) J hJ k hk)
  rwa [ENNReal.toReal_ofReal (mul_nonneg h1 (inv_nonneg.mpr (h.1.nonneg k))),
    ← discreteA1qNorm_def] at hle

/-- Pointwise $\mathcal{A}(p, \infty)$ bound on any discrete interval $J \subset \mathbb{Z}$. -/
theorem IsDiscreteApInfty.term_le_norm (h : IsDiscreteApInfty p ω) {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) {k : ℤ} (hk : k ∈ J) :
    ω k * ((∑ j ∈ J, (ω j) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1))) ≤
      discreteApInftyNorm p ω := by
  have h2 : 0 ≤ ((∑ j ∈ J, (ω j) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1))) :=
    Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (h.1.nonneg j) _)
      (Nat.cast_nonneg _)) _
  have hle := ENNReal.toReal_mono h.char_lt_top.ne
    (discreteApInftyChar_le_iff.mp (le_refl (discreteApInftyChar p ω)) J hJ k hk)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (h.1.nonneg k) h2),
    ← discreteApInftyNorm_def] at hle

/-- Every positive constant weight belongs to $\mathcal{A}(p, q)(\mathbb{Z})$ ($1 < p, q$). -/
theorem isDiscreteApq_const (hp : 1 < p) (hq : 1 < q) {c : ℝ} (hc : 0 < c) :
    IsDiscreteApq p q (fun _ ↦ c) := by
  refine ⟨fun _ ↦ hc, hp, hq, lt_of_le_of_lt (b := 1) ?_ ENNReal.one_lt_top⟩
  refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hp' : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  rw [discreteApqTerm_def]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']
  rw [← Real.rpow_mul hc.le, mul_one_div_cancel (zero_lt_one.trans hq).ne', Real.rpow_one,
    ← Real.rpow_mul hc.le, neg_mul, mul_one_div_cancel hp'.ne', Real.rpow_neg_one,
    mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]

theorem isDiscreteApq_const_one (hp : 1 < p) (hq : 1 < q) :
    IsDiscreteApq p q (fun _ : ℤ ↦ (1 : ℝ)) := isDiscreteApq_const hp hq zero_lt_one

/-- Every positive constant weight belongs to $\mathcal{A}(1, q)(\mathbb{Z})$ ($1 < q$). -/
theorem isDiscreteA1q_const (hq : 1 < q) {c : ℝ} (hc : 0 < c) :
    IsDiscreteA1q q (fun _ ↦ c) := by
  refine ⟨fun _ ↦ hc, hq, lt_of_le_of_lt (b := 1) ?_ ENNReal.one_lt_top⟩
  refine discreteA1qChar_le_iff.mpr fun J hJ _ _ ↦ ?_
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  simp only [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']
  rw [← Real.rpow_mul hc.le, mul_one_div_cancel (zero_lt_one.trans hq).ne', Real.rpow_one,
    mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]

theorem isDiscreteA1q_const_one (hq : 1 < q) : IsDiscreteA1q q (fun _ : ℤ ↦ (1 : ℝ)) :=
  isDiscreteA1q_const hq zero_lt_one

/-- Every positive constant weight belongs to $\mathcal{A}(p, \infty)(\mathbb{Z})$ ($1 < p$). -/
theorem isDiscreteApInfty_const (hp : 1 < p) {c : ℝ} (hc : 0 < c) :
    IsDiscreteApInfty p (fun _ ↦ c) := by
  refine ⟨fun _ ↦ hc, hp, lt_of_le_of_lt (b := 1) ?_ ENNReal.one_lt_top⟩
  refine discreteApInftyChar_le_iff.mpr fun J hJ _ _ ↦ ?_
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hp' : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']
  rw [← Real.rpow_mul hc.le, neg_mul, mul_one_div_cancel hp'.ne', Real.rpow_neg_one,
    mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]

theorem isDiscreteApInfty_const_one (hp : 1 < p) : IsDiscreteApInfty p (fun _ : ℤ ↦ (1 : ℝ)) :=
  isDiscreteApInfty_const hp zero_lt_one

end BasicAPI

/-! ### 2. Equivalence of Arbitrary and Symmetric Discrete Intervals -/

private lemma exists_discreteSymmInterval_superset_of_isDiscreteInterval {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) :
    ∃ (m : ℤ) (N : ℕ), J ⊆ discreteSymmInterval m N ∧
      (discreteSymmInterval m N).card ≤ 2 * J.card := by
  rcases hJ with ⟨a, b, hab, rfl⟩
  let m : ℤ := (a + b) / 2
  let N : ℕ := ((b - a + 1) / 2).toNat
  refine ⟨m, N, fun k hk ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc] at hk
    rw [mem_discreteSymmInterval]
    have h1 : 2 * m ≤ a + b := Int.mul_ediv_self_le (by norm_num)
    have h2 : a + b ≤ 2 * m + 1 := by
      have := Int.mul_ediv_add_emod (a + b) 2
      have hmod : (a + b) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
      omega
    have hN : (N : ℤ) = (b - a + 1) / 2 := Int.toNat_of_nonneg (by omega)
    have h2N1 : b - a + 1 ≤ 2 * (N : ℤ) + 1 := by
      have := Int.mul_ediv_add_emod (b - a + 1) 2
      have hmod : (b - a + 1) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
      omega
    omega
  · rw [card_discreteSymmInterval, Int.card_Icc]
    have hN : (N : ℤ) ≤ (b - a + 1) / 2 := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h2N : 2 * (N : ℤ) ≤ b - a + 1 := by
      have := Int.mul_ediv_self_le (by norm_num : (2 : ℤ) ≠ 0) (x := b - a + 1)
      omega
    have hcardJ : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
    omega

/-- Symmetric-interval characterization of $\mathcal{A}_1(\mathbb{Z})$. -/
theorem isDiscreteA1_iff_symmInterval {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteA1 ω ↔ ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (N : ℕ) (k : ℤ),
      k ∈ discreteSymmInterval m N →
        (discreteWeightSum ω (discreteSymmInterval m N) /
          ((discreteSymmInterval m N).card : ℝ)) / ω k ≤ C := by
  constructor
  · intro hA1
    refine ⟨discreteA1Norm ω, zero_lt_one.trans_le (one_le_discreteA1Norm hA1),
      fun m N k hk ↦ ?_⟩
    rw [div_le_iff₀ (hω.pos k)]
    exact hA1.avg_le_norm_mul (isDiscreteInterval_discreteSymmInterval m N) hk
  · rintro ⟨C, hC, hsymm⟩
    refine ⟨hω, lt_of_le_of_lt (b := ENNReal.ofReal (2 * C)) ?_ ENNReal.ofReal_lt_top⟩
    refine discreteA1Char_le_iff.mpr fun J hJ k hk ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨m, N, hsub, hcard⟩ := exists_discreteSymmInterval_superset_of_isDiscreteInterval hJ
    have hcardJ : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    have hcardS : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have hS : 0 ≤ discreteWeightSum ω (discreteSymmInterval m N) :=
      discreteWeightSum_nonneg fun j _ ↦ hω.nonneg j
    have hsum : discreteWeightSum ω J ≤ discreteWeightSum ω (discreteSymmInterval m N) :=
      discreteWeightSum_mono (fun j _ ↦ hω.nonneg j) hsub
    have hcardR : ((discreteSymmInterval m N).card : ℝ) ≤ 2 * (J.card : ℝ) := by
      exact_mod_cast hcard
    have h1 : discreteWeightSum ω J / (J.card : ℝ) ≤
        2 * (discreteWeightSum ω (discreteSymmInterval m N) /
          ((discreteSymmInterval m N).card : ℝ)) := by
      rw [div_le_iff₀ hcardJ]
      calc discreteWeightSum ω J
          ≤ discreteWeightSum ω (discreteSymmInterval m N) := hsum
        _ = (discreteWeightSum ω (discreteSymmInterval m N) /
              ((discreteSymmInterval m N).card : ℝ)) *
              ((discreteSymmInterval m N).card : ℝ) := by field_simp
        _ ≤ (discreteWeightSum ω (discreteSymmInterval m N) /
              ((discreteSymmInterval m N).card : ℝ)) * (2 * (J.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hcardR (div_nonneg hS hcardS.le)
        _ = 2 * (discreteWeightSum ω (discreteSymmInterval m N) /
              ((discreteSymmInterval m N).card : ℝ)) * (J.card : ℝ) := by ring
    calc (discreteWeightSum ω J / (J.card : ℝ)) / ω k
        ≤ (2 * (discreteWeightSum ω (discreteSymmInterval m N) /
            ((discreteSymmInterval m N).card : ℝ))) / ω k :=
          div_le_div_of_nonneg_right h1 (hω.nonneg k)
      _ = 2 * ((discreteWeightSum ω (discreteSymmInterval m N) /
            ((discreteSymmInterval m N).card : ℝ)) / ω k) := by ring
      _ ≤ 2 * C := mul_le_mul_of_nonneg_left (hsymm m N k (hsub hk)) zero_le_two

/-- Symmetric-interval characterization of $\mathcal{A}_p(\mathbb{Z})$ ($1 < p$). -/
theorem isDiscreteAp_iff_symmInterval {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteAp p ω ↔ ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (N : ℕ),
      (discreteWeightSum ω (discreteSymmInterval m N) /
        ((discreteSymmInterval m N).card : ℝ)) *
        ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(1 / (p - 1)))) /
          ((discreteSymmInterval m N).card : ℝ)) ^ (p - 1) ≤ C := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  constructor
  · intro hAp
    exact ⟨discreteApNorm p ω, zero_lt_one.trans_le (one_le_discreteApNorm hAp),
      fun m N ↦ hAp.pairing_le_norm hp (isDiscreteInterval_discreteSymmInterval m N)⟩
  · rintro ⟨C, hC, hsymm⟩
    refine ⟨hω, hp.le, lt_of_le_of_lt (b := ENNReal.ofReal (2 ^ p * C)) ?_ ENNReal.ofReal_lt_top⟩
    refine (discreteApChar_le_iff hp).mpr fun J hJ ↦ ?_
    rw [discreteApTerm_def]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨m, N, hsub, hcard⟩ := exists_discreteSymmInterval_superset_of_isDiscreteInterval hJ
    have hcardJ : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    have hcardS : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have hS1 : 0 ≤ discreteWeightSum ω (discreteSymmInterval m N) :=
      discreteWeightSum_nonneg fun j _ ↦ hω.nonneg j
    have hS2 : 0 ≤ ∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(1 / (p - 1))) :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
    have hS2J : 0 ≤ ∑ k ∈ J, (ω k) ^ (-(1 / (p - 1))) :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
    have hcardR : ((discreteSymmInterval m N).card : ℝ) ≤ 2 * (J.card : ℝ) := by
      exact_mod_cast hcard
    have havg1 : discreteWeightSum ω J / (J.card : ℝ) ≤
        2 * (discreteWeightSum ω (discreteSymmInterval m N) /
          ((discreteSymmInterval m N).card : ℝ)) := by
      rw [div_le_iff₀ hcardJ]
      calc discreteWeightSum ω J
          ≤ discreteWeightSum ω (discreteSymmInterval m N) :=
            discreteWeightSum_mono (fun j _ ↦ hω.nonneg j) hsub
        _ = (discreteWeightSum ω (discreteSymmInterval m N) /
              ((discreteSymmInterval m N).card : ℝ)) *
              ((discreteSymmInterval m N).card : ℝ) := by field_simp
        _ ≤ (discreteWeightSum ω (discreteSymmInterval m N) /
              ((discreteSymmInterval m N).card : ℝ)) * (2 * (J.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hcardR (div_nonneg hS1 hcardS.le)
        _ = 2 * (discreteWeightSum ω (discreteSymmInterval m N) /
              ((discreteSymmInterval m N).card : ℝ)) * (J.card : ℝ) := by ring
    have havg2 : (∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ) ≤
        2 * ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(1 / (p - 1)))) /
          ((discreteSymmInterval m N).card : ℝ)) := by
      rw [div_le_iff₀ hcardJ]
      calc ∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))
          ≤ ∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(1 / (p - 1))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg (hω.nonneg _) _
        _ = ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(1 / (p - 1)))) /
              ((discreteSymmInterval m N).card : ℝ)) *
              ((discreteSymmInterval m N).card : ℝ) := by field_simp
        _ ≤ ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(1 / (p - 1)))) /
              ((discreteSymmInterval m N).card : ℝ)) * (2 * (J.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hcardR (div_nonneg hS2 hcardS.le)
        _ = 2 * ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(1 / (p - 1)))) /
              ((discreteSymmInterval m N).card : ℝ)) * (J.card : ℝ) := by ring
    have hpow2 := Real.rpow_le_rpow (div_nonneg hS2J hcardJ.le) havg2 hp1.le
    rw [Real.mul_rpow zero_le_two (div_nonneg hS2 hcardS.le)] at hpow2
    calc (discreteWeightSum ω J / (J.card : ℝ)) *
          ((∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ)) ^ (p - 1)
        ≤ (2 * (discreteWeightSum ω (discreteSymmInterval m N) /
            ((discreteSymmInterval m N).card : ℝ))) *
          ((2 : ℝ) ^ (p - 1) *
            ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(1 / (p - 1)))) /
              ((discreteSymmInterval m N).card : ℝ)) ^ (p - 1)) :=
          mul_le_mul havg1 hpow2 (Real.rpow_nonneg (div_nonneg hS2J hcardJ.le) _)
            (mul_nonneg zero_le_two (div_nonneg hS1 hcardS.le))
      _ = 2 * (2 : ℝ) ^ (p - 1) * ((discreteWeightSum ω (discreteSymmInterval m N) /
            ((discreteSymmInterval m N).card : ℝ)) *
            ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(1 / (p - 1)))) /
              ((discreteSymmInterval m N).card : ℝ)) ^ (p - 1)) := by ring
      _ ≤ (2 : ℝ) ^ p * C := by
          have h2p : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
            conv_rhs => rw [show p = 1 + (p - 1) by ring]
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]
          rw [h2p]
          exact mul_le_mul_of_nonneg_left (hsymm m N) (Real.rpow_nonneg zero_le_two _)

/-! ### 3. Power-Weight Identifications and Open-Endedness of `A(p, q)` -/

private lemma sum_rpow_nonneg {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (J : Finset ℤ) (r : ℝ) :
    0 ≤ ∑ k ∈ J, (f k) ^ r :=
  Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf k) r

/-- Power-weight identification: $\omega \in \mathcal{A}(p, q)(\mathbb{Z}) \iff
\omega^q \in \mathcal{A}_{1 + q / p'}(\mathbb{Z})$ for $1 < p, q < \infty$. -/
theorem isDiscreteApq_iff_rpow_right {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {ω : ℤ → ℝ}
    (hω : IsDiscreteWeight ω) :
    IsDiscreteApq p q ω ↔
      IsDiscreteAp (1 + q / (p / (p - 1))) (fun k ↦ (ω k) ^ q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  set r : ℝ := 1 + q / (p / (p - 1))
  have hr : 1 < r := by dsimp [r]; linarith [div_pos hq0 hp']
  have hr1 : r - 1 = q / (p / (p - 1)) := by dsimp [r]; ring
  have hwq : IsDiscreteWeight (fun k ↦ (ω k) ^ q) := fun k ↦ Real.rpow_pos_of_pos (hω.pos k) q
  have hexp : ∀ k : ℤ, ((ω k) ^ q) ^ (-(1 / (r - 1))) = (ω k) ^ (-(p / (p - 1))) := fun k ↦ by
    rw [← Real.rpow_mul (hω.nonneg k), hr1]
    congr 1; field_simp [hq0.ne', hp'.ne']
  constructor
  · intro hApq
    refine ⟨hwq, hr.le, lt_of_le_of_lt (b := ENNReal.ofReal (discreteApqNorm p q ω ^ q)) ?_
      ENNReal.ofReal_lt_top⟩
    refine (discreteApChar_le_iff hr).mpr fun J hJ ↦ ?_
    rw [discreteApTerm_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    have hS1 := sum_rpow_nonneg hω.nonneg J q
    have hS2 := sum_rpow_nonneg hω.nonneg J (-(p / (p - 1)))
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hS1 hcard.le) _)
        (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _)) (hApq.term_le_norm hJ) hq0.le
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hS1 hcard.le) _)
        (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _),
      ← Real.rpow_mul (div_nonneg hS1 hcard.le), one_div_mul_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul (div_nonneg hS2 hcard.le),
      show (1 / (p / (p - 1))) * q = r - 1 by rw [hr1]; ring] at hpow
    simpa only [discreteWeightSum_def, hexp] using hpow
  · intro hAp
    refine ⟨hω, hp, hq, lt_of_le_of_lt (b := ENNReal.ofReal (discreteApNorm r (fun k ↦ (ω k) ^ q) ^
      (1 / q))) ?_ ENNReal.ofReal_lt_top⟩
    refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
    rw [discreteApqTerm_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    have hS1 := sum_rpow_nonneg hω.nonneg J q
    have hS2 := sum_rpow_nonneg hω.nonneg J (-(p / (p - 1)))
    have hpair := hAp.pairing_le_norm hr hJ
    simp only [discreteWeightSum_def, hexp] at hpair
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (div_nonneg hS1 hcard.le)
        (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _)) hpair (one_div_nonneg.mpr hq0.le)
    rw [Real.mul_rpow (div_nonneg hS1 hcard.le) (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _),
      ← Real.rpow_mul (div_nonneg hS2 hcard.le),
      show (r - 1) * (1 / q) = 1 / (p / (p - 1)) by rw [hr1]; field_simp [hq0.ne', hp'.ne']] at hpow
    exact hpow

/-- Power-weight identification: $\omega \in \mathcal{A}(p, q)(\mathbb{Z}) \iff
\omega^{-p'} \in \mathcal{A}_{1 + p' / q}(\mathbb{Z})$ for $1 < p, q < \infty$. -/
theorem isDiscreteApq_iff_rpow_left {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {ω : ℤ → ℝ}
    (hω : IsDiscreteWeight ω) :
    IsDiscreteApq p q ω ↔
      IsDiscreteAp (1 + (p / (p - 1)) / q) (fun k ↦ (ω k) ^ (-(p / (p - 1)))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  set s : ℝ := 1 + (p / (p - 1)) / q
  have hs : 1 < s := by dsimp [s]; linarith [div_pos hp' hq0]
  have hs1 : s - 1 = (p / (p - 1)) / q := by dsimp [s]; ring
  have hw' : IsDiscreteWeight (fun k ↦ (ω k) ^ (-(p / (p - 1)))) :=
    fun k ↦ Real.rpow_pos_of_pos (hω.pos k) _
  have hexp : ∀ k : ℤ, ((ω k) ^ (-(p / (p - 1)))) ^ (-(1 / (s - 1))) = (ω k) ^ q := fun k ↦ by
    rw [← Real.rpow_mul (hω.nonneg k), hs1]
    congr 1; field_simp [hq0.ne', hp'.ne']
  constructor
  · intro hApq
    refine ⟨hw', hs.le, lt_of_le_of_lt
      (b := ENNReal.ofReal (discreteApqNorm p q ω ^ (p / (p - 1)))) ?_ ENNReal.ofReal_lt_top⟩
    refine (discreteApChar_le_iff hs).mpr fun J hJ ↦ ?_
    rw [discreteApTerm_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    have hS1 := sum_rpow_nonneg hω.nonneg J q
    have hS2 := sum_rpow_nonneg hω.nonneg J (-(p / (p - 1)))
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hS1 hcard.le) _)
        (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _)) (hApq.term_le_norm hJ) hp'.le
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hS1 hcard.le) _)
        (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _),
      ← Real.rpow_mul (div_nonneg hS1 hcard.le),
      show (1 / q) * (p / (p - 1)) = s - 1 by rw [hs1]; ring,
      ← Real.rpow_mul (div_nonneg hS2 hcard.le),
      one_div_mul_cancel hp'.ne', Real.rpow_one, mul_comm] at hpow
    simpa only [discreteWeightSum_def, hexp] using hpow
  · intro hAp
    refine ⟨hω, hp, hq, lt_of_le_of_lt
      (b := ENNReal.ofReal (discreteApNorm s (fun k ↦ (ω k) ^ (-(p / (p - 1)))) ^
        (1 / (p / (p - 1))))) ?_ ENNReal.ofReal_lt_top⟩
    refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
    rw [discreteApqTerm_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    have hS1 := sum_rpow_nonneg hω.nonneg J q
    have hS2 := sum_rpow_nonneg hω.nonneg J (-(p / (p - 1)))
    have hpair := hAp.pairing_le_norm hs hJ
    simp only [discreteWeightSum_def, hexp] at hpair
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (div_nonneg hS2 hcard.le)
        (Real.rpow_nonneg (div_nonneg hS1 hcard.le) _)) hpair (one_div_nonneg.mpr hp'.le)
    rw [Real.mul_rpow (div_nonneg hS2 hcard.le) (Real.rpow_nonneg (div_nonneg hS1 hcard.le) _),
      ← Real.rpow_mul (div_nonneg hS1 hcard.le),
      show (s - 1) * (1 / (p / (p - 1))) = 1 / q by rw [hs1]; field_simp [hq0.ne', hp'.ne'],
      mul_comm] at hpow
    exact hpow

/-- Endpoint power-weight identification: $\omega \in \mathcal{A}(1, q)(\mathbb{Z}) \iff
\omega^q \in \mathcal{A}_1(\mathbb{Z})$ for $1 < q < \infty$. -/
theorem isDiscreteA1q_iff_rpow {q : ℝ} (hq : 1 < q) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteA1q q ω ↔ IsDiscreteA1 (fun k ↦ (ω k) ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hwq : IsDiscreteWeight (fun k ↦ (ω k) ^ q) := fun k ↦ Real.rpow_pos_of_pos (hω.pos k) q
  have hrel : ∀ (J : Finset ℤ) (k : ℤ),
      discreteWeightSum (fun j ↦ (ω j) ^ q) J / (J.card : ℝ) / (ω k) ^ q =
      (((∑ j ∈ J, (ω j) ^ q) / (J.card : ℝ)) ^ (1 / q) * (ω k)⁻¹) ^ q := by
    intro J k
    have hS := sum_rpow_nonneg hω.nonneg J q
    rw [discreteWeightSum_def,
      Real.mul_rpow (Real.rpow_nonneg (div_nonneg hS (Nat.cast_nonneg _)) _)
        (inv_nonneg.mpr (hω.nonneg k)),
      ← Real.rpow_mul (div_nonneg hS (Nat.cast_nonneg _)),
      one_div_mul_cancel hq0.ne', Real.rpow_one, Real.inv_rpow (hω.nonneg k) q, div_eq_mul_inv]
  constructor
  · intro hA1q
    refine ⟨hwq, lt_of_le_of_lt (b := ENNReal.ofReal (discreteA1qNorm q ω ^ q)) ?_
      ENNReal.ofReal_lt_top⟩
    refine discreteA1Char_le_iff.mpr fun J hJ k hk ↦ ENNReal.ofReal_le_ofReal ?_
    have hS := sum_rpow_nonneg hω.nonneg J q
    have hnonneg : 0 ≤ ((∑ j ∈ J, (ω j) ^ q) / (J.card : ℝ)) ^ (1 / q) * (ω k)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hS (Nat.cast_nonneg _)) _)
        (inv_nonneg.mpr (hω.nonneg k))
    rw [hrel]
    exact Real.rpow_le_rpow hnonneg (hA1q.term_le_norm hJ hk) hq0.le
  · intro hA1
    refine ⟨hω, hq, lt_of_le_of_lt
      (b := ENNReal.ofReal (discreteA1Norm (fun k ↦ (ω k) ^ q) ^ (1 / q))) ?_
      ENNReal.ofReal_lt_top⟩
    refine discreteA1qChar_le_iff.mpr fun J hJ k hk ↦ ENNReal.ofReal_le_ofReal ?_
    have hS := sum_rpow_nonneg hω.nonneg J q
    have hnonneg : 0 ≤ ((∑ j ∈ J, (ω j) ^ q) / (J.card : ℝ)) ^ (1 / q) * (ω k)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hS (Nat.cast_nonneg _)) _)
        (inv_nonneg.mpr (hω.nonneg k))
    have havg := hA1.avg_le_norm_mul hJ hk
    rw [← div_le_iff₀ (hwq.pos k), hrel] at havg
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) havg (one_div_nonneg.mpr hq0.le)
    rwa [← Real.rpow_mul hnonneg, mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow

/-- Endpoint power-weight identification: $\omega \in \mathcal{A}(p, \infty)(\mathbb{Z}) \iff
\omega^{-p'} \in \mathcal{A}_1(\mathbb{Z})$ for $1 < p < \infty$. -/
theorem isDiscreteApInfty_iff_rpow {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteApInfty p ω ↔ IsDiscreteA1 (fun k ↦ (ω k) ^ (-(p / (p - 1)))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  have hw' : IsDiscreteWeight (fun k ↦ (ω k) ^ (-(p / (p - 1)))) :=
    fun k ↦ Real.rpow_pos_of_pos (hω.pos k) _
  have hrel : ∀ (J : Finset ℤ) (k : ℤ),
      discreteWeightSum (fun j ↦ (ω j) ^ (-(p / (p - 1)))) J / (J.card : ℝ) /
        (ω k) ^ (-(p / (p - 1))) =
      (ω k * ((∑ j ∈ J, (ω j) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^
        (1 / (p / (p - 1)))) ^ (p / (p - 1)) := by
    intro J k
    have hS := sum_rpow_nonneg hω.nonneg J (-(p / (p - 1)))
    rw [discreteWeightSum_def, Real.mul_rpow (hω.nonneg k)
      (Real.rpow_nonneg (div_nonneg hS (Nat.cast_nonneg _)) _),
      ← Real.rpow_mul (div_nonneg hS (Nat.cast_nonneg _)),
      one_div_mul_cancel hp'.ne', Real.rpow_one,
      Real.rpow_neg (hω.nonneg k), div_inv_eq_mul, mul_comm]
  constructor
  · intro hApI
    refine ⟨hw', lt_of_le_of_lt (b := ENNReal.ofReal (discreteApInftyNorm p ω ^ (p / (p - 1)))) ?_
      ENNReal.ofReal_lt_top⟩
    refine discreteA1Char_le_iff.mpr fun J hJ k hk ↦ ENNReal.ofReal_le_ofReal ?_
    have hS := sum_rpow_nonneg hω.nonneg J (-(p / (p - 1)))
    have hnonneg : 0 ≤ ω k * ((∑ j ∈ J, (ω j) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^
        (1 / (p / (p - 1))) :=
      mul_nonneg (hω.nonneg k) (Real.rpow_nonneg (div_nonneg hS (Nat.cast_nonneg _)) _)
    rw [hrel]
    exact Real.rpow_le_rpow hnonneg (hApI.term_le_norm hJ hk) hp'.le
  · intro hA1
    refine ⟨hω, hp, lt_of_le_of_lt
      (b := ENNReal.ofReal (discreteA1Norm (fun k ↦ (ω k) ^ (-(p / (p - 1)))) ^
        (1 / (p / (p - 1))))) ?_ ENNReal.ofReal_lt_top⟩
    refine discreteApInftyChar_le_iff.mpr fun J hJ k hk ↦ ENNReal.ofReal_le_ofReal ?_
    have hS := sum_rpow_nonneg hω.nonneg J (-(p / (p - 1)))
    have hnonneg : 0 ≤ ω k * ((∑ j ∈ J, (ω j) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^
        (1 / (p / (p - 1))) :=
      mul_nonneg (hω.nonneg k) (Real.rpow_nonneg (div_nonneg hS (Nat.cast_nonneg _)) _)
    have havg := hA1.avg_le_norm_mul hJ hk
    rw [← div_le_iff₀ (hw'.pos k), hrel] at havg
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) havg (one_div_nonneg.mpr hp'.le)
    rwa [← Real.rpow_mul hnonneg, mul_one_div_cancel hp'.ne', Real.rpow_one] at hpow

/-- Symmetric-interval characterization of $\mathcal{A}(p, q)(\mathbb{Z})$ ($1 < p, q$). -/
theorem isDiscreteApq_iff_symmInterval {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {ω : ℤ → ℝ}
    (hω : IsDiscreteWeight ω) :
    IsDiscreteApq p q ω ↔ ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (N : ℕ),
      ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ q) /
        ((discreteSymmInterval m N).card : ℝ)) ^ (1 / q) *
        ((∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(p / (p - 1)))) /
          ((discreteSymmInterval m N).card : ℝ)) ^ (1 / (p / (p - 1))) ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  set r : ℝ := 1 + q / (p / (p - 1))
  have hr : 1 < r := by dsimp [r]; linarith [div_pos hq0 hp']
  have hr1 : r - 1 = q / (p / (p - 1)) := by dsimp [r]; ring
  have hwq : IsDiscreteWeight (fun k ↦ (ω k) ^ q) := fun k ↦ Real.rpow_pos_of_pos (hω.pos k) q
  have hexp : ∀ k : ℤ, ((ω k) ^ q) ^ (-(1 / (r - 1))) = (ω k) ^ (-(p / (p - 1))) := fun k ↦ by
    rw [← Real.rpow_mul (hω.nonneg k), hr1]; congr 1; field_simp [hq0.ne', hp'.ne']
  rw [isDiscreteApq_iff_rpow_right hp hq hω, isDiscreteAp_iff_symmInterval hr hwq]
  constructor
  · rintro ⟨C, hC, hsymm⟩
    refine ⟨C ^ (1 / q), Real.rpow_pos_of_pos hC _, fun m N ↦ ?_⟩
    have hS1 : 0 ≤ ∑ k ∈ discreteSymmInterval m N, (ω k) ^ q :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
    have hS2 : 0 ≤ ∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(p / (p - 1))) :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
    have hcard : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have h := hsymm m N
    simp only [discreteWeightSum_def, hexp] at h
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (div_nonneg hS1 hcard.le)
        (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _)) h (one_div_nonneg.mpr hq0.le)
    rw [Real.mul_rpow (div_nonneg hS1 hcard.le) (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _),
      ← Real.rpow_mul (div_nonneg hS2 hcard.le),
      show (r - 1) * (1 / q) = 1 / (p / (p - 1)) by rw [hr1]; field_simp [hq0.ne', hp'.ne']] at hpow
    exact hpow
  · rintro ⟨C, hC, hsymm⟩
    refine ⟨C ^ q, Real.rpow_pos_of_pos hC q, fun m N ↦ ?_⟩
    have hS1 : 0 ≤ ∑ k ∈ discreteSymmInterval m N, (ω k) ^ q :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
    have hS2 : 0 ≤ ∑ k ∈ discreteSymmInterval m N, (ω k) ^ (-(p / (p - 1))) :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
    have hcard : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    simp only [discreteWeightSum_def, hexp]
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hS1 hcard.le) _)
        (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _)) (hsymm m N) hq0.le
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hS1 hcard.le) _)
        (Real.rpow_nonneg (div_nonneg hS2 hcard.le) _),
      ← Real.rpow_mul (div_nonneg hS1 hcard.le), one_div_mul_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul (div_nonneg hS2 hcard.le),
      show (1 / (p / (p - 1))) * q = r - 1 by rw [hr1]; ring] at hpow
    exact hpow

/-- Symmetric-interval characterization of $\mathcal{A}(1, q)(\mathbb{Z})$ ($1 < q$). -/
theorem isDiscreteA1q_iff_symmInterval {q : ℝ} (hq : 1 < q) {ω : ℤ → ℝ}
    (hω : IsDiscreteWeight ω) :
    IsDiscreteA1q q ω ↔ ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (N : ℕ) (k : ℤ),
      k ∈ discreteSymmInterval m N →
        ((∑ j ∈ discreteSymmInterval m N, (ω j) ^ q) /
          ((discreteSymmInterval m N).card : ℝ)) ^ (1 / q) * (ω k)⁻¹ ≤ C := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hwq : IsDiscreteWeight (fun k ↦ (ω k) ^ q) := fun k ↦ Real.rpow_pos_of_pos (hω.pos k) q
  have hrel : ∀ (m : ℤ) (N : ℕ) (k : ℤ),
      discreteWeightSum (fun j ↦ (ω j) ^ q) (discreteSymmInterval m N) /
        ((discreteSymmInterval m N).card : ℝ) / (ω k) ^ q =
      (((∑ j ∈ discreteSymmInterval m N, (ω j) ^ q) /
        ((discreteSymmInterval m N).card : ℝ)) ^ (1 / q) * (ω k)⁻¹) ^ q := by
    intro m N k
    have hS : 0 ≤ ∑ j ∈ discreteSymmInterval m N, (ω j) ^ q :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _
    have hcard : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    rw [discreteWeightSum_def, Real.mul_rpow (Real.rpow_nonneg (div_nonneg hS hcard.le) _)
      (inv_nonneg.mpr (hω.nonneg k)), ← Real.rpow_mul (div_nonneg hS hcard.le),
      one_div_mul_cancel hq0.ne', Real.rpow_one, Real.inv_rpow (hω.nonneg k) q, div_eq_mul_inv]
  rw [isDiscreteA1q_iff_rpow hq hω, isDiscreteA1_iff_symmInterval hwq]
  constructor
  · rintro ⟨C, hC, hsymm⟩
    refine ⟨C ^ (1 / q), Real.rpow_pos_of_pos hC _, fun m N k hk ↦ ?_⟩
    have h := hsymm m N k hk
    rw [hrel] at h
    have hS : 0 ≤ ∑ j ∈ discreteSymmInterval m N, (ω j) ^ q :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _
    have hcard : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have hnonneg : 0 ≤ ((∑ j ∈ discreteSymmInterval m N, (ω j) ^ q) /
        ((discreteSymmInterval m N).card : ℝ)) ^ (1 / q) * (ω k)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hS hcard.le) _) (inv_nonneg.mpr (hω.nonneg k))
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) h (one_div_nonneg.mpr hq0.le)
    rwa [← Real.rpow_mul hnonneg, mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow
  · rintro ⟨C, hC, hsymm⟩
    refine ⟨C ^ q, Real.rpow_pos_of_pos hC q, fun m N k hk ↦ ?_⟩
    rw [hrel]
    have hS : 0 ≤ ∑ j ∈ discreteSymmInterval m N, (ω j) ^ q :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _
    have hcard : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have hnonneg : 0 ≤ ((∑ j ∈ discreteSymmInterval m N, (ω j) ^ q) /
        ((discreteSymmInterval m N).card : ℝ)) ^ (1 / q) * (ω k)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hS hcard.le) _) (inv_nonneg.mpr (hω.nonneg k))
    exact Real.rpow_le_rpow hnonneg (hsymm m N k hk) hq0.le

/-- Symmetric-interval characterization of $\mathcal{A}(p, \infty)(\mathbb{Z})$ ($1 < p$). -/
theorem isDiscreteApInfty_iff_symmInterval {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ}
    (hω : IsDiscreteWeight ω) :
    IsDiscreteApInfty p ω ↔ ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (N : ℕ) (k : ℤ),
      k ∈ discreteSymmInterval m N →
        ω k * ((∑ j ∈ discreteSymmInterval m N, (ω j) ^ (-(p / (p - 1)))) /
          ((discreteSymmInterval m N).card : ℝ)) ^ (1 / (p / (p - 1))) ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  have hw' : IsDiscreteWeight (fun k ↦ (ω k) ^ (-(p / (p - 1)))) :=
    fun k ↦ Real.rpow_pos_of_pos (hω.pos k) _
  have hrel : ∀ (m : ℤ) (N : ℕ) (k : ℤ),
      discreteWeightSum (fun j ↦ (ω j) ^ (-(p / (p - 1)))) (discreteSymmInterval m N) /
        ((discreteSymmInterval m N).card : ℝ) / (ω k) ^ (-(p / (p - 1))) =
      (ω k * ((∑ j ∈ discreteSymmInterval m N, (ω j) ^ (-(p / (p - 1)))) /
        ((discreteSymmInterval m N).card : ℝ)) ^ (1 / (p / (p - 1)))) ^ (p / (p - 1)) := by
    intro m N k
    have hS : 0 ≤ ∑ j ∈ discreteSymmInterval m N, (ω j) ^ (-(p / (p - 1))) :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _
    have hcard : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    rw [discreteWeightSum_def, Real.mul_rpow (hω.nonneg k)
      (Real.rpow_nonneg (div_nonneg hS hcard.le) _),
      ← Real.rpow_mul (div_nonneg hS hcard.le), one_div_mul_cancel hp'.ne', Real.rpow_one,
      Real.rpow_neg (hω.nonneg k), div_inv_eq_mul, mul_comm]
  rw [isDiscreteApInfty_iff_rpow hp hω, isDiscreteA1_iff_symmInterval hw']
  constructor
  · rintro ⟨C, hC, hsymm⟩
    refine ⟨C ^ (1 / (p / (p - 1))), Real.rpow_pos_of_pos hC _, fun m N k hk ↦ ?_⟩
    have h := hsymm m N k hk
    rw [hrel] at h
    have hS : 0 ≤ ∑ j ∈ discreteSymmInterval m N, (ω j) ^ (-(p / (p - 1))) :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _
    have hcard : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have hnonneg : 0 ≤ ω k * ((∑ j ∈ discreteSymmInterval m N, (ω j) ^ (-(p / (p - 1)))) /
        ((discreteSymmInterval m N).card : ℝ)) ^ (1 / (p / (p - 1))) :=
      mul_nonneg (hω.nonneg k) (Real.rpow_nonneg (div_nonneg hS hcard.le) _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) h (one_div_nonneg.mpr hp'.le)
    rwa [← Real.rpow_mul hnonneg, mul_one_div_cancel hp'.ne', Real.rpow_one] at hpow
  · rintro ⟨C, hC, hsymm⟩
    refine ⟨C ^ (p / (p - 1)), Real.rpow_pos_of_pos hC _, fun m N k hk ↦ ?_⟩
    rw [hrel]
    have hS : 0 ≤ ∑ j ∈ discreteSymmInterval m N, (ω j) ^ (-(p / (p - 1))) :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _
    have hcard : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have hnonneg : 0 ≤ ω k * ((∑ j ∈ discreteSymmInterval m N, (ω j) ^ (-(p / (p - 1)))) /
        ((discreteSymmInterval m N).card : ℝ)) ^ (1 / (p / (p - 1))) :=
      mul_nonneg (hω.nonneg k) (Real.rpow_nonneg (div_nonneg hS hcard.le) _)
    exact Real.rpow_le_rpow hnonneg (hsymm m N k hk) hp'.le

/-- Monotonicity of $\mathcal{A}(p, q)(\mathbb{Z})$ downwards in the second exponent. -/
theorem IsDiscreteApq.mono_right {p q₁ q₂ : ℝ} (hq₁ : 1 < q₁) (hq : q₁ ≤ q₂) {ω : ℤ → ℝ}
    (h : IsDiscreteApq p q₂ ω) : IsDiscreteApq p q₁ ω := by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact h
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₂0 : 0 < q₂ := hq₁0.trans hlt
  refine ⟨h.1, h.2.1, hq₁, lt_of_le_of_lt (b := ENNReal.ofReal (discreteApqNorm p q₂ ω)) ?_
    ENNReal.ofReal_lt_top⟩
  refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
  rw [discreteApqTerm_def]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hr : 1 < q₂ / q₁ := (one_lt_div hq₁0).mpr hlt
  have hhol := sum_abs_mul_weight_le_rpow_mul_weightSum hr (ω := fun _ ↦ (1 : ℝ)) (J := J)
    (fun _ _ ↦ zero_le_one) (fun k ↦ (ω k) ^ q₁)
  simp only [mul_one, discreteWeightSum_const_one] at hhol
  have hsum1 : ∑ k ∈ J, |(ω k) ^ q₁| = ∑ k ∈ J, (ω k) ^ q₁ :=
    Finset.sum_congr rfl fun k _ ↦ abs_of_pos (Real.rpow_pos_of_pos (h.1.pos k) q₁)
  have hsum2 : ∑ k ∈ J, |(ω k) ^ q₁| ^ (q₂ / q₁) = ∑ k ∈ J, (ω k) ^ q₂ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos (h.1.pos k) q₁), ← Real.rpow_mul (h.1.nonneg k),
        mul_div_cancel₀ _ hq₁0.ne']
  rw [hsum1, hsum2] at hhol
  have havg : ((∑ k ∈ J, (ω k) ^ q₁) / (J.card : ℝ)) ^ (1 / q₁) ≤
      ((∑ k ∈ J, (ω k) ^ q₂) / (J.card : ℝ)) ^ (1 / q₂) := by
    have h1 : (∑ k ∈ J, (ω k) ^ q₁) / (J.card : ℝ) ≤
        ((∑ k ∈ J, (ω k) ^ q₂) / (J.card : ℝ)) ^ (q₁ / q₂) := by
      rw [Real.div_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (h.1.nonneg k) _) hcard.le,
        div_le_div_iff₀ hcard (Real.rpow_pos_of_pos hcard _)]
      refine (mul_le_mul_of_nonneg_right hhol (Real.rpow_nonneg hcard.le _)).trans_eq ?_
      rw [one_div_div, mul_assoc, ← Real.rpow_add hcard, sub_add_cancel, Real.rpow_one]
    have hpow := Real.rpow_le_rpow (div_nonneg
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (h.1.nonneg k) _) hcard.le)
      h1 (one_div_nonneg.mpr hq₁0.le)
    rw [← Real.rpow_mul (div_nonneg
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (h.1.nonneg k) _) hcard.le),
      show q₁ / q₂ * (1 / q₁) = 1 / q₂ by field_simp [hq₁0.ne', hq₂0.ne']] at hpow
    exact hpow
  exact (mul_le_mul_of_nonneg_right havg (Real.rpow_nonneg (div_nonneg
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (h.1.nonneg k) _) hcard.le) _)).trans
    (h.term_le_norm hJ)

/-- Embedding $\mathcal{A}(p, \infty)(\mathbb{Z}) \subseteq \mathcal{A}(p, q)(\mathbb{Z})$ for
every $1 < p, q < \infty$. -/
theorem IsDiscreteApInfty.isDiscreteApq {p q : ℝ} (hq : 1 < q) {ω : ℤ → ℝ}
    (h : IsDiscreteApInfty p ω) : IsDiscreteApq p q ω := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨h.1, h.2.1, hq, lt_of_le_of_lt (b := ENNReal.ofReal (discreteApInftyNorm p ω)) ?_
    ENNReal.ofReal_lt_top⟩
  refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
  rw [discreteApqTerm_def]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  obtain ⟨k₀, hk₀, hmax⟩ := J.exists_max_image ω hJ.nonempty
  have havg : ((∑ k ∈ J, (ω k) ^ q) / (J.card : ℝ)) ^ (1 / q) ≤ ω k₀ := by
    have hsum : ∑ k ∈ J, (ω k) ^ q ≤ (J.card : ℝ) * (ω k₀) ^ q := by
      calc ∑ k ∈ J, (ω k) ^ q ≤ ∑ _k ∈ J, (ω k₀) ^ q :=
            Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (h.1.nonneg k) (hmax k hk) hq0.le
        _ = (J.card : ℝ) * (ω k₀) ^ q := by simp
    have hdiv : (∑ k ∈ J, (ω k) ^ q) / (J.card : ℝ) ≤ (ω k₀) ^ q := by
      rwa [div_le_iff₀ hcard, mul_comm]
    have hpow := Real.rpow_le_rpow (div_nonneg
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (h.1.nonneg k) _) hcard.le)
      hdiv (one_div_nonneg.mpr hq0.le)
    rwa [← Real.rpow_mul (h.1.nonneg k₀), mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow
  exact (mul_le_mul_of_nonneg_right havg (Real.rpow_nonneg (div_nonneg
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (h.1.nonneg k) _) hcard.le) _)).trans
    (h.term_le_norm hJ hk₀)

private lemma one_div_lt_one_of_one_lt {x : ℝ} (hx : 1 < x) : 1 / x < 1 :=
  (div_lt_one (zero_lt_one.trans hx)).mpr hx

private lemma one_lt_one_div_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 1 < 1 / x :=
  (one_lt_div hx0).mpr hx1

private lemma one_div_lt_one_div_of_gt {a b : ℝ} (hb : 0 < b) (hab : b < a) : 1 / a < 1 / b :=
  one_div_lt_one_div_of_lt hb hab

private lemma one_div_le_one_div_of_ge {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) : 1 / a ≤ 1 / b :=
  one_div_le_one_div_of_le hb hab

private lemma rpow_avg_le_max_of_pos {f : ℤ → ℝ} (hf : ∀ k, 0 < f k) {q : ℝ} (hq : 0 < q)
    {J : Finset ℤ} (hJ : J.Nonempty) {k₀ : ℤ} (hmax : ∀ k ∈ J, f k ≤ f k₀) :
    ((∑ k ∈ J, (f k) ^ q) / (J.card : ℝ)) ^ (1 / q) ≤ f k₀ := by
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hS : 0 ≤ ∑ k ∈ J, (f k) ^ q :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf k).le _
  have hsum : ∑ k ∈ J, (f k) ^ q ≤ (f k₀) ^ q * (J.card : ℝ) := by
    calc ∑ k ∈ J, (f k) ^ q ≤ ∑ _k ∈ J, (f k₀) ^ q :=
          Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (hf k).le (hmax k hk) hq.le
      _ = (f k₀) ^ q * (J.card : ℝ) := by simp [mul_comm]
  have hdiv : (∑ k ∈ J, (f k) ^ q) / (J.card : ℝ) ≤ (f k₀) ^ q := by
    rwa [div_le_iff₀ hcard]
  have hpow := Real.rpow_le_rpow (div_nonneg hS hcard.le) hdiv (one_div_nonneg.mpr hq.le)
  rwa [← Real.rpow_mul (hf k₀).le, mul_one_div_cancel hq.ne', Real.rpow_one] at hpow

private lemma rpow_avg_mono_of_le {f : ℤ → ℝ} (hf : ∀ k, 0 < f k) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp : p₁ < p₂) {J : Finset ℤ} (hJ : J.Nonempty) :
    ((∑ k ∈ J, (f k) ^ p₁) / (J.card : ℝ)) ^ (1 / p₁) ≤
      ((∑ k ∈ J, (f k) ^ p₂) / (J.card : ℝ)) ^ (1 / p₂) := by
  have hp₂ : 0 < p₂ := hp₁.trans hp
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hS₁ : 0 ≤ ∑ k ∈ J, (f k) ^ p₁ :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf k).le _
  have hS₂ : 0 ≤ ∑ k ∈ J, (f k) ^ p₂ :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf k).le _
  have hr : 1 < p₂ / p₁ := (one_lt_div hp₁).mpr hp
  have hhol := sum_abs_mul_weight_le_rpow_mul_weightSum hr (ω := fun _ ↦ (1 : ℝ)) (J := J)
    (fun _ _ ↦ zero_le_one) (fun k ↦ (f k) ^ p₁)
  simp only [mul_one, discreteWeightSum_const_one] at hhol
  have hsum1 : ∑ k ∈ J, |(f k) ^ p₁| = ∑ k ∈ J, (f k) ^ p₁ :=
    Finset.sum_congr rfl fun k _ ↦ abs_of_pos (Real.rpow_pos_of_pos (hf k) p₁)
  have hsum2 : ∑ k ∈ J, |(f k) ^ p₁| ^ (p₂ / p₁) = ∑ k ∈ J, (f k) ^ p₂ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos (hf k) p₁), ← Real.rpow_mul (hf k).le,
        mul_div_cancel₀ _ hp₁.ne']
  rw [hsum1, hsum2] at hhol
  have h1 : (∑ k ∈ J, (f k) ^ p₁) / (J.card : ℝ) ≤
      ((∑ k ∈ J, (f k) ^ p₂) / (J.card : ℝ)) ^ (p₁ / p₂) := by
    rw [Real.div_rpow hS₂ hcard.le, div_le_div_iff₀ hcard (Real.rpow_pos_of_pos hcard _)]
    refine (mul_le_mul_of_nonneg_right hhol (Real.rpow_nonneg hcard.le _)).trans_eq ?_
    rw [one_div_div, mul_assoc, ← Real.rpow_add hcard, sub_add_cancel, Real.rpow_one]
  have hpow := Real.rpow_le_rpow (div_nonneg hS₁ hcard.le) h1 (one_div_nonneg.mpr hp₁.le)
  rw [← Real.rpow_mul (div_nonneg hS₂ hcard.le),
    show p₁ / p₂ * (1 / p₁) = 1 / p₂ by field_simp [hp₁.ne', hp₂.ne']] at hpow
  exact hpow

/-- Open-endedness of $\mathcal{A}(p, q)(\mathbb{Z})$ along the Sobolev line $1/q = 1/p - \alpha$:
if $0 < \alpha < 1$, $1 < p < 1/\alpha$, $1/q = 1/p - \alpha$, and $\omega \in \mathcal{A}(p, q)$,
then there exist $1 < p_1 < p < p_2 < 1/\alpha$ with $1/q_i = 1/p_i - \alpha$ such that
$\omega \in \mathcal{A}(p_i, q_i)$ for $i = 1, 2$. -/
theorem IsDiscreteApq.exists_open_neighbors {α p q : ℝ} (hα0 : 0 < α)
    (hp1 : 1 < p) (hpα : p < 1 / α) (hpq : 1 / q = 1 / p - α) {ω : ℤ → ℝ}
    (hω : IsDiscreteApq p q ω) :
    ∃ (p₁ p₂ q₁ q₂ : ℝ), 1 < p₁ ∧ p₁ < p ∧ p < p₂ ∧ p₂ < 1 / α ∧
      1 / q₁ = 1 / p₁ - α ∧ 1 / q₂ = 1 / p₂ - α ∧
      IsDiscreteApq p₁ q₁ ω ∧ IsDiscreteApq p₂ q₂ ω := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1p_gt : α < 1 / p := by rwa [lt_div_iff₀ hp0, mul_comm, ← lt_div_iff₀ hα0]
  have h1p_lt : 1 / p < 1 := one_div_lt_one_of_one_lt hp1
  have hq_inv_pos : 0 < 1 / q := by linarith
  have hq1 : 1 < q := by
    rw [← one_div_one_div q]; exact one_lt_one_div_of_pos_lt_one hq_inv_pos (by linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
  obtain ⟨r₁, hr₁, hRH₁⟩ :=
    ((isDiscreteApq_iff_rpow_left hp1 hq1 hω.1).mp hω).isDiscreteAInfty.exists_isDiscreteRH
  obtain ⟨r₂, hr₂, hRH₂⟩ :=
    ((isDiscreteApq_iff_rpow_right hp1 hq1 hω.1).mp hω).isDiscreteAInfty.exists_isDiscreteRH
  have hr₁0 : 0 < r₁ := zero_lt_one.trans hr₁
  have hr₂0 : 0 < r₂ := zero_lt_one.trans hr₂
  set δ₁ : ℝ := min ((1 - 1 / p) * (1 - 1 / r₁) / 2) ((1 - 1 / p) / 2)
  have hδ₁ : 0 < δ₁ := lt_min
    (div_pos (mul_pos (sub_pos.mpr h1p_lt) (sub_pos.mpr (one_div_lt_one_of_one_lt hr₁)))
      zero_lt_two)
    (div_pos (sub_pos.mpr h1p_lt) zero_lt_two)
  set p₁ : ℝ := 1 / (1 / p + δ₁)
  have h1p₁ : 1 / p₁ = 1 / p + δ₁ := one_div_one_div _
  have h1p₁_lt : 1 / p₁ < 1 := by
    have : δ₁ ≤ (1 - 1 / p) / 2 := min_le_right _ _
    linarith
  have hp₁_gt : 1 < p₁ :=
    one_lt_one_div_of_pos_lt_one (by positivity) (by rw [← h1p₁]; exact h1p₁_lt)
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁_gt
  have hp₁_lt : p₁ < p := by
    rw [← one_div_one_div p]
    exact one_div_lt_one_div_of_gt (by positivity) (by linarith)
  set q₁ : ℝ := 1 / (1 / p₁ - α)
  have h1q₁ : 1 / q₁ = 1 / p₁ - α := one_div_one_div _
  have hq₁_gt : 1 < q₁ := one_lt_one_div_of_pos_lt_one (by linarith) (by linarith)
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁_gt
  set δ₂ : ℝ := min ((1 / p - α) * (1 - 1 / r₂) / 2) ((1 / p - α) / 2)
  have hδ₂ : 0 < δ₂ := lt_min
    (div_pos (mul_pos (sub_pos.mpr h1p_gt) (sub_pos.mpr (one_div_lt_one_of_one_lt hr₂)))
      zero_lt_two)
    (div_pos (sub_pos.mpr h1p_gt) zero_lt_two)
  set p₂ : ℝ := 1 / (1 / p - δ₂)
  have h1p₂ : 1 / p₂ = 1 / p - δ₂ := one_div_one_div _
  have h1p₂_gt : α < 1 / p₂ := by
    have : δ₂ ≤ (1 / p - α) / 2 := min_le_right _ _
    linarith
  have hp₂0 : 0 < p₂ := one_div_pos.mpr (by linarith)
  have hp₂_gt : p < p₂ := by
    rw [← one_div_one_div p]
    exact one_div_lt_one_div_of_gt (by linarith) (by linarith)
  have hp₂_lt : p₂ < 1 / α := by
    rw [lt_div_iff₀ hα0, mul_comm, ← lt_div_iff₀ hp₂0]; exact h1p₂_gt
  set q₂ : ℝ := 1 / (1 / p₂ - α)
  have h1q₂ : 1 / q₂ = 1 / p₂ - α := one_div_one_div _
  have hq₂_gt : 1 < q₂ := one_lt_one_div_of_pos_lt_one (by linarith) (by linarith)
  have hq₂0 : 0 < q₂ := zero_lt_one.trans hq₂_gt
  have hApq₁ : IsDiscreteApq p₁ q₁ ω := by
    have hp₁' : 0 < p₁ / (p₁ - 1) := div_pos hp₁0 (sub_pos.mpr hp₁_gt)
    have hinv_p₁' : 1 / (p₁ / (p₁ - 1)) = 1 - 1 / p₁ := by field_simp [hp₁0.ne']
    have hinv_p' : 1 / (p / (p - 1)) = 1 - 1 / p := by field_simp [hp0.ne']
    have hratio₁_gt : 1 < (p₁ / (p₁ - 1)) / (p / (p - 1)) := by
      rw [one_lt_div hp', ← one_div_one_div (p₁ / (p₁ - 1)), ← one_div_one_div (p / (p - 1))]
      exact one_div_lt_one_div_of_gt (by rw [hinv_p₁']; linarith)
        (by rw [hinv_p₁', hinv_p']; linarith)
    have hratio₁_le : (p₁ / (p₁ - 1)) / (p / (p - 1)) ≤ r₁ := by
      have h2 : δ₁ ≤ (1 - 1 / p) * (1 - 1 / r₁) / 2 := min_le_left _ _
      have hlow : (1 - 1 / p) / r₁ ≤ 1 - 1 / p₁ := by
        rw [div_le_iff₀ hr₁0]; nlinarith [div_mul_cancel₀ (1 : ℝ) hr₁0.ne']
      have h := one_div_le_one_div_of_ge (div_pos (sub_pos.mpr h1p_lt) hr₁0) hlow
      rw [← hinv_p₁', one_div_one_div, ← hinv_p', one_div_div, le_div_iff₀ (one_div_pos.mpr hp'),
        mul_one_div, div_le_iff₀ hp'] at h
      rw [div_le_iff₀ hp']; exact h
    have hRH₁' := hRH₁.mono hratio₁_gt hratio₁_le
    refine ⟨hω.1, hp₁_gt, hq₁_gt, lt_of_le_of_lt
      (b := ENNReal.ofReal (discreteRHNorm ((p₁ / (p₁ - 1)) / (p / (p - 1)))
        (fun k ↦ (ω k) ^ (-(p / (p - 1)))) ^ (1 / (p / (p - 1))) * discreteApqNorm p q ω)) ?_
      ENNReal.ofReal_lt_top⟩
    refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
    rw [discreteApqTerm_def]; refine ENNReal.ofReal_le_ofReal ?_
    have hq₁_lt : q₁ < q := by
      rw [← one_div_one_div q]; exact one_div_lt_one_div_of_gt (one_div_pos.mpr hq0) (by linarith)
    have havg_q₁ := rpow_avg_mono_of_le hω.1.pos hq₁0 hq₁_lt hJ.nonempty
    have hmono := (mul_le_mul_of_nonneg_right havg_q₁ (Real.rpow_nonneg
      (div_nonneg (sum_rpow_nonneg hω.1.nonneg J (-(p / (p - 1)))) (Nat.cast_nonneg J.card))
      _)).trans (hω.term_le_norm hJ)
    have hrh := hRH₁'.rpow_avg_le hJ; simp only [discreteWeightSum_def] at hrh
    have hsum_eq : ∑ k ∈ J, ((ω k) ^ (-(p / (p - 1)))) ^ ((p₁ / (p₁ - 1)) / (p / (p - 1))) =
        ∑ k ∈ J, (ω k) ^ (-(p₁ / (p₁ - 1))) := Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (hω.1.nonneg k)]; congr 1; field_simp [hp'.ne']
    rw [hsum_eq] at hrh
    have hbase :=
      div_nonneg (sum_rpow_nonneg hω.1.nonneg J (-(p₁ / (p₁ - 1)))) (Nat.cast_nonneg J.card)
    have hSq₁ := Real.rpow_nonneg
      (div_nonneg (sum_rpow_nonneg hω.1.nonneg J q₁) (Nat.cast_nonneg J.card)) (1 / q₁)
    have hrh_pow := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hrh (one_div_nonneg.mpr hp'.le)
    rw [Real.mul_rpow (zero_le_one.trans (one_le_discreteRHNorm hRH₁'))
      (div_nonneg (sum_rpow_nonneg hω.1.nonneg J (-(p / (p - 1)))) (Nat.cast_nonneg J.card)),
      ← Real.rpow_mul hbase,
      show 1 / ((p₁ / (p₁ - 1)) / (p / (p - 1))) * (1 / (p / (p - 1))) =
        1 / (p₁ / (p₁ - 1)) by field_simp [hp'.ne', hp₁'.ne']] at hrh_pow
    have hR₁ :=
      Real.rpow_nonneg (zero_le_one.trans (one_le_discreteRHNorm hRH₁')) (1 / (p / (p - 1)))
    exact ((mul_le_mul_of_nonneg_left hrh_pow hSq₁).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hmono hR₁)
  have hApq₂ : IsDiscreteApq p₂ q₂ ω := by
    have hp₂_one : 1 < p₂ := hp1.trans hp₂_gt
    have hp₂' : 0 < p₂ / (p₂ - 1) := div_pos hp₂0 (sub_pos.mpr hp₂_one)
    have hq₂_gt_q : q < q₂ := by
      rw [← one_div_one_div q]
      exact one_div_lt_one_div_of_gt (h1q₂ ▸ one_div_pos.mpr hq₂0) (by linarith [h1q₂, h1p₂])
    have hratio₂_gt : 1 < q₂ / q := (one_lt_div hq0).mpr hq₂_gt_q
    have hratio₂_le : q₂ / q ≤ r₂ := by
      have h2 : δ₂ ≤ (1 / p - α) * (1 - 1 / r₂) / 2 := min_le_left _ _
      have hlow : (1 / q) / r₂ ≤ 1 / q₂ := by
        rw [div_le_iff₀ hr₂0] at *; nlinarith [div_mul_cancel₀ (1 : ℝ) hr₂0.ne']
      have h := one_div_le_one_div_of_ge (div_pos (one_div_pos.mpr hq0) hr₂0) hlow
      rw [one_div_one_div, one_div_div, le_div_iff₀ (one_div_pos.mpr hq0), mul_one_div,
        div_le_iff₀ hq0] at h
      rw [div_le_iff₀ hq0]; exact h
    have hRH₂' := hRH₂.mono hratio₂_gt hratio₂_le
    have hmono_left : IsDiscreteApq p₂ q ω := by
      refine ⟨hω.1, hp₂_one, hq1, lt_of_le_of_lt (b := ENNReal.ofReal (discreteApqNorm p q ω)) ?_
        ENNReal.ofReal_lt_top⟩
      refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
      rw [discreteApqTerm_def]; refine ENNReal.ofReal_le_ofReal ?_
      have hinv_p₂' : 1 / (p₂ / (p₂ - 1)) = 1 - 1 / p₂ := by field_simp [hp₂0.ne']
      have hinv_p' : 1 / (p / (p - 1)) = 1 - 1 / p := by field_simp [hp0.ne']
      have hp₂'_lt : p₂ / (p₂ - 1) < p / (p - 1) := by
        rw [← one_div_one_div (p₂ / (p₂ - 1)), ← one_div_one_div (p / (p - 1))]
        exact one_div_lt_one_div_of_gt (by rw [hinv_p']; linarith)
          (by rw [hinv_p₂', hinv_p']; linarith)
      have havg_p₂ :=
        rpow_avg_mono_of_le (fun k ↦ inv_pos.mpr (hω.1.pos k)) hp₂' hp₂'_lt hJ.nonempty
      have hinv_eq : ∀ (r : ℝ) (k : ℤ), ((ω k)⁻¹) ^ r = (ω k) ^ (-r) := fun r k ↦ by
        rw [Real.inv_rpow (hω.1.nonneg k), Real.rpow_neg (hω.1.nonneg k)]
      simp only [hinv_eq] at havg_p₂
      exact (mul_le_mul_of_nonneg_left havg_p₂ (Real.rpow_nonneg
        (div_nonneg (sum_rpow_nonneg hω.1.nonneg J q) (Nat.cast_nonneg J.card)) (1 / q))).trans
        (hω.term_le_norm hJ)
    refine ⟨hω.1, hp₂_one, hq₂_gt, lt_of_le_of_lt
      (b := ENNReal.ofReal (discreteRHNorm (q₂ / q) (fun k ↦ (ω k) ^ q) ^ (1 / q) *
        discreteApqNorm p₂ q ω)) ?_ ENNReal.ofReal_lt_top⟩
    refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
    rw [discreteApqTerm_def]; refine ENNReal.ofReal_le_ofReal ?_
    have hrh := hRH₂'.rpow_avg_le hJ; simp only [discreteWeightSum_def] at hrh
    have hsum_eq : ∑ k ∈ J, ((ω k) ^ q) ^ (q₂ / q) = ∑ k ∈ J, (ω k) ^ q₂ :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← Real.rpow_mul (hω.1.nonneg k), mul_div_cancel₀ _ hq0.ne']
    rw [hsum_eq] at hrh
    have hbase₂ := div_nonneg (sum_rpow_nonneg hω.1.nonneg J q₂) (Nat.cast_nonneg J.card)
    have hSp₂' := Real.rpow_nonneg
      (div_nonneg (sum_rpow_nonneg hω.1.nonneg J (-(p₂ / (p₂ - 1)))) (Nat.cast_nonneg J.card))
      (1 / (p₂ / (p₂ - 1)))
    have hrh_pow := Real.rpow_le_rpow (Real.rpow_nonneg hbase₂ _) hrh (one_div_nonneg.mpr hq0.le)
    rw [Real.mul_rpow (zero_le_one.trans (one_le_discreteRHNorm hRH₂'))
      (div_nonneg (sum_rpow_nonneg hω.1.nonneg J q) (Nat.cast_nonneg J.card)),
      ← Real.rpow_mul hbase₂,
      show 1 / (q₂ / q) * (1 / q) = 1 / q₂ by field_simp [hq0.ne', hq₂0.ne']] at hrh_pow
    have hR₂ := Real.rpow_nonneg (zero_le_one.trans (one_le_discreteRHNorm hRH₂')) (1 / q)
    exact (mul_le_mul_of_nonneg_right hrh_pow hSp₂').trans
      (by linarith [mul_le_mul_of_nonneg_left (hmono_left.term_le_norm hJ) hR₂])
  exact ⟨p₁, p₂, q₁, q₂, hp₁_gt, hp₁_lt, hp₂_gt, hp₂_lt, h1q₁, h1q₂, hApq₁, hApq₂⟩

/-- Endpoint interpolation stability at $(1, q_0)$: if $0 < \alpha < 1$, $1/q_0 = 1 - \alpha$,
and $\omega \in \mathcal{A}(1, q_0)$, then there exist $p_1 \in (1, 1/\alpha)$ and
$q_1 \in (q_0, \infty)$ with $1/q_1 = 1/p_1 - \alpha$ such that $\omega \in \mathcal{A}(p, q)$
for all $t \in [0, 1)$, $1/p = t + (1 - t)/p_1$, $1/q = t/q_0 + (1 - t)/q_1$. -/
theorem IsDiscreteA1q.exists_interp_apq {α q₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq₀ : 1 / q₀ = 1 - α) {ω : ℤ → ℝ} (hω : IsDiscreteA1q q₀ ω) :
    ∃ (p₁ q₁ : ℝ), 1 < p₁ ∧ p₁ < 1 / α ∧ q₀ < q₁ ∧ 1 / q₁ = 1 / p₁ - α ∧
      ∀ {t p q : ℝ}, 0 ≤ t → t < 1 → 1 / p = t + (1 - t) / p₁ →
        1 / q = t / q₀ + (1 - t) / q₁ → IsDiscreteApq p q ω := by
  have h1q₀_pos : 0 < 1 / q₀ := by linarith
  have hq₀_gt : 1 < q₀ := by
    rw [← one_div_one_div q₀]
    exact one_lt_one_div_of_pos_lt_one h1q₀_pos (by linarith)
  have hq₀0 : 0 < q₀ := zero_lt_one.trans hq₀_gt
  obtain ⟨r₀, hr₀, hRH₀⟩ :=
    ((isDiscreteA1q_iff_rpow hq₀_gt hω.1).mp hω).isDiscreteAInfty.exists_isDiscreteRH
  have hr₀0 : 0 < r₀ := zero_lt_one.trans hr₀
  set q₁ : ℝ := q₀ * r₀
  have hq₁_gt_q₀ : q₀ < q₁ := lt_mul_of_one_lt_right hq₀0 hr₀
  have hq₁_gt : 1 < q₁ := hq₀_gt.trans hq₁_gt_q₀
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁_gt
  have h1q₁_lt : 1 / q₁ < 1 / q₀ := one_div_lt_one_div_of_gt hq₀0 hq₁_gt_q₀
  set p₁ : ℝ := 1 / (1 / q₁ + α)
  have h1p₁ : 1 / p₁ = 1 / q₁ + α := one_div_one_div _
  have h1q₁ : 1 / q₁ = 1 / p₁ - α := by linarith
  have hp₁_gt : 1 < p₁ := one_lt_one_div_of_pos_lt_one (by positivity)
    (by linarith [one_div_pos.mpr hq₁0])
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁_gt
  have hp₁_lt : p₁ < 1 / α := by
    rw [lt_div_iff₀ hα0, mul_comm, ← lt_div_iff₀ hp₁0, h1p₁]; linarith [one_div_pos.mpr hq₁0]
  refine ⟨p₁, q₁, hp₁_gt, hp₁_lt, hq₁_gt_q₀, h1q₁, ?_⟩
  intro t p q ht0 ht1 h1p h1q
  have hp₁_inv_lt : 1 / p₁ < 1 := one_div_lt_one_of_one_lt hp₁_gt
  have h1p_pos : 0 < 1 / p := by
    rw [h1p]; exact add_pos_of_nonneg_of_pos ht0 (div_pos (sub_pos.mpr ht1) hp₁0)
  have h1p_lt : 1 / p < 1 := by
    rw [h1p]
    have hmul : (1 - t) / p₁ < 1 - t := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hp₁_inv_lt (sub_pos.mpr ht1)
    linarith
  have hp_gt : 1 < p := by
    rw [← one_div_one_div p]
    exact one_lt_one_div_of_pos_lt_one h1p_pos h1p_lt
  have hp0 : 0 < p := zero_lt_one.trans hp_gt
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp_gt)
  have h1q_pos : 0 < 1 / q := by
    rw [h1q]
    exact add_pos_of_nonneg_of_pos (div_nonneg ht0 hq₀0.le) (div_pos (sub_pos.mpr ht1) hq₁0)
  have h1q_lt : 1 / q < 1 := by
    rw [h1q]
    have h1q₁_lt1 : 1 / q₁ < 1 := one_div_lt_one_of_one_lt hq₁_gt
    have hmul1 : t / q₀ ≤ t := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left (one_div_lt_one_of_one_lt hq₀_gt).le ht0
    have hmul2 : (1 - t) / q₁ < 1 - t := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h1q₁_lt1 (sub_pos.mpr ht1)
    linarith
  have hq_gt : 1 < q := by
    rw [← one_div_one_div q]
    exact one_lt_one_div_of_pos_lt_one h1q_pos h1q_lt
  have hq0 : 0 < q := zero_lt_one.trans hq_gt
  have h1q_lt_q₀ : 1 / q < 1 / q₀ := by
    rw [h1q]
    have hmul : (1 - t) / q₁ < (1 - t) / q₀ := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h1q₁_lt (sub_pos.mpr ht1)
    have heq : t / q₀ + (1 - t) / q₀ = 1 / q₀ := by ring
    linarith
  have h1q₁_le_q : 1 / q₁ ≤ 1 / q := by
    rw [h1q]
    have hmul : t / q₁ ≤ t / q₀ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1q₁_lt.le ht0
    have heq : t / q₁ + (1 - t) / q₁ = 1 / q₁ := by ring
    linarith
  have hq_gt_q₀ : q₀ < q := by
    rw [← one_div_one_div q₀, ← one_div_one_div q]
    exact one_div_lt_one_div_of_gt h1q_pos h1q_lt_q₀
  have hq_le_q₁ : q ≤ q₁ := by
    rw [← one_div_one_div q, ← one_div_one_div q₁]
    exact one_div_le_one_div_of_ge (one_div_pos.mpr hq₁0) h1q₁_le_q
  have hratio_gt : 1 < q / q₀ := (one_lt_div hq₀0).mpr hq_gt_q₀
  have hratio_le : q / q₀ ≤ r₀ := by rw [div_le_iff₀ hq₀0]; linarith [mul_comm q₀ r₀]
  have hRH' := hRH₀.mono hratio_gt hratio_le
  refine ⟨hω.1, hp_gt, hq_gt, lt_of_le_of_lt
    (b := ENNReal.ofReal (discreteRHNorm r₀ (fun k ↦ (ω k) ^ q₀) ^ (1 / q₀) *
      discreteA1qNorm q₀ ω)) ?_ ENNReal.ofReal_lt_top⟩
  refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
  rw [discreteApqTerm_def]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrh := hRH'.rpow_avg_le hJ
  simp only [discreteWeightSum_def] at hrh
  have hsum_eq : ∑ k ∈ J, ((ω k) ^ q₀) ^ (q / q₀) = ∑ k ∈ J, (ω k) ^ q :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (hω.1.nonneg k), mul_div_cancel₀ _ hq₀0.ne']
  rw [hsum_eq] at hrh
  have hS_q := sum_rpow_nonneg hω.1.nonneg J q
  have hS_q₀ := sum_rpow_nonneg hω.1.nonneg J q₀
  have hS_p' := sum_rpow_nonneg hω.1.nonneg J (-(p / (p - 1)))
  have hcard_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hrh_pow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hS_q hcard_pos.le) _)
    hrh (one_div_nonneg.mpr hq₀0.le)
  rw [Real.mul_rpow (zero_le_one.trans (one_le_discreteRHNorm hRH'))
    (div_nonneg hS_q₀ hcard_pos.le), ← Real.rpow_mul (div_nonneg hS_q hcard_pos.le),
    show 1 / (q / q₀) * (1 / q₀) = 1 / q by field_simp [hq₀0.ne', hq0.ne']] at hrh_pow
  obtain ⟨k₀, hk₀, hmin⟩ := J.exists_min_image ω hJ.nonempty
  have hinv_avg : ((∑ k ∈ J, (ω k) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1))) ≤
      (ω k₀)⁻¹ := by
    have hmax_inv : ∀ k ∈ J, (ω k)⁻¹ ≤ (ω k₀)⁻¹ := fun k hk ↦ inv_anti₀ (hω.1.pos k₀) (hmin k hk)
    have h := rpow_avg_le_max_of_pos (fun k ↦ inv_pos.mpr (hω.1.pos k)) hp' hJ.nonempty hmax_inv
    have hinv_eq : ∀ k : ℤ, ((ω k)⁻¹) ^ (p / (p - 1)) = (ω k) ^ (-(p / (p - 1))) := fun k ↦ by
      rw [Real.inv_rpow (hω.1.nonneg k), Real.rpow_neg (hω.1.nonneg k)]
    simpa only [hinv_eq] using h
  have hrh_norm_mono : discreteRHNorm (q / q₀) (fun k ↦ (ω k) ^ q₀) ≤
      discreteRHNorm r₀ (fun k ↦ (ω k) ^ q₀) := discreteRHNorm_le_of_le hRH₀ hratio_gt.le hratio_le
  have hrh_rpow_mono : discreteRHNorm (q / q₀) (fun k ↦ (ω k) ^ q₀) ^ (1 / q₀) ≤
      discreteRHNorm r₀ (fun k ↦ (ω k) ^ q₀) ^ (1 / q₀) :=
    Real.rpow_le_rpow (zero_le_one.trans (one_le_discreteRHNorm hRH')) hrh_norm_mono
      (one_div_nonneg.mpr hq₀0.le)
  calc ((∑ k ∈ J, (ω k) ^ q) / (J.card : ℝ)) ^ (1 / q) *
        ((∑ k ∈ J, (ω k) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1)))
      ≤ (discreteRHNorm (q / q₀) (fun k ↦ (ω k) ^ q₀) ^ (1 / q₀) *
          ((∑ k ∈ J, (ω k) ^ q₀) / (J.card : ℝ)) ^ (1 / q₀)) * (ω k₀)⁻¹ :=
        mul_le_mul hrh_pow hinv_avg (Real.rpow_nonneg (div_nonneg hS_p' hcard_pos.le) _)
          (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_discreteRHNorm hRH')) _)
            (Real.rpow_nonneg (div_nonneg hS_q₀ hcard_pos.le) _))
    _ ≤ (discreteRHNorm r₀ (fun k ↦ (ω k) ^ q₀) ^ (1 / q₀) *
          ((∑ k ∈ J, (ω k) ^ q₀) / (J.card : ℝ)) ^ (1 / q₀)) * (ω k₀)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrh_rpow_mono
          (Real.rpow_nonneg (div_nonneg hS_q₀ hcard_pos.le) _)) (inv_nonneg.mpr (hω.1.nonneg k₀))
    _ = discreteRHNorm r₀ (fun k ↦ (ω k) ^ q₀) ^ (1 / q₀) *
          (((∑ k ∈ J, (ω k) ^ q₀) / (J.card : ℝ)) ^ (1 / q₀) * (ω k₀)⁻¹) := by ring
    _ ≤ discreteRHNorm r₀ (fun k ↦ (ω k) ^ q₀) ^ (1 / q₀) * discreteA1qNorm q₀ ω :=
        mul_le_mul_of_nonneg_left (hω.term_le_norm hJ hk₀)
          (Real.rpow_nonneg (zero_le_one.trans (one_le_discreteRHNorm hRH₀)) _)

/-- Endpoint interpolation stability at $(p_0, \infty)$: if $0 < \alpha < 1$, $p_0 = 1/\alpha$,
and $\omega \in \mathcal{A}(p_0, \infty)$, then there exist $p_2 \in (1, p_0)$ and
$q_2 \in (1, \infty)$ with $1/q_2 = 1/p_2 - \alpha$ such that $\omega \in \mathcal{A}(p, q)$
for all $t \in [0, 1)$, $1/p = t/p_0 + (1 - t)/p_2$, $1/q = (1 - t)/q_2$. -/
theorem IsDiscreteApInfty.exists_interp_apq {α p₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp₀ : p₀ = 1 / α) {ω : ℤ → ℝ} (hω : IsDiscreteApInfty p₀ ω) :
    ∃ (p₂ q₂ : ℝ), 1 < p₂ ∧ p₂ < p₀ ∧ 1 < q₂ ∧ 1 / q₂ = 1 / p₂ - α ∧
      ∀ {t p q : ℝ}, 0 ≤ t → t < 1 → 1 / p = t / p₀ + (1 - t) / p₂ →
        1 / q = (1 - t) / q₂ → IsDiscreteApq p q ω := by
  have hp₀_gt : 1 < p₀ := by rw [hp₀]; exact one_lt_one_div_of_pos_lt_one hα0 hα1
  have hp₀0 : 0 < p₀ := zero_lt_one.trans hp₀_gt
  have hp₀' : 0 < p₀ / (p₀ - 1) := div_pos hp₀0 (sub_pos.mpr hp₀_gt)
  have h1p₀ : 1 / p₀ = α := by rw [hp₀, one_div_one_div]
  have hinv_p₀' : 1 / (p₀ / (p₀ - 1)) = 1 - α := by
    rw [one_div_div, ← h1p₀]; field_simp [hp₀0.ne']
  obtain ⟨r₀, hr₀, hRH₀⟩ :=
    ((isDiscreteApInfty_iff_rpow hp₀_gt hω.1).mp hω).isDiscreteAInfty.exists_isDiscreteRH
  have hr₀0 : 0 < r₀ := zero_lt_one.trans hr₀
  set s₂ : ℝ := (p₀ / (p₀ - 1)) * r₀
  have hs₂_gt : p₀ / (p₀ - 1) < s₂ := lt_mul_of_one_lt_right hp₀' hr₀
  have hs₂0 : 0 < s₂ := hp₀'.trans hs₂_gt
  have h1s₂_lt : 1 / s₂ < 1 - α := by
    rw [← hinv_p₀']; exact one_div_lt_one_div_of_gt hp₀' hs₂_gt
  set p₂ : ℝ := 1 / (1 - 1 / s₂)
  have h1p₂ : 1 / p₂ = 1 - 1 / s₂ := one_div_one_div _
  have h1p₂_gt : α < 1 / p₂ := by linarith
  have hp₂_gt : 1 < p₂ :=
    one_lt_one_div_of_pos_lt_one (by linarith) (by linarith [one_div_pos.mpr hs₂0])
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂_gt
  have hp₂_lt : p₂ < p₀ := by
    rw [← one_div_one_div p₀]
    exact one_div_lt_one_div_of_gt (by positivity) (by linarith)
  set q₂ : ℝ := 1 / (1 / p₂ - α)
  have h1q₂ : 1 / q₂ = 1 / p₂ - α := one_div_one_div _
  have hq₂_gt : 1 < q₂ := one_lt_one_div_of_pos_lt_one (by linarith)
    (by linarith [one_div_lt_one_of_one_lt hp₂_gt])
  have hq₂0 : 0 < q₂ := zero_lt_one.trans hq₂_gt
  refine ⟨p₂, q₂, hp₂_gt, hp₂_lt, hq₂_gt, h1q₂, ?_⟩
  intro t p q ht0 ht1 h1p h1q
  have h1p₀_lt_p₂ : 1 / p₀ < 1 / p₂ := one_div_lt_one_div_of_gt hp₂0 hp₂_lt
  have h1p_gt : 1 / p₀ < 1 / p := by
    rw [h1p]
    have hmul : (1 - t) / p₀ < (1 - t) / p₂ := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h1p₀_lt_p₂ (sub_pos.mpr ht1)
    have heq : t / p₀ + (1 - t) / p₀ = 1 / p₀ := by ring
    linarith
  have h1p_le_p₂ : 1 / p ≤ 1 / p₂ := by
    rw [h1p]
    have hmul : t / p₀ ≤ t / p₂ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1p₀_lt_p₂.le ht0
    have heq : t / p₂ + (1 - t) / p₂ = 1 / p₂ := by ring
    linarith
  have h1p_lt : 1 / p < 1 := h1p_le_p₂.trans_lt (one_div_lt_one_of_one_lt hp₂_gt)
  have hp_gt : 1 < p := by
    rw [← one_div_one_div p]
    exact one_lt_one_div_of_pos_lt_one (lt_trans (one_div_pos.mpr hp₀0) h1p_gt) h1p_lt
  have hp0 : 0 < p := zero_lt_one.trans hp_gt
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp_gt)
  have h1q_pos : 0 < 1 / q := by rw [h1q]; exact div_pos (sub_pos.mpr ht1) hq₂0
  have h1q_lt : 1 / q < 1 := by
    rw [h1q]
    linarith [show (1 - t) / q₂ ≤ 1 / q₂ from div_le_div_of_nonneg_right (by linarith) hq₂0.le,
      one_div_lt_one_of_one_lt hq₂_gt]
  have hq_gt : 1 < q := by
    rw [← one_div_one_div q]
    exact one_lt_one_div_of_pos_lt_one h1q_pos h1q_lt
  have hq0 : 0 < q := zero_lt_one.trans hq_gt
  have hinv_p' : 1 / (p / (p - 1)) = 1 - 1 / p := by field_simp [hp0.ne']
  have hratio_gt : 1 < (p / (p - 1)) / (p₀ / (p₀ - 1)) := by
    rw [one_lt_div hp₀', ← one_div_one_div (p / (p - 1)), ← one_div_one_div (p₀ / (p₀ - 1))]
    exact one_div_lt_one_div_of_gt (by rw [hinv_p']; linarith)
      (by rw [hinv_p', hinv_p₀']; linarith)
  have hratio_le : (p / (p - 1)) / (p₀ / (p₀ - 1)) ≤ r₀ := by
    have h1p₂'_eq : 1 - 1 / p₂ = (1 - α) / r₀ := by
      rw [h1p₂, sub_sub_cancel]; dsimp [s₂]; rw [← hinv_p₀']
      field_simp [hp₀0.ne', hr₀0.ne', sub_ne_zero.mpr hp₀_gt.ne']
    have hlow : (1 - α) / r₀ ≤ 1 - 1 / p := by linarith
    have hinv_le : p / (p - 1) ≤ r₀ * (p₀ / (p₀ - 1)) := by
      have h := one_div_le_one_div_of_ge (div_pos (sub_pos.mpr hα1) hr₀0) hlow
      rw [← hinv_p', one_div_one_div, ← hinv_p₀', one_div_div] at h
      rwa [le_div_iff₀ (one_div_pos.mpr hp₀'), mul_one_div, div_le_iff₀ hp₀'] at h
    rwa [div_le_iff₀ hp₀']
  have hRH' := hRH₀.mono hratio_gt hratio_le
  refine ⟨hω.1, hp_gt, hq_gt, lt_of_le_of_lt
    (b := ENNReal.ofReal (discreteRHNorm r₀ (fun k ↦ (ω k) ^ (-(p₀ / (p₀ - 1)))) ^
      (1 / (p₀ / (p₀ - 1))) * discreteApInftyNorm p₀ ω)) ?_ ENNReal.ofReal_lt_top⟩
  refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
  rw [discreteApqTerm_def]; refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨k₀, hk₀, hmax⟩ := J.exists_max_image ω hJ.nonempty
  have havg_q : ((∑ k ∈ J, (ω k) ^ q) / (J.card : ℝ)) ^ (1 / q) ≤ ω k₀ :=
    rpow_avg_le_max_of_pos hω.1.pos hq0 hJ.nonempty hmax
  have hrh := hRH'.rpow_avg_le hJ; simp only [discreteWeightSum_def] at hrh
  have hsum_eq : ∑ k ∈ J, ((ω k) ^ (-(p₀ / (p₀ - 1)))) ^ ((p / (p - 1)) / (p₀ / (p₀ - 1))) =
      ∑ k ∈ J, (ω k) ^ (-(p / (p - 1))) := Finset.sum_congr rfl fun k _ ↦ by
    rw [← Real.rpow_mul (hω.1.nonneg k)]; congr 1; field_simp [hp₀'.ne']
  rw [hsum_eq] at hrh
  have hS_p' := sum_rpow_nonneg hω.1.nonneg J (-(p / (p - 1)))
  have hS_p₀' := sum_rpow_nonneg hω.1.nonneg J (-(p₀ / (p₀ - 1)))
  have hcard_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hrh_pow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hS_p' hcard_pos.le) _)
    hrh (one_div_nonneg.mpr hp₀'.le)
  rw [Real.mul_rpow (zero_le_one.trans (one_le_discreteRHNorm hRH'))
    (div_nonneg hS_p₀' hcard_pos.le), ← Real.rpow_mul (div_nonneg hS_p' hcard_pos.le),
    show 1 / ((p / (p - 1)) / (p₀ / (p₀ - 1))) * (1 / (p₀ / (p₀ - 1))) =
      1 / (p / (p - 1)) by field_simp [hp₀'.ne', hp'.ne']] at hrh_pow
  have hrh_rpow_mono : discreteRHNorm ((p / (p - 1)) / (p₀ / (p₀ - 1)))
      (fun k ↦ (ω k) ^ (-(p₀ / (p₀ - 1)))) ^ (1 / (p₀ / (p₀ - 1))) ≤
      discreteRHNorm r₀ (fun k ↦ (ω k) ^ (-(p₀ / (p₀ - 1)))) ^ (1 / (p₀ / (p₀ - 1))) :=
    Real.rpow_le_rpow (zero_le_one.trans (one_le_discreteRHNorm hRH'))
      (discreteRHNorm_le_of_le hRH₀ hratio_gt.le hratio_le) (one_div_nonneg.mpr hp₀'.le)
  have hstep1 := mul_le_mul havg_q (hrh_pow.trans (mul_le_mul_of_nonneg_right hrh_rpow_mono
    (Real.rpow_nonneg (div_nonneg hS_p₀' hcard_pos.le) _)))
    (Real.rpow_nonneg (div_nonneg hS_p' hcard_pos.le) _) (hω.1.nonneg k₀)
  calc ((∑ k ∈ J, (ω k) ^ q) / (J.card : ℝ)) ^ (1 / q) *
        ((∑ k ∈ J, (ω k) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1)))
      ≤ discreteRHNorm r₀ (fun k ↦ (ω k) ^ (-(p₀ / (p₀ - 1)))) ^ (1 / (p₀ / (p₀ - 1))) *
          (ω k₀ * ((∑ k ∈ J, (ω k) ^ (-(p₀ / (p₀ - 1)))) / (J.card : ℝ)) ^
            (1 / (p₀ / (p₀ - 1)))) := by linarith
    _ ≤ discreteRHNorm r₀ (fun k ↦ (ω k) ^ (-(p₀ / (p₀ - 1)))) ^ (1 / (p₀ / (p₀ - 1))) *
          discreteApInftyNorm p₀ ω :=
        mul_le_mul_of_nonneg_left (hω.term_le_norm hJ hk₀)
          (Real.rpow_nonneg (zero_le_one.trans (one_le_discreteRHNorm hRH₀)) _)

private lemma two_mul_add_one_le_two_pow : ∀ n : ℕ, 3 ≤ n → 2 * n + 1 ≤ 2 ^ n
  | 0, h | 1, h | 2, h => by omega
  | 3, _ => by norm_num
  | n + 4, _ => by have := two_mul_add_one_le_two_pow (n + 3) (by omega); rw [pow_succ]; omega

/-- Non-tautology witness: the exponential weight $k \mapsto 2^k$ does not belong to
$\mathcal{A}(1, q)(\mathbb{Z})$ for any $1 < q$. -/
theorem not_isDiscreteA1q_two_zpow {q : ℝ} (hq : 1 < q) :
    ¬ IsDiscreteA1q q (fun k : ℤ ↦ (2 : ℝ) ^ k) := by
  intro hA1q
  have hA1 := (isDiscreteA1q_iff_rpow hq hA1q.1).mp hA1q
  rcases (isDiscreteA1_iff_symmInterval hA1.1).mp hA1 with ⟨C, hC, hsymm⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (C + 2)
  have hbd := hsymm 0 N (-(N : ℤ)) (by rw [mem_discreteSymmInterval]; omega)
  have hsum_ge : ((2 : ℝ) ^ (N : ℤ)) ^ q ≤
      discreteWeightSum (fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ q) (discreteSymmInterval 0 N) := by
    rw [discreteWeightSum_def]
    exact Finset.single_le_sum (f := fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ q) (fun _ _ ↦ by positivity)
      (by rw [mem_discreteSymmInterval]; omega)
  have hcard : ((discreteSymmInterval 0 N).card : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [card_discreteSymmInterval]; push_cast; ring
  have hval_neg : (((2 : ℝ) ^ (-(N : ℤ))) ^ q)⁻¹ = ((2 : ℝ) ^ (N : ℤ)) ^ q := by
    rw [zpow_neg, Real.inv_rpow (by positivity) q, inv_inv]
  rw [hcard, div_eq_mul_inv, hval_neg, zpow_natCast] at hbd
  rw [zpow_natCast] at hsum_ge
  have hpow_ge : (2 : ℝ) ^ N ≤ ((2 : ℝ) ^ N) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hq.le
  have h2N1_le : 2 * (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
    exact_mod_cast two_mul_add_one_le_two_pow N (Nat.cast_lt.mp (by linarith : (2 : ℝ) < N))
  have hpos_card : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have h1 : (2 : ℝ) ^ N / (2 * (N : ℝ) + 1) * (2 : ℝ) ^ N ≤ C := by
    nlinarith [div_le_div_of_nonneg_right hpow_ge hpos_card.le,
      div_le_div_of_nonneg_right hsum_ge hpos_card.le,
      show 0 ≤ (2 : ℝ) ^ N / (2 * (N : ℝ) + 1) by positivity,
      show 0 ≤ ((2 : ℝ) ^ N) ^ q by positivity]
  have h2 : C < (2 : ℝ) ^ N / (2 * (N : ℝ) + 1) * (2 : ℝ) ^ N := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hpos_card]
    nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := N)]
  linarith

/-! ### 4. Discrete Weighted Weak `ℓ^p_ω(ℤ)` and Discrete `BMO(ℤ)` Spaces -/

/-- The $\mathbb{R}_{\ge 0\infty}$-valued discrete weighted weak
$\ell^{p, \mathrm{weak}}_\omega(\mathbb{Z})$ quasinorm. -/
@[expose] noncomputable def discreteWeakLpENorm (p : ℝ) (ω x : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 0 < lam),
    ENNReal.ofReal lam * discreteWeightMeasure ω {k : ℤ | lam < |x k|} ^ (1 / p)

/-- The real-valued discrete weighted weak
$\ell^{p, \mathrm{weak}}_\omega(\mathbb{Z})$ quasinorm. -/
@[expose] noncomputable def discreteWeakLpNorm (p : ℝ) (ω x : ℤ → ℝ) : ℝ :=
  (discreteWeakLpENorm p ω x).toReal

/-- Membership predicate for $\ell^{p, \mathrm{weak}}_\omega(\mathbb{Z})$. -/
@[expose] def MemDiscreteWeakLp (p : ℝ) (ω x : ℤ → ℝ) : Prop := discreteWeakLpENorm p ω x < ⊤

/-- The $\mathbb{R}_{\ge 0\infty}$-valued discrete $\mathrm{BMO}(\mathbb{Z})$ seminorm. -/
@[expose] noncomputable def discreteSymmBMOENorm (x : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (m : ℤ) (N : ℕ), ENNReal.ofReal
    ((∑ k ∈ discreteSymmInterval m N, |x k - (∑ j ∈ discreteSymmInterval m N, x j) /
      ((discreteSymmInterval m N).card : ℝ)|) / ((discreteSymmInterval m N).card : ℝ))

/-- The real-valued discrete $\mathrm{BMO}(\mathbb{Z})$ seminorm. -/
@[expose] noncomputable def discreteSymmBMONorm (x : ℤ → ℝ) : ℝ := (discreteSymmBMOENorm x).toReal

/-- Membership predicate for $\mathrm{BMO}(\mathbb{Z})$. -/
@[expose] def MemDiscreteSymmBMO (x : ℤ → ℝ) : Prop := discreteSymmBMOENorm x < ⊤

theorem discreteWeakLpENorm_def (p : ℝ) (ω x : ℤ → ℝ) :
    discreteWeakLpENorm p ω x = ⨆ (lam : ℝ) (_ : 0 < lam),
      ENNReal.ofReal lam * discreteWeightMeasure ω {k : ℤ | lam < |x k|} ^ (1 / p) := rfl

theorem discreteWeakLpNorm_def (p : ℝ) (ω x : ℤ → ℝ) :
    discreteWeakLpNorm p ω x = (discreteWeakLpENorm p ω x).toReal := rfl

@[simp, grind =] theorem memDiscreteWeakLp_iff {p : ℝ} {ω x : ℤ → ℝ} :
    MemDiscreteWeakLp p ω x ↔ discreteWeakLpENorm p ω x < ⊤ := Iff.rfl

theorem discreteSymmBMOENorm_def (x : ℤ → ℝ) :
    discreteSymmBMOENorm x = ⨆ (m : ℤ) (N : ℕ), ENNReal.ofReal
      ((∑ k ∈ discreteSymmInterval m N, |x k - (∑ j ∈ discreteSymmInterval m N, x j) /
        ((discreteSymmInterval m N).card : ℝ)|) / ((discreteSymmInterval m N).card : ℝ)) := rfl

theorem discreteSymmBMONorm_def (x : ℤ → ℝ) :
    discreteSymmBMONorm x = (discreteSymmBMOENorm x).toReal := rfl

@[simp, grind =] theorem memDiscreteSymmBMO_iff {x : ℤ → ℝ} :
    MemDiscreteSymmBMO x ↔ discreteSymmBMOENorm x < ⊤ := Iff.rfl

theorem discreteWeakLpENorm_le_iff {p : ℝ} {ω x : ℤ → ℝ} {C : ℝ≥0∞} :
    discreteWeakLpENorm p ω x ≤ C ↔ ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam * discreteWeightMeasure ω {k : ℤ | lam < |x k|} ^ (1 / p) ≤ C := by
  rw [discreteWeakLpENorm_def]; simp only [iSup_le_iff]

theorem discreteSymmBMOENorm_le_iff {x : ℤ → ℝ} {C : ℝ≥0∞} :
    discreteSymmBMOENorm x ≤ C ↔ ∀ (m : ℤ) (N : ℕ), ENNReal.ofReal
      ((∑ k ∈ discreteSymmInterval m N, |x k - (∑ j ∈ discreteSymmInterval m N, x j) /
        ((discreteSymmInterval m N).card : ℝ)|) / ((discreteSymmInterval m N).card : ℝ)) ≤ C := by
  rw [discreteSymmBMOENorm_def]; simp only [iSup_le_iff]

@[simp] theorem discreteSymmBMOENorm_const (c : ℝ) :
    discreteSymmBMOENorm (fun _ : ℤ ↦ c) = 0 := by
  rw [discreteSymmBMOENorm_def]; refine le_antisymm (iSup_le fun m ↦ iSup_le fun N ↦ ?_) bot_le
  simp [Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (2 * (N : ℝ) + 1) ≠ 0)]

@[simp] theorem discreteSymmBMONorm_const (c : ℝ) :
    discreteSymmBMONorm (fun _ : ℤ ↦ c) = 0 := by
  rw [discreteSymmBMONorm_def, discreteSymmBMOENorm_const, ENNReal.toReal_zero]

theorem memDiscreteSymmBMO_const (c : ℝ) : MemDiscreteSymmBMO (fun _ : ℤ ↦ c) := by
  rw [memDiscreteSymmBMO_iff, discreteSymmBMOENorm_const]; exact ENNReal.zero_lt_top

end MeasureTheory
