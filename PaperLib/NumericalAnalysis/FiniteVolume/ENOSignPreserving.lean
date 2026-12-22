module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Cell-Average ENO Reconstruction and Sign-Preserving Interface Jumps

This module develops greedy cell-average Essentially Non-Oscillatory (ENO) polynomial
reconstruction on uniform one-dimensional grids `ℤ → ℝ` and establishes the
Fjordholm--Mishra--Tadmor (2013) sign-preserving property across cell interfaces for orders
`k = 1, 2, 3, 4`.

## Main declarations

* **Iterated forward differences & greedy ENO stencil selection**:
  `NumericalAnalysis.FiniteVolume.enoIterDiff`, `NumericalAnalysis.FiniteVolume.enoStencilStep`,
  `NumericalAnalysis.FiniteVolume.enoStencilLoop`, `NumericalAnalysis.FiniteVolume.enoStencilStart`,
  along with shift-equivariance (`enoIterDiff_shift`, `enoStencilStart_shift`), bounds
  (`enoStencilStart_le`, `le_enoStencilStart_add`), and adjacent-stencil monotonicity
  (`enoStencilStart_mono`).
* **Newton-primitive cell-average polynomial & edge values**:
  `NumericalAnalysis.FiniteVolume.enoPrimPoly`, `NumericalAnalysis.FiniteVolume.enoCellPoly`,
  `NumericalAnalysis.FiniteVolume.enoReconRight`, `NumericalAnalysis.FiniteVolume.enoReconLeft`,
  `NumericalAnalysis.FiniteVolume.enoJump`, constant reproduction (`enoReconRight_const`,
  `enoReconLeft_const`, `enoJump_const`), and exact cell-average conservation
  (`intervalIntegral_enoCellPoly`).
* **Sign-preserving interface jumps (Fjordholm--Mishra--Tadmor 2013)**:
  `NumericalAnalysis.FiniteVolume.enoJump_mul_nonneg_one`,
  `NumericalAnalysis.FiniteVolume.enoJump_mul_nonneg_two`,
  `NumericalAnalysis.FiniteVolume.enoJump_mul_nonneg_three`,
  `NumericalAnalysis.FiniteVolume.enoJump_mul_nonneg_four`, and
  `NumericalAnalysis.FiniteVolume.enoJump_mul_nonneg_of_le_four`, together with jump-ratio
  upper bounds and non-vacuity / sign-reversal sharpness witnesses.

## References

* Chetan Singh, Harish Kumar, Deepak Bhoriya, Dinshaw S. Balsara, *Entropy stable numerical
  schemes for divergence diminishing Chew, Goldberger & Low equations for plasma flows*,
  arXiv:2602.20757 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace NumericalAnalysis.FiniteVolume

section IteratedDiffAndStencil

/-- Iterated forward finite difference $\Delta^r v_j$ of order `r` starting at cell `j : ℤ`. -/
def enoIterDiff (v : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, j => v j
  | r + 1, j => enoIterDiff v r (j + 1) - enoIterDiff v r j

@[simp, grind =]
theorem enoIterDiff_zero (v : ℤ → ℝ) (j : ℤ) : enoIterDiff v 0 j = v j := by
  rw [enoIterDiff.eq_1]

@[simp, grind =]
theorem enoIterDiff_succ (v : ℤ → ℝ) (r : ℕ) (j : ℤ) :
    enoIterDiff v (r + 1) j = enoIterDiff v r (j + 1) - enoIterDiff v r j := by
  rw [enoIterDiff.eq_2]

theorem enoIterDiff_def (v : ℤ → ℝ) :
    enoIterDiff v = fun r j ↦ match r with
      | 0 => v j
      | r + 1 => enoIterDiff v r (j + 1) - enoIterDiff v r j := by
  funext r j
  cases r with
  | zero => exact enoIterDiff_zero v j
  | succ r => exact enoIterDiff_succ v r j

/-- Iterated forward differences vanish on constant sequences for positive order `r ≥ 1`. -/
theorem enoIterDiff_const (c : ℝ) {r : ℕ} (hr : 1 ≤ r) (j : ℤ) :
    enoIterDiff (fun _ ↦ c) r j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hr)
  clear hr
  induction m generalizing j with
  | zero => simp
  | succ m ih => rw [enoIterDiff_succ, ih, ih, sub_self]

/-- Shift equivariance of `enoIterDiff`. -/
theorem enoIterDiff_shift (v : ℤ → ℝ) (m : ℤ) (r : ℕ) (j : ℤ) :
    enoIterDiff (fun l ↦ v (l + m)) r j = enoIterDiff v r (j + m) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [enoIterDiff_succ, ih (j + 1), ih j, show j + 1 + m = j + m + 1 by ring,
      ← enoIterDiff_succ]

/-- One greedy ENO stencil expansion step at difference order `r` from left endpoint `s`. -/
noncomputable def enoStencilStep (v : ℤ → ℝ) (r : ℕ) (s : ℤ) : ℤ :=
  if |enoIterDiff v r (s - 1)| < |enoIterDiff v r s| then s - 1 else s

theorem enoStencilStep_def (v : ℤ → ℝ) (r : ℕ) (s : ℤ) :
    enoStencilStep v r s =
      if |enoIterDiff v r (s - 1)| < |enoIterDiff v r s| then s - 1 else s := by
  unfold enoStencilStep; rfl

@[simp, grind =]
theorem enoStencilStep_apply (v : ℤ → ℝ) (r : ℕ) (s : ℤ) :
    enoStencilStep v r s =
      if |enoIterDiff v r (s - 1)| < |enoIterDiff v r s| then s - 1 else s := by
  unfold enoStencilStep; rfl

/-- Greedy ENO left stencil endpoint after `m` expansion steps starting from cell `i`. -/
noncomputable def enoStencilLoop (v : ℤ → ℝ) (i : ℤ) : ℕ → ℤ
  | 0 => i
  | m + 1 => enoStencilStep v (m + 1) (enoStencilLoop v i m)

@[simp, grind =]
theorem enoStencilLoop_zero (v : ℤ → ℝ) (i : ℤ) : enoStencilLoop v i 0 = i := by
  rw [enoStencilLoop.eq_1]

@[simp, grind =]
theorem enoStencilLoop_succ (v : ℤ → ℝ) (i : ℤ) (m : ℕ) :
    enoStencilLoop v i (m + 1) = enoStencilStep v (m + 1) (enoStencilLoop v i m) := by
  rw [enoStencilLoop.eq_2]

/-- Left stencil endpoint `s_i` selected by order-`k` greedy ENO reconstruction on cell `i`. -/
noncomputable def enoStencilStart (v : ℤ → ℝ) (i : ℤ) (k : ℕ) : ℤ :=
  enoStencilLoop v i (k - 1)

theorem enoStencilStart_def (v : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    enoStencilStart v i k = enoStencilLoop v i (k - 1) := by
  unfold enoStencilStart; rfl

@[simp, grind =]
theorem enoStencilStart_apply (v : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    enoStencilStart v i k = enoStencilLoop v i (k - 1) := by
  unfold enoStencilStart; rfl

private lemma enoStencilLoop_le (v : ℤ → ℝ) (i : ℤ) (m : ℕ) :
    enoStencilLoop v i m ≤ i := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [enoStencilLoop_succ, enoStencilStep_apply]
    split_ifs <;> omega

private lemma le_enoStencilLoop_add (v : ℤ → ℝ) (i : ℤ) (m : ℕ) :
    i ≤ enoStencilLoop v i m + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [enoStencilLoop_succ, enoStencilStep_apply]
    split_ifs <;> omega

/-- The greedy ENO stencil for cell `i` always has left endpoint `s_i ≤ i`. -/
theorem enoStencilStart_le (v : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    enoStencilStart v i k ≤ i :=
  enoStencilLoop_le v i (k - 1)

/-- For order `k ≥ 1`, cell `i` lies inside its own ENO stencil `{s_i, ..., s_i + k - 1}`. -/
theorem le_enoStencilStart_add (v : ℤ → ℝ) (i : ℤ) {k : ℕ} (_hk : 1 ≤ k) :
    i ≤ enoStencilStart v i k + ((k - 1 : ℕ) : ℤ) :=
  le_enoStencilLoop_add v i (k - 1)

private lemma enoStencilLoop_shift (v : ℤ → ℝ) (m_shift : ℤ) (i : ℤ) (m : ℕ) :
    enoStencilLoop (fun l ↦ v (l + m_shift)) i m + m_shift =
      enoStencilLoop v (i + m_shift) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [enoStencilLoop_succ, enoStencilLoop_succ, enoStencilStep_apply, enoStencilStep_apply,
      enoIterDiff_shift, enoIterDiff_shift, ← ih]
    have h1 : enoStencilLoop (fun l ↦ v (l + m_shift)) i m - 1 + m_shift =
        enoStencilLoop (fun l ↦ v (l + m_shift)) i m + m_shift - 1 := by ring
    rw [h1]
    split_ifs <;> ring

/-- Shift equivariance of `enoStencilStart`. -/
theorem enoStencilStart_shift (v : ℤ → ℝ) (m_shift i : ℤ) (k : ℕ) :
    enoStencilStart (fun l ↦ v (l + m_shift)) i k + m_shift =
      enoStencilStart v (i + m_shift) k :=
  enoStencilLoop_shift v m_shift i (k - 1)

private lemma enoStencilStep_mono (v : ℤ → ℝ) (r : ℕ) {s₀ s₁ : ℤ} (h : s₀ ≤ s₁) :
    enoStencilStep v r s₀ ≤ enoStencilStep v r s₁ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · rw [enoStencilStep_apply, enoStencilStep_apply]
    split_ifs <;> omega

private lemma enoStencilLoop_mono (v : ℤ → ℝ) (i : ℤ) (m : ℕ) :
    enoStencilLoop v i m ≤ enoStencilLoop v (i + 1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [enoStencilLoop_succ, enoStencilLoop_succ]
    exact enoStencilStep_mono v (m + 1) ih

/-- Adjacent ENO stencil monotonicity: for every order `k`, `s_i ≤ s_{i + 1}`. -/
theorem enoStencilStart_mono (v : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    enoStencilStart v i k ≤ enoStencilStart v (i + 1) k :=
  enoStencilLoop_mono v i (k - 1)

end IteratedDiffAndStencil

section PolynomialAndCellAverage

/-- Newton primitive interpolation polynomial `Q_{s, k}(x)` on cell boundaries
`{s - 1/2, s + 1/2, ..., s + k - 1/2}`. -/
noncomputable def enoPrimPoly (v : ℤ → ℝ) (s : ℤ) (k : ℕ) : ℝ[X] :=
  ∑ r ∈ Finset.range k,
    Polynomial.C (enoIterDiff v r s / ((r + 1).factorial : ℝ)) *
      ∏ j ∈ Finset.range (r + 1), (Polynomial.X - Polynomial.C ((s : ℝ) - 1 / 2 + (j : ℝ)))

theorem enoPrimPoly_def (v : ℤ → ℝ) (s : ℤ) (k : ℕ) :
    enoPrimPoly v s k =
      ∑ r ∈ Finset.range k,
        Polynomial.C (enoIterDiff v r s / ((r + 1).factorial : ℝ)) *
          ∏ j ∈ Finset.range (r + 1),
            (Polynomial.X - Polynomial.C ((s : ℝ) - 1 / 2 + (j : ℝ))) := by
  unfold enoPrimPoly; rfl

/-- Degree-`(k - 1)` cell-average ENO reconstruction polynomial `P_{s, k} = Q'_{s, k}`. -/
noncomputable def enoCellPoly (v : ℤ → ℝ) (s : ℤ) (k : ℕ) : ℝ[X] :=
  Polynomial.derivative (enoPrimPoly v s k)

theorem enoCellPoly_def (v : ℤ → ℝ) (s : ℤ) (k : ℕ) :
    enoCellPoly v s k = Polynomial.derivative (enoPrimPoly v s k) := by
  unfold enoCellPoly; rfl

/-- ENO reconstructed interface value at the right boundary `x_{i + 1/2}` of cell `i`. -/
noncomputable def enoReconRight (v : ℤ → ℝ) (i : ℤ) (k : ℕ) : ℝ :=
  (enoCellPoly v (enoStencilStart v i k) k).eval ((i : ℝ) + 1 / 2)

theorem enoReconRight_def (v : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    enoReconRight v i k =
      (enoCellPoly v (enoStencilStart v i k) k).eval ((i : ℝ) + 1 / 2) := by
  unfold enoReconRight; rfl

/-- ENO reconstructed interface value at the left boundary `x_{i - 1/2}` of cell `i`. -/
noncomputable def enoReconLeft (v : ℤ → ℝ) (i : ℤ) (k : ℕ) : ℝ :=
  (enoCellPoly v (enoStencilStart v i k) k).eval ((i : ℝ) - 1 / 2)

theorem enoReconLeft_def (v : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    enoReconLeft v i k =
      (enoCellPoly v (enoStencilStart v i k) k).eval ((i : ℝ) - 1 / 2) := by
  unfold enoReconLeft; rfl

/-- Reconstructed ENO jump `P_{i+1}(x_{i+1/2}) - P_i(x_{i+1/2})` across cell interface
`i + 1/2`. -/
noncomputable def enoJump (v : ℤ → ℝ) (i : ℤ) (k : ℕ) : ℝ :=
  enoReconLeft v (i + 1) k - enoReconRight v i k

theorem enoJump_def (v : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    enoJump v i k = enoReconLeft v (i + 1) k - enoReconRight v i k := by
  unfold enoJump; rfl

private lemma enoPrimPoly_eval_const (c : ℝ) (s : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    enoPrimPoly (fun _ ↦ c) s k =
      Polynomial.C c * (Polynomial.X - Polynomial.C ((s : ℝ) - 1 / 2)) := by
  rw [enoPrimPoly_def]
  have hsum : ∀ r ∈ Finset.range k,
      (Polynomial.C (enoIterDiff (fun _ ↦ c) r s / ((r + 1).factorial : ℝ)) *
        ∏ j ∈ Finset.range (r + 1),
          (Polynomial.X - Polynomial.C ((s : ℝ) - 1 / 2 + (j : ℝ)))) =
      if r = 0 then Polynomial.C c * (Polynomial.X - Polynomial.C ((s : ℝ) - 1 / 2)) else 0 := by
    intro r _
    rcases r with rfl | r
    · simp
    · rw [enoIterDiff_const c (Nat.succ_pos r)]; simp
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hk]

/-- For any positive order `k ≥ 1`, `enoCellPoly` reproduces constant grid values identically. -/
theorem enoCellPoly_const (c : ℝ) (s : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    enoCellPoly (fun _ ↦ c) s k = Polynomial.C c := by
  rw [enoCellPoly_def, enoPrimPoly_eval_const c s hk, Polynomial.derivative_C_mul,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]

/-- Right interface ENO reconstruction preserves constant grid functions. -/
theorem enoReconRight_const (c : ℝ) (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    enoReconRight (fun _ ↦ c) i k = c := by
  rw [enoReconRight_def, enoCellPoly_const c _ hk, Polynomial.eval_C]

/-- Left interface ENO reconstruction preserves constant grid functions. -/
theorem enoReconLeft_const (c : ℝ) (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    enoReconLeft (fun _ ↦ c) i k = c := by
  rw [enoReconLeft_def, enoCellPoly_const c _ hk, Polynomial.eval_C]

/-- ENO interface jump vanishes on constant grid functions. -/
theorem enoJump_const (c : ℝ) (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    enoJump (fun _ ↦ c) i k = 0 := by
  rw [enoJump_def, enoReconLeft_const c (i + 1) hk, enoReconRight_const c i hk, sub_self]

private lemma prod_nat_sub_eq_choose (m r : ℕ) :
    (∏ j ∈ Finset.range (r + 1), ((m : ℝ) - (j : ℝ))) / ((r + 1).factorial : ℝ) =
      (Nat.choose m (r + 1) : ℝ) := by
  have hfac : ((r + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hfac, mul_comm]
  rcases lt_or_ge m (r + 1) with hlt | hle
  · have hzero : ∏ j ∈ Finset.range (r + 1), ((m : ℝ) - (j : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by ring)
    rw [hzero, Nat.choose_eq_zero_of_lt hlt]; simp
  · have hdesc : ∀ a b : ℕ, b ≤ a →
        (Nat.choose a b : ℝ) * (b.factorial : ℝ) = ∏ j ∈ Finset.range b, ((a : ℝ) - (j : ℝ)) := by
      intro a b hab
      have hc := Nat.descFactorial_eq_factorial_mul_choose a b
      have hd : (a.descFactorial b : ℝ) = ∏ j ∈ Finset.range b, ((a : ℝ) - (j : ℝ)) := by
        clear hc
        induction b with
        | zero => simp
        | succ b ih =>
          have hle' : b ≤ a := Nat.le_of_succ_le hab
          rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, ih hle',
            Nat.cast_sub hle']
          ring
      rw [← hd, mul_comm, ← Nat.cast_mul, hc]
    exact (hdesc m (r + 1) hle).symm.trans (mul_comm _ _)

private lemma sum_choose_mul_enoIterDiff (v : ℤ → ℝ) (s : ℤ) :
    ∀ n : ℕ,
      (∑ r ∈ Finset.range n, (Nat.choose n (r + 1) : ℝ) * enoIterDiff v r s) =
        ∑ l ∈ Finset.range n, v (s + (l : ℤ)) := by
  intro n
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rcases n with rfl | n
    · simp [enoIterDiff_zero]
    · have hrec : ∀ r ∈ Finset.range (n + 2),
          (Nat.choose (n + 2) (r + 1) : ℝ) * enoIterDiff v r s =
            ((Nat.choose (n + 1) r : ℝ) + (Nat.choose (n + 1) (r + 1) : ℝ)) *
              enoIterDiff v r s := by
        intro r _
        rw [Nat.choose_succ_succ (n + 1) r, Nat.cast_add, add_comm]
      rw [Finset.sum_congr rfl hrec]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hterm0 :
          (∑ r ∈ Finset.range (n + 2), (Nat.choose (n + 1) r : ℝ) * enoIterDiff v r s) =
            v s + ∑ r ∈ Finset.range (n + 1),
              (Nat.choose (n + 1) (r + 1) : ℝ) * enoIterDiff v (r + 1) s := by
        rw [Finset.sum_range_succ']
        simp [Nat.choose_zero_right, enoIterDiff_zero, add_comm]
      have hterm1 :
          (∑ r ∈ Finset.range (n + 2), (Nat.choose (n + 1) (r + 1) : ℝ) * enoIterDiff v r s) =
            ∑ r ∈ Finset.range (n + 1),
              (Nat.choose (n + 1) (r + 1) : ℝ) * enoIterDiff v r s := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]
        simp
      rw [hterm0, hterm1]
      have hcomb :
          (∑ r ∈ Finset.range (n + 1),
              (Nat.choose (n + 1) (r + 1) : ℝ) * enoIterDiff v (r + 1) s) +
            (∑ r ∈ Finset.range (n + 1),
              (Nat.choose (n + 1) (r + 1) : ℝ) * enoIterDiff v r s) =
          ∑ r ∈ Finset.range (n + 1),
            (Nat.choose (n + 1) (r + 1) : ℝ) * enoIterDiff v r (s + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [enoIterDiff_succ]; ring
      rw [add_assoc, hcomb, ih (s + 1)]
      conv_rhs => rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.cast_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ congrArg v (by push_cast; ring)

private lemma enoPrimPoly_eval_half (v : ℤ → ℝ) (s : ℤ) (k m : ℕ) (hm : m ≤ k) :
    (enoPrimPoly v s k).eval ((s : ℝ) + (m : ℝ) - 1 / 2) =
      ∑ l ∈ Finset.range m, v (s + (l : ℤ)) := by
  rw [enoPrimPoly_def, Polynomial.eval_finsetSum]
  have hterm : ∀ r ∈ Finset.range k,
      (Polynomial.C (enoIterDiff v r s / ((r + 1).factorial : ℝ)) *
        ∏ j ∈ Finset.range (r + 1),
          (Polynomial.X - Polynomial.C ((s : ℝ) - 1 / 2 + (j : ℝ)))).eval
          ((s : ℝ) + (m : ℝ) - 1 / 2) =
      if r < m then (Nat.choose m (r + 1) : ℝ) * enoIterDiff v r s else 0 := by
    intro r _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hfacs : ∏ j ∈ Finset.range (r + 1),
        ((Polynomial.X - Polynomial.C ((s : ℝ) - 1 / 2 + (j : ℝ))).eval
          ((s : ℝ) + (m : ℝ) - 1 / 2)) =
        ∏ j ∈ Finset.range (r + 1), ((m : ℝ) - (j : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp; ring
    rw [hfacs]
    split_ifs with hr
    · rw [div_mul_eq_mul_div, mul_div_assoc, prod_nat_sub_eq_choose m r, mul_comm]
    · have hm_lt : m < r + 1 := by omega
      have hzero : ∏ j ∈ Finset.range (r + 1), ((m : ℝ) - (j : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hm_lt) (by ring)
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : (∑ r ∈ Finset.range k,
        if r < m then (Nat.choose m (r + 1) : ℝ) * enoIterDiff v r s else 0) =
      ∑ r ∈ Finset.range m, (Nat.choose m (r + 1) : ℝ) * enoIterDiff v r s := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range k).filter (fun r ↦ r < m) = Finset.range m := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [hsplit, sum_choose_mul_enoIterDiff]

/-- **Exact cell-average conservation**: integrating `enoCellPoly v s k` over any stencil cell
`[j - 1/2, j + 1/2]` (`s ≤ j < s + k`) recovers the cell average `v j`. -/
theorem intervalIntegral_enoCellPoly (v : ℤ → ℝ) (s j : ℤ) (k : ℕ)
    (hlo : s ≤ j) (hhi : j < s + (k : ℤ)) :
    ∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), (enoCellPoly v s k).eval x = v j := by
  have hderiv : ∀ x ∈ Set.uIcc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2),
      HasDerivAt (fun t ↦ (enoPrimPoly v s k).eval t) ((enoCellPoly v s k).eval x) x := by
    intro x _
    rw [enoCellPoly_def]
    exact (enoPrimPoly v s k).hasDerivAt x
  have hint : IntervalIntegrable (fun x ↦ (enoCellPoly v s k).eval x)
      MeasureTheory.volume ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2) :=
    (enoCellPoly v s k).continuous.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hlo)
  have hm_eq : j = s + (m : ℤ) := by omega
  have hm_lt : m < k := by omega
  have hx1 : (j : ℝ) + 1 / 2 = (s : ℝ) + ((m + 1 : ℕ) : ℝ) - 1 / 2 := by
    rw [hm_eq]; push_cast; ring
  have hx0 : (j : ℝ) - 1 / 2 = (s : ℝ) + (m : ℝ) - 1 / 2 := by
    rw [hm_eq]; push_cast; ring
  rw [hx1, hx0, enoPrimPoly_eval_half v s k (m + 1) hm_lt,
    enoPrimPoly_eval_half v s k m (Nat.le_of_lt hm_lt), Finset.sum_range_succ, hm_eq]
  ring

private lemma enoPrimPoly_shift (v : ℤ → ℝ) (m_shift s : ℤ) (k : ℕ) (x : ℝ) :
    (enoPrimPoly (fun l ↦ v (l + m_shift)) s k).eval x =
      (enoPrimPoly v (s + m_shift) k).eval (x + (m_shift : ℝ)) := by
  rw [enoPrimPoly_def, enoPrimPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    enoIterDiff_shift, Polynomial.eval_prod, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp; ring

private lemma hasDerivAt_enoPrimPoly_shift (v : ℤ → ℝ) (m_shift s : ℤ) (k : ℕ) (x : ℝ) :
    (enoCellPoly (fun l ↦ v (l + m_shift)) s k).eval x =
      (enoCellPoly v (s + m_shift) k).eval (x + (m_shift : ℝ)) := by
  have h1 : HasDerivAt (fun t ↦ (enoPrimPoly (fun l ↦ v (l + m_shift)) s k).eval t)
      ((enoCellPoly (fun l ↦ v (l + m_shift)) s k).eval x) x := by
    rw [enoCellPoly_def]; exact (enoPrimPoly _ s k).hasDerivAt x
  have h2 : HasDerivAt (fun t ↦ (enoPrimPoly v (s + m_shift) k).eval (t + (m_shift : ℝ)))
      ((enoCellPoly v (s + m_shift) k).eval (x + (m_shift : ℝ))) x := by
    have hcomp := ((enoPrimPoly v (s + m_shift) k).hasDerivAt (x + (m_shift : ℝ))).comp x
      ((hasDerivAt_id x).add_const (m_shift : ℝ))
    have hd :
        (enoPrimPoly v (s + m_shift) k).derivative.eval (x + (m_shift : ℝ)) * 1 =
          (enoCellPoly v (s + m_shift) k).eval (x + (m_shift : ℝ)) := by
      rw [mul_one, enoCellPoly_def]
    rw [hd] at hcomp
    exact hcomp
  have heq : (fun t ↦ (enoPrimPoly (fun l ↦ v (l + m_shift)) s k).eval t) =
      fun t ↦ (enoPrimPoly v (s + m_shift) k).eval (t + (m_shift : ℝ)) :=
    funext (enoPrimPoly_shift v m_shift s k)
  rw [heq] at h1
  exact h1.unique h2

/-- Shift equivariance of `enoReconRight`, `enoReconLeft`, and `enoJump`. -/
theorem enoReconRight_shift (v : ℤ → ℝ) (m_shift i : ℤ) (k : ℕ) :
    enoReconRight (fun l ↦ v (l + m_shift)) i k = enoReconRight v (i + m_shift) k := by
  rw [enoReconRight_def, enoReconRight_def, hasDerivAt_enoPrimPoly_shift, enoStencilStart_shift]
  congr 1; push_cast; ring

theorem enoReconLeft_shift (v : ℤ → ℝ) (m_shift i : ℤ) (k : ℕ) :
    enoReconLeft (fun l ↦ v (l + m_shift)) i k = enoReconLeft v (i + m_shift) k := by
  rw [enoReconLeft_def, enoReconLeft_def, hasDerivAt_enoPrimPoly_shift, enoStencilStart_shift]
  congr 1; push_cast; ring

theorem enoJump_shift (v : ℤ → ℝ) (m_shift i : ℤ) (k : ℕ) :
    enoJump (fun l ↦ v (l + m_shift)) i k = enoJump v (i + m_shift) k := by
  rw [enoJump_def, enoJump_def, enoReconLeft_shift, enoReconRight_shift,
    show (i + 1) + m_shift = (i + m_shift) + 1 by ring]

end PolynomialAndCellAverage

section ClosedFormsAndSignPreservation

private lemma eval_enoCellPoly_at_half (v : ℤ → ℝ) (s : ℤ) (k : ℕ) :
    (enoCellPoly v s k).eval (1 / 2 : ℝ) =
      ∑ r ∈ Finset.range k,
        (enoIterDiff v r s / ((r + 1).factorial : ℝ)) *
          ∑ m ∈ Finset.range (r + 1),
            ∏ j ∈ (Finset.range (r + 1)).erase m,
              (1 - (s : ℝ) - (j : ℝ)) := by
  rw [enoCellPoly_def, enoPrimPoly_def, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_prod_finset, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, Polynomial.eval_one, mul_one, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

private lemma enoCellPoly_half_one (v : ℤ → ℝ) (s : ℤ) :
    (enoCellPoly v s 1).eval (1 / 2 : ℝ) = v s := by
  rw [eval_enoCellPoly_at_half]; simp [enoIterDiff_zero]

private lemma enoCellPoly_half_two (v : ℤ → ℝ) (s : ℤ) :
    (enoCellPoly v s 2).eval (1 / 2 : ℝ) =
      (enoCellPoly v s 1).eval (1 / 2 : ℝ) + (1 - 2 * (s : ℝ)) * enoIterDiff v 1 s / 2 := by
  rw [eval_enoCellPoly_at_half, eval_enoCellPoly_at_half, Finset.sum_range_succ]
  congr 1
  rw [show (1 + 1 : ℕ) = 2 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show (Finset.range 2).erase 0 = {1} by decide,
    show (Finset.range 2).erase 1 = {0} by decide,
    Finset.prod_singleton, Nat.cast_zero, Nat.cast_one]
  norm_num only; ring

private lemma enoCellPoly_half_three (v : ℤ → ℝ) (s : ℤ) :
    (enoCellPoly v s 3).eval (1 / 2 : ℝ) =
      (enoCellPoly v s 2).eval (1 / 2 : ℝ) +
        (3 * (s : ℝ) ^ 2 - 1) * enoIterDiff v 2 s / 6 := by
  rw [eval_enoCellPoly_at_half, eval_enoCellPoly_at_half, Finset.sum_range_succ]
  congr 1
  rw [show (2 + 1 : ℕ) = 3 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show (Finset.range 3).erase 0 = {1, 2} by decide,
    show (Finset.range 3).erase 1 = {0, 2} by decide,
    show (Finset.range 3).erase 2 = {0, 1} by decide,
    Finset.prod_insert, Finset.mem_singleton, zero_ne_one, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, not_false_eq_true, Finset.prod_singleton,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num only; ring

private lemma enoHalfCoeff_four (t : ℝ) :
    (∑ m ∈ Finset.range 4, ∏ j ∈ (Finset.range 4).erase m, (t - (j : ℝ))) =
      4 * t ^ 3 - 18 * t ^ 2 + 22 * t - 6 := by
  simp [Finset.sum_range_succ,
    show (Finset.range 4).erase 0 = {1, 2, 3} by decide,
    show (Finset.range 4).erase 1 = {0, 2, 3} by decide,
    show (Finset.range 4).erase 2 = {0, 1, 3} by decide,
    show (Finset.range 4).erase 3 = {0, 1, 2} by decide]
  ring

private lemma enoCellPoly_half_four (v : ℤ → ℝ) (s : ℤ) :
    (enoCellPoly v s 4).eval (1 / 2 : ℝ) =
      (enoCellPoly v s 3).eval (1 / 2 : ℝ) +
        (2 + 2 * (s : ℝ) - 6 * (s : ℝ) ^ 2 - 4 * (s : ℝ) ^ 3) * enoIterDiff v 3 s / 24 := by
  rw [eval_enoCellPoly_at_half, eval_enoCellPoly_at_half, Finset.sum_range_succ]
  congr 1
  rw [show (3 + 1 : ℕ) = 4 from rfl, enoHalfCoeff_four (1 - (s : ℝ))]
  norm_num only; ring

private lemma enoStencilStep_eq_sub_one_imp {v : ℤ → ℝ} {r : ℕ} {s : ℤ}
    (h : enoStencilStep v r s = s - 1) :
    |enoIterDiff v r (s - 1)| ≤ |enoIterDiff v r s| := by
  rw [enoStencilStep_apply] at h
  split_ifs at h with hlt
  · exact hlt.le
  · omega

private lemma enoStencilStep_eq_self_imp {v : ℤ → ℝ} {r : ℕ} {s : ℤ}
    (h : enoStencilStep v r s = s) :
    |enoIterDiff v r s| ≤ |enoIterDiff v r (s - 1)| := by
  rw [enoStencilStep_apply] at h
  split_ifs at h with hlt
  · omega
  · exact not_lt.mp hlt

private lemma abs_sub_le_add_abs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa using abs_sub_le x 0 y

private lemma enoStencilLoop_eq_of_eq (v : ℤ → ℝ) {m : ℕ}
    (hm : enoStencilLoop v 0 m = enoStencilLoop v 1 m) :
    ∀ n : ℕ, m ≤ n → enoStencilLoop v 0 n = enoStencilLoop v 1 n := by
  intro n hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact hm
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · rw [enoStencilLoop_succ, enoStencilLoop_succ, ih (by omega)]

private lemma mul_nonneg_of_abs_sub_le {a b base : ℝ} (hbase : 0 ≤ a * base)
    (hdiff : |b - a| ≤ |a|) : 0 ≤ b * base := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hbase_le : base ≤ 0 := by
      rcases le_or_gt base 0 with hb | hb
      · exact hb
      · exact absurd hbase (not_le_of_gt (mul_neg_of_neg_of_pos ha hb))
    have hb_le : b ≤ 0 := by linarith [(abs_le.mp (hdiff.trans_eq (abs_of_neg ha))).2]
    exact mul_nonneg_of_nonpos_of_nonpos hb_le hbase_le
  · simp only [sub_zero, abs_zero, abs_nonpos_iff] at hdiff
    simp [hdiff]
  · have hbase_ge : 0 ≤ base := by
      rcases le_or_gt 0 base with hb | hb
      · exact hb
      · exact absurd hbase (not_le_of_gt (mul_neg_of_pos_of_neg ha hb))
    have hb_ge : 0 ≤ b := by linarith [(abs_le.mp (hdiff.trans_eq (abs_of_pos ha))).1]
    exact mul_nonneg hb_ge hbase_ge

private lemma abs_le_two_mul_of_abs_sub_le {a b : ℝ} (hdiff : |b - a| ≤ |a|) :
    |b| ≤ 2 * |a| := by
  calc
    |b| = |a + (b - a)| := by ring_nf
    _ ≤ |a| + |b - a| := abs_add_le _ _
    _ ≤ |a| + |a| := by linarith
    _ = 2 * |a| := by ring

private lemma abs_sub_abs_le_of_mul_nonpos_two {c₁ c₂ x y : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hxy : x * y ≤ 0) :
    |c₁ * x - c₂ * y| = c₁ * |x| + c₂ * |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · have : x = 0 ∨ y = 0 := mul_eq_zero.mp (le_antisymm hxy (mul_nonneg hx hy))
    rcases this with rfl | rfl <;> simp [abs_of_nonneg, *]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy,
      abs_of_nonneg (by nlinarith : 0 ≤ c₁ * x - c₂ * y)]
    ring
  · rw [abs_of_nonpos hx, abs_of_nonneg hy,
      abs_of_nonpos (by nlinarith : c₁ * x - c₂ * y ≤ 0)]
    ring
  · have : x = 0 ∨ y = 0 :=
      mul_eq_zero.mp (le_antisymm hxy (mul_nonneg_of_nonpos_of_nonpos hx hy))
    rcases this with rfl | rfl <;> simp [abs_of_nonpos, *]

private lemma abs_combo_three_of_signs {c₁ c₂ c₃ x y z : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (h : (0 ≤ x ∧ y ≤ 0 ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ 0 ≤ y ∧ z ≤ 0)) :
    |c₁ * x - c₂ * y + c₃ * z| = c₁ * |x| + c₂ * |y| + c₃ * |z| := by
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg hz,
      abs_of_nonneg (by nlinarith : 0 ≤ c₁ * x - c₂ * y + c₃ * z)]
    ring
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hz,
      abs_of_nonpos (by nlinarith : c₁ * x - c₂ * y + c₃ * z ≤ 0)]
    ring

private lemma enoStep_choose_abs_le (v : ℤ → ℝ) (r : ℕ) (s : ℤ) :
    |enoIterDiff v r (enoStencilStep v r s)| ≤ |enoIterDiff v r s| ∧
      |enoIterDiff v r (enoStencilStep v r s)| ≤ |enoIterDiff v r (s - 1)| := by
  rw [enoStencilStep_apply]
  split_ifs with h
  · exact ⟨h.le, le_rfl⟩
  · exact ⟨le_rfl, not_lt.mp h⟩

private lemma enoJump_zero_eq (w : ℤ → ℝ) (k : ℕ) :
    enoJump w 0 k =
      (enoCellPoly w (enoStencilLoop w 1 (k - 1)) k).eval (1 / 2) -
        (enoCellPoly w (enoStencilLoop w 0 (k - 1)) k).eval (1 / 2) := by
  rw [enoJump_def, enoReconLeft_def, enoReconRight_def, enoStencilStart_apply,
    enoStencilStart_apply]
  congr 2 <;> norm_num

private lemma enoJump_one_zero (v : ℤ → ℝ) :
    enoJump v 0 1 = v 1 - v 0 := by
  rw [enoJump_zero_eq v 1]; norm_num [enoStencilLoop_zero, enoCellPoly_half_one]

private lemma step2_diff (v : ℤ → ℝ) (s ns : ℤ) (hns : ns = s - 1 ∨ ns = s) :
    (enoCellPoly v ns 2).eval (1 / 2) - (enoCellPoly v s 1).eval (1 / 2) =
      (1 - 2 * (s : ℝ)) * enoIterDiff v 1 ns / 2 := by
  rw [enoCellPoly_half_two, enoCellPoly_half_one, enoCellPoly_half_one]
  rcases hns with rfl | rfl
  · have h0 : v s = v (s - 1) + enoIterDiff v 1 (s - 1) := by
      have h := enoIterDiff_succ v 0 (s - 1)
      rw [sub_add_cancel, enoIterDiff_zero, enoIterDiff_zero] at h
      linarith
    rw [h0]; push_cast; ring
  · ring

private lemma step3_diff (v : ℤ → ℝ) (s ns : ℤ) (hns : ns = s - 1 ∨ ns = s) :
    (enoCellPoly v ns 3).eval (1 / 2) - (enoCellPoly v s 2).eval (1 / 2) =
      (3 * (s : ℝ) ^ 2 - 1) * enoIterDiff v 2 ns / 6 := by
  rw [enoCellPoly_half_three]
  rcases hns with rfl | rfl
  · rw [enoCellPoly_half_two, enoCellPoly_half_two, enoCellPoly_half_one, enoCellPoly_half_one]
    have h0 : v s = v (s - 1) + enoIterDiff v 1 (s - 1) := by
      have h := enoIterDiff_succ v 0 (s - 1)
      rw [sub_add_cancel, enoIterDiff_zero, enoIterDiff_zero] at h
      linarith
    have h1 : enoIterDiff v 1 s = enoIterDiff v 1 (s - 1) + enoIterDiff v 2 (s - 1) := by
      have h := enoIterDiff_succ v 1 (s - 1)
      rw [sub_add_cancel] at h
      linarith
    rw [h0, h1]; push_cast; ring
  · ring

private lemma step4_diff (v : ℤ → ℝ) (s ns : ℤ) (hns : ns = s - 1 ∨ ns = s) :
    (enoCellPoly v ns 4).eval (1 / 2) - (enoCellPoly v s 3).eval (1 / 2) =
      (2 + 2 * (s : ℝ) - 6 * (s : ℝ) ^ 2 - 4 * (s : ℝ) ^ 3) * enoIterDiff v 3 ns / 24 := by
  rw [enoCellPoly_half_four]
  rcases hns with rfl | rfl
  · rw [enoCellPoly_half_three, enoCellPoly_half_three, enoCellPoly_half_two,
      enoCellPoly_half_two, enoCellPoly_half_one, enoCellPoly_half_one]
    have h0 : v s = v (s - 1) + enoIterDiff v 1 (s - 1) := by
      have h := enoIterDiff_succ v 0 (s - 1)
      rw [sub_add_cancel, enoIterDiff_zero, enoIterDiff_zero] at h
      linarith
    have h1 : enoIterDiff v 1 s = enoIterDiff v 1 (s - 1) + enoIterDiff v 2 (s - 1) := by
      have h := enoIterDiff_succ v 1 (s - 1)
      rw [sub_add_cancel] at h
      linarith
    have h2 : enoIterDiff v 2 s = enoIterDiff v 2 (s - 1) + enoIterDiff v 3 (s - 1) := by
      have h := enoIterDiff_succ v 2 (s - 1)
      rw [sub_add_cancel] at h
      linarith
    rw [h0, h1, h2]; push_cast; ring
  · ring

private lemma enoStencilStep_cases {v : ℤ → ℝ} {r : ℕ} {s : ℤ} :
    enoStencilStep v r s = s - 1 ∨ enoStencilStep v r s = s := by
  rw [enoStencilStep_apply]; split_ifs <;> simp

private lemma enoDiff_two_bound (v : ℤ → ℝ) :
    let s0 := enoStencilLoop v 0 1
    let s1 := enoStencilLoop v 1 1
    let d1 := (enoCellPoly v 1 1).eval (1 / 2) - (enoCellPoly v 0 1).eval (1 / 2)
    let d2 := (enoCellPoly v s1 2).eval (1 / 2) - (enoCellPoly v s0 2).eval (1 / 2)
    |d2 - d1| ≤ |d1| := by
  dsimp only
  rw [enoCellPoly_half_one, enoCellPoly_half_one]
  have hs0 : enoStencilLoop v 0 1 = enoStencilStep v 1 0 := by
    rw [enoStencilLoop_succ, enoStencilLoop_zero]
  have hs1 : enoStencilLoop v 1 1 = enoStencilStep v 1 1 := by
    rw [enoStencilLoop_succ, enoStencilLoop_zero]
  have heq0 := step2_diff v 0 (enoStencilStep v 1 0) enoStencilStep_cases
  have heq1 := step2_diff v 1 (enoStencilStep v 1 1) enoStencilStep_cases
  rw [enoCellPoly_half_one] at heq0
  rw [enoCellPoly_half_one] at heq1
  have hbd0 := (enoStep_choose_abs_le v 1 0).1
  have hbd1 : |enoIterDiff v 1 (enoStencilStep v 1 1)| ≤ |enoIterDiff v 1 0| := by
    simpa only [sub_self] using (enoStep_choose_abs_le v 1 1).2
  simp only [Int.cast_zero, Int.cast_one] at heq0 heq1
  norm_num only at heq0 heq1
  rw [hs0, hs1]
  have hdiff : ((enoCellPoly v (enoStencilStep v 1 1) 2).eval (1 / 2) -
      (enoCellPoly v (enoStencilStep v 1 0) 2).eval (1 / 2)) - (v 1 - v 0) =
      -(enoIterDiff v 1 (enoStencilStep v 1 1) / 2) -
        enoIterDiff v 1 (enoStencilStep v 1 0) / 2 := by linarith
  have hd1 : |v 1 - v 0| = |enoIterDiff v 1 0| := by
    rw [enoIterDiff_succ, enoIterDiff_zero, enoIterDiff_zero, zero_add]
  rw [hdiff, hd1]
  refine (abs_sub_le_add_abs _ _).trans ?_
  rw [abs_neg, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma mul_nonpos_of_abs_le_pair {x y z : ℝ} (hxy : |x| ≤ |y|) (hzy : |z| ≤ |y|) :
    (y - x) * (z - y) ≤ 0 := by
  rcases le_total 0 y with hy | hy
  · have h1 := (abs_le.mp (hxy.trans_eq (abs_of_nonneg hy))).2
    have h2 := (abs_le.mp (hzy.trans_eq (abs_of_nonneg hy))).2
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)
  · have h1 := (abs_le.mp (hxy.trans_eq (abs_of_nonpos hy))).1
    have h2 := (abs_le.mp (hzy.trans_eq (abs_of_nonpos hy))).1
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by linarith))
      (sub_nonneg.mpr (by linarith))

private lemma mul_nonpos_of_abs_le_or_mul_nonpos {b₀ b₁ b₂ : ℝ} (h01 : |b₀| ≤ |b₁|)
    (h21 : |b₂| ≤ |b₁| ∨ b₁ * b₂ ≤ 0) :
    (b₁ - b₀) * (b₂ - b₁) ≤ 0 := by
  rcases h21 with hle | hmul
  · exact mul_nonpos_of_abs_le_pair h01 hle
  · rcases le_total 0 b₁ with hb1 | hb1
    · have h0 := (abs_le.mp (h01.trans_eq (abs_of_nonneg hb1))).2
      rcases eq_or_lt_of_le hb1 with rfl | hb1_pos
      · simp only [abs_zero, abs_nonpos_iff] at h01; subst h01; simp
      · have hb2 : b₂ ≤ 0 := by
          rcases le_or_gt b₂ 0 with hb | hb
          · exact hb
          · exact absurd hmul (not_le_of_gt (mul_pos hb1_pos hb))
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h0) (by linarith)
    · have h0 := (abs_le.mp (h01.trans_eq (abs_of_nonpos hb1))).1
      rcases eq_or_lt_of_le hb1 with rfl | hb1_neg
      · simp only [abs_zero, abs_nonpos_iff] at h01; subst h01; simp
      · have hb2 : 0 ≤ b₂ := by
          rcases le_or_gt 0 b₂ with hb | hb
          · exact hb
          · exact absurd hmul (not_le_of_gt (mul_pos_of_neg_of_neg hb1_neg hb))
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (by linarith))

private lemma mul_nonpos_of_abs_le_or_mul_nonpos' {b₀ b₁ b₂ : ℝ} (h21 : |b₂| ≤ |b₁|)
    (h01 : |b₀| ≤ |b₁| ∨ b₀ * b₁ ≤ 0) :
    (b₁ - b₀) * (b₂ - b₁) ≤ 0 := by
  have h := mul_nonpos_of_abs_le_or_mul_nonpos (b₀ := b₂) (b₁ := b₁) (b₂ := b₀) h21
    (h01.imp id (fun hh ↦ by rw [mul_comm]; exact hh))
  nlinarith

private lemma enoDiff_three_bound (v : ℤ → ℝ) :
    let s01 := enoStencilLoop v 0 1
    let s11 := enoStencilLoop v 1 1
    let s02 := enoStencilLoop v 0 2
    let s12 := enoStencilLoop v 1 2
    let d2 := (enoCellPoly v s11 2).eval (1 / 2) - (enoCellPoly v s01 2).eval (1 / 2)
    let d3 := (enoCellPoly v s12 3).eval (1 / 2) - (enoCellPoly v s02 3).eval (1 / 2)
    |d3 - d2| ≤ |d2| := by
  dsimp only
  rw [show enoStencilLoop v 1 2 = enoStencilStep v 2 (enoStencilLoop v 1 1) from
      enoStencilLoop_succ v 1 1,
    show enoStencilLoop v 0 2 = enoStencilStep v 2 (enoStencilLoop v 0 1) from
      enoStencilLoop_succ v 0 1]
  have hs0 : enoStencilLoop v 0 1 = enoStencilStep v 1 0 := by
    rw [enoStencilLoop_succ, enoStencilLoop_zero]
  have hs1 : enoStencilLoop v 1 1 = enoStencilStep v 1 1 := by
    rw [enoStencilLoop_succ, enoStencilLoop_zero]
  have hs0_c : enoStencilLoop v 0 1 = -1 ∨ enoStencilLoop v 0 1 = 0 := by
    simpa [enoStencilLoop_succ, enoStencilLoop_zero] using
      (enoStencilStep_cases (v := v) (r := 1) (s := 0))
  have hs1_c : enoStencilLoop v 1 1 = 0 ∨ enoStencilLoop v 1 1 = 1 := by
    simpa [enoStencilLoop_succ, enoStencilLoop_zero] using
      (enoStencilStep_cases (v := v) (r := 1) (s := 1))
  rcases hs0_c with hs0_val | hs0_val <;> rcases hs1_c with hs1_val | hs1_val
  · rw [hs0_val, hs1_val]
    have heq0 := step3_diff v (-1) (enoStencilStep v 2 (-1)) enoStencilStep_cases
    have heq1 := step3_diff v 0 (enoStencilStep v 2 0) enoStencilStep_cases
    have hbd0 := (enoStep_choose_abs_le v 2 (-1)).1
    have hbd1 : |enoIterDiff v 2 (enoStencilStep v 2 0)| ≤ |enoIterDiff v 2 (-1)| := by
      simpa only [show (0 - 1 : ℤ) = -1 from rfl] using (enoStep_choose_abs_le v 2 0).2
    have hd2 : (enoCellPoly v 0 2).eval (1 / 2) - (enoCellPoly v (-1) 2).eval (1 / 2) =
        enoIterDiff v 2 (-1) / 2 := by
      rw [enoCellPoly_half_two, enoCellPoly_half_two, enoCellPoly_half_one, enoCellPoly_half_one]
      have h0 : v 0 = v (-1) + enoIterDiff v 1 (-1) := by
        have h := enoIterDiff_succ v 0 (-1)
        rw [enoIterDiff_zero, enoIterDiff_zero, show (-1 + 1 : ℤ) = 0 from rfl] at h
        linarith
      have h1 : enoIterDiff v 1 0 = enoIterDiff v 1 (-1) + enoIterDiff v 2 (-1) := by
        have h := enoIterDiff_succ v 1 (-1)
        rw [show (-1 + 1 : ℤ) = 0 from rfl] at h
        linarith
      rw [h0, h1]
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
      ring
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at heq0 heq1
    norm_num only at heq0 heq1
    have hdiff : ((enoCellPoly v (enoStencilStep v 2 0) 3).eval (1 / 2) -
        (enoCellPoly v (enoStencilStep v 2 (-1)) 3).eval (1 / 2)) - enoIterDiff v 2 (-1) / 2 =
        -(enoIterDiff v 2 (enoStencilStep v 2 0) / 6) -
          enoIterDiff v 2 (enoStencilStep v 2 (-1)) / 3 := by linarith
    rw [hd2, hdiff]
    refine (abs_sub_le_add_abs _ _).trans ?_
    rw [abs_neg, abs_div, abs_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [hs0_val, hs1_val]
    have heq0 := step3_diff v (-1) (enoStencilStep v 2 (-1)) enoStencilStep_cases
    have heq1 := step3_diff v 1 (enoStencilStep v 2 1) enoStencilStep_cases
    have hbd0 := (enoStep_choose_abs_le v 2 (-1)).1
    have hbd1 : |enoIterDiff v 2 (enoStencilStep v 2 1)| ≤ |enoIterDiff v 2 0| := by
      simpa only [sub_self] using (enoStep_choose_abs_le v 2 1).2
    have ha0 : |enoIterDiff v 1 (-1)| ≤ |enoIterDiff v 1 0| := by
      rw [hs0] at hs0_val
      simpa only [show (0 - 1 : ℤ) = -1 from rfl] using enoStencilStep_eq_sub_one_imp hs0_val
    have ha2 : |enoIterDiff v 1 1| ≤ |enoIterDiff v 1 0| := by
      rw [hs1] at hs1_val
      simpa only [sub_self] using enoStencilStep_eq_self_imp hs1_val
    have hmul : enoIterDiff v 2 (-1) * enoIterDiff v 2 0 ≤ 0 := by
      simpa only [enoIterDiff_succ, show (-1 : ℤ) + 1 = 0 by ring, show (0 : ℤ) + 1 = 1 by ring]
        using mul_nonpos_of_abs_le_pair ha0 ha2
    have hd2 : (enoCellPoly v 1 2).eval (1 / 2) - (enoCellPoly v (-1) 2).eval (1 / 2) =
        (1 / 2 : ℝ) * enoIterDiff v 2 (-1) - (1 / 2 : ℝ) * enoIterDiff v 2 0 := by
      rw [enoCellPoly_half_two, enoCellPoly_half_two, enoCellPoly_half_one, enoCellPoly_half_one]
      have h0 : v 1 = v 0 + enoIterDiff v 1 0 := by
        have h := enoIterDiff_succ v 0 0
        rw [enoIterDiff_zero, enoIterDiff_zero, zero_add, show (0 + 1 : ℤ) = 1 from rfl] at h
        linarith
      have h0m : v 0 = v (-1) + enoIterDiff v 1 (-1) := by
        have h := enoIterDiff_succ v 0 (-1)
        rw [enoIterDiff_zero, enoIterDiff_zero, show (-1 + 1 : ℤ) = 0 from rfl] at h
        linarith
      have h1 : enoIterDiff v 1 1 = enoIterDiff v 1 0 + enoIterDiff v 2 0 := by
        have h := enoIterDiff_succ v 1 0; rw [zero_add] at h; linarith
      have h1m : enoIterDiff v 1 0 = enoIterDiff v 1 (-1) + enoIterDiff v 2 (-1) := by
        have h := enoIterDiff_succ v 1 (-1)
        rw [show (-1 + 1 : ℤ) = 0 from rfl] at h; linarith
      rw [h0, h0m, h1, h1m]
      simp only [Int.cast_neg, Int.cast_one]
      ring
    rw [hd2, abs_sub_abs_le_of_mul_nonpos_two (by norm_num) (by norm_num) hmul]
    simp only [Int.cast_neg, Int.cast_one] at heq0 heq1
    norm_num only at heq0 heq1
    have hdiff : ((enoCellPoly v (enoStencilStep v 2 1) 3).eval (1 / 2) -
        (enoCellPoly v (enoStencilStep v 2 (-1)) 3).eval (1 / 2)) -
        ((1 / 2 : ℝ) * enoIterDiff v 2 (-1) - (1 / 2 : ℝ) * enoIterDiff v 2 0) =
        enoIterDiff v 2 (enoStencilStep v 2 1) / 3 -
          enoIterDiff v 2 (enoStencilStep v 2 (-1)) / 3 := by linarith
    rw [hdiff]
    refine (abs_sub_le_add_abs _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hnn0 : 0 ≤ |enoIterDiff v 2 (-1)| := abs_nonneg _
    have hnn1 : 0 ≤ |enoIterDiff v 2 0| := abs_nonneg _
    linarith
  · rw [hs0_val, hs1_val]; simp only [sub_self, abs_zero, le_refl]
  · rw [hs0_val, hs1_val]
    have heq0 := step3_diff v 0 (enoStencilStep v 2 0) enoStencilStep_cases
    have heq1 := step3_diff v 1 (enoStencilStep v 2 1) enoStencilStep_cases
    have hbd0 := (enoStep_choose_abs_le v 2 0).1
    have hbd1 : |enoIterDiff v 2 (enoStencilStep v 2 1)| ≤ |enoIterDiff v 2 0| := by
      simpa only [sub_self] using (enoStep_choose_abs_le v 2 1).2
    have hd2 : (enoCellPoly v 1 2).eval (1 / 2) - (enoCellPoly v 0 2).eval (1 / 2) =
        -enoIterDiff v 2 0 / 2 := by
      rw [enoCellPoly_half_two, enoCellPoly_half_two, enoCellPoly_half_one, enoCellPoly_half_one]
      have h0 : v 1 = v 0 + enoIterDiff v 1 0 := by
        have h := enoIterDiff_succ v 0 0
        rw [enoIterDiff_zero, enoIterDiff_zero, zero_add, show (0 + 1 : ℤ) = 1 from rfl] at h
        linarith
      have h1 : enoIterDiff v 1 1 = enoIterDiff v 1 0 + enoIterDiff v 2 0 := by
        have h := enoIterDiff_succ v 1 0; rw [zero_add] at h; linarith
      rw [h0, h1]
      simp only [Int.cast_one, Int.cast_zero]
      ring
    simp only [Int.cast_one, Int.cast_zero] at heq0 heq1
    norm_num only at heq0 heq1
    have hdiff : ((enoCellPoly v (enoStencilStep v 2 1) 3).eval (1 / 2) -
        (enoCellPoly v (enoStencilStep v 2 0) 3).eval (1 / 2)) - (-enoIterDiff v 2 0 / 2) =
        enoIterDiff v 2 (enoStencilStep v 2 1) / 3 +
          enoIterDiff v 2 (enoStencilStep v 2 0) / 6 := by linarith
    rw [hd2, hdiff]
    refine (abs_add_le _ _).trans ?_
    rw [neg_div, abs_neg, abs_div, abs_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

private lemma cell3_diff_sub (v : ℤ → ℝ) (s : ℤ) :
    (enoCellPoly v (s + 1) 3).eval (1 / 2) - (enoCellPoly v s 3).eval (1 / 2) =
      (3 * ((s : ℝ) + 1) ^ 2 - 1) * enoIterDiff v 3 s / 6 := by
  have h1 := step3_diff v (s + 1) (s + 1) (Or.inr rfl)
  have h2 := step3_diff v (s + 1) s (Or.inl (by ring))
  have hd : enoIterDiff v 2 (s + 1) - enoIterDiff v 2 s = enoIterDiff v 3 s :=
    (enoIterDiff_succ v 2 s).symm
  push_cast at h1 h2
  calc
    (enoCellPoly v (s + 1) 3).eval (1 / 2) - (enoCellPoly v s 3).eval (1 / 2)
      = ((enoCellPoly v (s + 1) 3).eval (1 / 2) - (enoCellPoly v (s + 1) 2).eval (1 / 2)) -
        ((enoCellPoly v s 3).eval (1 / 2) - (enoCellPoly v (s + 1) 2).eval (1 / 2)) := by ring
    _ = (3 * ((s : ℝ) + 1) ^ 2 - 1) * enoIterDiff v 2 (s + 1) / 6 -
        (3 * ((s : ℝ) + 1) ^ 2 - 1) * enoIterDiff v 2 s / 6 := by rw [h1, h2]
    _ = (3 * ((s : ℝ) + 1) ^ 2 - 1) * (enoIterDiff v 2 (s + 1) - enoIterDiff v 2 s) / 6 := by ring
    _ = (3 * ((s : ℝ) + 1) ^ 2 - 1) * enoIterDiff v 3 s / 6 := by rw [hd]

private lemma enoDiff_four_adj (v : ℤ → ℝ) (s0 s1 : ℤ)
    (hs : (s0 = -2 ∧ s1 = -1) ∨ (s0 = -1 ∧ s1 = 0) ∨ (s0 = 0 ∧ s1 = 1)) :
    let d3 := (enoCellPoly v s1 3).eval (1 / 2) - (enoCellPoly v s0 3).eval (1 / 2)
    let d4 := (enoCellPoly v (enoStencilStep v 3 s1) 4).eval (1 / 2) -
      (enoCellPoly v (enoStencilStep v 3 s0) 4).eval (1 / 2)
    |d4 - d3| ≤ |d3| := by
  dsimp only
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have heq0 := step4_diff v (-2) (enoStencilStep v 3 (-2)) enoStencilStep_cases
    have heq1 := step4_diff v (-1) (enoStencilStep v 3 (-1)) enoStencilStep_cases
    have hbd0 := (enoStep_choose_abs_le v 3 (-2)).1
    have hbd1 : |enoIterDiff v 3 (enoStencilStep v 3 (-1))| ≤ |enoIterDiff v 3 (-2)| := by
      simpa only [show (-1 - 1 : ℤ) = -2 from rfl] using (enoStep_choose_abs_le v 3 (-1)).2
    have hd3 : (enoCellPoly v (-1) 3).eval (1 / 2) - (enoCellPoly v (-2) 3).eval (1 / 2) =
        enoIterDiff v 3 (-2) / 3 := by
      have h := cell3_diff_sub v (-2)
      rw [show (-2 + 1 : ℤ) = -1 from rfl] at h
      simp only [Int.cast_neg, Int.cast_ofNat] at h
      linarith
    simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] at heq0 heq1
    norm_num only at heq0 heq1
    have hdiff : ((enoCellPoly v (enoStencilStep v 3 (-1)) 4).eval (1 / 2) -
        (enoCellPoly v (enoStencilStep v 3 (-2)) 4).eval (1 / 2)) - enoIterDiff v 3 (-2) / 3 =
        -(enoIterDiff v 3 (enoStencilStep v 3 (-1)) / 12) -
          enoIterDiff v 3 (enoStencilStep v 3 (-2)) / 4 := by linarith
    rw [hd3, hdiff]
    refine (abs_sub_le_add_abs _ _).trans ?_
    rw [abs_neg, abs_div, abs_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  · have heq0 := step4_diff v (-1) (enoStencilStep v 3 (-1)) enoStencilStep_cases
    have heq1 := step4_diff v 0 (enoStencilStep v 3 0) enoStencilStep_cases
    have hbd0 := (enoStep_choose_abs_le v 3 (-1)).1
    have hbd1 : |enoIterDiff v 3 (enoStencilStep v 3 0)| ≤ |enoIterDiff v 3 (-1)| := by
      simpa only [show (0 - 1 : ℤ) = -1 from rfl] using (enoStep_choose_abs_le v 3 0).2
    have hd3 : (enoCellPoly v 0 3).eval (1 / 2) - (enoCellPoly v (-1) 3).eval (1 / 2) =
        -(enoIterDiff v 3 (-1) / 6) := by
      have h := cell3_diff_sub v (-1)
      rw [show (-1 + 1 : ℤ) = 0 from rfl] at h
      simp only [Int.cast_neg, Int.cast_one] at h
      linarith
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at heq0 heq1
    norm_num only at heq0 heq1
    have hdiff : ((enoCellPoly v (enoStencilStep v 3 0) 4).eval (1 / 2) -
        (enoCellPoly v (enoStencilStep v 3 (-1)) 4).eval (1 / 2)) - (-(enoIterDiff v 3 (-1) / 6)) =
        enoIterDiff v 3 (enoStencilStep v 3 0) / 12 +
          enoIterDiff v 3 (enoStencilStep v 3 (-1)) / 12 := by linarith
    rw [hd3, hdiff]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  · have heq0 := step4_diff v 0 (enoStencilStep v 3 0) enoStencilStep_cases
    have heq1 := step4_diff v 1 (enoStencilStep v 3 1) enoStencilStep_cases
    have hbd0 := (enoStep_choose_abs_le v 3 0).1
    have hbd1 : |enoIterDiff v 3 (enoStencilStep v 3 1)| ≤ |enoIterDiff v 3 0| := by
      simpa only [sub_self] using (enoStep_choose_abs_le v 3 1).2
    have hd3 : (enoCellPoly v 1 3).eval (1 / 2) - (enoCellPoly v 0 3).eval (1 / 2) =
        enoIterDiff v 3 0 / 3 := by
      have h := cell3_diff_sub v 0
      rw [zero_add] at h
      simp only [Int.cast_zero] at h
      linarith
    simp only [Int.cast_zero, Int.cast_one] at heq0 heq1
    norm_num only at heq0 heq1
    have hdiff : ((enoCellPoly v (enoStencilStep v 3 1) 4).eval (1 / 2) -
        (enoCellPoly v (enoStencilStep v 3 0) 4).eval (1 / 2)) - enoIterDiff v 3 0 / 3 =
        -(enoIterDiff v 3 (enoStencilStep v 3 1) / 4) -
          enoIterDiff v 3 (enoStencilStep v 3 0) / 12 := by linarith
    rw [hd3, hdiff]
    refine (abs_sub_le_add_abs _ _).trans ?_
    rw [abs_neg, abs_div, abs_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 12),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith

private lemma enoDiff_four_neg2_zero (v : ℤ → ℝ)
    (hmul : enoIterDiff v 3 (-2) * enoIterDiff v 3 (-1) ≤ 0) :
    let d3 := (enoCellPoly v 0 3).eval (1 / 2) - (enoCellPoly v (-2) 3).eval (1 / 2)
    let d4 := (enoCellPoly v (enoStencilStep v 3 0) 4).eval (1 / 2) -
      (enoCellPoly v (enoStencilStep v 3 (-2)) 4).eval (1 / 2)
    |d4 - d3| ≤ |d3| := by
  dsimp only
  have heq0 := step4_diff v (-2) (enoStencilStep v 3 (-2)) enoStencilStep_cases
  have heq1 := step4_diff v 0 (enoStencilStep v 3 0) enoStencilStep_cases
  have hbd0 := (enoStep_choose_abs_le v 3 (-2)).1
  have hbd1 : |enoIterDiff v 3 (enoStencilStep v 3 0)| ≤ |enoIterDiff v 3 (-1)| := by
    simpa only [show (0 - 1 : ℤ) = -1 from rfl] using (enoStep_choose_abs_le v 3 0).2
  have hc1 := cell3_diff_sub v (-2)
  have hc2 := cell3_diff_sub v (-1)
  rw [show (-2 + 1 : ℤ) = -1 from rfl] at hc1
  rw [show (-1 + 1 : ℤ) = 0 from rfl] at hc2
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] at hc1 hc2
  norm_num only at hc1 hc2
  have hd3 : (enoCellPoly v 0 3).eval (1 / 2) - (enoCellPoly v (-2) 3).eval (1 / 2) =
      (1 / 3 : ℝ) * enoIterDiff v 3 (-2) - (1 / 6 : ℝ) * enoIterDiff v 3 (-1) := by linarith
  rw [hd3, abs_sub_abs_le_of_mul_nonpos_two (by norm_num) (by norm_num) hmul]
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at heq0 heq1
  norm_num only at heq0 heq1
  have hdiff : ((enoCellPoly v (enoStencilStep v 3 0) 4).eval (1 / 2) -
      (enoCellPoly v (enoStencilStep v 3 (-2)) 4).eval (1 / 2)) -
      ((1 / 3 : ℝ) * enoIterDiff v 3 (-2) - (1 / 6 : ℝ) * enoIterDiff v 3 (-1)) =
      enoIterDiff v 3 (enoStencilStep v 3 0) / 12 -
        enoIterDiff v 3 (enoStencilStep v 3 (-2)) / 4 := by linarith
  rw [hdiff]
  refine (abs_sub_le_add_abs _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hnn0 : 0 ≤ |enoIterDiff v 3 (-2)| := abs_nonneg _
  have hnn1 : 0 ≤ |enoIterDiff v 3 (-1)| := abs_nonneg _
  linarith

private lemma enoDiff_four_neg1_one (v : ℤ → ℝ)
    (hmul : enoIterDiff v 3 0 * enoIterDiff v 3 (-1) ≤ 0) :
    let d3 := (enoCellPoly v 1 3).eval (1 / 2) - (enoCellPoly v (-1) 3).eval (1 / 2)
    let d4 := (enoCellPoly v (enoStencilStep v 3 1) 4).eval (1 / 2) -
      (enoCellPoly v (enoStencilStep v 3 (-1)) 4).eval (1 / 2)
    |d4 - d3| ≤ |d3| := by
  dsimp only
  have heq0 := step4_diff v (-1) (enoStencilStep v 3 (-1)) enoStencilStep_cases
  have heq1 := step4_diff v 1 (enoStencilStep v 3 1) enoStencilStep_cases
  have hbd0 := (enoStep_choose_abs_le v 3 (-1)).1
  have hbd1 : |enoIterDiff v 3 (enoStencilStep v 3 1)| ≤ |enoIterDiff v 3 0| := by
    simpa only [sub_self] using (enoStep_choose_abs_le v 3 1).2
  have hc1 := cell3_diff_sub v (-1)
  have hc2 := cell3_diff_sub v 0
  rw [show (-1 + 1 : ℤ) = 0 from rfl] at hc1
  rw [zero_add] at hc2
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hc1 hc2
  norm_num only at hc1 hc2
  have hd3 : (enoCellPoly v 1 3).eval (1 / 2) - (enoCellPoly v (-1) 3).eval (1 / 2) =
      (1 / 3 : ℝ) * enoIterDiff v 3 0 - (1 / 6 : ℝ) * enoIterDiff v 3 (-1) := by linarith
  rw [hd3, abs_sub_abs_le_of_mul_nonpos_two (by norm_num) (by norm_num) hmul]
  simp only [Int.cast_neg, Int.cast_one] at heq0 heq1
  norm_num only at heq0 heq1
  have hdiff : ((enoCellPoly v (enoStencilStep v 3 1) 4).eval (1 / 2) -
      (enoCellPoly v (enoStencilStep v 3 (-1)) 4).eval (1 / 2)) -
      ((1 / 3 : ℝ) * enoIterDiff v 3 0 - (1 / 6 : ℝ) * enoIterDiff v 3 (-1)) =
      -(enoIterDiff v 3 (enoStencilStep v 3 1) / 4) +
        enoIterDiff v 3 (enoStencilStep v 3 (-1)) / 12 := by linarith
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have hnn0 : 0 ≤ |enoIterDiff v 3 0| := abs_nonneg _
  have hnn1 : 0 ≤ |enoIterDiff v 3 (-1)| := abs_nonneg _
  linarith

private lemma enoDiff_four_bound (v : ℤ → ℝ) :
    let s02 := enoStencilLoop v 0 2
    let s12 := enoStencilLoop v 1 2
    let s03 := enoStencilLoop v 0 3
    let s13 := enoStencilLoop v 1 3
    let d3 := (enoCellPoly v s12 3).eval (1 / 2) - (enoCellPoly v s02 3).eval (1 / 2)
    let d4 := (enoCellPoly v s13 4).eval (1 / 2) - (enoCellPoly v s03 4).eval (1 / 2)
    |d4 - d3| ≤ |d3| := by
  dsimp only
  rw [show enoStencilLoop v 1 3 = enoStencilStep v 3 (enoStencilLoop v 1 2) from
      enoStencilLoop_succ v 1 2,
    show enoStencilLoop v 0 3 = enoStencilStep v 3 (enoStencilLoop v 0 2) from
      enoStencilLoop_succ v 0 2]
  have hs01_c : enoStencilLoop v 0 1 = -1 ∨ enoStencilLoop v 0 1 = 0 := by
    simpa [enoStencilLoop_succ, enoStencilLoop_zero] using
      (enoStencilStep_cases (v := v) (r := 1) (s := 0))
  have hs11_c : enoStencilLoop v 1 1 = 0 ∨ enoStencilLoop v 1 1 = 1 := by
    simpa [enoStencilLoop_succ, enoStencilLoop_zero] using
      (enoStencilStep_cases (v := v) (r := 1) (s := 1))
  have hs02_eq : enoStencilLoop v 0 2 = enoStencilStep v 2 (enoStencilLoop v 0 1) := by
    rw [enoStencilLoop_succ]
  have hs12_eq : enoStencilLoop v 1 2 = enoStencilStep v 2 (enoStencilLoop v 1 1) := by
    rw [enoStencilLoop_succ]
  rcases hs01_c with hs01 | hs01 <;> rcases hs11_c with hs11 | hs11
  · have h0step : enoStencilLoop v 0 2 = -2 ∨ enoStencilLoop v 0 2 = -1 := by
      rw [hs02_eq, hs01]; simpa using (enoStencilStep_cases (v := v) (r := 2) (s := -1))
    have h1step : enoStencilLoop v 1 2 = -1 ∨ enoStencilLoop v 1 2 = 0 := by
      rw [hs12_eq, hs11]; simpa using (enoStencilStep_cases (v := v) (r := 2) (s := 0))
    rcases h0step with hs02 | hs02 <;> rcases h1step with hs12 | hs12
    · rw [hs02, hs12]; exact enoDiff_four_adj v (-2) (-1) (Or.inl ⟨rfl, rfl⟩)
    · rw [hs02, hs12]
      have hb_m2 : |enoIterDiff v 2 (-2)| ≤ |enoIterDiff v 2 (-1)| := by
        rw [hs02_eq, hs01] at hs02
        simpa only [show (-1 - 1 : ℤ) = -2 from rfl] using enoStencilStep_eq_sub_one_imp hs02
      have hb_0 : |enoIterDiff v 2 0| ≤ |enoIterDiff v 2 (-1)| := by
        rw [hs12_eq, hs11] at hs12
        simpa only [show (0 - 1 : ℤ) = -1 from rfl] using enoStencilStep_eq_self_imp hs12
      refine enoDiff_four_neg2_zero v ?_
      simpa only [enoIterDiff_succ, show (-2 : ℤ) + 1 = -1 by ring, show (-1 : ℤ) + 1 = 0 by ring]
        using mul_nonpos_of_abs_le_pair hb_m2 hb_0
    · rw [hs02, hs12]; simp only [sub_self, abs_zero, le_refl]
    · rw [hs02, hs12]; exact enoDiff_four_adj v (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · have ha0 : |enoIterDiff v 1 (-1)| ≤ |enoIterDiff v 1 0| := by
      rw [enoStencilLoop_succ, enoStencilLoop_zero] at hs01
      simpa only [show (0 - 1 : ℤ) = -1 from rfl] using enoStencilStep_eq_sub_one_imp hs01
    have ha2 : |enoIterDiff v 1 1| ≤ |enoIterDiff v 1 0| := by
      rw [enoStencilLoop_succ, enoStencilLoop_zero] at hs11
      simpa only [sub_self] using enoStencilStep_eq_self_imp hs11
    have hbmul : enoIterDiff v 2 (-1) * enoIterDiff v 2 0 ≤ 0 := by
      simpa only [enoIterDiff_succ, show (-1 : ℤ) + 1 = 0 by ring, show (0 : ℤ) + 1 = 1 by ring]
        using mul_nonpos_of_abs_le_pair ha0 ha2
    have h0step : enoStencilLoop v 0 2 = -2 ∨ enoStencilLoop v 0 2 = -1 := by
      rw [hs02_eq, hs01]; simpa using (enoStencilStep_cases (v := v) (r := 2) (s := -1))
    have h1step : enoStencilLoop v 1 2 = 0 ∨ enoStencilLoop v 1 2 = 1 := by
      rw [hs12_eq, hs11]; simpa using (enoStencilStep_cases (v := v) (r := 2) (s := 1))
    rcases h0step with hs02 | hs02 <;> rcases h1step with hs12 | hs12
    · rw [hs02, hs12]
      have hb_m2 : |enoIterDiff v 2 (-2)| ≤ |enoIterDiff v 2 (-1)| := by
        rw [hs02_eq, hs01] at hs02
        simpa only [show (-1 - 1 : ℤ) = -2 from rfl] using enoStencilStep_eq_sub_one_imp hs02
      refine enoDiff_four_neg2_zero v ?_
      rw [enoIterDiff_succ v 2 (-2), enoIterDiff_succ v 2 (-1),
        show (-2 + 1 : ℤ) = -1 from rfl, show (-1 + 1 : ℤ) = 0 from rfl]
      exact mul_nonpos_of_abs_le_or_mul_nonpos hb_m2 (Or.inr hbmul)
    · rw [hs02, hs12]
      have heq0 := step4_diff v (-2) (enoStencilStep v 3 (-2)) enoStencilStep_cases
      have heq1 := step4_diff v 1 (enoStencilStep v 3 1) enoStencilStep_cases
      have hbd0 := (enoStep_choose_abs_le v 3 (-2)).1
      have hbd1 : |enoIterDiff v 3 (enoStencilStep v 3 1)| ≤ |enoIterDiff v 3 0| := by
        simpa only [sub_self] using (enoStep_choose_abs_le v 3 1).2
      have hb_m2 : |enoIterDiff v 2 (-2)| ≤ |enoIterDiff v 2 (-1)| := by
        rw [hs02_eq, hs01] at hs02
        simpa only [show (-1 - 1 : ℤ) = -2 from rfl] using enoStencilStep_eq_sub_one_imp hs02
      have hb_1 : |enoIterDiff v 2 1| ≤ |enoIterDiff v 2 0| := by
        rw [hs12_eq, hs11] at hs12
        simpa only [sub_self] using enoStencilStep_eq_self_imp hs12
      have hsigns : (0 ≤ enoIterDiff v 3 (-2) ∧ enoIterDiff v 3 (-1) ≤ 0 ∧
            0 ≤ enoIterDiff v 3 0) ∨
          (enoIterDiff v 3 (-2) ≤ 0 ∧ 0 ≤ enoIterDiff v 3 (-1) ∧
            enoIterDiff v 3 0 ≤ 0) := by
        rcases le_total 0 (enoIterDiff v 1 0) with ha1 | ha1
        · have hbm1 : 0 ≤ enoIterDiff v 2 (-1) := by
            have := (abs_le.mp (ha0.trans_eq (abs_of_nonneg ha1))).2
            rw [enoIterDiff_succ v 1 (-1), show (-1 + 1 : ℤ) = 0 from rfl]; linarith
          have hb0 : enoIterDiff v 2 0 ≤ 0 := by
            have := (abs_le.mp (ha2.trans_eq (abs_of_nonneg ha1))).2
            rw [enoIterDiff_succ v 1 0, zero_add]; linarith
          have hm2 := (abs_le.mp (hb_m2.trans_eq (abs_of_nonneg hbm1))).2
          have h1' := (abs_le.mp (hb_1.trans_eq (abs_of_nonpos hb0))).1
          rw [enoIterDiff_succ v 2 (-2), enoIterDiff_succ v 2 (-1), enoIterDiff_succ v 2 0,
            show (-2 + 1 : ℤ) = -1 from rfl, show (-1 + 1 : ℤ) = 0 from rfl, zero_add]
          left; refine ⟨by linarith, by linarith, by linarith⟩
        · have hbm1 : enoIterDiff v 2 (-1) ≤ 0 := by
            have := (abs_le.mp (ha0.trans_eq (abs_of_nonpos ha1))).1
            rw [enoIterDiff_succ v 1 (-1), show (-1 + 1 : ℤ) = 0 from rfl]; linarith
          have hb0 : 0 ≤ enoIterDiff v 2 0 := by
            have := (abs_le.mp (ha2.trans_eq (abs_of_nonpos ha1))).1
            rw [enoIterDiff_succ v 1 0, zero_add]; linarith
          have hm2 := (abs_le.mp (hb_m2.trans_eq (abs_of_nonpos hbm1))).1
          have h1' := (abs_le.mp (hb_1.trans_eq (abs_of_nonneg hb0))).2
          rw [enoIterDiff_succ v 2 (-2), enoIterDiff_succ v 2 (-1), enoIterDiff_succ v 2 0,
            show (-2 + 1 : ℤ) = -1 from rfl, show (-1 + 1 : ℤ) = 0 from rfl, zero_add]
          right; refine ⟨by linarith, by linarith, by linarith⟩
      have hc1 := cell3_diff_sub v (-2)
      have hc2 := cell3_diff_sub v (-1)
      have hc3 := cell3_diff_sub v 0
      rw [show (-2 + 1 : ℤ) = -1 from rfl] at hc1
      rw [show (-1 + 1 : ℤ) = 0 from rfl] at hc2
      rw [zero_add] at hc3
      simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] at hc1 hc2 hc3
      norm_num only at hc1 hc2 hc3
      have hd3 : (enoCellPoly v 1 3).eval (1 / 2) - (enoCellPoly v (-2) 3).eval (1 / 2) =
          (1 / 3 : ℝ) * enoIterDiff v 3 (-2) - (1 / 6 : ℝ) * enoIterDiff v 3 (-1) +
          (1 / 3 : ℝ) * enoIterDiff v 3 0 := by linarith
      rw [hd3, abs_combo_three_of_signs (by norm_num) (by norm_num) (by norm_num) hsigns]
      simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] at heq0 heq1
      norm_num only at heq0 heq1
      have hdiff : ((enoCellPoly v (enoStencilStep v 3 1) 4).eval (1 / 2) -
          (enoCellPoly v (enoStencilStep v 3 (-2)) 4).eval (1 / 2)) -
          ((1 / 3 : ℝ) * enoIterDiff v 3 (-2) - (1 / 6 : ℝ) * enoIterDiff v 3 (-1) +
          (1 / 3 : ℝ) * enoIterDiff v 3 0) =
          -(enoIterDiff v 3 (enoStencilStep v 3 1) / 4) -
            enoIterDiff v 3 (enoStencilStep v 3 (-2)) / 4 := by linarith
      rw [hdiff]
      refine (abs_sub_le_add_abs _ _).trans ?_
      rw [abs_neg, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hnn : 0 ≤ |enoIterDiff v 3 (-1)| := abs_nonneg _
      have hnn0 : 0 ≤ |enoIterDiff v 3 (-2)| := abs_nonneg _
      have hnn2 : 0 ≤ |enoIterDiff v 3 0| := abs_nonneg _
      linarith
    · rw [hs02, hs12]; exact enoDiff_four_adj v (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rw [hs02, hs12]
      have hb_1 : |enoIterDiff v 2 1| ≤ |enoIterDiff v 2 0| := by
        rw [hs12_eq, hs11] at hs12
        simpa only [sub_self] using enoStencilStep_eq_self_imp hs12
      refine enoDiff_four_neg1_one v ?_
      have hm := mul_nonpos_of_abs_le_or_mul_nonpos' hb_1 (Or.inr hbmul)
      rw [enoIterDiff_succ v 2 0, enoIterDiff_succ v 2 (-1),
        zero_add, show (-1 + 1 : ℤ) = 0 from rfl]
      nlinarith
  · have hloop : enoStencilLoop v 0 1 = enoStencilLoop v 1 1 := hs01.trans hs11.symm
    have hs2 : enoStencilLoop v 0 2 = enoStencilLoop v 1 2 :=
      enoStencilLoop_eq_of_eq v hloop 2 (by omega)
    rw [hs2]; simp only [sub_self, abs_zero, le_refl]
  · have h0step : enoStencilLoop v 0 2 = -1 ∨ enoStencilLoop v 0 2 = 0 := by
      rw [hs02_eq, hs01]; simpa using (enoStencilStep_cases (v := v) (r := 2) (s := 0))
    have h1step : enoStencilLoop v 1 2 = 0 ∨ enoStencilLoop v 1 2 = 1 := by
      rw [hs12_eq, hs11]; simpa using (enoStencilStep_cases (v := v) (r := 2) (s := 1))
    rcases h0step with hs02 | hs02 <;> rcases h1step with hs12 | hs12
    · rw [hs02, hs12]; exact enoDiff_four_adj v (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rw [hs02, hs12]
      have hb_m1 : |enoIterDiff v 2 (-1)| ≤ |enoIterDiff v 2 0| := by
        rw [hs02_eq, hs01] at hs02
        simpa only [show (0 - 1 : ℤ) = -1 from rfl] using enoStencilStep_eq_sub_one_imp hs02
      have hb_1 : |enoIterDiff v 2 1| ≤ |enoIterDiff v 2 0| := by
        rw [hs12_eq, hs11] at hs12
        simpa only [sub_self] using enoStencilStep_eq_self_imp hs12
      refine enoDiff_four_neg1_one v ?_
      have hm := mul_nonpos_of_abs_le_pair hb_m1 hb_1
      rw [enoIterDiff_succ v 2 0, enoIterDiff_succ v 2 (-1),
        zero_add, show (-1 + 1 : ℤ) = 0 from rfl]
      nlinarith
    · rw [hs02, hs12]; simp only [sub_self, abs_zero, le_refl]
    · rw [hs02, hs12]; exact enoDiff_four_adj v 0 1 (Or.inr (Or.inr ⟨rfl, rfl⟩))

private lemma enoJump_mul_nonneg_of_zero {k : ℕ}
    (h0 : ∀ w : ℤ → ℝ, 0 ≤ enoJump w 0 k * (w 1 - w 0)) (v : ℤ → ℝ) (i : ℤ) :
    0 ≤ enoJump v i k * (v (i + 1) - v i) := by
  have hsh := enoJump_shift v i 0 k
  rw [zero_add] at hsh
  rw [← hsh]
  simpa only [zero_add, add_comm 1 i] using h0 (fun l ↦ v (l + i))

private lemma abs_enoJump_le_of_zero {k : ℕ} {C : ℝ}
    (h0 : ∀ w : ℤ → ℝ, |enoJump w 0 k| ≤ C * |w 1 - w 0|) (v : ℤ → ℝ) (i : ℤ) :
    |enoJump v i k| ≤ C * |v (i + 1) - v i| := by
  have hsh := enoJump_shift v i 0 k
  rw [zero_add] at hsh
  rw [← hsh]
  simpa only [zero_add, add_comm 1 i] using h0 (fun l ↦ v (l + i))

/-- **Sign-preserving property of order-1 ENO reconstruction**:
`0 ≤ enoJump v i 1 * (v (i + 1) - v i)`. -/
theorem enoJump_mul_nonneg_one (v : ℤ → ℝ) (i : ℤ) :
    0 ≤ enoJump v i 1 * (v (i + 1) - v i) := by
  refine enoJump_mul_nonneg_of_zero (fun w ↦ ?_) v i
  rw [enoJump_one_zero]
  exact mul_self_nonneg _

/-- Exact jump norm bound for order-1 ENO reconstruction. -/
theorem abs_enoJump_le_one (v : ℤ → ℝ) (i : ℤ) :
    |enoJump v i 1| ≤ (1 : ℝ) * |v (i + 1) - v i| := by
  refine abs_enoJump_le_of_zero (fun w ↦ ?_) v i
  rw [enoJump_one_zero, one_mul]

/-- **Sign-preserving property of order-2 ENO reconstruction** (Fjordholm--Mishra--Tadmor 2013):
`0 ≤ enoJump v i 2 * (v (i + 1) - v i)`. -/
theorem enoJump_mul_nonneg_two (v : ℤ → ℝ) (i : ℤ) :
    0 ≤ enoJump v i 2 * (v (i + 1) - v i) := by
  refine enoJump_mul_nonneg_of_zero (fun w ↦ ?_) v i
  have hj1 : w 1 - w 0 =
      (enoCellPoly w 1 1).eval (1 / 2) - (enoCellPoly w 0 1).eval (1 / 2) := by
    rw [enoCellPoly_half_one, enoCellPoly_half_one]
  have h1sq : 0 ≤ ((enoCellPoly w 1 1).eval (1 / 2) -
      (enoCellPoly w 0 1).eval (1 / 2)) * (w 1 - w 0) := by
    rw [← hj1]; exact mul_self_nonneg _
  rw [enoJump_zero_eq w 2]
  exact mul_nonneg_of_abs_sub_le h1sq (by simpa only [← hj1] using enoDiff_two_bound w)

/-- Jump ratio upper bound for order-2 ENO reconstruction: `|⟦v⟧_{i+1/2}| ≤ 2 |v_{i+1} - v_i|`. -/
theorem abs_enoJump_le_two (v : ℤ → ℝ) (i : ℤ) :
    |enoJump v i 2| ≤ 2 * |v (i + 1) - v i| := by
  refine abs_enoJump_le_of_zero (fun w ↦ ?_) v i
  have hj1 : w 1 - w 0 =
      (enoCellPoly w 1 1).eval (1 / 2) - (enoCellPoly w 0 1).eval (1 / 2) := by
    rw [enoCellPoly_half_one, enoCellPoly_half_one]
  rw [enoJump_zero_eq w 2, hj1]
  exact abs_le_two_mul_of_abs_sub_le (enoDiff_two_bound w)

/-- **Sign-preserving property of order-3 ENO reconstruction** (Fjordholm--Mishra--Tadmor 2013):
`0 ≤ enoJump v i 3 * (v (i + 1) - v i)`. -/
theorem enoJump_mul_nonneg_three (v : ℤ → ℝ) (i : ℤ) :
    0 ≤ enoJump v i 3 * (v (i + 1) - v i) := by
  refine enoJump_mul_nonneg_of_zero (fun w ↦ ?_) v i
  have h2sgn : 0 ≤ ((enoCellPoly w (enoStencilLoop w 1 1) 2).eval (1 / 2) -
      (enoCellPoly w (enoStencilLoop w 0 1) 2).eval (1 / 2)) * (w 1 - w 0) := by
    simpa only [enoJump_zero_eq w 2, show (2 - 1 : ℕ) = 1 from rfl, zero_add] using
      enoJump_mul_nonneg_two w 0
  rw [enoJump_zero_eq w 3]
  exact mul_nonneg_of_abs_sub_le h2sgn (enoDiff_three_bound w)

/-- Jump ratio upper bound for order-3 ENO reconstruction: `|⟦v⟧_{i+1/2}| ≤ 4 |v_{i+1} - v_i|`. -/
theorem abs_enoJump_le_three (v : ℤ → ℝ) (i : ℤ) :
    |enoJump v i 3| ≤ 4 * |v (i + 1) - v i| := by
  refine abs_enoJump_le_of_zero (fun w ↦ ?_) v i
  have h2le : |(enoCellPoly w (enoStencilLoop w 1 1) 2).eval (1 / 2) -
      (enoCellPoly w (enoStencilLoop w 0 1) 2).eval (1 / 2)| ≤ 2 * |w 1 - w 0| := by
    simpa only [enoJump_zero_eq w 2, show (2 - 1 : ℕ) = 1 from rfl, zero_add] using
      abs_enoJump_le_two w 0
  rw [enoJump_zero_eq w 3]
  exact (abs_le_two_mul_of_abs_sub_le (enoDiff_three_bound w)).trans (by linarith)

/-- **Sign-preserving property of order-4 ENO reconstruction** (Fjordholm--Mishra--Tadmor 2013):
`0 ≤ enoJump v i 4 * (v (i + 1) - v i)`. -/
theorem enoJump_mul_nonneg_four (v : ℤ → ℝ) (i : ℤ) :
    0 ≤ enoJump v i 4 * (v (i + 1) - v i) := by
  refine enoJump_mul_nonneg_of_zero (fun w ↦ ?_) v i
  have h3sgn : 0 ≤ ((enoCellPoly w (enoStencilLoop w 1 2) 3).eval (1 / 2) -
      (enoCellPoly w (enoStencilLoop w 0 2) 3).eval (1 / 2)) * (w 1 - w 0) := by
    simpa only [enoJump_zero_eq w 3, show (3 - 1 : ℕ) = 2 from rfl, zero_add] using
      enoJump_mul_nonneg_three w 0
  rw [enoJump_zero_eq w 4]
  exact mul_nonneg_of_abs_sub_le h3sgn (enoDiff_four_bound w)

/-- Jump ratio upper bound for order-4 ENO reconstruction: `|⟦v⟧_{i+1/2}| ≤ 8 |v_{i+1} - v_i|`. -/
theorem abs_enoJump_le_four (v : ℤ → ℝ) (i : ℤ) :
    |enoJump v i 4| ≤ 8 * |v (i + 1) - v i| := by
  refine abs_enoJump_le_of_zero (fun w ↦ ?_) v i
  have h3le : |(enoCellPoly w (enoStencilLoop w 1 2) 3).eval (1 / 2) -
      (enoCellPoly w (enoStencilLoop w 0 2) 3).eval (1 / 2)| ≤ 4 * |w 1 - w 0| := by
    simpa only [enoJump_zero_eq w 3, show (3 - 1 : ℕ) = 2 from rfl, zero_add] using
      abs_enoJump_le_three w 0
  rw [enoJump_zero_eq w 4]
  exact (abs_le_two_mul_of_abs_sub_le (enoDiff_four_bound w)).trans (by linarith)

/-- Unified **Fjordholm--Mishra--Tadmor (2013) ENO sign preservation** for orders `1 ≤ k ≤ 4`:
`0 ≤ enoJump v i k * (v (i + 1) - v i)`. -/
theorem enoJump_mul_nonneg_of_le_four (v : ℤ → ℝ) (i : ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    0 ≤ enoJump v i k * (v (i + 1) - v i) := by
  interval_cases k
  · exact enoJump_mul_nonneg_one v i
  · exact enoJump_mul_nonneg_two v i
  · exact enoJump_mul_nonneg_three v i
  · exact enoJump_mul_nonneg_four v i

/-- Unified ENO interface jump ratio bound for orders `1 ≤ k ≤ 4`:
`|enoJump v i k| ≤ 2 ^ (k - 1) * |v (i + 1) - v i|`. -/
theorem abs_enoJump_le_of_le_four (v : ℤ → ℝ) (i : ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    |enoJump v i k| ≤ (2 : ℝ) ^ (k - 1) * |v (i + 1) - v i| := by
  interval_cases k
  · simpa using abs_enoJump_le_one v i
  · simpa using abs_enoJump_le_two v i
  · simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using abs_enoJump_le_three v i
  · simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using abs_enoJump_le_four v i

end ClosedFormsAndSignPreservation

section Witnesses

/-- Non-vacuity witness on a Heaviside step profile: for `k = 1, 2, 3, 4`, the ENO jump across
interface `1/2` is strictly positive and has the same sign as `v 1 - v 0 = 1`. -/
theorem enoJump_step_witness :
    let v : ℤ → ℝ := fun j ↦ if j ≤ 0 then 0 else 1
    0 < enoJump v 0 1 ∧ 0 < enoJump v 0 2 ∧ 0 < enoJump v 0 3 ∧ 0 < enoJump v 0 4 := by
  dsimp only
  have hstep1 : enoStencilLoop (fun j : ℤ ↦ if j ≤ 0 then 0 else 1) 0 1 = -1 := by
    rw [enoStencilLoop_succ, enoStencilLoop_zero, enoStencilStep_apply]
    simp [enoIterDiff_succ, enoIterDiff_zero]
  have hstep1' : enoStencilLoop (fun j : ℤ ↦ if j ≤ 0 then 0 else 1) 1 1 = 1 := by
    rw [enoStencilLoop_succ, enoStencilLoop_zero, enoStencilStep_apply]
    simp [enoIterDiff_succ, enoIterDiff_zero]
  have hstep2 : enoStencilLoop (fun j : ℤ ↦ if j ≤ 0 then 0 else 1) 0 2 = -2 := by
    rw [enoStencilLoop_succ, hstep1, enoStencilStep_apply]
    simp [enoIterDiff_succ, enoIterDiff_zero]
  have hstep2' : enoStencilLoop (fun j : ℤ ↦ if j ≤ 0 then 0 else 1) 1 2 = 1 := by
    rw [enoStencilLoop_succ, hstep1', enoStencilStep_apply]
    simp [enoIterDiff_succ, enoIterDiff_zero]
  have hstep3 : enoStencilLoop (fun j : ℤ ↦ if j ≤ 0 then 0 else 1) 0 3 = -3 := by
    rw [enoStencilLoop_succ, hstep2, enoStencilStep_apply]
    simp [enoIterDiff_succ, enoIterDiff_zero]
  have hstep3' : enoStencilLoop (fun j : ℤ ↦ if j ≤ 0 then 0 else 1) 1 3 = 1 := by
    rw [enoStencilLoop_succ, hstep2', enoStencilStep_apply]
    simp [enoIterDiff_succ, enoIterDiff_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [enoJump_one_zero]; norm_num
  · rw [enoJump_zero_eq _ 2, hstep1, hstep1', enoCellPoly_half_two, enoCellPoly_half_two,
      enoCellPoly_half_one, enoCellPoly_half_one]
    simp [enoIterDiff_succ, enoIterDiff_zero]
  · rw [enoJump_zero_eq _ 3, hstep2, hstep2', enoCellPoly_half_three, enoCellPoly_half_three,
      enoCellPoly_half_two, enoCellPoly_half_two, enoCellPoly_half_one, enoCellPoly_half_one]
    simp [enoIterDiff_succ, enoIterDiff_zero]
  · rw [enoJump_zero_eq _ 4, hstep3, hstep3', enoCellPoly_half_four, enoCellPoly_half_four,
      enoCellPoly_half_three, enoCellPoly_half_three, enoCellPoly_half_two, enoCellPoly_half_two,
      enoCellPoly_half_one, enoCellPoly_half_one]
    simp [enoIterDiff_succ, enoIterDiff_zero]

/-- Non-tautology sharpness witness: on `v = (-4, 0, 1, 5)`, a naive fixed left-biased stencil
`s₀ = -1, s₁ = 0` reverses the jump sign (`(0 + 1)/2 - (3*0 - (-4))/2 = -3/2 < 0` while
`v 1 - v 0 = 1 > 0`), whereas greedy ENO selection yields `enoJump v 0 2 = 0`. -/
theorem enoJump_fixed_stencil_sign_reversal_witness :
    let v : ℤ → ℝ := fun j ↦ if j < 0 then -4 else if j = 0 then 0 else if j = 1 then 1 else 5
    ((enoCellPoly v 0 2).eval (1 / 2) - (enoCellPoly v (-1) 2).eval (1 / 2)) *
        (v 1 - v 0) < 0 ∧
      enoJump v 0 2 = 0 := by
  dsimp only
  have hfix : (enoCellPoly (fun j : ℤ ↦ if j < 0 then -4 else if j = 0 then 0 else
        if j = 1 then 1 else 5) 0 2).eval (1 / 2) -
      (enoCellPoly (fun j : ℤ ↦ if j < 0 then -4 else if j = 0 then 0 else
        if j = 1 then 1 else 5) (-1) 2).eval (1 / 2) = -3 / 2 := by
    rw [enoCellPoly_half_two, enoCellPoly_half_two, enoCellPoly_half_one, enoCellPoly_half_one]
    simp [enoIterDiff_succ, enoIterDiff_zero]; norm_num
  have h0 : enoStencilStart (fun j : ℤ ↦ if j < 0 then -4 else if j = 0 then 0 else
      if j = 1 then 1 else 5) 0 2 = 0 := by
    rw [enoStencilStart_apply, enoStencilLoop_succ, enoStencilLoop_zero, enoStencilStep_apply]
    simp [enoIterDiff_succ, enoIterDiff_zero]
  have h1 : enoStencilStart (fun j : ℤ ↦ if j < 0 then -4 else if j = 0 then 0 else
      if j = 1 then 1 else 5) 1 2 = 0 := by
    rw [enoStencilStart_apply, enoStencilLoop_succ, enoStencilLoop_zero, enoStencilStep_apply]
    simp [enoIterDiff_succ, enoIterDiff_zero]; norm_num
  refine ⟨?_, ?_⟩
  · rw [hfix]; norm_num
  · rw [enoJump_def, enoReconLeft_def, enoReconRight_def, show (0 + 1 : ℤ) = 1 by rfl, h0, h1]
    norm_num

end Witnesses

end NumericalAnalysis.FiniteVolume
