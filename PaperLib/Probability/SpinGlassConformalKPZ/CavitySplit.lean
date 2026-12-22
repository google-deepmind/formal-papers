module

public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedSplit

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.Prod.Lp
import TauCeti.MeasureTheory.Integral.Prod.MulLog
import TauCeti.MeasureTheory.Integral.Prod.Support
import TauCeti.MeasureTheory.Integral.Prod.Swap
import TauCeti.MeasureTheory.Integral.Prod.WeightedSeries
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# One-Step Perturbed SK Cavity Splitting and Overlap Bridge

Splits the quenched log-partition increment `log Z_{N,m+1}(β) - log Z_{N,m}(β)` into the
cavity `Z` and `Y` Gaussian expectations, compares finite-volume cavity fields to `N`-spin
limiting fields, and applies `CavityBridge.abs_integral_cavityPolyMap_sub_cavity_le` to bound
the expected `cavityPolyMap` under `pertExtOverlapLawAt`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace Polynomial

namespace ProbabilityTheory

section OneStepCavityComparison

private lemma abs_log_sum_mul_two_cosh_le {S : Type*} [Fintype S]
    {w : S → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : S, w s = 1)
    (h : ℝ) (z : S → ℝ) :
    |Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h)))| ≤
      Real.log 2 + |h| + ∑ s : S, |z s| := by
  set C : ℝ := |h| + ∑ s : S, |z s|
  have hlow_pt (s : S) : 2 ≤ 2 * Real.cosh (z s + h) := by
    linarith [Real.one_le_cosh (z s + h)]
  have hup_pt (s : S) : 2 * Real.cosh (z s + h) ≤ 2 * Real.exp C := by
    have hz_le : |z s| ≤ ∑ τ : S, |z τ| :=
      Finset.single_le_sum (fun τ _ ↦ abs_nonneg (z τ)) (Finset.mem_univ s)
    have h1 : z s + h ≤ C := by linarith [le_abs_self (z s), le_abs_self h]
    have h2 : -(z s + h) ≤ C := by linarith [neg_le_abs (z s), neg_le_abs h]
    rw [Real.cosh_eq]
    have hexp1 := Real.exp_le_exp.mpr h1
    have hexp2 := Real.exp_le_exp.mpr h2
    linarith
  have hlow : 2 ≤ ∑ s : S, w s * (2 * Real.cosh (z s + h)) := by
    calc (2 : ℝ) = ∑ s : S, w s * 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ s : S, w s * (2 * Real.cosh (z s + h)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hlow_pt s) (hw_nn s)
  have hup : ∑ s : S, w s * (2 * Real.cosh (z s + h)) ≤ 2 * Real.exp C := by
    calc ∑ s : S, w s * (2 * Real.cosh (z s + h))
        ≤ ∑ s : S, w s * (2 * Real.exp C) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hup_pt s) (hw_nn s)
      _ = 2 * Real.exp C := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hlog_lo : 0 ≤ Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h))) :=
    Real.log_nonneg (by linarith)
  have hlog_hi : Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h))) ≤ Real.log 2 + C := by
    have h1 := Real.log_le_log (by linarith) hup
    rwa [Real.log_mul two_ne_zero (Real.exp_ne_zero C), Real.log_exp] at h1
  rw [abs_of_nonneg hlog_lo]
  exact show Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h))) ≤
    Real.log 2 + |h| + ∑ s : S, |z s| by dsimp only [C] at hlog_hi; linarith

private lemma abs_log_sum_mul_exp_le {S : Type*} [Fintype S]
    {w : S → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : S, w s = 1) (y : S → ℝ) :
    |Real.log (∑ s : S, w s * Real.exp (y s))| ≤ ∑ s : S, |y s| := by
  set C : ℝ := ∑ s : S, |y s|
  have hlow_pt (s : S) : Real.exp (-C) ≤ Real.exp (y s) := by
    refine Real.exp_le_exp.mpr ?_
    have hys : -C ≤ y s := by
      have h1 := neg_abs_le (y s)
      have h2 := Finset.single_le_sum (fun τ _ ↦ abs_nonneg (y τ)) (Finset.mem_univ s)
      linarith
    exact hys
  have hup_pt (s : S) : Real.exp (y s) ≤ Real.exp C :=
    Real.exp_le_exp.mpr ((le_abs_self (y s)).trans
      (Finset.single_le_sum (fun τ _ ↦ abs_nonneg (y τ)) (Finset.mem_univ s)))
  have hlow : Real.exp (-C) ≤ ∑ s : S, w s * Real.exp (y s) := by
    calc Real.exp (-C) = ∑ s : S, w s * Real.exp (-C) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ s : S, w s * Real.exp (y s) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hlow_pt s) (hw_nn s)
  have hup : ∑ s : S, w s * Real.exp (y s) ≤ Real.exp C := by
    calc ∑ s : S, w s * Real.exp (y s)
        ≤ ∑ s : S, w s * Real.exp C :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hup_pt s) (hw_nn s)
      _ = Real.exp C := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsum_pos : 0 < ∑ s : S, w s * Real.exp (y s) := lt_of_lt_of_le (Real.exp_pos _) hlow
  have h1 := Real.log_le_log (Real.exp_pos _) hlow
  have h2 := Real.log_le_log hsum_pos hup
  rw [Real.log_exp] at h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

private lemma integrable_log_pertExtPartition_g (N m : ℕ) (β_eff h s : ℝ)
    (u : Fin N → ℝ) (z : PertSpinIdx N N → ℝ) :
    Integrable (fun g : Fin (N + m) × Fin (N + m) → ℝ ↦
      Real.log (pertExtPartition N m β_eff h s u g z)) (skCouplingMeasure (N + m)) := by
  let b (τ : Fin (N + m) → Bool) : ℝ :=
    h * ∑ i : Fin (N + m), isingSpin (τ i) + pertHamiltonian s u z (pertExtSpinRestr τ)
  let A (τ : Fin (N + m) → Bool) (p : Fin (N + m) × Fin (N + m)) : ℝ :=
    β_eff * (Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ * isingSpin (τ p.1) * isingSpin (τ p.2)
  have heq (g : Fin (N + m) × Fin (N + m) → ℝ) :
      Real.log (pertExtPartition N m β_eff h s u g z) =
        Real.log (∑ τ : Fin (N + m) → Bool, Real.exp (b τ + ∑ p, A τ p * g p)) := by
    congr 1
    rw [pertExtPartition_def]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    have hS : β_eff * skHamiltonian g τ = ∑ p : Fin (N + m) × Fin (N + m), A τ p * g p := by
      rw [skHamiltonian_def, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [A]; ring
    rw [hS]
    dsimp only [b]
    ring
  simp_rw [heq, skCouplingMeasure_def]
  exact integrable_log_sum_exp_of_hasGaussianLaw b (hasGaussianLaw_linComb_pi A)

lemma integrable_log_pertExtPartition_gz (N m : ℕ) (β_eff h s : ℝ) (u : Fin N → ℝ) :
    Integrable (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
      Real.log (pertExtPartition N m β_eff h s u q.1 q.2)) (pertExtGZMeasure N m) := by
  have hcont :
      Continuous (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
        Real.log (pertExtPartition N m β_eff h s u q.1 q.2)) := by
    refine Continuous.log ?_ fun q ↦ (pertExtPartition_pos N m β_eff h s u q.1 q.2).ne'
    simp_rw [pertExtPartition_def, skHamiltonian_def]
    refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
    have h1 :
        Continuous (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
          β_eff * ((Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
            ∑ p : Fin (N + m) × Fin (N + m),
              q.1 p * isingSpin (σ p.1) * isingSpin (σ p.2))) :=
      continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        (((continuous_apply p).comp continuous_fst).mul continuous_const).mul continuous_const))
    have h2 :
        Continuous (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
          pertHamiltonian s u q.2 (pertExtSpinRestr σ)) := by
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr σ)).comp
          continuous_snd))
    exact (h1.add continuous_const).add h2
  let C (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
    |β_eff| * ((Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
        ∑ p : Fin (N + m) × Fin (N + m), |q.1 p|) +
      |h| * ((N + m : ℕ) : ℝ) +
      |s| * ∑ p : Fin N, pertWeight p.val * |u p| *
        ((Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
          ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|)
  have hg_int (p : Fin (N + m) × Fin (N + m)) :
      Integrable (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
        |q.1 p|) (pertExtGZMeasure N m) := by
    have hmp := measurePreserving_eval (fun _ : Fin (N + m) × Fin (N + m) ↦ gaussianReal 0 1) p
    have h1 : Integrable (fun g : Fin (N + m) × Fin (N + m) → ℝ ↦ |g p|)
        (skCouplingMeasure (N + m)) :=
      (hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).abs
    exact h1.comp_fst (pertCouplingMeasure N N)
  have hz_int (idx : PertSpinIdx N N) :
      Integrable (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
        |q.2 idx|) (pertExtGZMeasure N m) := by
    have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) idx
    have h1 : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|) (pertCouplingMeasure N N) :=
      (hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).abs
    exact h1.comp_snd (skCouplingMeasure (N + m))
  have hdom : Integrable (fun q ↦ ((N + m : ℕ) : ℝ) * Real.log 2 + C q)
      (pertExtGZMeasure N m) := by
    refine (integrable_const _).add (((((integrable_finsetSum Finset.univ fun p _ ↦
      hg_int p).const_mul _).const_mul _).add (integrable_const _)).add ?_)
    exact (integrable_finsetSum Finset.univ fun p _ ↦
      ((integrable_finsetSum Finset.univ fun α _ ↦
        hz_int ⟨p, α⟩).const_mul _).const_mul _).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have hterm (σ : Fin (N + m) → Bool) :
      |β_eff * skHamiltonian q.1 σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
        pertHamiltonian s u q.2 (pertExtSpinRestr σ)| ≤ C q := by
    have hH : |skHamiltonian q.1 σ| ≤
        (Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
          ∑ p : Fin (N + m) × Fin (N + m), |q.1 p| := by
      rw [skHamiltonian_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
        simp [abs_mul, abs_isingSpin])
    have hmag : |∑ i : Fin (N + m), isingSpin (σ i)| ≤ ((N + m : ℕ) : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])
    have hpert : |pertHamiltonian s u q.2 (pertExtSpinRestr σ)| ≤
        |s| * ∑ p : Fin N, pertWeight p.val * |u p| *
          ((Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
            ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|) := by
      rw [pertHamiltonian_def, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pertWeight_nonneg p.val)]
      have hp_abs : |pertTermField p q.2 (pertExtSpinRestr σ)| ≤
          (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
            ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩| := by
        rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        simp [abs_isingSpin]
      exact mul_le_mul_of_nonneg_left hp_abs (mul_nonneg (pertWeight_nonneg p.val) (abs_nonneg _))
    calc |β_eff * skHamiltonian q.1 σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
            pertHamiltonian s u q.2 (pertExtSpinRestr σ)|
        ≤ |β_eff * skHamiltonian q.1 σ| + |h * ∑ i : Fin (N + m), isingSpin (σ i)| +
            |pertHamiltonian s u q.2 (pertExtSpinRestr σ)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C q := by
          rw [abs_mul, abs_mul]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hH (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hmag (abs_nonneg _))) hpert
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo : Real.exp (-C q) ≤ pertExtPartition N m β_eff h s u q.1 q.2 := by
      rw [pertExtPartition_def]
      exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm (fun _ ↦ true)))).trans
        (Finset.single_le_sum (f := fun σ : Fin (N + m) → Bool ↦ Real.exp
            (β_eff * skHamiltonian q.1 σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
              pertHamiltonian s u q.2 (pertExtSpinRestr σ)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (fun _ ↦ true)))
    have h1 := Real.log_le_log (Real.exp_pos (-C q)) hlo
    rw [Real.log_exp] at h1
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (N + m))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · have hup :
        pertExtPartition N m β_eff h s u q.1 q.2 ≤ (2 : ℝ) ^ (N + m) * Real.exp (C q) := by
      rw [pertExtPartition_def]
      exact (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))).trans_eq (by simp)
    exact (Real.log_le_log (pertExtPartition_pos N m β_eff h s u q.1 q.2) hup).trans_eq
      (by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp])

private lemma integral_log_pertExtPartition_succ_eq {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (β h : ℝ) (u : Fin N → ℝ) (z : PertSpinIdx N N → ℝ) :
    (∫ g, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u g z)
        ∂skCouplingMeasure (N + (m + 1))) =
      (∫ g', Real.log (pertExtPartition N m (skBaseEffTemp (N + m) β) h (pertScale N) u g' z)
          ∂skCouplingMeasure (N + m)) +
        ∫ g', ∫ rc, Real.log (∑ τ : Fin (N + m) → Bool,
          pertExtWeight (skBaseEffTemp (N + m) β) h (pertScale N) u g' z τ *
            (2 * Real.cosh (pertCavityZ (N + m) β rc τ + h)))
          ∂pertCavityZMeasure (N + m) ∂skCouplingMeasure (N + m) := by
  let K : ℕ := N + m
  let β_eff : ℝ := skBaseEffTemp K β
  let S := (Fin K → Bool) × Bool
  let b0 (p : S) : ℝ :=
    h * ∑ i : Fin K, isingSpin (p.1 i) + h * isingSpin p.2 +
      pertHamiltonian (pertScale N) u z (pertExtSpinRestr p.1)
  let X1 (g : Fin (K + 1) × Fin (K + 1) → ℝ) (p : S) : ℝ :=
    β * skHamiltonian g (Fin.snoc p.1 p.2)
  let P2 := (pertCavityZMeasure K).prod (pertCavityZMeasure 1)
  let PZ := (skCouplingMeasure K).prod P2
  let Z_spin (rc : Fin K → ℝ) (p : S) : ℝ := isingSpin p.2 * pertCavityZ K β rc p.1
  let d_field (d : Fin 1 → ℝ) (_p : S) : ℝ :=
    β * (Real.sqrt (2 * ((K : ℝ) + 1)))⁻¹ * d 0
  let Y1 (ω : (Fin K × Fin K → ℝ) × (Fin K → ℝ) × (Fin 1 → ℝ)) (p : S) : ℝ :=
    β_eff * skHamiltonian ω.1 p.1 + (Z_spin ω.2.1 p + d_field ω.2.2 p)
  have hX1_gauss : HasGaussianLaw X1 (skCouplingMeasure (K + 1)) := by
    let A (p : S) (q : Fin (K + 1) × Fin (K + 1)) : ℝ :=
      β * (Real.sqrt (2 * ((K + 1 : ℕ) : ℝ)))⁻¹ *
        isingSpin (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2 q.1) *
        isingSpin (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2 q.2)
    have heq : X1 = fun g p ↦ ∑ q, A p q * g q := by
      ext g p
      simp only [X1, A, skHamiltonian_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [heq, skCouplingMeasure_def]
    exact hasGaussianLaw_linComb_pi A
  have hX1_mean (p : S) : ∫ g, X1 g p ∂skCouplingMeasure (K + 1) = 0 :=
    integral_skHamiltonian_scaled (K + 1) β (Fin.snoc p.1 p.2)
  have hZ_spin_gauss : HasGaussianLaw Z_spin (pertCavityZMeasure K) := by
    let A (p : S) (i : Fin K) : ℝ :=
      isingSpin p.2 * (β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * isingSpin (p.1 i))
    have heq : Z_spin = fun rc p ↦ ∑ i, A p i * rc i := by
      ext rc p
      have hcz : pertCavityZ K β rc p.1 =
          β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * ∑ i : Fin K, rc i * isingSpin (p.1 i) := rfl
      simp only [Z_spin, hcz, A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, pertCavityZMeasure_def]
    exact hasGaussianLaw_linComb_pi A
  have hZ_spin_mean (p : S) : ∫ rc, Z_spin rc p ∂pertCavityZMeasure K = 0 := by
    simp only [Z_spin, integral_const_mul, integral_pertCavityZ, mul_zero]
  have hd_gauss : HasGaussianLaw d_field (pertCavityZMeasure 1) := by
    let A (_p : S) (_i : Fin 1) : ℝ := β * (Real.sqrt (2 * ((K : ℝ) + 1)))⁻¹
    have heq : d_field = fun d p ↦ ∑ i : Fin 1, A p i * d i := by
      ext d p; simp [d_field, A, mul_comm]
    rw [heq, pertCavityZMeasure_def]
    exact hasGaussianLaw_linComb_pi A
  have hd_mean (p : S) : ∫ d, d_field d p ∂pertCavityZMeasure 1 = 0 := by
    let A (_p : S) (_i : Fin 1) : ℝ := β * (Real.sqrt (2 * ((K : ℝ) + 1)))⁻¹
    have heq : (fun d ↦ d_field d p) = fun d ↦ ∑ i : Fin 1, A p i * d i := by
      ext d; simp [d_field, A, mul_comm]
    rw [heq, pertCavityZMeasure_def]
    exact integral_linComb_pi A p
  have hG_gauss : HasGaussianLaw (fun (g' : Fin K × Fin K → ℝ) (p : S) ↦
      β_eff * skHamiltonian g' p.1) (skCouplingMeasure K) := by
    let A (p : S) (q : Fin K × Fin K) : ℝ :=
      β_eff * (Real.sqrt (2 * (K : ℝ)))⁻¹ * isingSpin (p.1 q.1) * isingSpin (p.1 q.2)
    have heq : (fun (g' : Fin K × Fin K → ℝ) (p : S) ↦ β_eff * skHamiltonian g' p.1) =
        fun g' p ↦ ∑ q, A p q * g' q := by
      ext g' p
      simp only [skHamiltonian_def, A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [heq, skCouplingMeasure_def]
    exact hasGaussianLaw_linComb_pi A
  have hG_mean (p : S) : ∫ g', β_eff * skHamiltonian g' p.1 ∂skCouplingMeasure K = 0 :=
    integral_skHamiltonian_scaled K β_eff p.1
  have hY2_gauss := hasGaussianLaw_prod_add hZ_spin_gauss hd_gauss
  have hY2_mean (p : S) :
      ∫ q : (Fin K → ℝ) × (Fin 1 → ℝ), (Z_spin q.1 p + d_field q.2 p) ∂P2 = 0 :=
    integral_prod_add_eq_zero hZ_spin_gauss hZ_spin_mean hd_gauss hd_mean p
  have hY1_gauss : HasGaussianLaw Y1 PZ := hasGaussianLaw_prod_add hG_gauss hY2_gauss
  have hY1_mean (p : S) : ∫ ω, Y1 ω p ∂PZ = 0 :=
    integral_prod_add_eq_zero hG_gauss hG_mean hY2_gauss hY2_mean p
  have hcov_eq (p₁ p₂ : S) :
      cov[fun g ↦ X1 g p₁, fun g ↦ X1 g p₂; skCouplingMeasure (K + 1)] =
        cov[fun ω ↦ Y1 ω p₁, fun ω ↦ Y1 ω p₂; PZ] := by
    have hK : 1 ≤ K := le_trans hN (Nat.le_add_right N m)
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hcov_X :
        cov[fun g ↦ X1 g p₁, fun g ↦ X1 g p₂; skCouplingMeasure (K + 1)] =
          β ^ 2 / (2 * ((K : ℝ) + 1)) *
            (∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i) +
              isingSpin p₁.2 * isingSpin p₂.2) ^ 2 := by
      simp_rw [X1, covariance_const_mul_left, covariance_const_mul_right,
        covariance_skHamiltonian (Nat.succ_ne_zero K)]
      rw [siteOverlap_def, Finset.card_univ, Fintype.card_fin]
      simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      push_cast
      field_simp [hK1pos.ne']
    have hcov_G :
        cov[fun g' ↦ β_eff * skHamiltonian g' p₁.1,
            fun g' ↦ β_eff * skHamiltonian g' p₂.1; skCouplingMeasure K] =
          β ^ 2 / (2 * ((K : ℝ) + 1)) *
            (∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)) ^ 2 := by
      simp_rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_skHamiltonian (N := K) (Nat.ne_of_gt hK)]
      rw [siteOverlap_def, Finset.card_univ, Fintype.card_fin]
      have hbe : skBaseEffTemp K β = β * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1)) := rfl
      have hsq :
          Real.sqrt ((K : ℝ) / ((K : ℝ) + 1)) * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1)) =
            (K : ℝ) / ((K : ℝ) + 1) :=
        Real.mul_self_sqrt (div_nonneg hKpos.le hK1pos.le)
      dsimp only [β_eff]
      rw [hbe]
      simp only [Function.comp_apply]
      calc (β * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1))) *
            ((β * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1))) *
              ((K : ℝ) / 2 *
                ((K : ℝ)⁻¹ * ∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)) ^ 2))
          = β ^ 2 *
              (Real.sqrt ((K : ℝ) / ((K : ℝ) + 1)) * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1))) *
              ((K : ℝ) / 2) *
              ((K : ℝ) * (K : ℝ))⁻¹ *
                (∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)) ^ 2 := by
            ring
        _ = β ^ 2 * ((K : ℝ) / ((K : ℝ) + 1)) * ((K : ℝ) / 2) *
              (((K : ℝ) * (K : ℝ))⁻¹ *
                (∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)) ^ 2) := by
            rw [hsq]; ring
        _ = β ^ 2 / (2 * ((K : ℝ) + 1)) *
              (∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)) ^ 2 := by
            field_simp [hKpos.ne', hK1pos.ne']
    have hcov_Z :
        cov[fun rc ↦ Z_spin rc p₁, fun rc ↦ Z_spin rc p₂; pertCavityZMeasure K] =
          isingSpin p₁.2 * isingSpin p₂.2 * (β ^ 2 / ((K : ℝ) + 1)) *
            ∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i) := by
      simp_rw [Z_spin, covariance_const_mul_left, covariance_const_mul_right, cov_pertCavityZ]
      ring
    have hcov_d :
        cov[fun d ↦ d_field d p₁, fun d ↦ d_field d p₂; pertCavityZMeasure 1] =
          β ^ 2 / (2 * ((K : ℝ) + 1)) := by
      let A (_p : S) (_i : Fin 1) : ℝ := β * (Real.sqrt (2 * ((K : ℝ) + 1)))⁻¹
      have heq (p : S) : (fun d ↦ d_field d p) = fun d ↦ ∑ i : Fin 1, A p i * d i := by
        ext d; simp [d_field, A, mul_comm]
      rw [heq p₁, pertCavityZMeasure_def, cov_linComb_pi A p₁ p₁]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, A]
      calc β * (Real.sqrt (2 * ((K : ℝ) + 1)))⁻¹ *
            (β * (Real.sqrt (2 * ((K : ℝ) + 1)))⁻¹)
          = β ^ 2 * ((Real.sqrt (2 * ((K : ℝ) + 1)))⁻¹ *
              (Real.sqrt (2 * ((K : ℝ) + 1)))⁻¹) := by ring
        _ = β ^ 2 / (2 * ((K : ℝ) + 1)) := by
            rw [← mul_inv, Real.mul_self_sqrt (by positivity), div_eq_mul_inv]
    rw [cov_prod_add hG_gauss hY2_gauss, cov_prod_add hZ_spin_gauss hd_gauss,
      hcov_X, hcov_G, hcov_Z, hcov_d]
    have he2 : (isingSpin p₁.2 * isingSpin p₂.2) ^ 2 = 1 := by
      cases p₁.2 <;> cases p₂.2 <;> simp
    set U : ℝ := ∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)
    have h1 : (U + isingSpin p₁.2 * isingSpin p₂.2) ^ 2 =
        U ^ 2 + 2 * U * (isingSpin p₁.2 * isingSpin p₂.2) + 1 := by
      linear_combination he2
    rw [h1]
    field_simp [hK1pos.ne']
    ring
  have hcomp := abs_integral_logSumExp_sub_le b0 hX1_gauss hX1_mean hY1_gauss hY1_mean
    (Δ := 0) fun p₁ p₂ ↦ by rw [hcov_eq p₁ p₂, sub_self, abs_zero]
  have hI_eq :
      (∫ g, Real.log (∑ p : S, Real.exp (b0 p + X1 g p)) ∂skCouplingMeasure (K + 1)) =
        ∫ ω, Real.log (∑ p : S, Real.exp (b0 p + Y1 ω p)) ∂PZ := by
    have h0 := abs_nonpos_iff.mp hcomp
    linarith [sub_eq_zero.mp h0]
  have hLHS :
      (∫ g, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u g z)
          ∂skCouplingMeasure (N + (m + 1))) =
        ∫ g, Real.log (∑ p : S, Real.exp (b0 p + X1 g p)) ∂skCouplingMeasure (K + 1) := by
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    congr 1
    rw [pertExtPartition_def]
    refine (Fintype.sum_equiv (snocEquiv K) (fun p : S ↦ Real.exp (b0 p + X1 g p)) _
      fun p ↦ ?_).symm
    congr 1
    simp only [snocEquiv_apply, b0, X1]
    have hsum_spin :
        ∑ i : Fin (N + (m + 1)), isingSpin (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2 i) =
          (∑ i : Fin K, isingSpin (p.1 i)) + isingSpin p.2 := by
      change (∑ i : Fin (K + 1), isingSpin (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2 i)) = _
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum_spin, pertExtSpinRestr_snoc]
    ring
  have hsplit_pt (ω : (Fin K × Fin K → ℝ) × (Fin K → ℝ) × (Fin 1 → ℝ)) :
      Real.log (∑ p : S, Real.exp (b0 p + Y1 ω p)) =
        d_field ω.2.2 (default, true) +
          Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z) +
          Real.log (∑ τ : Fin K → Bool,
            pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
              (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h))) := by
    have hsum :
        ∑ p : S, Real.exp (b0 p + Y1 ω p) =
          Real.exp (d_field ω.2.2 (default, true)) *
            pertExtPartition N m β_eff h (pertScale N) u ω.1 z *
            ∑ τ : Fin K → Bool,
              pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
                (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h)) := by
      rw [Fintype.sum_prod_type]
      have hinner (τ : Fin K → Bool) :
          ∑ b : Bool, Real.exp (b0 (τ, b) + Y1 ω (τ, b)) =
            Real.exp (d_field ω.2.2 (default, true)) *
              Real.exp (β_eff * skHamiltonian ω.1 τ + h * ∑ i : Fin K, isingSpin (τ i) +
                pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) *
              (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h)) := by
        have hexp (b : Bool) :
            Real.exp (b0 (τ, b) + Y1 ω (τ, b)) =
              Real.exp (d_field ω.2.2 (default, true)) *
                Real.exp (β_eff * skHamiltonian ω.1 τ + h * ∑ i : Fin K, isingSpin (τ i) +
                  pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) *
                Real.exp (isingSpin b * (pertCavityZ K β ω.2.1 τ + h)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          simp only [b0, Y1, Z_spin, d_field]
          ring
        simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
          one_mul, neg_one_mul, Real.cosh_eq]
        ring
      simp_rw [hinner, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hZ_ne := (pertExtPartition_pos N m β_eff h (pertScale N) u ω.1 z).ne'
      have hwe : pertExtWeight β_eff h (pertScale N) u ω.1 z τ =
          Real.exp (β_eff * skHamiltonian ω.1 τ + h * ∑ i : Fin K, isingSpin (τ i) +
              pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) /
            pertExtPartition N m β_eff h (pertScale N) u ω.1 z := rfl
      rw [hwe]
      field_simp [hZ_ne]
    have hZ_pos := pertExtPartition_pos N m β_eff h (pertScale N) u ω.1 z
    have hC_pos : 0 < ∑ τ : Fin K → Bool,
        pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
          (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h)) := by
      refine Finset.sum_pos (fun τ _ ↦ mul_pos ?_ ?_) Finset.univ_nonempty
      · exact div_pos (Real.exp_pos _) hZ_pos
      · linarith [Real.one_le_cosh (pertCavityZ K β ω.2.1 τ + h)]
    rw [hsum, Real.log_mul (mul_pos (Real.exp_pos _) hZ_pos).ne' hC_pos.ne',
      Real.log_mul (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
  have hint_d :
      Integrable (fun ω : (Fin K × Fin K → ℝ) × (Fin K → ℝ) × (Fin 1 → ℝ) ↦
        d_field ω.2.2 (default, true)) PZ :=
    ((hd_gauss.eval (default, true)).integrable.comp_snd (pertCavityZMeasure K)).comp_snd
      (skCouplingMeasure K)
  have hint_Z :
      Integrable (fun ω : (Fin K × Fin K → ℝ) × (Fin K → ℝ) × (Fin 1 → ℝ) ↦
        Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z)) PZ :=
    (integrable_log_pertExtPartition_g N m β_eff h (pertScale N) u z).comp_fst P2
  have hint_Y1 := integrable_log_sum_exp_of_hasGaussianLaw b0 hY1_gauss
  have hRHS_eq :
      (∫ ω, Real.log (∑ p : S, Real.exp (b0 p + Y1 ω p)) ∂PZ) =
        (∫ ω, d_field ω.2.2 (default, true) ∂PZ) +
          (∫ ω, Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z) ∂PZ) +
          ∫ ω, Real.log (∑ τ : Fin K → Bool,
            pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
              (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h))) ∂PZ := by
    have hint_C :
        Integrable (fun ω : (Fin K × Fin K → ℝ) × (Fin K → ℝ) × (Fin 1 → ℝ) ↦
          Real.log (∑ τ : Fin K → Bool,
            pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
              (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h)))) PZ := by
      have heq_sub :
          (fun ω : (Fin K × Fin K → ℝ) × (Fin K → ℝ) × (Fin 1 → ℝ) ↦
            Real.log (∑ τ : Fin K → Bool,
              pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
                (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h)))) =
            fun ω ↦ Real.log (∑ p : S, Real.exp (b0 p + Y1 ω p)) -
              (d_field ω.2.2 (default, true) +
                Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z)) := by
        ext ω; linarith [hsplit_pt ω]
      rw [heq_sub]
      exact hint_Y1.sub (hint_d.add hint_Z)
    rw [integral_congr_ae (.of_forall hsplit_pt),
      integral_add (f := fun ω ↦ d_field ω.2.2 (default, true) +
        Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z))
        (hint_d.add hint_Z) hint_C,
      integral_add hint_d hint_Z]
  have hd_int0 : (∫ ω, d_field ω.2.2 (default, true) ∂PZ) = 0 := by
    have h1 : (∫ ω : (Fin K × Fin K → ℝ) × (Fin K → ℝ) × (Fin 1 → ℝ),
        d_field ω.2.2 (default, true) ∂PZ) =
        ∫ q : (Fin K → ℝ) × (Fin 1 → ℝ), d_field q.2 (default, true) ∂P2 := by
      rw [integral_prod_symm _ hint_d]
      simp only [integral_const, probReal_univ, one_smul]
    have h2 : (∫ q : (Fin K → ℝ) × (Fin 1 → ℝ), d_field q.2 (default, true) ∂P2) =
        ∫ d : Fin 1 → ℝ, d_field d (default, true) ∂pertCavityZMeasure 1 := by
      rw [integral_prod_symm _ ((hd_gauss.eval (default, true)).integrable.comp_snd
        (pertCavityZMeasure K))]
      simp only [integral_const, probReal_univ, one_smul]
      rfl
    rw [h1, h2, hd_mean (default, true)]
  have hZ_int :
      (∫ ω, Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z) ∂PZ) =
        ∫ g', Real.log (pertExtPartition N m β_eff h (pertScale N) u g' z)
          ∂skCouplingMeasure K := by
    rw [integral_prod _ hint_Z]
    simp [integral_const, probReal_univ]
  have hC_int :
      (∫ ω, Real.log (∑ τ : Fin K → Bool,
          pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
            (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h))) ∂PZ) =
        ∫ g', ∫ rc, Real.log (∑ τ : Fin K → Bool,
          pertExtWeight β_eff h (pertScale N) u g' z τ *
            (2 * Real.cosh (pertCavityZ K β rc τ + h)))
          ∂pertCavityZMeasure K ∂skCouplingMeasure K := by
    have hint_C :
        Integrable (fun ω : (Fin K × Fin K → ℝ) × (Fin K → ℝ) × (Fin 1 → ℝ) ↦
          Real.log (∑ τ : Fin K → Bool,
            pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
              (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h)))) PZ := by
      have heq_sub :
          (fun ω : (Fin K × Fin K → ℝ) × (Fin K → ℝ) × (Fin 1 → ℝ) ↦
            Real.log (∑ τ : Fin K → Bool,
              pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
                (2 * Real.cosh (pertCavityZ K β ω.2.1 τ + h)))) =
            fun ω ↦ Real.log (∑ p : S, Real.exp (b0 p + Y1 ω p)) -
              (d_field ω.2.2 (default, true) +
                Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z)) := by
        ext ω; linarith [hsplit_pt ω]
      rw [heq_sub]
      exact hint_Y1.sub (hint_d.add hint_Z)
    rw [integral_prod _ hint_C]
    refine integral_congr_ae (.of_forall fun g' ↦ ?_)
    dsimp only
    have hint_inner :
        Integrable (fun rc : Fin K → ℝ ↦ Real.log (∑ τ : Fin K → Bool,
          pertExtWeight β_eff h (pertScale N) u g' z τ *
            (2 * Real.cosh (pertCavityZ K β rc τ + h)))) (pertCavityZMeasure K) := by
      let b' (p : S) : ℝ :=
        Real.log (pertExtWeight β_eff h (pertScale N) u g' z p.1) + h * isingSpin p.2
      have heq' (rc : Fin K → ℝ) :
          Real.log (∑ τ : Fin K → Bool, pertExtWeight β_eff h (pertScale N) u g' z τ *
              (2 * Real.cosh (pertCavityZ K β rc τ + h))) =
            Real.log (∑ p : S, Real.exp (b' p + Z_spin rc p)) := by
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hw_pos : 0 < pertExtWeight β_eff h (pertScale N) u g' z τ :=
          div_pos (Real.exp_pos _) (pertExtPartition_pos N m β_eff h (pertScale N) u g' z)
        have hexp (b : Bool) :
            Real.exp (b' (τ, b) + Z_spin rc (τ, b)) =
              pertExtWeight β_eff h (pertScale N) u g' z τ *
                Real.exp (isingSpin b * (pertCavityZ K β rc τ + h)) := by
          rw [← Real.exp_log hw_pos, ← Real.exp_add]
          congr 1
          simp only [b', Z_spin]
          ring
        simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
          one_mul, neg_one_mul, Real.cosh_eq]
        ring
      simp_rw [heq']
      exact integrable_log_sum_exp_of_hasGaussianLaw b' hZ_spin_gauss
    rw [integral_prod _ (hint_inner.comp_fst (pertCavityZMeasure 1))]
    simp only [integral_const, probReal_univ, one_smul]
  rw [hLHS, hI_eq, hRHS_eq, hd_int0, zero_add, hZ_int, hC_int]

private lemma integral_log_pertExtPartition_eq {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (β h : ℝ) (u : Fin N → ℝ) (z : PertSpinIdx N N → ℝ) :
    (∫ g, Real.log (pertExtPartition N m β h (pertScale N) u g z)
        ∂skCouplingMeasure (N + m)) =
      (∫ g', Real.log (pertExtPartition N m (skBaseEffTemp (N + m) β) h (pertScale N) u g' z)
          ∂skCouplingMeasure (N + m)) +
        ∫ g', ∫ y, Real.log (∑ τ : Fin (N + m) → Bool,
          pertExtWeight (skBaseEffTemp (N + m) β) h (pertScale N) u g' z τ *
            Real.exp (pertCavityY (N + m) β y τ))
          ∂skCouplingMeasure (N + m) ∂skCouplingMeasure (N + m) := by
  let K : ℕ := N + m
  let β_eff : ℝ := skBaseEffTemp K β
  let S := Fin K → Bool
  let b0 (τ : S) : ℝ :=
    h * ∑ i : Fin K, isingSpin (τ i) + pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)
  let X2 (g : Fin K × Fin K → ℝ) (τ : S) : ℝ := β * skHamiltonian g τ
  let PY := (skCouplingMeasure K).prod (skCouplingMeasure K)
  let Y2 (ω : (Fin K × Fin K → ℝ) × (Fin K × Fin K → ℝ)) (τ : S) : ℝ :=
    β_eff * skHamiltonian ω.1 τ + pertCavityY K β ω.2 τ
  have hX2_gauss : HasGaussianLaw X2 (skCouplingMeasure K) :=
    hasGaussianLaw_skHamiltonian_scaled K β
  have hX2_mean (τ : S) : ∫ g, X2 g τ ∂skCouplingMeasure K = 0 :=
    integral_skHamiltonian_scaled K β τ
  have hG_gauss : HasGaussianLaw (fun (g' : Fin K × Fin K → ℝ) (τ : S) ↦
      β_eff * skHamiltonian g' τ) (skCouplingMeasure K) :=
    hasGaussianLaw_skHamiltonian_scaled K β_eff
  have hG_mean (τ : S) : ∫ g', β_eff * skHamiltonian g' τ ∂skCouplingMeasure K = 0 :=
    integral_skHamiltonian_scaled K β_eff τ
  have hCY_gauss : HasGaussianLaw (pertCavityY K β) (skCouplingMeasure K) :=
    hasGaussianLaw_skHamiltonian_scaled K (β * (Real.sqrt ((K : ℝ) + 1))⁻¹)
  have hCY_mean (τ : S) : ∫ y, pertCavityY K β y τ ∂skCouplingMeasure K = 0 :=
    integral_skHamiltonian_scaled K _ τ
  have hY2_gauss : HasGaussianLaw Y2 PY := hasGaussianLaw_prod_add hG_gauss hCY_gauss
  have hY2_mean (τ : S) : ∫ ω, Y2 ω τ ∂PY = 0 :=
    integral_prod_add_eq_zero hG_gauss hG_mean hCY_gauss hCY_mean τ
  have hcov_eq (τ₁ τ₂ : S) :
      cov[fun g ↦ X2 g τ₁, fun g ↦ X2 g τ₂; skCouplingMeasure K] =
        cov[fun ω ↦ Y2 ω τ₁, fun ω ↦ Y2 ω τ₂; PY] := by
    have hK : 1 ≤ K := le_trans hN (Nat.le_add_right N m)
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hcov_X :
        cov[fun g ↦ X2 g τ₁, fun g ↦ X2 g τ₂; skCouplingMeasure K] =
          β ^ 2 * (K : ℝ) / 2 *
            (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2 := by
      simp_rw [X2, covariance_const_mul_left, covariance_const_mul_right,
        covariance_skHamiltonian (Nat.ne_of_gt hK)]
      ring
    have hcov_G :
        cov[fun g' ↦ β_eff * skHamiltonian g' τ₁,
            fun g' ↦ β_eff * skHamiltonian g' τ₂; skCouplingMeasure K] =
          β ^ 2 * (K : ℝ) ^ 2 / (2 * ((K : ℝ) + 1)) *
            (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2 := by
      simp_rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_skHamiltonian (N := K) (Nat.ne_of_gt hK)]
      have hbe : skBaseEffTemp K β = β * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1)) := rfl
      have hsq :
          Real.sqrt ((K : ℝ) / ((K : ℝ) + 1)) * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1)) =
            (K : ℝ) / ((K : ℝ) + 1) :=
        Real.mul_self_sqrt (div_nonneg hKpos.le hK1pos.le)
      dsimp only [β_eff]
      rw [hbe]
      calc (β * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1))) *
            ((β * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1))) *
              ((K : ℝ) / 2 *
                (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2))
          = β ^ 2 *
              (Real.sqrt ((K : ℝ) / ((K : ℝ) + 1)) * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1))) *
              ((K : ℝ) / 2) *
              (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2 := by ring
        _ = β ^ 2 * ((K : ℝ) / ((K : ℝ) + 1)) * ((K : ℝ) / 2) *
              (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2 := by
            rw [hsq]
        _ = β ^ 2 * (K : ℝ) ^ 2 / (2 * ((K : ℝ) + 1)) *
              (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2 := by
            field_simp [hK1pos.ne']
    rw [cov_prod_add hG_gauss hCY_gauss, hcov_X, hcov_G, cov_pertCavityY hK β τ₁ τ₂]
    field_simp [hK1pos.ne']
  have hcomp := abs_integral_logSumExp_sub_le b0 hX2_gauss hX2_mean hY2_gauss hY2_mean
    (Δ := 0) fun τ₁ τ₂ ↦ by rw [hcov_eq τ₁ τ₂, sub_self, abs_zero]
  have hI_eq :
      (∫ g, Real.log (∑ τ : S, Real.exp (b0 τ + X2 g τ)) ∂skCouplingMeasure K) =
        ∫ ω, Real.log (∑ τ : S, Real.exp (b0 τ + Y2 ω τ)) ∂PY := by
    have h0 := abs_nonpos_iff.mp hcomp
    linarith [sub_eq_zero.mp h0]
  have hLHS :
      (∫ g, Real.log (pertExtPartition N m β h (pertScale N) u g z) ∂skCouplingMeasure K) =
        ∫ g, Real.log (∑ τ : S, Real.exp (b0 τ + X2 g τ)) ∂skCouplingMeasure K := by
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    congr 1
    rw [pertExtPartition_def]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1; simp only [b0, X2]; ring
  have hsplit_pt (ω : (Fin K × Fin K → ℝ) × (Fin K × Fin K → ℝ)) :
      Real.log (∑ τ : S, Real.exp (b0 τ + Y2 ω τ)) =
        Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z) +
          Real.log (∑ τ : S, pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
            Real.exp (pertCavityY K β ω.2 τ)) := by
    have hsum :
        ∑ τ : S, Real.exp (b0 τ + Y2 ω τ) =
          pertExtPartition N m β_eff h (pertScale N) u ω.1 z *
            ∑ τ : S, pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
              Real.exp (pertCavityY K β ω.2 τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hZ_ne := (pertExtPartition_pos N m β_eff h (pertScale N) u ω.1 z).ne'
      have hwe : pertExtWeight β_eff h (pertScale N) u ω.1 z τ =
          Real.exp (β_eff * skHamiltonian ω.1 τ + h * ∑ i : Fin K, isingSpin (τ i) +
              pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) /
            pertExtPartition N m β_eff h (pertScale N) u ω.1 z := rfl
      rw [hwe, ← mul_assoc, mul_div_cancel₀ _ hZ_ne, ← Real.exp_add]
      congr 1; simp only [b0, Y2]; ring
    have hZ_pos := pertExtPartition_pos N m β_eff h (pertScale N) u ω.1 z
    have hC_pos : 0 < ∑ τ : S, pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
        Real.exp (pertCavityY K β ω.2 τ) :=
      Finset.sum_pos (fun τ _ ↦ mul_pos (div_pos (Real.exp_pos _) hZ_pos) (Real.exp_pos _))
        Finset.univ_nonempty
    rw [hsum, Real.log_mul hZ_pos.ne' hC_pos.ne']
  have hint_Z : Integrable (fun ω : (Fin K × Fin K → ℝ) × (Fin K × Fin K → ℝ) ↦
      Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z)) PY :=
    (integrable_log_pertExtPartition_g N m β_eff h (pertScale N) u z).comp_fst
      (skCouplingMeasure K)
  have hint_Y2 := integrable_log_sum_exp_of_hasGaussianLaw b0 hY2_gauss
  have hint_C : Integrable (fun ω : (Fin K × Fin K → ℝ) × (Fin K × Fin K → ℝ) ↦
      Real.log (∑ τ : S, pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
        Real.exp (pertCavityY K β ω.2 τ))) PY := by
    have heq_sub :
        (fun ω : (Fin K × Fin K → ℝ) × (Fin K × Fin K → ℝ) ↦
          Real.log (∑ τ : S, pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
            Real.exp (pertCavityY K β ω.2 τ))) =
          fun ω ↦ Real.log (∑ τ : S, Real.exp (b0 τ + Y2 ω τ)) -
            Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z) := by
      ext ω; linarith [hsplit_pt ω]
    rw [heq_sub]
    exact hint_Y2.sub hint_Z
  have hRHS_eq :
      (∫ ω, Real.log (∑ τ : S, Real.exp (b0 τ + Y2 ω τ)) ∂PY) =
        (∫ ω, Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z) ∂PY) +
          ∫ ω, Real.log (∑ τ : S, pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
            Real.exp (pertCavityY K β ω.2 τ)) ∂PY := by
    rw [integral_congr_ae (.of_forall hsplit_pt), integral_add hint_Z hint_C]
  have hZ_int :
      (∫ ω, Real.log (pertExtPartition N m β_eff h (pertScale N) u ω.1 z) ∂PY) =
        ∫ g', Real.log (pertExtPartition N m β_eff h (pertScale N) u g' z)
          ∂skCouplingMeasure K := by
    rw [integral_prod _ hint_Z]
    simp [integral_const, probReal_univ]
  have hC_int :
      (∫ ω, Real.log (∑ τ : S, pertExtWeight β_eff h (pertScale N) u ω.1 z τ *
          Real.exp (pertCavityY K β ω.2 τ)) ∂PY) =
        ∫ g', ∫ y, Real.log (∑ τ : Fin K → Bool,
          pertExtWeight β_eff h (pertScale N) u g' z τ *
            Real.exp (pertCavityY K β y τ)) ∂skCouplingMeasure K ∂skCouplingMeasure K :=
    integral_prod _ hint_C
  rw [hLHS, hI_eq, hRHS_eq, hZ_int, hC_int]

end OneStepCavityComparison

section CavityOverlapBridge

private lemma cov_prod_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X Y : Ω₁ → ℝ} (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₁) :
    cov[fun ω : Ω₁ × Ω₂ ↦ X ω.1, fun ω : Ω₁ × Ω₂ ↦ Y ω.1; P₁.prod P₂] =
      cov[X, Y; P₁] := by
  have hX' : AEStronglyMeasurable X ((P₁.prod P₂).map Prod.fst) := by
    rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]; exact hX.aestronglyMeasurable
  have hY' : AEStronglyMeasurable Y ((P₁.prod P₂).map Prod.fst) := by
    rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]; exact hY.aestronglyMeasurable
  rw [← covariance_map_fun hX' hY' measurable_fst.aemeasurable,
    (measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]

private lemma cov_prod_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X Y : Ω₂ → ℝ} (hX : AEMeasurable X P₂) (hY : AEMeasurable Y P₂) :
    cov[fun ω : Ω₁ × Ω₂ ↦ X ω.2, fun ω : Ω₁ × Ω₂ ↦ Y ω.2; P₁.prod P₂] =
      cov[X, Y; P₂] := by
  have hX' : AEStronglyMeasurable X ((P₁.prod P₂).map Prod.snd) := by
    rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]; exact hX.aestronglyMeasurable
  have hY' : AEStronglyMeasurable Y ((P₁.prod P₂).map Prod.snd) := by
    rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]; exact hY.aestronglyMeasurable
  rw [← covariance_map_fun hX' hY' measurable_snd.aemeasurable,
    (measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]

/-- **One-step cavity polynomial upper bound** for `pertExtOverlapLawAt`: for `N ≥ 1` and
`m : ℕ`, the expectation of `cavityPolyMap (β^2) (β^2/2) h L Pz Py` under the `(N + m)`-spin
extended perturbed Gibbs overlap law at effective inverse temperature `skBaseEffTemp (N + m) β` is
bounded above by the `(g, z)`-annealed log-partition increment plus `4 * β^2 * (m + 1) / N` and
the polynomial/Gaussian-tail truncation error. -/
theorem integral_cavityPolyMap_pertExtOverlapLawAt_le
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (β h : ℝ) (u : Fin N → ℝ)
    {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ x ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval x - Real.log x| < εz)
    (hPy : ∀ x ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval x - Real.log x| < εy) :
    (∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q
        ∂(pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray)) ≤
      ((∫ q, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u q.1 q.2)
          ∂pertExtGZMeasure N (m + 1)) -
        ∫ q, Real.log (pertExtPartition N m β h (pertScale N) u q.1 q.2)
          ∂pertExtGZMeasure N m) +
        (4 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) +
          (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
            8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2)))) := by
  let K : ℕ := N + m
  let β_eff : ℝ := skBaseEffTemp K β
  let Q := (Fin K × Fin K → ℝ) × (PertSpinIdx N N → ℝ)
  let P : Measure Q := pertExtGZMeasure N m
  let P' : Measure ((Fin N → ℝ) × (Fin N × Fin N → ℝ)) :=
    (pertCavityZMeasure N).prod (skCouplingMeasure N)
  let e : (Fin K → Bool) → Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    fun τ ↦ pertSpinBallVec N (pertExtSpinRestr τ)
  let w : Q → (Fin K → Bool) → ℝ :=
    fun q τ ↦ pertExtWeight β_eff h (pertScale N) u q.1 q.2 τ
  let Z_lim : ((Fin N → ℝ) × (Fin N × Fin N → ℝ)) → (Fin K → Bool) → ℝ :=
    fun ω' τ ↦ pertLimZ N β ω'.1 (pertExtSpinRestr τ)
  let Y_lim : ((Fin N → ℝ) × (Fin N × Fin N → ℝ)) → (Fin K → Bool) → ℝ :=
    fun ω' τ ↦ pertLimY N β ω'.2 (pertExtSpinRestr τ)
  have hw_nn (q : Q) (τ : Fin K → Bool) : 0 ≤ w q τ :=
    pertExtWeight_nonneg β_eff h (pertScale N) u q.1 q.2 τ
  have hw_sum (q : Q) : ∑ τ : Fin K → Bool, w q τ = 1 :=
    sum_pertExtWeight β_eff h (pertScale N) u q.1 q.2
  have hw_meas (τ : Fin K → Bool) : Measurable (fun q : Q ↦ w q τ) :=
    (continuous_pertExtWeight_gz N m β_eff h (pertScale N) u τ).measurable
  have hG_eq (q : Q) :
      (pertExtGibbsMeasure N m β_eff h (pertScale N) u q.1 q.2 :
          Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) =
        ∑ τ : Fin K → Bool, ENNReal.ofReal (w q τ) • Measure.dirac (e τ) :=
    pertExtGibbsMeasure_toMeasure_eq N m β_eff h (pertScale N) u q.1 q.2
  have hpertLimZ_def :
      pertLimZ N β = fun rc' σ ↦
        β * (Real.sqrt (N : ℝ))⁻¹ * ∑ i : Fin N, rc' i * isingSpin (σ i) := rfl
  have hpertLimY_def :
      pertLimY N β = fun y' σ ↦ β * (Real.sqrt (N : ℝ))⁻¹ * skHamiltonian y' σ := rfl
  have hpertCavityZ_def :
      pertCavityZ K β = fun rc τ ↦
        β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * ∑ i : Fin K, rc i * isingSpin (τ i) := rfl
  have hpertCavityY_def :
      pertCavityY K β = fun y τ ↦
        β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * skHamiltonian y τ := rfl
  have hZ_lim_cont (τ : Fin K → Bool) :
      Continuous (fun ω' : (Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ Z_lim ω' τ) := by
    change Continuous fun ω' : (Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      pertLimZ N β ω'.1 (pertExtSpinRestr τ)
    rw [hpertLimZ_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).mul continuous_const)
  have hY_lim_cont (τ : Fin K → Bool) :
      Continuous (fun ω' : (Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ Y_lim ω' τ) := by
    change Continuous fun ω' : (Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      pertLimY N β ω'.2 (pertExtSpinRestr τ)
    rw [hpertLimY_def]
    refine continuous_const.mul ?_
    simp_rw [skHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      (((continuous_apply p).comp continuous_snd).mul continuous_const).mul continuous_const)
  let L_restr : ((Fin N → Bool) → ℝ) →L[ℝ] ((Fin K → Bool) → ℝ) :=
    { toFun f τ := f (pertExtSpinRestr τ)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_pi fun τ ↦ continuous_apply (pertExtSpinRestr τ) }
  have hZ_lim_gauss : HasGaussianLaw Z_lim P' :=
    hasGaussianLaw_prod_fst ((hasGaussianLaw_pertLimZ N β).map_fun L_restr)
  have hY_lim_gauss : HasGaussianLaw Y_lim P' :=
    hasGaussianLaw_prod_snd
      ((hasGaussianLaw_skHamiltonian_scaled N (β * (Real.sqrt (N : ℝ))⁻¹)).map_fun L_restr)
  have hEZ_lim (τ : Fin K → Bool) : ∫ ω', Z_lim ω' τ ∂P' = 0 := by
    rw [integral_prod_symm _ ((hZ_lim_gauss.eval τ).integrable)]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_pertLimZ N β (pertExtSpinRestr τ)
  have hEY_lim (τ : Fin K → Bool) : ∫ ω', Y_lim ω' τ ∂P' = 0 := by
    rw [integral_prod _ ((hY_lim_gauss.eval τ).integrable)]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_skHamiltonian_scaled N (β * (Real.sqrt (N : ℝ))⁻¹) (pertExtSpinRestr τ)
  have hpertLimY_ae (σ : Fin N → Bool) :
      AEMeasurable (fun y' : Fin N × Fin N → ℝ ↦ pertLimY N β y' σ)
        (skCouplingMeasure N) := by
    rw [hpertLimY_def]
    exact ((hasGaussianLaw_skHamiltonian_scaled N
      (β * (Real.sqrt (N : ℝ))⁻¹)).eval σ).aemeasurable
  have hcovZ_lim (τ₁ τ₂ : Fin K → Bool) :
      cov[fun ω' ↦ Z_lim ω' τ₁, fun ω' ↦ Z_lim ω' τ₂; P'] =
        β ^ 2 * ⟪(e τ₁ : EuclideanSpace ℝ (Fin N)),
          (e τ₂ : EuclideanSpace ℝ (Fin N))⟫_ℝ := by
    dsimp only [Z_lim, P']
    rw [cov_prod_fst ((hasGaussianLaw_pertLimZ N β).eval (pertExtSpinRestr τ₁)).aemeasurable
        ((hasGaussianLaw_pertLimZ N β).eval (pertExtSpinRestr τ₂)).aemeasurable,
      cov_pertLimZ hN β (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂),
      inner_pertSpinBallVec hN (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂)]
  have hcovY_lim (τ₁ τ₂ : Fin K → Bool) :
      cov[fun ω' ↦ Y_lim ω' τ₁, fun ω' ↦ Y_lim ω' τ₂; P'] =
        β ^ 2 / 2 *
          ⟪(e τ₁ : EuclideanSpace ℝ (Fin N)),
            (e τ₂ : EuclideanSpace ℝ (Fin N))⟫_ℝ ^ 2 := by
    dsimp only [Y_lim, P']
    rw [cov_prod_snd (hpertLimY_ae (pertExtSpinRestr τ₁))
        (hpertLimY_ae (pertExtSpinRestr τ₂)),
      cov_pertLimY hN β (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂),
      inner_pertSpinBallVec hN (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂)]
  have hbridge := abs_integral_cavityPolyMap_sub_cavity_le P
    (fun q : Q ↦ pertExtGibbsMeasure N m β_eff h (pertScale N) u q.1 q.2)
    (measurable_pertExtGibbsMeasureAt N m β_eff h (pertScale N) u)
    e w hw_nn hw_sum hw_meas hG_eq (sq_nonneg β) (by positivity) h hL hPz hPy
    (fun τ ↦ (hZ_lim_cont τ).measurable) hZ_lim_gauss hEZ_lim hcovZ_lim
    (fun τ ↦ (hY_lim_cont τ).measurable) hY_lim_gauss hEY_lim hcovY_lim
  have hlaw_eq :
      gibbsOverlapLaw P (fun q : Q ↦ pertExtGibbsMeasure N m β_eff h (pertScale N) u q.1 q.2)
          (measurable_pertExtGibbsMeasureAt N m β_eff h (pertScale N) u) =
        pertExtOverlapLawAt N m β_eff h u := rfl
  rw [hlaw_eq] at hbridge
  let AZ (q : Q) : ℝ := ∫ rc : Fin K → ℝ,
    Real.log (∑ τ : Fin K → Bool, w q τ * (2 * Real.cosh (pertCavityZ K β rc τ + h)))
      ∂pertCavityZMeasure K
  let AY (q : Q) : ℝ := ∫ y : Fin K × Fin K → ℝ,
    Real.log (∑ τ : Fin K → Bool, w q τ * Real.exp (pertCavityY K β y τ))
      ∂skCouplingMeasure K
  let BZ (q : Q) : ℝ := ∫ ω',
    Real.log (∑ τ : Fin K → Bool, w q τ * (2 * Real.cosh (Z_lim ω' τ + h))) ∂P'
  let BY (q : Q) : ℝ := ∫ ω',
    Real.log (∑ τ : Fin K → Bool, w q τ * Real.exp (Y_lim ω' τ)) ∂P'
  have hpertCavityZ_cont (τ : Fin K → Bool) :
      Continuous (fun rc : Fin K → ℝ ↦ pertCavityZ K β rc τ) := by
    rw [hpertCavityZ_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul continuous_const)
  have hpertCavityY_cont (τ : Fin K → Bool) :
      Continuous (fun y : Fin K × Fin K → ℝ ↦ pertCavityY K β y τ) := by
    rw [hpertCavityY_def]
    refine continuous_const.mul ?_
    simp_rw [skHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      ((continuous_apply p).mul continuous_const).mul continuous_const)
  have hfAZ_int : Integrable (fun p : Q × (Fin K → ℝ) ↦
      Real.log (∑ τ : Fin K → Bool, w p.1 τ * (2 * Real.cosh (pertCavityZ K β p.2 τ + h))))
      (P.prod (pertCavityZMeasure K)) := by
    have hcont : Continuous (fun p : Q × (Fin K → ℝ) ↦
        Real.log (∑ τ : Fin K → Bool,
          w p.1 τ * (2 * Real.cosh (pertCavityZ K β p.2 τ + h)))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_pertExtWeight_gz N m β_eff h (pertScale N) u τ).comp continuous_fst).mul
          (continuous_const.mul (Real.continuous_cosh.comp
            (((hpertCavityZ_cont τ).comp continuous_snd).add continuous_const))))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos
          (div_pos (Real.exp_pos _) (pertExtPartition_pos N m β_eff h (pertScale N) u p.1.1 p.1.2))
          (by linarith [Real.one_le_cosh (pertCavityZ K β p.2 τ + h)]))
          Finset.univ_nonempty).ne'
    have hdom : Integrable (fun p : Q × (Fin K → ℝ) ↦
        Real.log 2 + |h| + ∑ τ : Fin K → Bool, |pertCavityZ K β p.2 τ|)
        (P.prod (pertCavityZMeasure K)) :=
      (integrable_const _).add (integrable_finsetSum Finset.univ fun τ _ ↦
        (((hasGaussianLaw_pertCavityZ K β).eval τ).integrable.norm.comp_snd P))
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_two_cosh_le (hw_nn p.1) (hw_sum p.1) h (pertCavityZ K β p.2)
  have hfAY_int : Integrable (fun p : Q × (Fin K × Fin K → ℝ) ↦
      Real.log (∑ τ : Fin K → Bool, w p.1 τ * Real.exp (pertCavityY K β p.2 τ)))
      (P.prod (skCouplingMeasure K)) := by
    have hcont : Continuous (fun p : Q × (Fin K × Fin K → ℝ) ↦
        Real.log (∑ τ : Fin K → Bool, w p.1 τ * Real.exp (pertCavityY K β p.2 τ))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_pertExtWeight_gz N m β_eff h (pertScale N) u τ).comp continuous_fst).mul
          (Real.continuous_exp.comp ((hpertCavityY_cont τ).comp continuous_snd)))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos
          (div_pos (Real.exp_pos _) (pertExtPartition_pos N m β_eff h (pertScale N) u p.1.1 p.1.2))
          (Real.exp_pos _)) Finset.univ_nonempty).ne'
    have hCY_gauss : HasGaussianLaw (pertCavityY K β) (skCouplingMeasure K) := by
      rw [hpertCavityY_def]
      exact hasGaussianLaw_skHamiltonian_scaled K (β * (Real.sqrt ((K : ℝ) + 1))⁻¹)
    have hdom : Integrable (fun p : Q × (Fin K × Fin K → ℝ) ↦
        ∑ τ : Fin K → Bool, |pertCavityY K β p.2 τ|) (P.prod (skCouplingMeasure K)) :=
      integrable_finsetSum Finset.univ fun τ _ ↦
        ((hCY_gauss.eval τ).integrable.norm.comp_snd P)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_exp_le (hw_nn p.1) (hw_sum p.1) (pertCavityY K β p.2)
  have hfBZ_int : Integrable (fun p : Q × ((Fin N → ℝ) × (Fin N × Fin N → ℝ)) ↦
      Real.log (∑ τ : Fin K → Bool, w p.1 τ * (2 * Real.cosh (Z_lim p.2 τ + h))))
      (P.prod P') := by
    have hcont : Continuous (fun p : Q × ((Fin N → ℝ) × (Fin N × Fin N → ℝ)) ↦
        Real.log (∑ τ : Fin K → Bool, w p.1 τ * (2 * Real.cosh (Z_lim p.2 τ + h)))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_pertExtWeight_gz N m β_eff h (pertScale N) u τ).comp continuous_fst).mul
          (continuous_const.mul (Real.continuous_cosh.comp
            (((hZ_lim_cont τ).comp continuous_snd).add continuous_const))))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos
          (div_pos (Real.exp_pos _) (pertExtPartition_pos N m β_eff h (pertScale N) u p.1.1 p.1.2))
          (by linarith [Real.one_le_cosh (Z_lim p.2 τ + h)])) Finset.univ_nonempty).ne'
    have hdom : Integrable (fun p : Q × ((Fin N → ℝ) × (Fin N × Fin N → ℝ)) ↦
        Real.log 2 + |h| + ∑ τ : Fin K → Bool, |Z_lim p.2 τ|) (P.prod P') :=
      (integrable_const _).add (integrable_finsetSum Finset.univ fun τ _ ↦
        ((hZ_lim_gauss.eval τ).integrable.norm.comp_snd P))
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_two_cosh_le (hw_nn p.1) (hw_sum p.1) h (Z_lim p.2)
  have hfBY_int : Integrable (fun p : Q × ((Fin N → ℝ) × (Fin N × Fin N → ℝ)) ↦
      Real.log (∑ τ : Fin K → Bool, w p.1 τ * Real.exp (Y_lim p.2 τ))) (P.prod P') := by
    have hcont : Continuous (fun p : Q × ((Fin N → ℝ) × (Fin N × Fin N → ℝ)) ↦
        Real.log (∑ τ : Fin K → Bool, w p.1 τ * Real.exp (Y_lim p.2 τ))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_pertExtWeight_gz N m β_eff h (pertScale N) u τ).comp continuous_fst).mul
          (Real.continuous_exp.comp ((hY_lim_cont τ).comp continuous_snd)))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos
          (div_pos (Real.exp_pos _) (pertExtPartition_pos N m β_eff h (pertScale N) u p.1.1 p.1.2))
          (Real.exp_pos _)) Finset.univ_nonempty).ne'
    have hdom : Integrable (fun p : Q × ((Fin N → ℝ) × (Fin N × Fin N → ℝ)) ↦
        ∑ τ : Fin K → Bool, |Y_lim p.2 τ|) (P.prod P') :=
      integrable_finsetSum Finset.univ fun τ _ ↦
        ((hY_lim_gauss.eval τ).integrable.norm.comp_snd P)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_exp_le (hw_nn p.1) (hw_sum p.1) (Y_lim p.2)
  have hAZ_int : Integrable AZ P := hfAZ_int.integral_prod_left
  have hAY_int : Integrable AY P := hfAY_int.integral_prod_left
  have hBZ_int : Integrable BZ P := hfBZ_int.integral_prod_left
  have hBY_int : Integrable BY P := hfBY_int.integral_prod_left
  have hAZ_sub_BZ (q : Q) : |AZ q - BZ q| ≤ 2 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
    let SZ := (Fin K → Bool) × Bool
    let bZ (p : SZ) : ℝ := Real.log (w q p.1) + h * isingSpin p.2
    let XZ (rc : Fin K → ℝ) (p : SZ) : ℝ := isingSpin p.2 * pertCavityZ K β rc p.1
    let YZ (ω' : (Fin N → ℝ) × (Fin N × Fin N → ℝ)) (p : SZ) : ℝ :=
      isingSpin p.2 * Z_lim ω' p.1
    let L_Z : ((Fin K → Bool) → ℝ) →L[ℝ] (SZ → ℝ) :=
      { toFun f p := isingSpin p.2 * f p.1
        map_add' f₁ f₂ := by ext p; simp [mul_add]
        map_smul' c f := by ext p; simp; ring
        cont := continuous_pi fun p ↦ continuous_const.mul (continuous_apply p.1) }
    let L_Z' : ((Fin K → Bool) → ℝ) →L[ℝ] (SZ → ℝ) := L_Z
    have hXZ_gauss : HasGaussianLaw XZ (pertCavityZMeasure K) :=
      (hasGaussianLaw_pertCavityZ K β).map_fun L_Z
    have hYZ_gauss : HasGaussianLaw YZ P' := hZ_lim_gauss.map_fun L_Z'
    have hEXZ (p : SZ) : ∫ rc, XZ rc p ∂pertCavityZMeasure K = 0 := by
      simp_rw [XZ, integral_const_mul, integral_pertCavityZ, mul_zero]
    have hEYZ (p : SZ) : ∫ ω', YZ ω' p ∂P' = 0 := by
      simp_rw [YZ, integral_const_mul, hEZ_lim, mul_zero]
    have hAZ_eq : AZ q = ∫ rc, Real.log (∑ p : SZ, Real.exp (bZ p + XZ rc p))
        ∂pertCavityZMeasure K := by
      refine integral_congr_ae (.of_forall fun rc ↦ ?_)
      dsimp only
      congr 1; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hw_pos : 0 < w q τ :=
        div_pos (Real.exp_pos _) (pertExtPartition_pos N m β_eff h (pertScale N) u q.1 q.2)
      have hexp (b : Bool) : Real.exp (bZ (τ, b) + XZ rc (τ, b)) =
          w q τ * Real.exp (isingSpin b * (pertCavityZ K β rc τ + h)) := by
        rw [← Real.exp_log hw_pos, ← Real.exp_add]
        congr 1; simp only [bZ, XZ]; ring
      simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
        one_mul, neg_one_mul, Real.cosh_eq]
      ring
    have hBZ_eq : BZ q = ∫ ω', Real.log (∑ p : SZ, Real.exp (bZ p + YZ ω' p)) ∂P' := by
      refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
      dsimp only
      congr 1; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hw_pos : 0 < w q τ :=
        div_pos (Real.exp_pos _) (pertExtPartition_pos N m β_eff h (pertScale N) u q.1 q.2)
      have hexp (b : Bool) : Real.exp (bZ (τ, b) + YZ ω' (τ, b)) =
          w q τ * Real.exp (isingSpin b * (Z_lim ω' τ + h)) := by
        rw [← Real.exp_log hw_pos, ← Real.exp_add]
        congr 1; simp only [bZ, YZ]; ring
      simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
        one_mul, neg_one_mul, Real.cosh_eq]
      ring
    rw [hAZ_eq, hBZ_eq]
    refine abs_integral_logSumExp_sub_le bZ hXZ_gauss hEXZ hYZ_gauss hEYZ fun p₁ p₂ ↦ ?_
    have hc1 : cov[fun rc ↦ XZ rc p₁, fun rc ↦ XZ rc p₂; pertCavityZMeasure K] =
        (isingSpin p₁.2 * isingSpin p₂.2) *
          cov[fun rc ↦ pertCavityZ K β rc p₁.1, fun rc ↦ pertCavityZ K β rc p₂.1;
            pertCavityZMeasure K] := by
      simp_rw [XZ, covariance_const_mul_left, covariance_const_mul_right]; ring
    have hc2 : cov[fun ω' ↦ YZ ω' p₁, fun ω' ↦ YZ ω' p₂; P'] =
        (isingSpin p₁.2 * isingSpin p₂.2) *
          cov[fun rc' ↦ pertLimZ N β rc' (pertExtSpinRestr p₁.1),
            fun rc' ↦ pertLimZ N β rc' (pertExtSpinRestr p₂.1); pertCavityZMeasure N] := by
      simp_rw [YZ, covariance_const_mul_left, covariance_const_mul_right]
      have hcov_fst : cov[fun ω' ↦ Z_lim ω' p₁.1, fun ω' ↦ Z_lim ω' p₂.1; P'] =
          cov[fun rc' ↦ pertLimZ N β rc' (pertExtSpinRestr p₁.1),
            fun rc' ↦ pertLimZ N β rc' (pertExtSpinRestr p₂.1); pertCavityZMeasure N] := by
        dsimp only [Z_lim, P']
        exact cov_prod_fst
          ((hasGaussianLaw_pertLimZ N β).eval (pertExtSpinRestr p₁.1)).aemeasurable
          ((hasGaussianLaw_pertLimZ N β).eval (pertExtSpinRestr p₂.1)).aemeasurable
      rw [hcov_fst]
      ring
    rw [hc1, hc2, ← mul_sub, abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, one_mul]
    exact abs_cov_pertCavityZ_sub_pertLimZ_le hN m β p₁.1 p₂.1
  have hAY_sub_BY (q : Q) : |AY q - BY q| ≤ 2 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
    let SY := Fin K → Bool
    let bY (τ : SY) : ℝ := Real.log (w q τ)
    let XY (y : Fin K × Fin K → ℝ) (τ : SY) : ℝ := pertCavityY K β y τ
    let YY (ω' : (Fin N → ℝ) × (Fin N × Fin N → ℝ)) (τ : SY) : ℝ := Y_lim ω' τ
    have hXY_gauss : HasGaussianLaw XY (skCouplingMeasure K) := by
      change HasGaussianLaw (pertCavityY K β) (skCouplingMeasure K)
      rw [hpertCavityY_def]
      exact hasGaussianLaw_skHamiltonian_scaled K (β * (Real.sqrt ((K : ℝ) + 1))⁻¹)
    have hEXY (τ : SY) : ∫ y, XY y τ ∂skCouplingMeasure K = 0 := by
      change ∫ y, pertCavityY K β y τ ∂skCouplingMeasure K = 0
      rw [hpertCavityY_def]
      exact integral_skHamiltonian_scaled K _ τ
    have hAY_eq : AY q = ∫ y, Real.log (∑ τ : SY, Real.exp (bY τ + XY y τ))
        ∂skCouplingMeasure K := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hw_pos : 0 < w q τ :=
        div_pos (Real.exp_pos _) (pertExtPartition_pos N m β_eff h (pertScale N) u q.1 q.2)
      rw [Real.exp_add, Real.exp_log hw_pos]
    have hBY_eq : BY q = ∫ ω', Real.log (∑ τ : SY, Real.exp (bY τ + YY ω' τ)) ∂P' := by
      refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hw_pos : 0 < w q τ :=
        div_pos (Real.exp_pos _) (pertExtPartition_pos N m β_eff h (pertScale N) u q.1 q.2)
      rw [Real.exp_add, Real.exp_log hw_pos]
    rw [hAY_eq, hBY_eq]
    refine abs_integral_logSumExp_sub_le
      bY hXY_gauss hEXY hY_lim_gauss hEY_lim fun τ₁ τ₂ ↦ ?_
    have hcov_snd : cov[fun ω' ↦ Y_lim ω' τ₁, fun ω' ↦ Y_lim ω' τ₂; P'] =
        cov[fun y' ↦ pertLimY N β y' (pertExtSpinRestr τ₁),
          fun y' ↦ pertLimY N β y' (pertExtSpinRestr τ₂); skCouplingMeasure N] := by
      dsimp only [Y_lim, P']
      exact cov_prod_snd (hpertLimY_ae (pertExtSpinRestr τ₁))
        (hpertLimY_ae (pertExtSpinRestr τ₂))
    change |cov[fun y ↦ pertCavityY K β y τ₁,
        fun y ↦ pertCavityY K β y τ₂; skCouplingMeasure K] -
        cov[fun ω' ↦ Y_lim ω' τ₁, fun ω' ↦ Y_lim ω' τ₂; P']| ≤ _
    rw [hcov_snd]
    exact abs_cov_pertCavityY_sub_pertLimY_le hN m β τ₁ τ₂
  have hcomp_A_B :
      |(∫ q, (AZ q - AY q) ∂P) - ∫ q, (BZ q - BY q) ∂P| ≤
        4 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
    rw [← integral_sub (f := fun q ↦ AZ q - AY q) (g := fun q ↦ BZ q - BY q)
      (hAZ_int.sub hAY_int) (hBZ_int.sub hBY_int), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt (q : Q) : ‖(AZ q - AY q) - (BZ q - BY q)‖ ≤
        4 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
      rw [Real.norm_eq_abs]
      calc |(AZ q - AY q) - (BZ q - BY q)|
          = |(AZ q - BZ q) - (AY q - BY q)| := by ring_nf
        _ ≤ |AZ q - BZ q| + |AY q - BY q| := abs_sub _ _
        _ ≤ 2 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) +
            2 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) :=
            add_le_add (hAZ_sub_BZ q) (hAY_sub_BY q)
        _ = 4 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by ring
    have hm := integral_mono (f := fun q ↦ ‖(AZ q - AY q) - (BZ q - BY q)‖)
      ((hAZ_int.sub hAY_int).sub (hBZ_int.sub hBY_int)).norm (integrable_const _) hpt
    simpa only [integral_const, probReal_univ, one_smul] using hm
  have hint_succ_gz := integrable_log_pertExtPartition_gz N (m + 1) β h (pertScale N) u
  have hint_curr_gz := integrable_log_pertExtPartition_gz N m β h (pertScale N) u
  have hdiff_gz_eq :
      (∫ q, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u q.1 q.2)
          ∂pertExtGZMeasure N (m + 1)) -
        (∫ q, Real.log (pertExtPartition N m β h (pertScale N) u q.1 q.2)
          ∂pertExtGZMeasure N m) =
        ∫ q, (AZ q - AY q) ∂P := by
    have h1 :
        (∫ q, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u q.1 q.2)
            ∂pertExtGZMeasure N (m + 1)) =
          ∫ z, (∫ g, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u g z)
            ∂skCouplingMeasure (N + (m + 1))) ∂pertCouplingMeasure N N := by
      change ∫ q, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u q.1 q.2)
        ∂((skCouplingMeasure (N + (m + 1))).prod (pertCouplingMeasure N N)) = _
      exact integral_prod_symm _ hint_succ_gz
    have h2 :
        (∫ q, Real.log (pertExtPartition N m β h (pertScale N) u q.1 q.2)
            ∂pertExtGZMeasure N m) =
          ∫ z, (∫ g, Real.log (pertExtPartition N m β h (pertScale N) u g z)
            ∂skCouplingMeasure (N + m)) ∂pertCouplingMeasure N N := by
      change ∫ q, Real.log (pertExtPartition N m β h (pertScale N) u q.1 q.2)
        ∂((skCouplingMeasure (N + m)).prod (pertCouplingMeasure N N)) = _
      exact integral_prod_symm _ hint_curr_gz
    have h1_int : Integrable (fun z : PertSpinIdx N N → ℝ ↦
        ∫ g, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u g z)
          ∂skCouplingMeasure (N + (m + 1))) (pertCouplingMeasure N N) :=
      hint_succ_gz.integral_prod_right
    have h2_int : Integrable (fun z : PertSpinIdx N N → ℝ ↦
        ∫ g, Real.log (pertExtPartition N m β h (pertScale N) u g z)
          ∂skCouplingMeasure (N + m)) (pertCouplingMeasure N N) :=
      hint_curr_gz.integral_prod_right
    have hA_z : (∫ q, (AZ q - AY q) ∂P) =
        ∫ z, (∫ g', (AZ (g', z) - AY (g', z)) ∂skCouplingMeasure K)
          ∂pertCouplingMeasure N N := by
      change ∫ q, (AZ q - AY q) ∂((skCouplingMeasure K).prod (pertCouplingMeasure N N)) = _
      exact integral_prod_symm _ (hAZ_int.sub hAY_int)
    have hae_AZ := ((integrable_prod_iff' hAZ_int.aestronglyMeasurable).mp hAZ_int).1
    have hae_AY := ((integrable_prod_iff' hAY_int.aestronglyMeasurable).mp hAY_int).1
    rw [h1, h2, ← integral_sub h1_int h2_int, hA_z]
    refine integral_congr_ae ?_
    filter_upwards [hae_AZ, hae_AY] with z hzAZ hzAY
    rw [integral_log_pertExtPartition_succ_eq hN m β h u z,
      integral_log_pertExtPartition_eq hN m β h u z]
    have hsub_eq :
        ((∫ g', Real.log (pertExtPartition N m β_eff h (pertScale N) u g' z)
            ∂skCouplingMeasure K) + ∫ g', AZ (g', z) ∂skCouplingMeasure K) -
          ((∫ g', Real.log (pertExtPartition N m β_eff h (pertScale N) u g' z)
            ∂skCouplingMeasure K) + ∫ g', AY (g', z) ∂skCouplingMeasure K) =
          (∫ g', AZ (g', z) ∂skCouplingMeasure K) -
            ∫ g', AY (g', z) ∂skCouplingMeasure K := by
      ring
    rw [hsub_eq, ← integral_sub hzAZ hzAY]
  rw [hdiff_gz_eq]
  have hB_le : (∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q
        ∂(pertExtOverlapLawAt N m β_eff h u : Measure OverlapArray)) ≤
      (∫ q, (BZ q - BY q) ∂P) +
        (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
          8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2))) :=
    (le_add_of_sub_left_le (le_trans (le_abs_self _) hbridge)).trans_eq (by ring)
  have hAB_le : ∫ q, (BZ q - BY q) ∂P ≤
      (∫ q, (AZ q - AY q) ∂P) + 4 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
    linarith [neg_le_of_abs_le hcomp_A_B]
  linarith

end CavityOverlapBridge

end ProbabilityTheory
