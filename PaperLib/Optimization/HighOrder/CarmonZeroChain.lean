module

public import PaperLib.Optimization.HighOrder.ZeroChain
public import PaperLib.Optimization.HighOrder.ZeroChainBump

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Carmon–Duchi–Hinder–Sidford High-Order Zero-Chain Function

Construction and analytic verification of the
Carmon–Duchi–Hinder–Sidford (2020) `C^∞` zero-chain objective `Optimization.carmonZeroChain`
on `EuclideanSpace ℝ (Fin T)`.

## Main declarations

- `Optimization.carmonZeroChain`, `Optimization.carmonZeroChain_def`: the `C^∞` zero-chain
  potential `h_T : EuclideanSpace ℝ (Fin T) → ℝ`.
- `Optimization.contDiff_carmonZeroChain`: global `C^∞` regularity of `carmonZeroChain T`.
- `Optimization.carmonZeroChain_zero_sub_le`, `Optimization.carmonZeroChain_bddBelow`,
  `Optimization.carmonZeroChain_zero_sub_iInf_le`: uniform suboptimality bound
  `h_T(0) - inf h_T ≤ 12 * T`.
- `Optimization.abs_fderiv_carmonZeroChain_single_le`,
  `Optimization.norm_gradient_carmonZeroChain_ge_one`,
  `Optimization.one_lt_norm_gradient_carmonZeroChain`,
  `Optimization.one_lt_norm_gradient_carmonZeroChain_of_vecProg_zero_lt`: gradient lower bounds
  below coordinate progression.
- `Optimization.fderivProg_carmonZeroChain_le`,
  `Optimization.oracleProg_iteratedFDeriv_carmonZeroChain_le`: zero-chain derivative
  progression `fderivProg r (carmonZeroChain T) x ≤ vecProg (1 / 2) x + 1`.
- `Optimization.carmonPsiDerivBound`, `Optimization.carmonPhiDerivBound`,
  `Optimization.carmonDerivBound`, `Optimization.carmonLipschitz`,
  `Optimization.norm_iteratedFDeriv_carmonZeroChain_le`,
  `Optimization.norm_curryLeft_iteratedFDeriv_carmonZeroChain_le`,
  `Optimization.hasLipschitzIteratedFDeriv_carmonZeroChain`,
  `Optimization.carmonLipschitz_le_exp`: dimension-free Lipschitz smoothness of all orders and
  `exp ((5 / 2) * q * log q + c * q)` growth of `carmonLipschitz q`.
- `Optimization.carmonZeroChain_witness`: nontrivial positive, negative, and sharpness witnesses.

## References

* Abdurakhmon Sadiev, Peter Richtárik, Ilyas Fatkhullin, *Second-order Optimization under
  Heavy-Tailed Noise: Hessian Clipping and Sample Complexity Limits*, arXiv:2510.10690 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Optimization

section CarmonZeroChain

/-- Carmon–Duchi–Hinder–Sidford (2020) smooth zero-chain function `carmonZeroChain T` on
`EuclideanSpace ℝ (Fin T)`. -/
def carmonZeroChain (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  match T with
  | 0 => 0
  | n + 1 =>
    -carmonZeroChainPsi 1 * carmonZeroChainPhi (x 0) +
      ∑ i : Fin n,
        (carmonZeroChainPsi (-x i.castSucc) * carmonZeroChainPhi (-x i.succ) -
          carmonZeroChainPsi (x i.castSucc) * carmonZeroChainPhi (x i.succ))

theorem carmonZeroChain_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    carmonZeroChain T x =
      match T with
      | 0 => 0
      | n + 1 =>
        -carmonZeroChainPsi 1 * carmonZeroChainPhi (x 0) +
          ∑ i : Fin n,
            (carmonZeroChainPsi (-x i.castSucc) * carmonZeroChainPhi (-x i.succ) -
              carmonZeroChainPsi (x i.castSucc) * carmonZeroChainPhi (x i.succ)) := by
  unfold carmonZeroChain; rfl

@[simp, grind =]
theorem carmonZeroChain_zero (x : EuclideanSpace ℝ (Fin 0)) : carmonZeroChain 0 x = 0 := by
  simp [carmonZeroChain_def]

theorem carmonZeroChain_succ (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    carmonZeroChain (n + 1) x =
      -carmonZeroChainPsi 1 * carmonZeroChainPhi (x 0) +
        ∑ i : Fin n,
          (carmonZeroChainPsi (-x i.castSucc) * carmonZeroChainPhi (-x i.succ) -
            carmonZeroChainPsi (x i.castSucc) * carmonZeroChainPhi (x i.succ)) := by
  simp [carmonZeroChain_def]

@[simp, grind =]
theorem carmonZeroChain_at_zero (n : ℕ) :
    carmonZeroChain (n + 1) 0 = -carmonZeroChainPhi 0 := by
  rw [carmonZeroChain_succ]; simp

/-- Global `C^∞` regularity of `carmonZeroChain T` on `EuclideanSpace ℝ (Fin T)`. -/
theorem contDiff_carmonZeroChain (T : ℕ) : ContDiff ℝ ∞ (carmonZeroChain T) := by
  cases T with
  | zero =>
    rw [show carmonZeroChain 0 = fun _ ↦ 0 from funext carmonZeroChain_zero]
    exact contDiff_const
  | succ n =>
    let p : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj
    have h0 : ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          -carmonZeroChainPsi 1 * carmonZeroChainPhi (x 0)) :=
      contDiff_const.mul (contDiff_carmonZeroChainPhi.comp (p 0).contDiff)
    have hsum : ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin n,
            (carmonZeroChainPsi (-x i.castSucc) * carmonZeroChainPhi (-x i.succ) -
              carmonZeroChainPsi (x i.castSucc) * carmonZeroChainPhi (x i.succ))) := by
      refine ContDiff.sum fun i _ ↦ ?_
      exact ((contDiff_carmonZeroChainPsi.comp (p i.castSucc).contDiff.neg).mul
        (contDiff_carmonZeroChainPhi.comp (p i.succ).contDiff.neg)).sub
        ((contDiff_carmonZeroChainPsi.comp (p i.castSucc).contDiff).mul
          (contDiff_carmonZeroChainPhi.comp (p i.succ).contDiff))
    rw [show carmonZeroChain (n + 1) = _ from funext (carmonZeroChain_succ n)]
    exact h0.add hsum

private lemma exp_one_mul_phi_le_twelve (t : ℝ) :
    Real.exp 1 * carmonZeroChainPhi t ≤ 12 := by
  have h1 : Real.exp 1 * carmonZeroChainPhi t ≤
      Real.exp 1 * Real.sqrt (2 * Real.pi * Real.exp 1) :=
    mul_le_mul_of_nonneg_left (carmonZeroChainPhi_le t) (Real.exp_pos 1).le
  refine h1.trans (le_of_sq_le_sq ?_ (by norm_num))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 1 ^ 2 * (2 * Real.pi * Real.exp 1) ≤ 2.72 ^ 2 * (2 * 3.15 * 2.72) := by
    gcongr
  linarith

/-- Pointwise suboptimality bound `carmonZeroChain T 0 - carmonZeroChain T x ≤ 12 * T`. -/
theorem carmonZeroChain_zero_sub_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    carmonZeroChain T 0 - carmonZeroChain T x ≤ 12 * (T : ℝ) := by
  cases T with
  | zero => simp
  | succ n =>
    rw [carmonZeroChain_at_zero, carmonZeroChain_succ, carmonZeroChainPsi_one]
    have h0 : carmonZeroChainPhi (x 0) - carmonZeroChainPhi 0 ≤ 12 := by
      linarith [carmonZeroChainPhi_le_five (x 0), carmonZeroChainPhi_nonneg 0]
    have hterm : ∀ i : Fin n,
        -(carmonZeroChainPsi (-x i.castSucc) * carmonZeroChainPhi (-x i.succ) -
          carmonZeroChainPsi (x i.castSucc) * carmonZeroChainPhi (x i.succ)) ≤ 12 := fun i ↦ by
      have hneg : 0 ≤ carmonZeroChainPsi (-x i.castSucc) * carmonZeroChainPhi (-x i.succ) :=
        mul_nonneg (carmonZeroChainPsi_nonneg _) (carmonZeroChainPhi_nonneg _)
      have hpos : carmonZeroChainPsi (x i.castSucc) * carmonZeroChainPhi (x i.succ) ≤
          Real.exp 1 * carmonZeroChainPhi (x i.succ) :=
        mul_le_mul_of_nonneg_right (carmonZeroChainPsi_le_exp_one _) (carmonZeroChainPhi_nonneg _)
      linarith [exp_one_mul_phi_le_twelve (x i.succ)]
    have hsum : -∑ i : Fin n,
        (carmonZeroChainPsi (-x i.castSucc) * carmonZeroChainPhi (-x i.succ) -
          carmonZeroChainPsi (x i.castSucc) * carmonZeroChainPhi (x i.succ)) ≤
        12 * (n : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    push_cast; linarith

/-- Lower boundedness of `Set.range (carmonZeroChain T)`. -/
theorem carmonZeroChain_bddBelow (T : ℕ) : BddBelow (Set.range (carmonZeroChain T)) := by
  refine ⟨carmonZeroChain T 0 - 12 * (T : ℝ), ?_⟩
  rintro y ⟨x, rfl⟩; linarith [carmonZeroChain_zero_sub_le T x]

/-- Infimum suboptimality bound `carmonZeroChain T 0 - ⨅ x, carmonZeroChain T x ≤ 12 * T`. -/
theorem carmonZeroChain_zero_sub_iInf_le (T : ℕ) :
    carmonZeroChain T 0 - ⨅ x : EuclideanSpace ℝ (Fin T), carmonZeroChain T x ≤ 12 * (T : ℝ) := by
  have hle : carmonZeroChain T 0 - 12 * (T : ℝ) ≤
      ⨅ x : EuclideanSpace ℝ (Fin T), carmonZeroChain T x :=
    le_ciInf fun x ↦ by linarith [carmonZeroChain_zero_sub_le T x]
  linarith

private def carmonLeftTerm (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) : ℝ :=
  if hk0 : k.val = 0 then deriv carmonZeroChainPhi (x 0)
  else
    let j : Fin n := ⟨k.val - 1, by omega⟩
    carmonZeroChainPsi (-x j.castSucc) * deriv carmonZeroChainPhi (-x k) +
      carmonZeroChainPsi (x j.castSucc) * deriv carmonZeroChainPhi (x k)

private def carmonRightTerm (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) : ℝ :=
  if hkn : k.val < n then
    let j : Fin n := ⟨k.val, hkn⟩
    deriv carmonZeroChainPsi (-x k) * carmonZeroChainPhi (-x j.succ) +
      deriv carmonZeroChainPsi (x k) * carmonZeroChainPhi (x j.succ)
  else 0

private def carmonPartialTerm (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) : ℝ :=
  -(carmonLeftTerm n x k + carmonRightTerm n x k)

private lemma hasFDerivAt_carmon_coord {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin m) (s : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ f (s * y j))
      ((s * deriv f (s * x j)) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
      x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ s * y j)
      (s • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.const_mul s
  have hf1 : HasDerivAt f (deriv f (s * x j)) (s * x j) :=
    (hf.differentiable (by simp) (s * x j)).hasDerivAt
  exact (hf1.comp_hasFDerivAt x hproj).congr_fderiv (by ext v; simp; ring)

private lemma sum_fin_castSucc_proj_single {n : ℕ} (f : Fin n → ℝ) (k : Fin (n + 1)) :
    ∑ i : Fin n, f i * (EuclideanSpace.proj i.castSucc :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (EuclideanSpace.single k 1) =
      if hkn : k.val < n then f ⟨k.val, hkn⟩ else 0 := by
  split_ifs with hkn
  · rw [Finset.sum_eq_single ⟨k.val, hkn⟩]
    · simp [show (⟨k.val, hkn⟩ : Fin n).castSucc = k from Fin.ext rfl]
    · intro i _ hi
      have hne : i.castSucc ≠ k := fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.castSucc ≠ k := fun h ↦ hkn (by rw [← h]; exact i.isLt)
    simp [hne]

private lemma sum_fin_succ_proj_single {n : ℕ} (f : Fin n → ℝ) (k : Fin (n + 1)) :
    ∑ i : Fin n, f i * (EuclideanSpace.proj i.succ :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (EuclideanSpace.single k 1) =
      if hk0 : k.val = 0 then 0 else f ⟨k.val - 1, by omega⟩ := by
  split_ifs with hk0
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.succ ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  · have hk_lt : k.val - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨k.val - 1, hk_lt⟩]
    · simp [show (⟨k.val - 1, hk_lt⟩ : Fin n).succ = k from Fin.ext (by dsimp; omega)]
    · intro i _ hi
      have hne : i.succ ≠ k := fun h ↦ by
        have hval : i.val + 1 = k.val := congrArg Fin.val h
        exact hi (Fin.ext (by dsimp; omega))
      simp [hne]
    · simp

private lemma fderiv_carmonZeroChain_single (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    fderiv ℝ (carmonZeroChain (n + 1)) x (EuclideanSpace.single k 1) =
      carmonPartialTerm n x k := by
  let p : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj
  have hd0 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ -carmonZeroChainPsi 1 * carmonZeroChainPhi (y 0))
      ((-carmonZeroChainPsi 1 * deriv carmonZeroChainPhi (x 0)) • p 0) x := by
    have h := (hasFDerivAt_carmon_coord contDiff_carmonZeroChainPhi 0 1 x).const_mul
      (-carmonZeroChainPsi 1)
    simp only [one_mul] at h
    exact h.congr_fderiv (by ext v; simp [p])
  have hdi : ∀ i : Fin n, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        carmonZeroChainPsi (-y i.castSucc) * carmonZeroChainPhi (-y i.succ) -
          carmonZeroChainPsi (y i.castSucc) * carmonZeroChainPhi (y i.succ))
      (((-deriv carmonZeroChainPsi (-x i.castSucc) * carmonZeroChainPhi (-x i.succ) -
            deriv carmonZeroChainPsi (x i.castSucc) * carmonZeroChainPhi (x i.succ)) •
          p i.castSucc) +
        ((-carmonZeroChainPsi (-x i.castSucc) * deriv carmonZeroChainPhi (-x i.succ) -
            carmonZeroChainPsi (x i.castSucc) * deriv carmonZeroChainPhi (x i.succ)) •
          p i.succ)) x := fun i ↦ by
    have hm1 := by
      simpa only [neg_one_mul] using
        (hasFDerivAt_carmon_coord contDiff_carmonZeroChainPsi i.castSucc (-1) x).mul
          (hasFDerivAt_carmon_coord contDiff_carmonZeroChainPhi i.succ (-1) x)
    have hm2 := by
      simpa only [one_mul] using
        (hasFDerivAt_carmon_coord contDiff_carmonZeroChainPsi i.castSucc 1 x).mul
          (hasFDerivAt_carmon_coord contDiff_carmonZeroChainPhi i.succ 1 x)
    exact (hm1.sub hm2).congr_fderiv (by ext v; simp [p, smul_eq_mul]; ring)
  have htot := hd0.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hdi i)
  have heq : ((fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      -carmonZeroChainPsi 1 * carmonZeroChainPhi (y 0)) +
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∑ i : Fin n, (carmonZeroChainPsi (-y i.castSucc) * carmonZeroChainPhi (-y i.succ) -
          carmonZeroChainPsi (y i.castSucc) * carmonZeroChainPhi (y i.succ)))) =
      carmonZeroChain (n + 1) := funext fun y ↦ (carmonZeroChain_succ n y).symm
  rw [heq] at htot
  rw [htot.fderiv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    carmonZeroChainPsi_one, neg_one_mul, Finset.sum_add_distrib]
  rw [sum_fin_castSucc_proj_single, sum_fin_succ_proj_single]
  have h0_if : -deriv carmonZeroChainPhi (x 0) * p 0 (EuclideanSpace.single k 1) =
      if hk0 : k.val = 0 then -deriv carmonZeroChainPhi (x 0) else 0 := by
    split_ifs with hk0
    · have hk : k = 0 := Fin.ext hk0; simp [p, hk]
    · have hk : k ≠ 0 := fun h ↦ hk0 (by rw [h]; rfl); simp [p, hk]
  rw [h0_if, carmonPartialTerm, carmonLeftTerm, carmonRightTerm]
  by_cases hk0 : k.val = 0 <;> by_cases hkn : k.val < n
  · simp only [hkn, ↓reduceDIte]
    rw [show (⟨k.val, hkn⟩ : Fin n).castSucc = k from Fin.ext rfl]
    simp only [hk0, ↓reduceDIte]
    ring
  · simp only [hkn, ↓reduceDIte]
    simp only [hk0, ↓reduceDIte]
    ring
  · simp only [hkn, ↓reduceDIte]
    rw [show (⟨k.val, hkn⟩ : Fin n).castSucc = k from Fin.ext rfl]
    simp only [hk0, ↓reduceDIte]
    rw [show (⟨k.val - 1, by omega⟩ : Fin n).succ = k from Fin.ext (by dsimp; omega)]
    ring
  · simp only [hkn, ↓reduceDIte]
    simp only [hk0, ↓reduceDIte]
    rw [show (⟨k.val - 1, by omega⟩ : Fin n).succ = k from Fin.ext (by dsimp; omega)]
    ring

private lemma carmonLeftTerm_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) : 0 ≤ carmonLeftTerm n x k := by
  unfold carmonLeftTerm; split_ifs
  · exact (deriv_carmonZeroChainPhi_pos _).le
  · exact add_nonneg
      (mul_nonneg (carmonZeroChainPsi_nonneg _) (deriv_carmonZeroChainPhi_pos _).le)
      (mul_nonneg (carmonZeroChainPsi_nonneg _) (deriv_carmonZeroChainPhi_pos _).le)

private lemma carmonRightTerm_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) : 0 ≤ carmonRightTerm n x k := by
  unfold carmonRightTerm; split_ifs
  · exact add_nonneg
      (mul_nonneg (deriv_carmonZeroChainPsi_nonneg _) (carmonZeroChainPhi_nonneg _))
      (mul_nonneg (deriv_carmonZeroChainPsi_nonneg _) (carmonZeroChainPhi_nonneg _))
  · exact le_rfl

private lemma carmonLeftTerm_le (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    carmonLeftTerm n x k ≤ Real.exp 1 * Real.sqrt (Real.exp 1) := by
  have he_ge1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  unfold carmonLeftTerm; split_ifs
  · exact (deriv_carmonZeroChainPhi_le _).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) he_ge1)
  · dsimp only
    set u := x (⟨k.val - 1, by omega⟩ : Fin n).castSucc
    rcases mul_eq_zero.mp (carmonZeroChainPsi_neg_mul_eq_zero u) with h | h
    · rw [h, zero_mul, zero_add]
      exact mul_le_mul (carmonZeroChainPsi_le_exp_one u) (deriv_carmonZeroChainPhi_le _)
        (deriv_carmonZeroChainPhi_pos _).le (Real.exp_pos 1).le
    · rw [h, zero_mul, add_zero]
      exact mul_le_mul (carmonZeroChainPsi_le_exp_one (-u)) (deriv_carmonZeroChainPhi_le _)
        (deriv_carmonZeroChainPhi_pos _).le (Real.exp_pos 1).le

private lemma carmonRightTerm_le (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    carmonRightTerm n x k ≤
      3 * Real.sqrt (6 / Real.exp 1) * Real.sqrt (2 * Real.pi * Real.exp 1) := by
  unfold carmonRightTerm; split_ifs
  · dsimp only
    rcases mul_eq_zero.mp (deriv_carmonZeroChainPsi_neg_mul_eq_zero (x k)) with h | h
    · rw [h, zero_mul, zero_add]
      have hd : deriv carmonZeroChainPsi (x k) ≤ 3 * Real.sqrt (6 / Real.exp 1) := by
        simpa [abs_of_nonneg (deriv_carmonZeroChainPsi_nonneg _)] using
          abs_deriv_carmonZeroChainPsi_le (x k)
      exact mul_le_mul hd (carmonZeroChainPhi_le _) (carmonZeroChainPhi_nonneg _) (by positivity)
    · rw [h, zero_mul, add_zero]
      have hd : deriv carmonZeroChainPsi (-x k) ≤ 3 * Real.sqrt (6 / Real.exp 1) := by
        simpa [abs_of_nonneg (deriv_carmonZeroChainPsi_nonneg _)] using
          abs_deriv_carmonZeroChainPsi_le (-x k)
      exact mul_le_mul hd (carmonZeroChainPhi_le _) (carmonZeroChainPhi_nonneg _) (by positivity)
  · positivity

/-- Dimension-free coordinatewise partial-derivative bound `|∂_k (carmonZeroChain T)(x)| ≤ 23`. -/
theorem abs_fderiv_carmonZeroChain_single_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (k : Fin T) :
    |fderiv ℝ (carmonZeroChain T) x (EuclideanSpace.single k 1)| ≤ 23 := by
  cases T with
  | zero => exact Fin.elim0 k
  | succ n =>
    rw [fderiv_carmonZeroChain_single, carmonPartialTerm, abs_neg,
      abs_of_nonneg (add_nonneg (carmonLeftTerm_nonneg n x k) (carmonRightTerm_nonneg n x k))]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hnum1 : Real.exp 1 * Real.sqrt (Real.exp 1) ≤ 4.5 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, Real.sq_sqrt (Real.exp_pos 1).le]
      nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
    have hnum2 :
        3 * Real.sqrt (6 / Real.exp 1) * Real.sqrt (2 * Real.pi * Real.exp 1) ≤ 18.5 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos (by norm_num) (Real.exp_pos 1)).le,
        Real.sq_sqrt (by positivity),
        show 3 ^ 2 * (6 / Real.exp 1) * (2 * Real.pi * Real.exp 1) = 108 * Real.pi from by
          field_simp [(Real.exp_pos 1).ne']; ring]
      nlinarith [Real.pi_pos]
    linarith [carmonLeftTerm_le n x k, carmonRightTerm_le n x k]

private lemma carmonPartialTerm_le_neg_one {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hprog : vecProg 1 x < n + 1) :
    let k : Fin (n + 1) := ⟨vecProg 1 x, hprog⟩
    carmonPartialTerm n x k ≤ -1 ∧
      (1 ≤ n → carmonPartialTerm n x k < -1) ∧
      (vecProg 0 x < n + 1 → carmonPartialTerm n x k < -1) := by
  set k : Fin (n + 1) := ⟨vecProg 1 x, hprog⟩
  have hxk_le : |x k| ≤ 1 := abs_le_of_vecProg_le (le_rfl : vecProg 1 x ≤ k.val)
  have hphi_ge : 1 ≤ deriv carmonZeroChainPhi (x k) := one_le_deriv_carmonZeroChainPhi hxk_le
  have hphi_neg_ge : 1 ≤ deriv carmonZeroChainPhi (-x k) :=
    one_le_deriv_carmonZeroChainPhi (by simpa [abs_neg] using hxk_le)
  have hr_nonneg := carmonRightTerm_nonneg n x k
  by_cases hk0 : k.val = 0
  · have hk_eq0 : k = 0 := Fin.ext hk0
    have hleft_eq : carmonLeftTerm n x k = deriv carmonZeroChainPhi (x 0) := by
      simp [carmonLeftTerm, hk0]
    have hleft_ge : 1 ≤ carmonLeftTerm n x k := by rw [hleft_eq]; exact hk_eq0 ▸ hphi_ge
    have hgt_n : 1 ≤ n → carmonPartialTerm n x k < -1 := fun hn1 ↦ by
      have hkn : k.val < n := by omega
      by_cases hlt1 : |x 0| < 1
      · have hlt := one_lt_deriv_carmonZeroChainPhi hlt1
        rw [carmonPartialTerm, hleft_eq]; linarith
      · have heq1 : |x 0| = 1 := le_antisymm (hk_eq0 ▸ hxk_le) (not_lt.mp hlt1)
        have hright_pos : 0 < carmonRightTerm n x k := by
          simp only [carmonRightTerm, hkn, ↓reduceDIte]
          rcases (abs_eq zero_le_one).mp heq1 with hx1 | hx1
          · have h1 : deriv carmonZeroChainPsi (x k) = 4 := by
              rw [hk_eq0, hx1]; exact deriv_carmonZeroChainPsi_one
            have h0 : 0 ≤ deriv carmonZeroChainPsi (-x k) *
                carmonZeroChainPhi (-x (⟨k.val, hkn⟩ : Fin n).succ) :=
              mul_nonneg (deriv_carmonZeroChainPsi_nonneg _) (carmonZeroChainPhi_nonneg _)
            have h2 : 0 < deriv carmonZeroChainPsi (x k) *
                carmonZeroChainPhi (x (⟨k.val, hkn⟩ : Fin n).succ) :=
              mul_pos (by linarith) (carmonZeroChainPhi_pos _)
            linarith
          · have h1 : deriv carmonZeroChainPsi (-x k) = 4 := by
              rw [hk_eq0, hx1, neg_neg]; exact deriv_carmonZeroChainPsi_one
            have h0 : 0 ≤ deriv carmonZeroChainPsi (x k) *
                carmonZeroChainPhi (x (⟨k.val, hkn⟩ : Fin n).succ) :=
              mul_nonneg (deriv_carmonZeroChainPsi_nonneg _) (carmonZeroChainPhi_nonneg _)
            have h2 : 0 < deriv carmonZeroChainPsi (-x k) *
                carmonZeroChainPhi (-x (⟨k.val, hkn⟩ : Fin n).succ) :=
              mul_pos (by linarith) (carmonZeroChainPhi_pos _)
            linarith
        rw [carmonPartialTerm]; linarith
    refine ⟨by rw [carmonPartialTerm]; linarith, hgt_n, fun hprog0 ↦ ?_⟩
    by_cases hn0 : n = 0
    · have hvp0 : vecProg 0 x = 0 := by omega
      have hx0_zero : x 0 = 0 := eq_zero_of_vecProg_zero_le (by rw [hvp0]; exact Nat.zero_le _)
      have hlt := one_lt_deriv_carmonZeroChainPhi (t := x 0)
        (by rw [hx0_zero, abs_zero]; exact zero_lt_one)
      rw [carmonPartialTerm, hleft_eq]; linarith
    · exact hgt_n (Nat.pos_of_ne_zero hn0)
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
    have hk_succ : vecProg 1 x = (k.val - 1) + 1 := by change k.val = _; omega
    obtain ⟨hjT, hj_abs⟩ := lt_abs_of_vecProg_eq_succ hk_succ
    have hk_lt : k.val - 1 < n := by omega
    set j : Fin n := ⟨k.val - 1, hk_lt⟩
    have hj_cast : x j.castSucc = x ⟨k.val - 1, hjT⟩ := rfl
    have hleft_eq : carmonLeftTerm n x k =
        carmonZeroChainPsi (-x j.castSucc) * deriv carmonZeroChainPhi (-x k) +
          carmonZeroChainPsi (x j.castSucc) * deriv carmonZeroChainPhi (x k) := by
      simp [carmonLeftTerm, hk0, j]
    have hleft_gt : 1 < carmonLeftTerm n x k := by
      rw [hleft_eq]
      rcases lt_abs.mp hj_abs with hpos | hneg
      · have hpsi : 1 < carmonZeroChainPsi (x j.castSucc) :=
          one_lt_carmonZeroChainPsi_of_one_lt (by rw [hj_cast]; exact hpos)
        have h0 : 0 ≤ carmonZeroChainPsi (-x j.castSucc) * deriv carmonZeroChainPhi (-x k) :=
          mul_nonneg (carmonZeroChainPsi_nonneg _) (deriv_carmonZeroChainPhi_pos _).le
        have h1 : 1 < carmonZeroChainPsi (x j.castSucc) * deriv carmonZeroChainPhi (x k) :=
          lt_of_lt_of_le hpsi (le_mul_of_one_le_right (carmonZeroChainPsi_nonneg _) hphi_ge)
        linarith
      · have hpsi : 1 < carmonZeroChainPsi (-x j.castSucc) :=
          one_lt_carmonZeroChainPsi_of_one_lt (by rw [hj_cast]; linarith)
        have h0 : 0 ≤ carmonZeroChainPsi (x j.castSucc) * deriv carmonZeroChainPhi (x k) :=
          mul_nonneg (carmonZeroChainPsi_nonneg _) (deriv_carmonZeroChainPhi_pos _).le
        have h1 : 1 < carmonZeroChainPsi (-x j.castSucc) * deriv carmonZeroChainPhi (-x k) :=
          lt_of_lt_of_le hpsi (le_mul_of_one_le_right (carmonZeroChainPsi_nonneg _) hphi_neg_ge)
        linarith
    have hlt : carmonPartialTerm n x k < -1 := by rw [carmonPartialTerm]; linarith
    exact ⟨hlt.le, fun _ ↦ hlt, fun _ ↦ hlt⟩

private lemma abs_fderiv_single_le_norm_gradient {T : ℕ} {g : EuclideanSpace ℝ (Fin T) → ℝ}
    {x : EuclideanSpace ℝ (Fin T)} (hg : DifferentiableAt ℝ g x) (k : Fin T) :
    |fderiv ℝ g x (EuclideanSpace.single k 1)| ≤ ‖gradient g x‖ := by
  have h1 : fderiv ℝ g x (EuclideanSpace.single k 1) =
      ⟪gradient g x, EuclideanSpace.single k 1⟫ := by
    rw [hg.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  rw [h1, ← Real.norm_eq_abs]
  calc ‖⟪gradient g x, EuclideanSpace.single k 1⟫‖
      ≤ ‖gradient g x‖ * ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin T))‖ :=
        norm_inner_le_norm _ _
    _ = ‖gradient g x‖ := by rw [EuclideanSpace.orthonormal_single.norm_eq_one k, mul_one]

/-- First-order stationarity lower bound `1 ≤ ‖∇ (carmonZeroChain T) x‖` whenever `1 ≤ T` and
`vecProg 1 x < T`. -/
theorem norm_gradient_carmonZeroChain_ge_one {T : ℕ} (hT : 1 ≤ T)
    {x : EuclideanSpace ℝ (Fin T)} (hprog : vecProg 1 x < T) :
    1 ≤ ‖gradient (carmonZeroChain T) x‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  let k : Fin (n + 1) := ⟨vecProg 1 x, hprog⟩
  have hdiff : DifferentiableAt ℝ (carmonZeroChain (n + 1)) x :=
    (contDiff_carmonZeroChain (n + 1)).differentiable (by simp) x
  have hk := (carmonPartialTerm_le_neg_one hprog).1
  rw [← fderiv_carmonZeroChain_single n x k] at hk
  have habs : 1 ≤ |fderiv ℝ (carmonZeroChain (n + 1)) x (EuclideanSpace.single k 1)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  exact habs.trans (abs_fderiv_single_le_norm_gradient hdiff k)

/-- Strict gradient lower bound `1 < ‖∇ (carmonZeroChain T) x‖` whenever `2 ≤ T` and
`vecProg 1 x < T`. -/
theorem one_lt_norm_gradient_carmonZeroChain {T : ℕ} (hT : 2 ≤ T)
    {x : EuclideanSpace ℝ (Fin T)} (hprog : vecProg 1 x < T) :
    1 < ‖gradient (carmonZeroChain T) x‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  let k : Fin (n + 1) := ⟨vecProg 1 x, hprog⟩
  have hdiff : DifferentiableAt ℝ (carmonZeroChain (n + 1)) x :=
    (contDiff_carmonZeroChain (n + 1)).differentiable (by simp) x
  have hk := (carmonPartialTerm_le_neg_one hprog).2.1 (by omega)
  rw [← fderiv_carmonZeroChain_single n x k] at hk
  have habs : 1 < |fderiv ℝ (carmonZeroChain (n + 1)) x (EuclideanSpace.single k 1)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  exact lt_of_lt_of_le habs (abs_fderiv_single_le_norm_gradient hdiff k)

/-- Strict gradient lower bound `1 < ‖∇ (carmonZeroChain T) x‖` whenever `vecProg 0 x < T`
(including `T = 1`). -/
theorem one_lt_norm_gradient_carmonZeroChain_of_vecProg_zero_lt {T : ℕ}
    {x : EuclideanSpace ℝ (Fin T)} (hprog : vecProg 0 x < T) :
    1 < ‖gradient (carmonZeroChain T) x‖ := by
  have hT : 1 ≤ T := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hprog)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  let k : Fin (n + 1) := ⟨vecProg 1 x,
    lt_of_le_of_lt (vecProg_mono (by norm_num : (0 : ℝ) ≤ 1) x) hprog⟩
  have hdiff : DifferentiableAt ℝ (carmonZeroChain (n + 1)) x :=
    (contDiff_carmonZeroChain (n + 1)).differentiable (by simp) x
  have hk := (carmonPartialTerm_le_neg_one k.isLt).2.2 hprog
  rw [← fderiv_carmonZeroChain_single n x k] at hk
  have habs : 1 < |fderiv ℝ (carmonZeroChain (n + 1)) x (EuclideanSpace.single k 1)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  exact lt_of_lt_of_le habs (abs_fderiv_single_le_norm_gradient hdiff k)

private lemma iteratedFDeriv_comp_proj_apply_single_zero {T r : ℕ} (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (i : Fin T) (x : EuclideanSpace ℝ (Fin T))
    {j : Fin r → Fin T} {s : Fin r} (his : i ≠ j s) :
    iteratedFDeriv ℝ r (fun y : EuclideanSpace ℝ (Fin T) ↦ h (y i)) x
      (fun q ↦ EuclideanSpace.single (j q) 1) = 0 := by
  let L : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ := EuclideanSpace.proj i
  change iteratedFDeriv ℝ r (h ∘ L) x (fun q ↦ EuclideanSpace.single (j q) 1) = 0
  rw [L.iteratedFDeriv_comp_right hh x (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine (iteratedFDeriv ℝ r h (L x)).map_coord_zero s ?_
  simp [L, his]

private lemma iteratedFDeriv_comp_proj_eq_zero_of_iteratedDeriv {T m : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (i : Fin T) {x : EuclideanSpace ℝ (Fin T)}
    (hder : iteratedDeriv m h (x i) = 0) :
    iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin T) ↦ h (y i)) x = 0 := by
  let L : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ := EuclideanSpace.proj i
  change iteratedFDeriv ℝ m (h ∘ L) x = 0
  rw [L.iteratedFDeriv_comp_right hh x (by simp)]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, zero_apply]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  change (∏ k, L (v k)) • iteratedDeriv m h (x i) = 0
  rw [hder, smul_zero]

/-- Zero-chain derivative progression property
`fderivProg r (carmonZeroChain T) x ≤ vecProg (1 / 2) x + 1`. -/
theorem fderivProg_carmonZeroChain_le (r T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    fderivProg r (carmonZeroChain T) x ≤ vecProg (1 / 2) x + 1 := by
  rw [fderivProg_le_iff_iteratedPartialDeriv]
  intro j ⟨s, hs⟩
  cases T with
  | zero => exact Fin.elim0 (j s)
  | succ n =>
    let p : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj
    let g0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun y ↦ (-carmonZeroChainPsi 1) • carmonZeroChainPhi (y 0)
    let giNeg : Fin n → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun i y ↦ carmonZeroChainPsi (-y i.castSucc) * carmonZeroChainPhi (-y i.succ)
    let giPos : Fin n → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun i y ↦ carmonZeroChainPsi (y i.castSucc) * carmonZeroChainPhi (y i.succ)
    let gi : Fin n → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun i ↦ giNeg i - giPos i
    rw [iteratedPartialDeriv_def, show carmonZeroChain (n + 1) = g0 + ∑ i : Fin n, gi i from by
      ext y; simp [g0, gi, giNeg, giPos, carmonZeroChain_succ]]
    have hcd0 : ContDiffAt ℝ r g0 x :=
      ((contDiff_const.mul (contDiff_carmonZeroChainPhi.comp (p 0).contDiff)).of_le
        (by simp)).contDiffAt
    have hneg1 : ContDiff ℝ ∞ (fun t : ℝ ↦ carmonZeroChainPsi (-t)) :=
      contDiff_carmonZeroChainPsi.comp contDiff_neg
    have hneg2 : ContDiff ℝ ∞ (fun t : ℝ ↦ carmonZeroChainPhi (-t)) :=
      contDiff_carmonZeroChainPhi.comp contDiff_neg
    have hcd_neg : ∀ i : Fin n, ContDiffAt ℝ r (giNeg i) x := fun i ↦
      (((hneg1.comp (p i.castSucc).contDiff).mul
        (hneg2.comp (p i.succ).contDiff)).of_le (by simp)).contDiffAt
    have hcd_pos : ∀ i : Fin n, ContDiffAt ℝ r (giPos i) x := fun i ↦
      (((contDiff_carmonZeroChainPsi.comp (p i.castSucc).contDiff).mul
        (contDiff_carmonZeroChainPhi.comp (p i.succ).contDiff)).of_le (by simp)).contDiffAt
    have hcdi : ∀ i : Fin n, ContDiffAt ℝ r (gi i) x := fun i ↦ (hcd_neg i).sub (hcd_pos i)
    have hsum_eq : (fun y ↦ ∑ i : Fin n, gi i y) = ∑ i : Fin n, gi i :=
      funext fun y ↦ (Finset.sum_apply y Finset.univ gi).symm
    have hcd_sum : ContDiffAt ℝ r (∑ i : Fin n, gi i) x :=
      hsum_eq ▸ ContDiffAt.sum fun i _ ↦ hcdi i
    rw [iteratedFDeriv_add_apply hcd0 hcd_sum, iteratedFDeriv_sum_apply fun i _ ↦ hcdi i]
    simp only [add_apply, sum_apply]
    have h0_zero : iteratedFDeriv ℝ r g0 x (fun q ↦ EuclideanSpace.single (j q) 1) = 0 := by
      have h0ne : (0 : Fin (n + 1)) ≠ j s := fun h ↦ by
        have : (j s).val = 0 := by rw [← h]; rfl
        omega
      have hcd_phi0 :
          ContDiffAt ℝ r (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ carmonZeroChainPhi (y 0)) x :=
        ((contDiff_carmonZeroChainPhi.comp (p 0).contDiff).of_le (by simp)).contDiffAt
      dsimp only [g0]
      rw [iteratedFDeriv_const_smul_apply' hcd_phi0, smul_apply,
        iteratedFDeriv_comp_proj_apply_single_zero _ contDiff_carmonZeroChainPhi 0 x h0ne,
        smul_zero]
    have hi_zero : ∀ i : Fin n,
        iteratedFDeriv ℝ r (gi i) x (fun q ↦ EuclideanSpace.single (j q) 1) = 0 := fun i ↦ by
      have hsub := iteratedFDeriv_sub_apply (hcd_neg i) (hcd_pos i) (i := r) (x := x)
      dsimp only [gi]
      rw [hsub, sub_apply]
      by_cases hij : j s = i.castSucc ∨ j s = i.succ
      · have hle : vecProg (1 / 2) x ≤ i.val := by
          rcases hij with h | h
          · have hv : (j s).val = i.val := congrArg Fin.val h
            omega
          · have hv : (j s).val = i.val + 1 := congrArg Fin.val h
            omega
        have habs : |x i.castSucc| ≤ 1 / 2 := abs_le_of_vecProg_le (by simpa using hle)
        have hxpos : x i.castSucc ≤ 1 / 2 := (abs_le.mp habs).2
        have hxneg : -x i.castSucc ≤ 1 / 2 := by linarith [(abs_le.mp habs).1]
        have hzero_term : ∀ {ψ φ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ φ →
            (∀ m, iteratedDeriv m ψ (x i.castSucc) = 0) →
            iteratedFDeriv ℝ r (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
              ψ (y i.castSucc) * φ (y i.succ)) x = 0 := fun {ψ φ} hψ hφ hm ↦ by
          refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
          have hb := norm_iteratedFDeriv_mul_le
            ((hψ.comp (p i.castSucc).contDiff).of_le (by simp))
            ((hφ.comp (p i.succ).contDiff).of_le (by simp)) x (n := r) le_rfl
          refine hb.trans_eq (Finset.sum_eq_zero fun m _ ↦ ?_)
          have hz := iteratedFDeriv_comp_proj_eq_zero_of_iteratedDeriv hψ i.castSucc (hm m)
          change iteratedFDeriv ℝ m (ψ ∘ p i.castSucc) x = 0 at hz
          rw [hz, norm_zero, mul_zero, zero_mul]
        have hm1 : ∀ m, iteratedDeriv m (fun t : ℝ ↦ carmonZeroChainPsi (-t)) (x i.castSucc) =
            0 := fun m ↦ by
          rw [iteratedDeriv_comp_neg, iteratedDeriv_carmonZeroChainPsi_of_le m hxneg, smul_zero]
        have hm2 : ∀ m, iteratedDeriv m carmonZeroChainPsi (x i.castSucc) = 0 :=
          fun m ↦ iteratedDeriv_carmonZeroChainPsi_of_le m hxpos
        have h1 := hzero_term hneg1 hneg2 hm1
        dsimp only at h1
        have h2 := hzero_term contDiff_carmonZeroChainPsi contDiff_carmonZeroChainPhi hm2
        dsimp only [giNeg, giPos]
        rw [h1, h2]
        simp
      · push Not at hij
        have h1ne : i.castSucc ≠ j s := hij.1.symm
        have h2ne : i.succ ≠ j s := hij.2.symm
        have hkill : ∀ {ψ φ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ φ →
            iteratedFDeriv ℝ r (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
              ψ (y i.castSucc) * φ (y i.succ)) x
              (fun q ↦ EuclideanSpace.single (j q) 1) = 0 := fun {ψ φ} hψ hφ ↦ by
          let P : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ × ℝ :=
            (p i.castSucc).prod (p i.succ)
          let G : ℝ × ℝ → ℝ := fun z ↦ ψ z.1 * φ z.2
          have hG : ContDiff ℝ ∞ G := (hψ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
          change iteratedFDeriv ℝ r (G ∘ P) x (fun q ↦ EuclideanSpace.single (j q) 1) = 0
          rw [P.iteratedFDeriv_comp_right hG x (by simp),
            ContinuousMultilinearMap.compContinuousLinearMap_apply]
          refine (iteratedFDeriv ℝ r G (P x)).map_coord_zero s ?_
          ext
          · simp [P, p, h1ne]
          · simp [P, p, h2ne]
        have h1 := hkill hneg1 hneg2
        dsimp only at h1
        have h2 := hkill contDiff_carmonZeroChainPsi contDiff_carmonZeroChainPhi
        dsimp only [giNeg, giPos]
        rw [h1, h2, sub_zero]
    rw [h0_zero, Finset.sum_eq_zero fun i _ ↦ hi_zero i, add_zero]

/-- Combined `q`-th order derivative oracle progression bound
`oracleProg (fun r ↦ D^r (carmonZeroChain T) x) ≤ vecProg (1 / 2) x + 1`. -/
theorem oracleProg_iteratedFDeriv_carmonZeroChain_le (T q : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    oracleProg (fun r : Fin (q + 1) ↦ iteratedFDeriv ℝ r.val (carmonZeroChain T) x) ≤
      vecProg (1 / 2) x + 1 := by
  rw [oracleProg_iteratedFDeriv_le_iff]
  intro r; exact fderivProg_carmonZeroChain_le r.val T x

/-- Explicit `m`-th derivative bound `B_Ψ(m)` for `carmonZeroChainPsi`. -/
def carmonPsiDerivBound (m : ℕ) : ℝ :=
  Real.exp 1 * 6 ^ m * (m.factorial : ℝ) * (1 + (((3 * m + 1) / 2).factorial : ℝ))

theorem carmonPsiDerivBound_def (m : ℕ) :
    carmonPsiDerivBound m =
      Real.exp 1 * 6 ^ m * (m.factorial : ℝ) * (1 + (((3 * m + 1) / 2).factorial : ℝ)) := by
  unfold carmonPsiDerivBound; rfl

/-- Explicit `k`-th derivative bound `B_Φ(k)` for `carmonZeroChainPhi`. -/
def carmonPhiDerivBound (k : ℕ) : ℝ :=
  if k = 0 then 5
  else Real.sqrt (Real.exp 1) * (((k - 1).factorial : ℝ)) *
    (1 + 2 ^ (k / 2) * ((k / 2).factorial : ℝ))

theorem carmonPhiDerivBound_def (k : ℕ) :
    carmonPhiDerivBound k =
      if k = 0 then 5
      else Real.sqrt (Real.exp 1) * (((k - 1).factorial : ℝ)) *
        (1 + 2 ^ (k / 2) * ((k / 2).factorial : ℝ)) := by
  unfold carmonPhiDerivBound; rfl

private lemma abs_iteratedDeriv_carmonZeroChainPhi_le (k : ℕ) (t : ℝ) :
    |iteratedDeriv k carmonZeroChainPhi t| ≤ carmonPhiDerivBound k := by
  cases k with
  | zero =>
    rw [iteratedDeriv_zero, abs_of_nonneg (carmonZeroChainPhi_nonneg t), carmonPhiDerivBound]
    simpa using carmonZeroChainPhi_le_five t
  | succ m =>
    simp only [carmonPhiDerivBound, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact abs_iteratedDeriv_succ_carmonZeroChainPhi_le m t

private lemma carmonPsiDerivBound_nonneg (m : ℕ) : 0 ≤ carmonPsiDerivBound m := by
  unfold carmonPsiDerivBound; positivity

private lemma carmonPhiDerivBound_nonneg (k : ℕ) : 0 ≤ carmonPhiDerivBound k := by
  unfold carmonPhiDerivBound; split_ifs <;> positivity

/-- Explicit derivative operator-norm bound `carmonDerivBound r` for `‖D^r (carmonZeroChain T) x‖`
(`r ≥ 2`), independent of the dimension `T`. -/
def carmonDerivBound (r : ℕ) : ℝ :=
  carmonPhiDerivBound r +
    2 * ∑ m ∈ Finset.range (r + 1),
      (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m)

theorem carmonDerivBound_def (r : ℕ) :
    carmonDerivBound r =
      carmonPhiDerivBound r +
        2 * ∑ m ∈ Finset.range (r + 1),
          (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m) := by
  unfold carmonDerivBound; rfl

theorem carmonDerivBound_nonneg (r : ℕ) : 0 ≤ carmonDerivBound r := by
  unfold carmonDerivBound
  exact add_nonneg (carmonPhiDerivBound_nonneg r) (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (carmonPsiDerivBound_nonneg m))
        (carmonPhiDerivBound_nonneg (r - m))))

/-- Carmon's order-`q` Lipschitz constant `ℓ_q`: `ℓ_0 = 23` and `ℓ_q = carmonDerivBound (q + 1)`
for `q ≥ 1`. -/
def carmonLipschitz (q : ℕ) : ℝ :=
  if q = 0 then 23 else carmonDerivBound (q + 1)

theorem carmonLipschitz_def (q : ℕ) :
    carmonLipschitz q = if q = 0 then 23 else carmonDerivBound (q + 1) := by
  unfold carmonLipschitz; rfl

@[simp, grind =]
theorem carmonLipschitz_zero : carmonLipschitz 0 = 23 := by unfold carmonLipschitz; simp

@[simp, grind =]
theorem carmonLipschitz_succ (q : ℕ) : carmonLipschitz (q + 1) = carmonDerivBound (q + 2) := by
  unfold carmonLipschitz; simp

theorem carmonLipschitz_nonneg (q : ℕ) : 0 ≤ carmonLipschitz q := by
  unfold carmonLipschitz; split_ifs
  · norm_num
  · exact carmonDerivBound_nonneg _

private lemma iteratedDeriv_comp_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (r : ℕ) (x v : E) :
    ∀ t : ℝ, iteratedDeriv r (fun s : ℝ ↦ g (x + s • v)) t =
      iteratedDirectionalDeriv g r (x + t • v) v := by
  induction r with
  | zero => intro t; simp [iteratedDirectionalDeriv_zero]
  | succ r ih =>
    intro t
    rw [iteratedDeriv_succ, show iteratedDeriv r (fun s : ℝ ↦ g (x + s • v)) =
        fun s : ℝ ↦ iteratedFDeriv ℝ r g (x + s • v) (fun _ ↦ v) from funext ih]
    let f_clm : (ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E) ℝ (fun _ ↦ v)
    have hF : DifferentiableAt ℝ (iteratedFDeriv ℝ r g) (x + t • v) :=
      (hg.of_le (by simp)).contDiffAt.differentiableAt_iteratedFDeriv
        (Nat.cast_lt.2 (Nat.lt_succ_self r))
    have hd : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp := (f_clm.hasFDerivAt.comp (x + t • v) hF.hasFDerivAt).comp_hasDerivAt t hd
    change deriv ((f_clm ∘ iteratedFDeriv ℝ r g) ∘ fun s ↦ x + s • v) t = _
    rw [hcomp.deriv]
    simp only [ContinuousLinearMap.comp_apply, f_clm, ContinuousMultilinearMap.apply_apply,
      iteratedDirectionalDeriv_def, iteratedFDeriv_succ_apply_left]
    rfl

private lemma iteratedDeriv_comp_linear {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (r : ℕ) (a b t : ℝ) :
    iteratedDeriv r (fun s : ℝ ↦ f (a + b * s)) t = b ^ r * iteratedDeriv r f (a + b * t) := by
  have hc : ContDiff ℝ ∞ (fun u : ℝ ↦ f (a + u)) := hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv r (fun s : ℝ ↦ (fun u ↦ f (a + u)) (b * s)) t = _
  rw [iteratedDeriv_comp_const_mul (hc.of_le (by simp)) b, iteratedDeriv_comp_const_add]

private lemma sum_coord_pow_mul_le_one {n m k : ℕ} (hm : 2 ≤ m + k)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1) :
    ∑ i : Fin n, |v i.castSucc| ^ m * |v i.succ| ^ k ≤ 1 := by
  have hv_sq : ∑ j : Fin (n + 1), (v j) ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [hv, one_pow] at h
    exact h.symm
  have hcoord_le : ∀ j : Fin (n + 1), |v j| ≤ 1 := fun j ↦ by
    have hle : (v j) ^ 2 ≤ ∑ l : Fin (n + 1), (v l) ^ 2 :=
      Finset.single_le_sum (fun l _ ↦ sq_nonneg (v l)) (Finset.mem_univ j)
    rw [hv_sq] at hle
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hsum_cast : ∑ i : Fin n, (v i.castSucc) ^ 2 ≤ 1 := by
    rw [← hv_sq, Fin.sum_univ_castSucc]; linarith [sq_nonneg (v (Fin.last n))]
  have hsum_succ : ∑ i : Fin n, (v i.succ) ^ 2 ≤ 1 := by
    rw [← hv_sq, Fin.sum_univ_succ]; linarith [sq_nonneg (v 0)]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · calc ∑ i : Fin n, |v i.castSucc| ^ 0 * |v i.succ| ^ k
        = ∑ i : Fin n, |v i.succ| ^ k := by simp
      _ ≤ ∑ i : Fin n, (v i.succ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_of_le_one (abs_nonneg _) (hcoord_le i.succ) (by omega)
      _ ≤ 1 := hsum_succ
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · calc ∑ i : Fin n, |v i.castSucc| ^ m * |v i.succ| ^ 0
          = ∑ i : Fin n, |v i.castSucc| ^ m := by simp
        _ ≤ ∑ i : Fin n, (v i.castSucc) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_of_le_one (abs_nonneg _) (hcoord_le i.castSucc) (by omega)
        _ ≤ 1 := hsum_cast
    · calc ∑ i : Fin n, |v i.castSucc| ^ m * |v i.succ| ^ k
          ≤ ∑ i : Fin n, |v i.castSucc| * |v i.succ| := Finset.sum_le_sum fun i _ ↦
              mul_le_mul (pow_le_of_le_one (abs_nonneg _) (hcoord_le i.castSucc) hm_pos.ne')
                (pow_le_of_le_one (abs_nonneg _) (hcoord_le i.succ) hk_pos.ne')
                (by positivity) (by positivity)
        _ ≤ ∑ i : Fin n, ((v i.castSucc) ^ 2 + (v i.succ) ^ 2) / 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              nlinarith [sq_nonneg (|v i.castSucc| - |v i.succ|), sq_abs (v i.castSucc),
                sq_abs (v i.succ)]
        _ = (∑ i : Fin n, (v i.castSucc) ^ 2 + ∑ i : Fin n, (v i.succ) ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ ≤ 1 := by linarith

private lemma abs_iteratedDirectionalDeriv_carmonZeroChain_unit_le {T r : ℕ} (hr : 2 ≤ r)
    (x v : EuclideanSpace ℝ (Fin T)) (hv : ‖v‖ = 1) :
    |iteratedDirectionalDeriv (carmonZeroChain T) r x v| ≤ carmonDerivBound r := by
  cases T with
  | zero =>
    have h0 : carmonZeroChain 0 = 0 := funext carmonZeroChain_zero
    rw [iteratedDirectionalDeriv_def, h0, iteratedFDeriv_zero, Pi.zero_apply, zero_apply,
      abs_zero]
    exact carmonDerivBound_nonneg r
  | succ n =>
    conv_lhs => rw [show x = x + (0 : ℝ) • v from by simp]
    rw [← iteratedDeriv_comp_add_smul (carmonZeroChain (n + 1))
      (contDiff_carmonZeroChain (n + 1)) r x v 0]
    let g0 : ℝ → ℝ := fun s ↦ -carmonZeroChainPsi 1 * carmonZeroChainPhi (x 0 + v 0 * s)
    let gp : ℝ → Fin n → ℝ → ℝ := fun ε i s ↦
      carmonZeroChainPsi (ε * x i.castSucc + (ε * v i.castSucc) * s) *
        carmonZeroChainPhi (ε * x i.succ + (ε * v i.succ) * s)
    let gi : Fin n → ℝ → ℝ := fun i s ↦ gp (-1) i s - gp 1 i s
    have heq : (fun s : ℝ ↦ carmonZeroChain (n + 1) (x + s • v)) =
        g0 + fun s ↦ ∑ i : Fin n, gi i s := by
      ext s
      simp only [g0, gi, gp, carmonZeroChain_succ, Pi.add_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, neg_one_mul, one_mul]
      ring_nf
    have hcd_pair : ∀ (ε : ℝ) (i : Fin n), ContDiffAt ℝ r (gp ε i) 0 := fun ε i ↦
      (((contDiff_carmonZeroChainPsi.comp
          (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
        (contDiff_carmonZeroChainPhi.comp
          (contDiff_const.add (contDiff_const.mul contDiff_id)))).of_le (by simp)).contDiffAt
    have hcd0 : ContDiffAt ℝ r g0 0 :=
      ((contDiff_const.mul (contDiff_carmonZeroChainPhi.comp
        (contDiff_const.add (contDiff_const.mul contDiff_id)))).of_le (by simp)).contDiffAt
    have hcdi : ∀ i : Fin n, ContDiffAt ℝ r (gi i) 0 :=
      fun i ↦ (hcd_pair (-1) i).sub (hcd_pair 1 i)
    rw [heq, iteratedDeriv_add hcd0 (ContDiffAt.sum fun i _ ↦ hcdi i),
      iteratedDeriv_fun_sum fun i _ ↦ hcdi i]
    have hv0_le : |v 0| ≤ 1 := by
      have h := EuclideanSpace.real_norm_sq_eq v
      rw [hv, one_pow] at h
      have hle := Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ (v j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (n + 1)))
      have hsq : (v 0) ^ 2 ≤ 1 := hle.trans h.symm.le
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have h0_bound : |iteratedDeriv r g0 0| ≤ carmonPhiDerivBound r := by
      dsimp only [g0]
      rw [iteratedDeriv_const_mul_field, carmonZeroChainPsi_one,
        iteratedDeriv_comp_linear contDiff_carmonZeroChainPhi, mul_zero, add_zero, abs_mul,
        abs_mul, abs_neg, abs_one, one_mul, abs_pow]
      calc |v 0| ^ r * |iteratedDeriv r carmonZeroChainPhi (x 0)|
          ≤ 1 * carmonPhiDerivBound r :=
            mul_le_mul (pow_le_one₀ (abs_nonneg _) hv0_le)
              (abs_iteratedDeriv_carmonZeroChainPhi_le r (x 0)) (abs_nonneg _) zero_le_one
        _ = carmonPhiDerivBound r := one_mul _
    have hpair_bound : ∀ (ε : ℝ), |ε| = 1 → ∀ i : Fin n,
        |iteratedDeriv r (gp ε i) 0| ≤ ∑ m ∈ Finset.range (r + 1),
          (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m) *
            (|v i.castSucc| ^ m * |v i.succ| ^ (r - m)) := fun ε hε i ↦ by
      have hp1 : ContDiffAt ℝ r
          (fun s : ℝ ↦ carmonZeroChainPsi (ε * x i.castSucc + (ε * v i.castSucc) * s)) 0 :=
        ((contDiff_carmonZeroChainPsi.comp
          (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le (by simp)).contDiffAt
      have hp2 : ContDiffAt ℝ r
          (fun s : ℝ ↦ carmonZeroChainPhi (ε * x i.succ + (ε * v i.succ) * s)) 0 :=
        ((contDiff_carmonZeroChainPhi.comp
          (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le (by simp)).contDiffAt
      dsimp only [gp]
      rw [iteratedDeriv_fun_mul hp1 hp2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [iteratedDeriv_comp_linear contDiff_carmonZeroChainPsi,
        iteratedDeriv_comp_linear contDiff_carmonZeroChainPhi, mul_zero, add_zero, mul_zero,
        add_zero, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_pow, abs_pow, abs_mul, abs_mul, hε, one_mul, one_mul]
      calc (r.choose m : ℝ) *
            (|v i.castSucc| ^ m * |iteratedDeriv m carmonZeroChainPsi (ε * x i.castSucc)|) *
            (|v i.succ| ^ (r - m) * |iteratedDeriv (r - m) carmonZeroChainPhi (ε * x i.succ)|)
          ≤ (r.choose m : ℝ) * (|v i.castSucc| ^ m * carmonPsiDerivBound m) *
              (|v i.succ| ^ (r - m) * carmonPhiDerivBound (r - m)) := by
            have hψb := carmonPsiDerivBound_nonneg m
            have hφb := carmonPhiDerivBound_nonneg (r - m)
            gcongr
            · exact abs_iteratedDeriv_carmonZeroChainPsi_le m _
            · exact abs_iteratedDeriv_carmonZeroChainPhi_le (r - m) _
        _ = (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m) *
              (|v i.castSucc| ^ m * |v i.succ| ^ (r - m)) := by ring
    have hi_bound : ∀ i : Fin n,
        |iteratedDeriv r (gi i) 0| ≤ 2 * ∑ m ∈ Finset.range (r + 1),
          (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m) *
            (|v i.castSucc| ^ m * |v i.succ| ^ (r - m)) := fun i ↦ by
      change |iteratedDeriv r (gp (-1) i - gp 1 i) 0| ≤ _
      rw [iteratedDeriv_sub (hcd_pair (-1) i) (hcd_pair 1 i)]
      refine (abs_sub _ _).trans ?_
      linarith [hpair_bound (-1) (by norm_num) i, hpair_bound 1 (by norm_num) i]
    have hsum_bound :
        |∑ i : Fin n, iteratedDeriv r (gi i) 0| ≤ 2 * ∑ m ∈ Finset.range (r + 1),
          (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hi_bound i).trans ?_)
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ ?_) (by norm_num)
      have hm_le : m ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left
        (sum_coord_pow_mul_le_one (m := m) (k := r - m) (by omega) hv)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg (r.choose m))
          (carmonPsiDerivBound_nonneg m)) (carmonPhiDerivBound_nonneg (r - m)))).trans_eq
        (mul_one _)
    exact (abs_add_le _ _).trans (by rw [carmonDerivBound]; linarith)

/-- Uniform operator-norm bound `‖D^r (carmonZeroChain T) x‖ ≤ carmonDerivBound r` for all
`r ≥ 2`. -/
theorem norm_iteratedFDeriv_carmonZeroChain_le {T r : ℕ} (hr : 2 ≤ r)
    (x : EuclideanSpace ℝ (Fin T)) :
    ‖iteratedFDeriv ℝ r (carmonZeroChain T) x‖ ≤ carmonDerivBound r := by
  refine norm_le_of_symmetric_diag_bound (iteratedFDeriv ℝ r (carmonZeroChain T) x)
    (fun σ v ↦
      iteratedFDeriv_perm_eq ((contDiff_carmonZeroChain T).of_le (by simp)).contDiffAt σ v)
    (carmonDerivBound_nonneg r) fun h ↦ ?_
  change |iteratedDirectionalDeriv (carmonZeroChain T) r x h| ≤ carmonDerivBound r * ‖h‖ ^ r
  by_cases hh : h = 0
  · subst hh
    rw [iteratedDirectionalDeriv_zero_right _ (by omega), abs_zero, norm_zero,
      zero_pow (by omega), mul_zero]
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let u : EuclideanSpace ℝ (Fin T) := (‖h‖⁻¹) • h
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hscale : iteratedDirectionalDeriv (carmonZeroChain T) r x h =
        ‖h‖ ^ r * iteratedDirectionalDeriv (carmonZeroChain T) r x u := by
      rw [← iteratedDirectionalDeriv_smul,
        show ‖h‖ • u = h from by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']]
    rw [hscale, abs_mul, abs_pow, abs_norm, mul_comm (carmonDerivBound r)]
    exact mul_le_mul_of_nonneg_left
      (abs_iteratedDirectionalDeriv_carmonZeroChain_unit_le hr x u hu) (by positivity)

/-- Operator-norm bound on `q`-linear directional slices `(D^{q+1} carmonZeroChain T x) e_i` for
all `q ≥ 0`. -/
theorem norm_curryLeft_iteratedFDeriv_carmonZeroChain_le (T q : ℕ)
    (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    ‖(iteratedFDeriv ℝ (q + 1) (carmonZeroChain T) x).curryLeft
        (EuclideanSpace.single i 1)‖ ≤ carmonLipschitz q := by
  have hi_norm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin T))‖ = 1 :=
    EuclideanSpace.orthonormal_single.norm_eq_one i
  cases q with
  | zero =>
    rw [carmonLipschitz_zero]
    refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun m ↦ ?_
    have hcons : Fin.cons (EuclideanSpace.single i (1 : ℝ)) m =
        fun _ ↦ EuclideanSpace.single i 1 := funext fun s ↦ by fin_cases s; rfl
    rw [ContinuousMultilinearMap.curryLeft_apply, hcons, iteratedFDeriv_one_apply,
      Real.norm_eq_abs, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact abs_fderiv_carmonZeroChain_single_le T x i
  | succ q =>
    rw [carmonLipschitz_succ]
    refine ContinuousMultilinearMap.opNorm_le_bound (carmonDerivBound_nonneg (q + 2))
      fun m ↦ ?_
    rw [ContinuousMultilinearMap.curryLeft_apply]
    refine ((iteratedFDeriv ℝ (q + 2) (carmonZeroChain T) x).le_opNorm _).trans ?_
    rw [Fin.prod_univ_succ, Fin.cons_zero, hi_norm, one_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_iteratedFDeriv_carmonZeroChain_le (by omega) x)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Dimension-free `q`-th order Lipschitz smoothness of `carmonZeroChain T` for all `q ≥ 1`. -/
theorem hasLipschitzIteratedFDeriv_carmonZeroChain {T q : ℕ} (hq : 1 ≤ q) :
    HasLipschitzIteratedFDeriv (carmonZeroChain T) q (carmonLipschitz q) := by
  refine ⟨carmonLipschitz_nonneg q, fun x y ↦ ?_⟩
  have hdiff : ∀ z : EuclideanSpace ℝ (Fin T),
      DifferentiableAt ℝ (iteratedFDeriv ℝ q (carmonZeroChain T)) z := fun z ↦
    ((contDiff_carmonZeroChain T).of_le (by simp)).contDiffAt.differentiableAt_iteratedFDeriv
      (Nat.cast_lt.2 (Nat.lt_succ_self q))
  have hbound : ∀ z : EuclideanSpace ℝ (Fin T),
      ‖fderiv ℝ (iteratedFDeriv ℝ q (carmonZeroChain T)) z‖ ≤ carmonLipschitz q := fun z ↦ by
    rw [norm_fderiv_iteratedFDeriv, carmonLipschitz_def]
    simp only [Nat.ne_of_gt hq, ↓reduceIte]
    exact norm_iteratedFDeriv_carmonZeroChain_le (by omega) z
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z) (fun z _ ↦ hbound z)
    (Set.mem_univ y) (Set.mem_univ x)

private lemma factorial_mul_factorial_le_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hpos : 1 ≤ (a + b).choose a := Nat.choose_pos (Nat.le_add_right a b)
  nlinarith

private lemma factorial_le_pow_self (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    push_cast
    have h1 : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) n
    exact mul_le_mul_of_nonneg_left (ih.trans h1) (by positivity)

/-- Dimension-free sub-factorial growth bound
`carmonLipschitz q ≤ exp ((5 / 2) * q * log q + c * q)` for all `q ≥ 1`. -/
theorem carmonLipschitz_le_exp :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q →
      carmonLipschitz q ≤
        Real.exp ((5 / 2 : ℝ) * (q : ℝ) * Real.log (q : ℝ) + c * (q : ℝ)) := by
  refine ⟨22, by norm_num, fun q hq ↦ ?_⟩
  set r : ℕ := q + 1
  rw [carmonLipschitz_def, carmonDerivBound]
  simp only [Nat.ne_of_gt hq, ↓reduceIte]
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hterm : ∀ m ∈ Finset.range (r + 1),
      (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m) ≤
        24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r *
          (r.factorial : ℝ) * (((3 * r + 1) / 2).factorial : ℝ) := fun m hm ↦ by
    have hm_le : m ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hpsi_le : carmonPsiDerivBound m ≤
        2 * Real.exp 1 * 6 ^ m * (m.factorial : ℝ) * (((3 * m + 1) / 2).factorial : ℝ) := by
      rw [carmonPsiDerivBound]
      have h1 : (1 : ℝ) ≤ (((3 * m + 1) / 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      calc Real.exp 1 * 6 ^ m * (m.factorial : ℝ) * (1 + (((3 * m + 1) / 2).factorial : ℝ))
          ≤ Real.exp 1 * 6 ^ m * (m.factorial : ℝ) *
              (2 * (((3 * m + 1) / 2).factorial : ℝ)) := by gcongr; linarith
        _ = 2 * Real.exp 1 * 6 ^ m * (m.factorial : ℝ) *
              (((3 * m + 1) / 2).factorial : ℝ) := by ring
    have hphi_le : carmonPhiDerivBound (r - m) ≤
        6 * Real.sqrt (Real.exp 1) * ((r - m).factorial : ℝ) *
          2 ^ ((r - m) / 2) * (((r - m) / 2).factorial : ℝ) := by
      rw [carmonPhiDerivBound]
      split_ifs with h0
      · have h5 : (5 : ℝ) ≤ 6 * Real.sqrt (Real.exp 1) := by
          have : (1 : ℝ) ≤ Real.sqrt (Real.exp 1) :=
            Real.one_le_sqrt.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
          linarith
        calc (5 : ℝ) ≤ 6 * Real.sqrt (Real.exp 1) * 1 * 1 * 1 := by linarith
          _ ≤ 6 * Real.sqrt (Real.exp 1) * ((r - m).factorial : ℝ) *
                2 ^ ((r - m) / 2) * (((r - m) / 2).factorial : ℝ) := by
              gcongr
              · exact_mod_cast Nat.factorial_pos _
              · exact one_le_pow₀ (by norm_num)
              · exact_mod_cast Nat.factorial_pos _
      · have hsubR : ((r - m - 1).factorial : ℝ) ≤ ((r - m).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.sub_le _ 1)
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((r - m) / 2) * (((r - m) / 2).factorial : ℝ) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
            (by exact_mod_cast Nat.factorial_pos _)
        calc Real.sqrt (Real.exp 1) * ((r - m - 1).factorial : ℝ) *
              (1 + 2 ^ ((r - m) / 2) * (((r - m) / 2).factorial : ℝ))
            ≤ Real.sqrt (Real.exp 1) * ((r - m).factorial : ℝ) *
                (2 * (2 ^ ((r - m) / 2) * (((r - m) / 2).factorial : ℝ))) := by
              gcongr; linarith
          _ ≤ 6 * Real.sqrt (Real.exp 1) * ((r - m).factorial : ℝ) *
                2 ^ ((r - m) / 2) * (((r - m) / 2).factorial : ℝ) := by
              have : 0 ≤ Real.sqrt (Real.exp 1) * ((r - m).factorial : ℝ) *
                  2 ^ ((r - m) / 2) * (((r - m) / 2).factorial : ℝ) := by positivity
              linarith
    have hchoose : (r.choose m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) =
        (r.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
    have hfac_add : (((3 * m + 1) / 2).factorial : ℝ) * (((r - m) / 2).factorial : ℝ) ≤
        (((3 * r + 1) / 2).factorial : ℝ) := by
      have h1 := factorial_mul_factorial_le_add ((3 * m + 1) / 2) ((r - m) / 2)
      exact_mod_cast h1.trans (Nat.factorial_le (by omega))
    have hpow6 : (6 : ℝ) ^ m * (2 : ℝ) ^ ((r - m) / 2) ≤ 12 ^ r := by
      have h6 : (6 : ℝ) ^ m ≤ 6 ^ r := pow_le_pow_right₀ (by norm_num) hm_le
      have h2 : (2 : ℝ) ^ ((r - m) / 2) ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (6 : ℝ) ^ m * (2 : ℝ) ^ ((r - m) / 2) ≤ 6 ^ r * 2 ^ r :=
            mul_le_mul h6 h2 (by positivity) (by positivity)
        _ = 12 ^ r := by rw [← mul_pow]; norm_num
    calc (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m)
        ≤ (r.choose m : ℝ) *
            (2 * Real.exp 1 * 6 ^ m * (m.factorial : ℝ) * (((3 * m + 1) / 2).factorial : ℝ)) *
            (6 * Real.sqrt (Real.exp 1) * ((r - m).factorial : ℝ) *
              2 ^ ((r - m) / 2) * (((r - m) / 2).factorial : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le (Nat.cast_nonneg _)) hphi_le
            (carmonPhiDerivBound_nonneg _) (by positivity)
      _ = 12 * Real.exp 1 * Real.sqrt (Real.exp 1) * ((6 : ℝ) ^ m * 2 ^ ((r - m) / 2)) *
            ((r.choose m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ)) *
            ((((3 * m + 1) / 2).factorial : ℝ) * (((r - m) / 2).factorial : ℝ)) := by ring
      _ = 12 * Real.exp 1 * Real.sqrt (Real.exp 1) * ((6 : ℝ) ^ m * 2 ^ ((r - m) / 2)) *
            (r.factorial : ℝ) *
            ((((3 * m + 1) / 2).factorial : ℝ) * (((r - m) / 2).factorial : ℝ)) := by rw [hchoose]
      _ ≤ 12 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r * (r.factorial : ℝ) *
            (((3 * r + 1) / 2).factorial : ℝ) := by gcongr
      _ ≤ 24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r * (r.factorial : ℝ) *
            (((3 * r + 1) / 2).factorial : ℝ) := by
          have : 0 ≤ Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r * (r.factorial : ℝ) *
              (((3 * r + 1) / 2).factorial : ℝ) := by positivity
          linarith
  have hphi_head : carmonPhiDerivBound r ≤
      24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r *
        (r.factorial : ℝ) * (((3 * r + 1) / 2).factorial : ℝ) := by
    have h0 := hterm 0 (Finset.mem_range.mpr (Nat.succ_pos r))
    have hpsi0 : (1 : ℝ) ≤ carmonPsiDerivBound 0 := by
      rw [carmonPsiDerivBound]
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simp; linarith
    calc carmonPhiDerivBound r = (r.choose 0 : ℝ) * 1 * carmonPhiDerivBound (r - 0) := by simp
      _ ≤ (r.choose 0 : ℝ) * carmonPsiDerivBound 0 * carmonPhiDerivBound (r - 0) :=
          mul_le_mul_of_nonneg_right (by simpa using hpsi0) (carmonPhiDerivBound_nonneg _)
      _ ≤ _ := h0
  have hsum_le :
      carmonPhiDerivBound r + 2 * ∑ m ∈ Finset.range (r + 1),
        (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m) ≤
      (1 + 2 * ((r : ℝ) + 1)) * (24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r *
        (r.factorial : ℝ) * (((3 * r + 1) / 2).factorial : ℝ)) := by
    have hs := (Finset.sum_le_sum hterm).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    push_cast at hs
    linarith
  have hr1_pow : 1 + 2 * ((r : ℝ) + 1) ≤ 4 ^ r := by
    suffices ∀ k : ℕ, 2 ≤ k → 1 + 2 * ((k : ℝ) + 1) ≤ 4 ^ k from this r hr2
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with h2 | hlt
      · have : k = 1 := by omega
        subst this; norm_num
      · rw [pow_succ]; push_cast
        have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ k := le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)
        linarith [ih (by omega)]
  set K : ℕ := (3 * r + 1) / 2
  have hK_le : K ≤ 2 * r := by omega
  have hK_fac : (K.factorial : ℝ) ≤ (2 : ℝ) ^ K * (r : ℝ) ^ K := by
    calc (K.factorial : ℝ) ≤ (K : ℝ) ^ K := factorial_le_pow_self K
      _ ≤ (2 * (r : ℝ)) ^ K := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hK_le) K
      _ = (2 : ℝ) ^ K * (r : ℝ) ^ K := mul_pow 2 (r : ℝ) K
  have h2K : (2 : ℝ) ^ K ≤ 4 ^ r := by
    calc (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (2 * r) := pow_le_pow_right₀ (by norm_num) hK_le
      _ = 4 ^ r := by rw [pow_mul]; norm_num
  have hr_2q : r ≤ 2 * q := by omega
  have hpref :
      (1 + 2 * ((r : ℝ) + 1)) * (24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r) *
        (2 : ℝ) ^ K ≤ Real.exp (16 * (q : ℝ)) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsqrt_e : Real.sqrt (Real.exp 1) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hprod_le :
        (1 + 2 * ((r : ℝ) + 1)) * (24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r) *
          (2 : ℝ) ^ K ≤ 144 * 192 ^ r := by
      have h1 :
          (1 + 2 * ((r : ℝ) + 1)) * (24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r) *
            (2 : ℝ) ^ K ≤ 4 ^ r * (144 * 12 ^ r) * 4 ^ r := by
        have : 24 * Real.exp 1 * Real.sqrt (Real.exp 1) ≤ 144 := by nlinarith [Real.exp_pos 1]
        gcongr
      refine h1.trans_eq ?_
      rw [show (192 : ℝ) ^ r = 4 ^ r * 12 ^ r * 4 ^ r from by
        rw [← mul_pow, ← mul_pow]; norm_num]; ring
    have h144 : (144 : ℝ) * 192 ^ r ≤ (144 * 192 ^ 2 : ℝ) ^ q := by
      have h192 : (192 : ℝ) ^ r ≤ (192 ^ 2 : ℝ) ^ q := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hr_2q
      calc (144 : ℝ) * 192 ^ r ≤ 144 ^ q * (192 ^ 2) ^ q :=
            mul_le_mul (le_self_pow₀ (by norm_num) (Nat.ne_of_gt hq)) h192
              (by positivity) (by positivity)
        _ = (144 * 192 ^ 2 : ℝ) ^ q := (mul_pow 144 (192 ^ 2) q).symm
    have hbase : (144 * 192 ^ 2 : ℝ) ≤ Real.exp 16 := by
      have he2 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (144 * 192 ^ 2 : ℝ) = 5308416 := by norm_num
        _ ≤ (2.71 : ℝ) ^ 16 := by norm_num
        _ ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he2 16
        _ = Real.exp 16 := by rw [← Real.exp_natCast_mul]; norm_num
    calc (1 + 2 * ((r : ℝ) + 1)) * (24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r) *
          (2 : ℝ) ^ K
        ≤ 144 * 192 ^ r := hprod_le
      _ ≤ (144 * 192 ^ 2 : ℝ) ^ q := h144
      _ ≤ (Real.exp 16) ^ q := pow_le_pow_left₀ (by norm_num) hbase q
      _ = Real.exp (16 * (q : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr_pow :
      (r.factorial : ℝ) * (r : ℝ) ^ K ≤ Real.exp (((r : ℝ) + (K : ℝ)) * Real.log (r : ℝ)) := by
    calc (r.factorial : ℝ) * (r : ℝ) ^ K
        ≤ (r : ℝ) ^ r * (r : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right (factorial_le_pow_self r) (by positivity)
      _ = (r : ℝ) ^ (r + K) := (pow_add (r : ℝ) r K).symm
      _ = ((r : ℝ) ^ ((r + K : ℕ) : ℝ)) := (Real.rpow_natCast (r : ℝ) (r + K)).symm
      _ = Real.exp (Real.log (r : ℝ) * ((r + K : ℕ) : ℝ)) := Real.rpow_def_of_pos hr_pos _
      _ = Real.exp (((r : ℝ) + (K : ℝ)) * Real.log (r : ℝ)) := by congr 1; push_cast; ring
  have hexp_pow_le :
      ((r : ℝ) + (K : ℝ)) * Real.log (r : ℝ) ≤
        (5 / 2 : ℝ) * (q : ℝ) * Real.log (q : ℝ) + 6 * (q : ℝ) := by
    have hlog_r_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
    have hlog_2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_q : Real.log (q : ℝ) ≤ (q : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by exact_mod_cast hq)
    have hlog_r_le : Real.log (r : ℝ) ≤ Real.log (q : ℝ) + 1 := by
      have hr_le_2q : (r : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hr_2q
      have h1 := Real.log_le_log hr_pos hr_le_2q
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : q ≠ 0))] at h1
      linarith
    have hrK_le : (r : ℝ) + (K : ℝ) ≤ (5 / 2 : ℝ) * (q : ℝ) + 3 := by
      have hK2R : 2 * (K : ℝ) ≤ 3 * (r : ℝ) + 1 :=
        by exact_mod_cast (by omega : 2 * K ≤ 3 * r + 1)
      have hrR : (r : ℝ) = (q : ℝ) + 1 := by push_cast [r]; rfl
      linarith
    have hmul : ((r : ℝ) + (K : ℝ)) * Real.log (r : ℝ) ≤
        ((5 / 2 : ℝ) * (q : ℝ) + 3) * (Real.log (q : ℝ) + 1) :=
      mul_le_mul hrK_le hlog_r_le hlog_r_nonneg (by positivity)
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith [show ((5 / 2 : ℝ) * (q : ℝ) + 3) * (Real.log (q : ℝ) + 1) =
      (5 / 2 : ℝ) * (q : ℝ) * Real.log (q : ℝ) + (5 / 2 : ℝ) * (q : ℝ) +
        3 * Real.log (q : ℝ) + 3 from by ring]
  calc carmonPhiDerivBound r + 2 * ∑ m ∈ Finset.range (r + 1),
        (r.choose m : ℝ) * carmonPsiDerivBound m * carmonPhiDerivBound (r - m)
      ≤ (1 + 2 * ((r : ℝ) + 1)) * (24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r *
          (r.factorial : ℝ) * (K.factorial : ℝ)) := hsum_le
    _ ≤ (1 + 2 * ((r : ℝ) + 1)) * (24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r *
          (r.factorial : ℝ) * ((2 : ℝ) ^ K * (r : ℝ) ^ K)) := by gcongr
    _ = ((1 + 2 * ((r : ℝ) + 1)) * (24 * Real.exp 1 * Real.sqrt (Real.exp 1) * 12 ^ r) *
          (2 : ℝ) ^ K) * ((r.factorial : ℝ) * (r : ℝ) ^ K) := by ring
    _ ≤ Real.exp (16 * (q : ℝ)) *
          Real.exp ((5 / 2 : ℝ) * (q : ℝ) * Real.log (q : ℝ) + 6 * (q : ℝ)) := by
        gcongr
        exact hr_pow.trans (Real.exp_le_exp.mpr hexp_pow_le)
    _ = Real.exp ((5 / 2 : ℝ) * (q : ℝ) * Real.log (q : ℝ) + 22 * (q : ℝ)) := by
        rw [← Real.exp_add]; ring_nf

end CarmonZeroChain

section Witnesses

/-- Nontrivial positive, negative, and sharpness witnesses for `carmonZeroChain`. -/
theorem carmonZeroChain_witness :
    1 < ‖gradient (carmonZeroChain 2) 0‖ ∧
      ‖gradient (carmonZeroChain 1) (EuclideanSpace.single 0 1)‖ = 1 ∧
      ¬ fderivProg 1 (carmonZeroChain 2) 0 ≤ 0 ∧
      HasLipschitzIteratedFDeriv (carmonZeroChain 2) 1 (carmonLipschitz 1) := by
  refine ⟨?_, ?_, ?_, hasLipschitzIteratedFDeriv_carmonZeroChain (T := 2) (by norm_num)⟩
  · refine one_lt_norm_gradient_carmonZeroChain_of_vecProg_zero_lt ?_
    rw [vecProg_zero_of_nonneg le_rfl]; norm_num
  · let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hvp0 : vecProg 1 x₁ = 0 := by
      rw [vecProg_eq_zero_iff]; intro i; fin_cases i; simp [x₁]
    have hge := norm_gradient_carmonZeroChain_ge_one (T := 1) le_rfl (by omega : vecProg 1 x₁ < 1)
    have hdiff : DifferentiableAt ℝ (carmonZeroChain 1) x₁ :=
      (contDiff_carmonZeroChain 1).differentiable (by simp) x₁
    have hf : fderiv ℝ (carmonZeroChain 1) x₁ (EuclideanSpace.single 0 1) = -1 := by
      rw [fderiv_carmonZeroChain_single 0 x₁ 0, carmonPartialTerm, carmonLeftTerm,
        carmonRightTerm]
      simp only [Fin.val_zero, ↓reduceDIte, Nat.lt_irrefl, add_zero]
      have hx0 : x₁ 0 = 1 := by simp [x₁]
      rw [hx0, deriv_carmonZeroChainPhi, show -(1 : ℝ) ^ 2 / 2 = -1 / 2 by norm_num]
      have hsq1 : Real.sqrt (Real.exp 1) * Real.exp (-1 / 2) = 1 := by
        have hs : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
          rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
            ← Real.exp_natCast_mul]
          norm_num
        rw [hs, ← Real.exp_add]; norm_num
      linarith
    have hgrad_eq : gradient (carmonZeroChain 1) x₁ = EuclideanSpace.single (0 : Fin 1) (-1) := by
      have h0 : (gradient (carmonZeroChain 1) x₁) 0 = -1 := by
        have hinner := EuclideanSpace.inner_single_right (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ)
          (gradient (carmonZeroChain 1) x₁)
        rw [← hf]
        simpa using hinner.symm
      ext i; fin_cases i; simp [h0]
    have hle : ‖gradient (carmonZeroChain 1) x₁‖ ≤ 1 := by
      rw [hgrad_eq, PiLp.norm_single, norm_neg, norm_one]
    exact le_antisymm hle hge
  · rw [fderivProg_one_eq_vecProg
      ((contDiff_carmonZeroChain 2).differentiable (by simp) 0)]
    have hlt : 1 < ‖gradient (carmonZeroChain 2) 0‖ := by
      refine one_lt_norm_gradient_carmonZeroChain_of_vecProg_zero_lt ?_
      rw [vecProg_zero_of_nonneg le_rfl]; norm_num
    intro hle
    have h0 : gradient (carmonZeroChain 2) 0 = 0 := by
      ext i; exact eq_zero_of_vecProg_zero_le (hle.trans (Nat.zero_le _))
    rw [h0, norm_zero] at hlt
    norm_num at hlt

end Witnesses

end Optimization

end
